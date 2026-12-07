module LeaderElection
module S = FStar.Set

(* 0. Назначение модели и принятые упрощения. *)
(* Модель описывает выборы лидера в Raft: начало выборов, обмен запросами *)
(* и голосами, избрание кандидата с большинством голосов. Журнал, heartbeat, *)
(* реальные таймеры, сбои и восстановление узлов не рассматриваются. *)
(* Начало выборов недетерминировано. *)
(* Размер кластера произволен, а сроки не ограничены. *)
(* Свойство ElectionSafety и его доказательство находятся *)
(* в модуле LeaderElectionSafety; модель от доказательства не зависит. *)


(* 1. Типы узлов и сообщений. *)
(* Размер кластера s положителен; идентификаторы узлов лежат от 0 до s - 1. *)
(* Сроки не ограничены сверху. Параметр s передаётся неявно через (#s:pos). *)
type term_t = nat

type node_t (s:pos) = id:nat{id < s}

type role_t =
  | Follower
  | Candidate
  | Leader

type message_t (s:pos) =
  | RequestVote :
    t:term_t ->
    from:node_t s ->
    to:node_t s ->
    message_t s
  | VoteGranted :
    t:term_t ->
    from:node_t s ->
    to:node_t s ->
    message_t s


(* 2. Состояние системы. *)
(* node_states хранит локальное состояние каждого узла: роль, срок, *)
(* отданный голос и множество полученных голосов текущей кампании. *)
(* messages — неупорядоченное множество сообщений в сети; совпадающие *)
(* сообщения не различаются. elected — накапливаемая история избраний. *)
(* Смена роли узла не удаляет сведения о его прежних избраниях. *)
noeq
type node_state_t (s:pos) = {
  role: role_t;
  term: term_t;
  voted_for: option (node_t s);
  votes_received: S.set (node_t s)
}

noeq
type cluster_state_t (s:pos) = {
  node_states: node_t s -> node_state_t s;
  messages: S.set (message_t s);
  elected: S.set (term_t & node_t s)
}


(* 3. Начальное состояние. *)
(* Все узлы — последователи в нулевом сроке. Отданных и полученных *)
(* голосов нет, сеть и история избраний пусты. *)
let initial_state (#s:pos) ()
  : cluster_state_t s
  = {
    node_states = (fun _ -> {
      role = Follower;
      term = 0;
      voted_for = None;
      votes_received = S.empty
    });
    messages = S.empty;
    elected = S.empty
  }


(* 4. Вспомогательные операции. *)
(* Подсчёт голосов перебирает узлы с идентификаторами меньше count. *)
(* При count = s учитываются все узлы кластера; повторный голос одного *)
(* узла не увеличивает результат, поскольку голоса образуют множество. *)
let rec count_votes
  (#s:pos)
  (votes:S.set (node_t s))
  (count:nat{count <= s})
  : Tot nat (decreases count)
  = if count = 0 then 0
    else
      let node = count - 1 in
      let rest = count_votes votes node in
      if S.mem node votes
      then rest + 1
      else rest


(* Проверка наличия голосов строго более чем половины всех узлов. *)
(* st_votes_majority применяет то же определение к голосам кандидата. *)
let votes_majority
  (#s:pos)
  (votes:S.set (node_t s))
  : bool
  = 2 * (count_votes votes s) > s

let st_votes_majority
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s)
  : bool
  = votes_majority (st.node_states node).votes_received


(* Запросы голоса всем узлам с идентификаторами меньше count, кроме src. *)
(* Начало выборов вызывает эту функцию с count = s. *)
let rec election_requests
  (#s:pos)
  (t:term_t)
  (src:node_t s)
  (count:nat{count <= s})
  : Tot (S.set (message_t s))
        (decreases count)
  = if count = 0 then S.empty
    else
      let dest = count - 1 in
      let rest = election_requests t src dest in
      if dest = src
      then rest
      else S.add (RequestVote t src dest) rest


(* Игнорирование удаляет сообщение из сети, не меняя локальное *)
(* состояние узлов и историю избраний. *)
let ignore_message
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : cluster_state_t s
  = { st with messages = S.remove msg st.messages }


(* Переход к большему сроку: узел становится последователем, *)
(* сбрасывает отданный голос и множество полученных голосов. *)
let advance_term
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s)
  (t:term_t{(st.node_states node).term < t})
  : cluster_state_t s
  = let next_state = {
    role = Follower;
    term = t;
    voted_for = None;
    votes_received = S.empty;
  } in {
    st with node_states = (
        fun other -> if other = node
                  then next_state
                  else st.node_states other
    )
  }


(* Условия выдачи голоса: запрос находится в сети, сроки совпадают, *)
(* а узел ещё не голосовал либо уже голосовал за того же кандидата. *)
(* valid_voter_t — уточнённый тип узла, которому разрешено выдать голос *)
(* в состоянии st; can_vote — вычисляемая проверка прежнего выбора. *)
type valid_voter_t
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  = voter:node_t s{
    let voter_st = st.node_states voter in
        S.mem (RequestVote t candidate voter) st.messages /\
        voter_st.term = t /\
        (voter_st.voted_for = None \/
        voter_st.voted_for = Some candidate)
  }

let can_vote
  (#s:pos)
  (candidate: node_t s)
  (voter_st: node_state_t s)
  : bool
  = (voter_st.voted_for = None || voter_st.voted_for = Some candidate)


(* Выдача голоса фиксирует выбор узла, удаляет запрос из сети *)
(* и добавляет ответ VoteGranted. Аргумент voter имеет тип valid_voter_t, *)
(* поэтому условия выдачи голоса проверяются при вызове grant_vote. *)
let grant_vote
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:valid_voter_t st t candidate)
  : cluster_state_t s
  = let prev = st.node_states voter in
    let next_state = { prev with voted_for = Some candidate } in {
      st with
        node_states = (
          fun other -> if other = voter
                    then next_state
                    else st.node_states other
        );
        messages = S.add
          (VoteGranted t voter candidate)
          (S.remove (RequestVote t candidate voter) st.messages)
    }


(* valid_candidate_t — уточнённый тип получателя, которому разрешено *)
(* учесть ответ: сообщение находится в сети, его срок совпадает *)
(* со сроком получателя, а получатель — кандидат. *)
type valid_candidate_t
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  = candidate:node_t s{
    S.mem (VoteGranted t voter candidate) st.messages /\
    (st.node_states candidate).term = t /\
    (st.node_states candidate).role = Candidate
  }


(* Учёт ответа добавляет отправителя в множество полученных голосов *)
(* и удаляет ответ из сети. Тип valid_candidate_t аргумента candidate *)
(* обеспечивает допустимость учёта ответа при вызове accept_vote. *)
(* Даже при получении большинства избрание не происходит автоматически: *)
(* его задаёт отдельное become_leader. *)
let accept_vote
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:valid_candidate_t st t voter)
  : cluster_state_t s
  = let prev = st.node_states candidate in
    let next_state = {
      prev with votes_received = S.add voter prev.votes_received
    } in {
      st with
        node_states = (
          fun other -> if other = candidate
                    then next_state
                    else st.node_states other
        );
        messages = S.remove
          (VoteGranted t voter candidate)
          st.messages
    }


(* 5. Действия системы. *)
(* Начало выборов. Узел, не являющийся лидером: *)
(* 1. Увеличивает свой срок на единицу и становится кандидатом. *)
(* 2. Голосует за себя и заменяет полученные голоса на {node}. *)
(* 3. Добавляет в сеть запросы голоса остальным узлам. *)
let start_election
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{(st.node_states node).role <> Leader})
  : cluster_state_t s
  = let prev = st.node_states node in
    let next_term = prev.term + 1 in
    let candidate = {
      role = Candidate;
      term = next_term;
      voted_for = Some node;
      votes_received = S.singleton node
    } in {
      st with
        node_states = (
          fun other -> if other = node
                    then candidate
                    else st.node_states other
        );
        messages = S.union
          st.messages
          (election_requests next_term node s)
    }


(* Избрание лидера. Кандидат с большинством голосов становится *)
(* лидером; пара «срок, лидер» добавляется в историю избраний. *)
let become_leader
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{
    (st.node_states node).role = Candidate /\
    st_votes_majority st node
  })
  : cluster_state_t s
  = let prev = st.node_states node in
    let leader = { prev with role = Leader } in {
      st with
        node_states = (
          fun other -> if other = node
                    then leader
                    else st.node_states other
        );
        elected = S.add
          (leader.term, node)
          st.elected
    }


(* Обработка запроса голоса. Получатель сравнивает сроки: *)
(* - Больший срок: обновляет срок, становится последователем и голосует. *)
(* - Совпадающий срок: голосует, если ещё не выбрал другого кандидата. *)
(* - Меньший срок либо несовместимый выбор: игнорирует запрос. *)
(* Повторная выдача голоса тому же кандидату допустима. *)
let handle_request_vote
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:node_t s{
    S.mem (RequestVote t candidate voter) st.messages
  })
  : cluster_state_t s
  = let prev = st.node_states voter in
    if prev.term < t then
      let after = advance_term st voter t in
      grant_vote after t candidate voter
    else if prev.term = t && can_vote candidate prev
    then grant_vote st t candidate voter
    else ignore_message st (RequestVote t candidate voter)


(* Обработка полученного голоса. Получатель сравнивает сроки: *)
(* - Больший срок: обновляет срок, становится последователем *)
(*   и удаляет ответ без учёта голоса. *)
(* - Совпадающий срок: учитывает голос, только если остаётся кандидатом. *)
(* - Иначе игнорирует ответ. Во всех ветвях ответ удаляется из сети. *)
let handle_vote_granted
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:node_t s {
    S.mem (VoteGranted t voter candidate) st.messages
  })
  : cluster_state_t s
  = let prev = st.node_states candidate in
    if prev.term < t then
      let after = advance_term st candidate t in
      ignore_message after (VoteGranted t voter candidate)
    else if prev.term = t && prev.role = Candidate
    then accept_vote st t voter candidate
    else ignore_message st (VoteGranted t voter candidate)


(* Обработка одного сообщения из сети. Вид сообщения определяет, *)
(* какой из двух обработчиков задаёт изменение состояния. *)
(* Отправка уже добавила сообщение в messages; отдельного транспорта нет. *)
let handle_message
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : cluster_state_t s
  = match msg with
    | RequestVote t candidate voter ->
      handle_request_vote st t candidate voter
    | VoteGranted t voter candidate ->
      handle_vote_granted st t voter candidate


(* 6. Правила переходов. *)
(* Свидетельство next выбирает одно разрешённое действие: начало *)
(* выборов, избрание лидера или обработку сообщения из сети. *)
(* Предусловия действий заданы уточнениями типов аргументов. *)
(* Вспомогательные операции не являются самостоятельными шагами. *)
noeq
type next (#s:pos) : cluster_state_t s -> cluster_state_t s -> Type =
  | NextStartElection :
    st:cluster_state_t s ->
    node:node_t s{(st.node_states node).role <> Leader} ->
    next st (start_election st node)
  | NextBecomeLeader :
    st:cluster_state_t s ->
    node:node_t s{
    (st.node_states node).role = Candidate /\
    st_votes_majority st node
    } ->
    next st (become_leader st node)
  | NextHandleMessage :
    st:cluster_state_t s ->
    msg:message_t s{S.mem msg st.messages} ->
    next st (handle_message st msg)


(* 7. Достижимые состояния. *)
(* Достижимость задаётся конечным исполнением из начального состояния. *)
(* ReachableInit начальное состояние; *)
(* ReachableStep добавляет переход next; *)
(* ReachableStutter повторяет предыдущее состояние. *)
noeq
type reachable (#s:pos) : cluster_state_t s -> Type =
  | ReachableInit :
    reachable (initial_state #s ())
  | ReachableStep :
    st:cluster_state_t s ->
    st':cluster_state_t s ->
    before:reachable st ->
    transition:next st st' ->
    reachable st'
  | ReachableStutter :
    st:cluster_state_t s ->
    before:reachable st ->
    reachable st
