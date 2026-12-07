module LeaderElectionSafety
open LeaderElection
module S = FStar.Set

(* 0. Схема доказательства безопасности выборов. *)
(* Начальное состояние удовлетворяет усиленному инварианту; каждый *)
(* переход next его сохраняет; инвариант влечёт ElectionSafety. *)
(* Индукция по достижимости даёт безопасность всех конечных префиксов *)
(* исполнения. История голосования используется только в доказательстве *)
(* и не добавляет переменных или переходов в модель LeaderElection. *)


(* 1. Проверяемое свойство. *)
(* В одном сроке не могут быть избраны два разных лидера. *)
(* Проверяется история elected, а не только текущие роли узлов. *)
let election_safety (#s:pos) (st:cluster_state_t s)
  : prop
  = forall (t:term_t) (n1:node_t s) (n2:node_t s).
      S.mem (t, n1) st.elected /\
      S.mem (t, n2) st.elected ==>
      n1 == n2


(* Начальное состояние безопасно: история избраний пуста. *)
(* Начало выборов также сохраняет безопасность, поскольку не меняет elected. *)
(* Для общего доказательства потребуется более сильный инвариант. *)
let initial_state_safety (#s:pos) ()
  : Lemma (ensures (election_safety (initial_state #s ())))
  = ()

let start_election_safety
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{(st.node_states node).role <> Leader})
  : Lemma (requires (election_safety st))
          (ensures (election_safety (start_election st node)))
  = ()


(* 2. История голосования — вспомогательный свидетель доказательства. *)
(* Тройка (t, voter, candidate) означает голос voter за candidate в сроке t. *)
(* История не входит в состояние модели и не влияет на её переходы. *)
(* Она сохраняет голоса прошлых сроков, которые уже не видны в voted_for. *)
type vote_history_t (s:pos) =
  S.set (term_t & node_t s & node_t s)


(* Один узел не голосует за двух разных кандидатов в одном сроке. *)
let one_vote_per_term
  (#s:pos)
  (history:vote_history_t s)
  : prop
  = forall (t:term_t) (voter:node_t s)
      (c1:node_t s) (c2:node_t s).
      S.mem (t, voter, c1) history /\
      S.mem (t, voter, c2) history ==>
      c1 == c2

let empty_history_one_vote (#s:pos) ()
  : Lemma (ensures (one_vote_per_term #s S.empty))
  = ()


(* Исторический голос не относится к будущему сроку узла. *)
(* Если голос относится к текущему сроку, voted_for хранит того же кандидата. *)
let history_consistent_with_state
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : prop
  = forall (t:term_t) (voter:node_t s) (candidate:node_t s).
      let voter_st = st.node_states voter in
      S.mem (t, voter, candidate) history ==>
        t <= voter_st.term /\
        (t == voter_st.term ==>
          voter_st.voted_for == Some candidate)

let initial_history_consistent (#s:pos) ()
  : Lemma
    (ensures (history_consistent_with_state
      (initial_state #s ()) S.empty))
  = ()


(* Каждый учтённый кандидатом голос подтверждается историей *)
(* в текущем сроке этого кандидата. *)
let received_votes_valid
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : prop
  = forall (candidate:node_t s) (voter:node_t s).
      let cand_st = st.node_states candidate in
      S.mem voter cand_st.votes_received ==>
        S.mem (cand_st.term, voter, candidate) history

let initial_received_votes_valid (#s:pos) ()
  : Lemma
    (ensures (received_votes_valid (initial_state #s ()) S.empty))
  = ()


(* Каждый ответ VoteGranted в сети подтверждается историей голосования. *)
(* Это позволяет безопасно учитывать ответы при последующей доставке. *)
let vote_messages_valid
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : prop
  = forall (t:term_t) (voter:node_t s) (candidate:node_t s).
      S.mem (VoteGranted t voter candidate) st.messages ==>
        S.mem (t, voter, candidate) history

let initial_vote_messages_valid (#s:pos) ()
  : Lemma
    (ensures (vote_messages_valid (initial_state #s ()) S.empty))
  = ()


(* Каждое избрание подтверждается большинством узлов, действительно *)
(* голосовавших за этого лидера в данном сроке. Свидетель большинства *)
(* сохраняется и после смены роли или срока избранного узла. *)
let elected_has_majority
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : prop
  = forall (t:term_t) (leader:node_t s).
      S.mem (t, leader) st.elected ==> (
        exists (majority:S.set (node_t s)).
          votes_majority majority /\ (
            forall (voter:node_t s).
              S.mem voter majority ==>
              S.mem (t, voter, leader) history
          )
      )

let initial_state_has_majority (#s:pos) ()
  : Lemma
    (ensures(elected_has_majority (initial_state #s ()) S.empty))
  = ()


(* 3. Усиленный инвариант. *)
(* Все пять условий связывают историю голосов с состоянием и избраниями. *)
(* invariant скрывает конкретную историю: достаточно существования *)
(* свидетеля, согласованного с состоянием. *)
let votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : prop
  = one_vote_per_term history /\
    history_consistent_with_state st history /\
    received_votes_valid st history /\
    vote_messages_valid st history /\
    elected_has_majority st history

let invariant
  (#s:pos)
  (st:cluster_state_t s)
  : prop
  = exists (history:vote_history_t s).
      votes_invariant st history


(* Начальный случай индукции. Пустая история удовлетворяет всем *)
(* условиям и служит свидетелем инварианта начального состояния. *)
let initial_votes_invariant (#s:pos) ()
  : Lemma
    (ensures (votes_invariant (initial_state #s ()) S.empty))
  = empty_history_one_vote #s ();
    initial_history_consistent #s ();
    initial_received_votes_valid #s ();
    initial_vote_messages_valid #s ();
    initial_state_has_majority #s ()

let initial_invariant (#s:pos) ()
  : Lemma (ensures (invariant (initial_state #s ())))
  = initial_votes_invariant #s ();
    assert (votes_invariant (initial_state #s ()) S.empty)


(* 4. Пересечение большинства и вывод безопасности. *)
(* Если суммарное число элементов двух множеств среди первых count *)
(* узлов больше count, у множеств есть общий узел. *)
(* Доказательство — индукция по count: без общего последнего узла *)
(* неравенство сохраняется для оставшегося префикса. *)
let rec count_votes_intersection
  (#s:pos)
  (a:S.set (node_t s))
  (b:S.set (node_t s))
  (count:nat{ count <= s })
  : Lemma
    (requires (count_votes a count + count_votes b count > count))
    (ensures (exists (voter:node_t s). S.mem voter a /\ S.mem voter b))
    (decreases count)
  = if count = 0 then ()
    else
      let node = count - 1 in
      if S.mem node a && S.mem node b
      then assert (S.mem node a /\ S.mem node b)
      else count_votes_intersection a b node


(* Два строгих большинства одного кластера обязательно пересекаются. *)
let majorities_intersect
  (#s:pos)
  (a:S.set (node_t s))
  (b:S.set (node_t s))
  : Lemma (requires (votes_majority a /\ votes_majority b))
          (ensures (exists (voter:node_t s). S.mem voter a /\ S.mem voter b))
  = count_votes_intersection a b s


(* Два избранных лидера одного срока имеют большинства голосов. *)
(* Общий узел этих большинств должен был голосовать за обоих; *)
(* one_vote_per_term вынуждает кандидатов совпадать. *)
(* Остальные условия инварианта нужны для его сохранения переходами, *)
(* но для этого вывода достаточно двух указанных предпосылок. *)
let history_implies_safety
  (#s:pos)
  (st:cluster_state_t s)
  (history:vote_history_t s)
  : Lemma
    (requires (one_vote_per_term history /\
               elected_has_majority st history))
    (ensures (election_safety st))
  = (introduce forall (a:S.set (node_t s)) (b:S.set (node_t s)).
        votes_majority a /\ votes_majority b ==>
        (exists (voter:node_t s). S.mem voter a /\ S.mem voter b)
      with (
        if votes_majority a && votes_majority b
        then majorities_intersect a b
        else ()
      ));
    ()


(* Существование согласованной истории влечёт безопасность выборов. *)
let invariant_safety
  (#s:pos)
  (st:cluster_state_t s)
  : Lemma
    (requires (invariant st))
    (ensures (election_safety st))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with history_implies_safety st history


(* 5. Сохранение инварианта отдельными действиями. *)
(* Избрание не меняет историю голосов. Полученное большинство кандидата *)
(* служит свидетелем для новой записи в elected. Леммы с суффиксом *)
(* _votes_invariant работают с явной историей; леммы _invariant *)
(* скрывают её с помощью квантора существования. *)
let become_leader_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{
    (st.node_states node).role = Candidate /\
    st_votes_majority st node
  })
  (history:vote_history_t s)
  : Lemma
    (requires (votes_invariant st history))
    (ensures (votes_invariant (become_leader st node) history))
  = let candidate = st.node_states node in
    let majority = candidate.votes_received in
    assert (votes_majority majority);
    assert (forall (voter:node_t s).
      S.mem voter majority ==>
      S.mem (candidate.term, voter, node) history)

let become_leader_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{
    (st.node_states node).role = Candidate /\
    st_votes_majority st node
  })
  : Lemma (requires (invariant st))
          (ensures (invariant (become_leader st node)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with become_leader_votes_invariant st node history

let become_leader_safety
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{
    (st.node_states node).role = Candidate /\
    st_votes_majority st node
  })
  : Lemma (requires (invariant st))
          (ensures (election_safety (become_leader st node)))
  = become_leader_invariant st node;
    invariant_safety (become_leader st node)


(* Рассылка запросов не создаёт ответов VoteGranted. *)
(* Индукция по числу адресатов отделяет новые запросы от прежних голосов. *)
let rec election_requests_no_votes
  (#s:pos)
  (t:term_t)
  (src:node_t s)
  (count:nat{count <= s})
  : Lemma
    (ensures (forall (vote_term:term_t)
      (voter:node_t s) (candidate:node_t s).
      ~(S.mem (VoteGranted vote_term voter candidate)
        (election_requests t src count))))
    (decreases count)
  = if count = 0 then ()
    else election_requests_no_votes t src (count - 1)


(* Начало выборов расширяет историю самоголосом в новом сроке. *)
(* Согласованность истории с текущим сроком исключает прежние голоса *)
(* этого узла в новом сроке. Остальные исторические голоса сохраняются. *)
let start_election_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{(st.node_states node).role <> Leader})
  (history:vote_history_t s)
  : Lemma
    (requires (votes_invariant st history))
    (ensures (
      votes_invariant
        (start_election st node)
        (S.add ((st.node_states node).term + 1, node, node) history)
    ))
  = let next_term = (st.node_states node).term + 1 in
    let next_history = S.add (next_term, node, node) history in
    let next = start_election st node in
    election_requests_no_votes next_term node s;
    assert (one_vote_per_term next_history);
    assert (history_consistent_with_state next next_history);
    assert (received_votes_valid next next_history);
    assert (vote_messages_valid next next_history);
    assert (elected_has_majority next next_history)

let start_election_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s{(st.node_states node).role <> Leader})
  : Lemma (requires (invariant st))
          (ensures (invariant (start_election st node)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with start_election_votes_invariant st node history


(* Удаление сообщения сохраняет инвариант с той же историей: оно *)
(* не создаёт неподтверждённых голосов и не меняет состояние узлов. *)
let ignore_message_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  (history:vote_history_t s)
  : Lemma
    (requires (votes_invariant st history))
    (ensures (votes_invariant (ignore_message st msg) history))
  = ()

let ignore_message_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : Lemma (requires (invariant st))
          (ensures (invariant (ignore_message st msg)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with ignore_message_votes_invariant st msg history


(* Выдача голоса добавляет в историю (t, voter, candidate). *)
(* Допустимость голосования и согласованность voted_for с историей *)
(* исключают голос за другого кандидата в том же сроке. *)
(* Новый ответ VoteGranted подтверждается добавленной записью. *)
let grant_vote_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:valid_voter_t st t candidate)
  (history:vote_history_t s)
  : Lemma (requires (votes_invariant st history))
          (ensures (votes_invariant
            (grant_vote st t candidate voter)
            (S.add (t, voter, candidate) history)
          ))
  = ()

let grant_vote_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:valid_voter_t st t candidate)
  : Lemma
    (requires (invariant st))
    (ensures (invariant (grant_vote st t candidate voter)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with grant_vote_votes_invariant st t candidate voter history


(* Переход к большему сроку сохраняет прежнюю историю. Старые голоса *)
(* теперь относятся к прошлым срокам; отданный и полученные голоса *)
(* нового локального состояния пусты. *)
let advance_term_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s)
  (t:term_t{(st.node_states node).term < t})
  (history:vote_history_t s)
  : Lemma
    (requires (votes_invariant st history))
    (ensures (votes_invariant (advance_term st node t) history))
  = ()

let advance_term_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (node:node_t s)
  (t:term_t{(st.node_states node).term < t})
  : Lemma
    (requires (invariant st))
    (ensures (invariant (advance_term st node t)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with advance_term_votes_invariant st node t history


(* Обработчик запроса повторяет разбор ветвей действия: *)
(* при большем сроке последовательно применяет повышение срока *)
(* и выдачу голоса; при совпадающем — выдачу либо игнорирование. *)
(* История расширяется только в ветвях фактической выдачи голоса. *)
let handle_request_vote_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:node_t s{
    S.mem (RequestVote t candidate voter) st.messages
  })
  (history:vote_history_t s)
  : Lemma
      (requires (votes_invariant st history))
      (ensures (
        let prev = st.node_states voter in
        let next_history =
          if prev.term < t || (
            prev.term = t &&
            can_vote candidate prev
          )
          then S.add (t, voter, candidate) history
          else history
        in
        votes_invariant
          (handle_request_vote st t candidate voter)
          next_history
      ))
  = let prev = st.node_states voter in
    if prev.term < t then (
      advance_term_votes_invariant st voter t history;
      let after = advance_term st voter t in
      grant_vote_votes_invariant after t candidate voter history
    ) else if prev.term = t && can_vote candidate prev
    then grant_vote_votes_invariant st t candidate voter history
    else ignore_message_votes_invariant
      st (RequestVote t candidate voter) history

let handle_request_vote_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:node_t s{
    S.mem (RequestVote t candidate voter) st.messages
  })
  : Lemma
      (requires (invariant st))
      (ensures (invariant (handle_request_vote st t candidate voter)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with handle_request_vote_votes_invariant
      st t candidate voter history


(* Учёт ответа сохраняет историю: голос уже подтверждён условием *)
(* vote_messages_valid. Множество учтённых голосов остаётся корректным. *)
let accept_vote_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:valid_candidate_t st t voter)
  (history:vote_history_t s)
  : Lemma
      (requires (votes_invariant st history))
      (ensures (votes_invariant
        (accept_vote st t voter candidate) history))
  = ()

let accept_vote_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:valid_candidate_t st t voter)
  : Lemma (requires (invariant st))
          (ensures (invariant (accept_vote st t voter candidate)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with accept_vote_votes_invariant
      st t voter candidate history


(* Обработчик ответа сохраняет ту же историю во всех ветвях: *)
(* повышает срок и удаляет ответ, учитывает голос либо игнорирует его. *)
let handle_vote_granted_votes_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:node_t s {
    S.mem (VoteGranted t voter candidate) st.messages
  })
  (history:vote_history_t s)
  : Lemma
      (requires (votes_invariant st history))
      (ensures (votes_invariant
        (handle_vote_granted st t voter candidate) history))
  = let prev = st.node_states candidate in
    if prev.term < t then (
      advance_term_votes_invariant st candidate t history;
      let after = advance_term st candidate t in
      ignore_message_votes_invariant
        after (VoteGranted t voter candidate) history
    ) else if prev.term = t && prev.role = Candidate
    then accept_vote_votes_invariant st t voter candidate history
    else ignore_message_votes_invariant
      st (VoteGranted t voter candidate) history

let handle_vote_granted_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (voter:node_t s)
  (candidate:node_t s {
    S.mem (VoteGranted t voter candidate) st.messages
  })
  : Lemma
      (requires (invariant st))
      (ensures (invariant (handle_vote_granted st t voter candidate)))
  = eliminate exists (history:vote_history_t s).
      votes_invariant st history
    with handle_vote_granted_votes_invariant
      st t voter candidate history


(* Сохранение инварианта при доставке следует из леммы *)
(* соответствующего обработчика сообщения. *)
let handle_message_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : Lemma
      (requires (invariant st))
      (ensures (invariant (handle_message st msg)))
  = match msg with
    | RequestVote t candidate voter ->
      handle_request_vote_invariant st t candidate voter
    | VoteGranted t voter candidate ->
      handle_vote_granted_invariant st t voter candidate


(* 6. Индуктивность относительно общего перехода. *)
(* Разбор свидетельства next сводит доказательство к одной *)
(* из трёх уже проверенных лемм действий системы. *)
let next_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (st':cluster_state_t s)
  (transition:next st st')
  : Lemma (requires (invariant st))
          (ensures (invariant st'))
  = match transition with
    | NextStartElection _ node ->
      start_election_invariant st node
    | NextBecomeLeader _ node ->
      become_leader_invariant st node
    | NextHandleMessage _ msg ->
      handle_message_invariant st msg


(* 7. Инвариант во всех достижимых состояниях. *)
(* Структурная индукция по свидетельству конечного исполнения: *)
(* - Начальное состояние удовлетворяет инварианту. *)
(* - Переход next сохраняет его по next_invariant. *)
(* - Шаг без изменения состояния использует результат для того же состояния. *)
let rec reachable_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (execution:reachable st)
  : Lemma (ensures (invariant st))
          (decreases execution)
  = match execution with
    | ReachableInit  ->
      initial_invariant #s ()
    | ReachableStep before after previous transition ->
      reachable_invariant before previous;
      next_invariant before after transition
    | ReachableStutter same previous ->
      reachable_invariant same previous


(* Итоговая теорема ElectionSafety. Для любого положительного размера *)
(* кластера и любого достижимого состояния два разных лидера *)
(* не могут быть избраны в одном сроке. Отдельная предпосылка *)
(* инварианта не нужна: она следует из достижимости. *)
(* Теорема не утверждает завершение выборов или формальную *)
(* эквивалентность этой модели спецификации TLA+. *)
let reachable_election_safety
  (#s:pos)
  (st:cluster_state_t s)
  (execution:reachable st)
  : Lemma (ensures (election_safety st))
  = reachable_invariant st execution;
    invariant_safety st
