module LeaderElectionUnsafe
open LeaderElection
open LeaderElectionSafety
module S = FStar.Set

(* 0. Намеренная ошибка протокола. *)
(* При совпадении сроков узел может повторно голосовать за другого *)
(* кандидата. Начало выборов, получение голосов и избрание не изменены. *)
(* Модель параметризована произвольным #s:pos; контрпример использует s = 3. *)


(* 1. Выдача голоса без ограничения на прежний выбор. *)
(* Запрос по-прежнему должен находиться в сети, а срок — совпадать. *)
(* Безопасный grant_vote здесь неприменим: аргумент voter имеет тип *)
(* valid_voter_t st t candidate, запрещающий выбор другого кандидата. *)
let unsafe_grant_vote
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:node_t s{
    S.mem (RequestVote t candidate voter) st.messages /\
    (st.node_states voter).term = t
  })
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


(* Изменена только ветвь совпадающего срока: проверка can_vote убрана. *)
(* При большем и меньшем сроках действует исходный обработчик. *)
let unsafe_handle_request_vote
  (#s:pos)
  (st:cluster_state_t s)
  (t:term_t)
  (candidate:node_t s)
  (voter:node_t s{
    S.mem (RequestVote t candidate voter) st.messages
  })
  : cluster_state_t s
  = if (st.node_states voter).term = t
    then unsafe_grant_vote st t candidate voter
    else handle_request_vote st t candidate voter

let unsafe_handle_message
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : cluster_state_t s
  = match msg with
    | RequestVote t candidate voter ->
      unsafe_handle_request_vote st t candidate voter
    | VoteGranted t voter candidate ->
      handle_vote_granted st t voter candidate


(* 2. Отношение переходов с заменённым обработчиком. *)
(* Безопасная и небезопасная обработка не являются альтернативными *)
(* действиями: запросы обрабатываются только новым обработчиком. *)
noeq
type unsafe_next (#s:pos) : cluster_state_t s -> cluster_state_t s -> Type =
  | UnsafeStartElection :
    st:cluster_state_t s ->
    node:node_t s{(st.node_states node).role <> Leader} ->
    unsafe_next st (start_election st node)
  | UnsafeBecomeLeader :
    st:cluster_state_t s ->
    node:node_t s{
      (st.node_states node).role = Candidate /\
      st_votes_majority st node
    } ->
    unsafe_next st (become_leader st node)
  | UnsafeHandleMessage :
    st:cluster_state_t s ->
    msg:message_t s{S.mem msg st.messages} ->
    unsafe_next st (unsafe_handle_message st msg)

noeq
type unsafe_reachable (#s:pos) : cluster_state_t s -> Type =
  | UnsafeReachableInit :
    unsafe_reachable (initial_state #s ())
  | UnsafeReachableStep :
    st:cluster_state_t s ->
    st':cluster_state_t s ->
    before:unsafe_reachable st ->
    transition:unsafe_next st st' ->
    unsafe_reachable st'
  | UnsafeReachableStutter :
    st:cluster_state_t s ->
    before:unsafe_reachable st ->
    unsafe_reachable st


(* 3. Контрпример: два лидера в первом сроке на трёх узлах. *)
(* Узлы 0 и 1 начинают выборы и голосуют за себя. Узел 2 сначала *)
(* голосует за 0, затем за 1. Большинства {0,2} и {1,2} избирают *)
(* разных лидеров в одном сроке из-за повторного голоса общего узла. *)
let s0 = initial_state #3 ()
let s1 = start_election s0 0
let s2 = start_election s1 1
let s3 = unsafe_handle_message s2 (RequestVote 1 0 2)
let s4 = unsafe_handle_message s3 (VoteGranted 1 2 0)
let s5 = become_leader s4 0
let s6 = unsafe_handle_message s5 (RequestVote 1 1 2)
let s7 = unsafe_handle_message s6 (VoteGranted 1 2 1)
let s8 = become_leader s7 1


(* Свидетельство достижимости проверяет каждый шаг, включая наличие *)
(* доставляемых сообщений в сети и большинство перед избранием. *)
let concrete_reachable () : Tot (unsafe_reachable s8)
  = let r1 = UnsafeReachableStep s0 s1 UnsafeReachableInit
      (UnsafeStartElection s0 0) in
    let r2 = UnsafeReachableStep s1 s2 r1
      (UnsafeStartElection s1 1) in
    let r3 = UnsafeReachableStep s2 s3 r2
      (UnsafeHandleMessage s2 (RequestVote 1 0 2)) in
    let r4 = UnsafeReachableStep s3 s4 r3
      (UnsafeHandleMessage s3 (VoteGranted 1 2 0)) in
    let r5 = UnsafeReachableStep s4 s5 r4
      (UnsafeBecomeLeader s4 0) in
    let r6 = UnsafeReachableStep s5 s6 r5
      (UnsafeHandleMessage s5 (RequestVote 1 1 2)) in
    let r7 = UnsafeReachableStep s6 s7 r6
      (UnsafeHandleMessage s6 (VoteGranted 1 2 1)) in
    UnsafeReachableStep s7 s8 r7 (UnsafeBecomeLeader s7 1)


(* 4. Нарушение ElectionSafety в достижимом состоянии. *)
(* concrete_reachable подтверждает допустимость трассы. Для опровержения *)
(* безопасности достаточно двух разных лидеров в одном сроке; *)
(* усиленный инвариант и леммы о большинстве здесь не нужны. *)
let concrete_counterexample ()
  : Lemma (ensures (~(election_safety s8)))
  = let _execution = concrete_reachable () in
    assert (S.mem (1, 0) s8.elected /\ S.mem (1, 1) s8.elected);
    ()
