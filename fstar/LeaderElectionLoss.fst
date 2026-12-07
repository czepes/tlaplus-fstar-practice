module LeaderElectionLoss
open LeaderElection
open LeaderElectionSafety
module S = FStar.Set

(* 0. Расширение модели потерями сообщений. *)
(* Все переходы LeaderElection сохранены; дополнительное действие удаляет *)
(* произвольное сообщение из сети. Состояние транспорта не добавляется. *)
(* Потери могут происходить в любом количестве и не требуют справедливости. *)


(* 1. Потеря сообщения. Преобразование совпадает с ignore_message, *)
(* но разрешено независимо от того, как получатель обработал бы сообщение. *)
let drop_message
  (#s:pos)
  (st:cluster_state_t s)
  (msg:message_t s{S.mem msg st.messages})
  : cluster_state_t s
  = ignore_message st msg

(* 2. Расширенное отношение переходов: обычный шаг либо потеря. *)
noeq
type loss_next (#s:pos) : cluster_state_t s -> cluster_state_t s -> Type =
  | LossBase :
    st:cluster_state_t s ->
    st':cluster_state_t s ->
    transition:next st st' ->
    loss_next st st'
  | LossDrop :
    st:cluster_state_t s ->
    msg:message_t s{S.mem msg st.messages} ->
    loss_next st (drop_message st msg)

(* 3. Достижимость допускает произвольное чередование обычных шагов, *)
(* потерь сообщений и шагов без изменения состояния. *)
noeq
type loss_reachable (#s:pos) : cluster_state_t s -> Type =
  | LossReachableInit :
    loss_reachable (initial_state #s ())
  | LossReachableStep :
    st:cluster_state_t s ->
    st':cluster_state_t s ->
    before:loss_reachable st ->
    transition:loss_next st st' ->
    loss_reachable st'
  | LossReachableStutter :
    st:cluster_state_t s ->
    before:loss_reachable st ->
    loss_reachable st

(* 4. Сохранение прежнего усиленного инварианта. *)
(* Потеря сохраняет тот же свидетель истории голосования; обычный шаг *)
(* сохраняет инвариант по доказательству из LeaderElectionSafety. *)
let loss_next_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (st':cluster_state_t s)
  (transition:loss_next st st')
  : Lemma (requires (invariant st))
          (ensures (invariant st'))
  = match transition with
    | LossBase before after base ->
      next_invariant before after base
    | LossDrop before msg ->
      ignore_message_invariant before msg


(* Структурная индукция по конечному исполнению расширенной модели. *)
let rec loss_reachable_invariant
  (#s:pos)
  (st:cluster_state_t s)
  (execution:loss_reachable st)
  : Lemma (ensures (invariant st))
          (decreases execution)
  = match execution with
    | LossReachableInit  ->
      initial_invariant #s ()
    | LossReachableStep before after previous transition ->
      loss_reachable_invariant before previous;
      loss_next_invariant before after transition
    | LossReachableStutter same previous ->
      loss_reachable_invariant same previous

(* 5. ElectionSafety при произвольных потерях для любого #s:pos. *)
(* Теорема не гарантирует завершения выборов: потери могут помешать *)
(* кандидату получить большинство, но не создают второго лидера срока. *)
let loss_reachable_election_safety
  (#s:pos)
  (st:cluster_state_t s)
  (execution:loss_reachable st)
  : Lemma (ensures (election_safety st))
  = loss_reachable_invariant st execution;
    invariant_safety st
