--------------------------- MODULE LeaderElection ---------------------------
EXTENDS Naturals, FiniteSets, TLC

(*******)
(* 0. Назначение спецификации и принятые упрощения. *)
(* Спецификация описывает выборы лидера в Raft: узлы начинают выборы, *)
(* обмениваются запросами и голосами, а кандидат с большинством голосов *)
(* становится лидером. Журнал и проверка его актуальности отсутствуют; *)
(* периодические сообщения лидера (heartbeat) не моделируются. *)
(* Реальные таймеры заменены недетерминированным началом выборов у любого *)
(* узла, который не является лидером. Сбои и восстановление узлов *)
(* не рассматриваются. Модель предназначена для проверки безопасности *)
(* выборов, а не гарантированного избрания лидера. *)
(*******)


(*******)
(* 1. Объявления переменных и констант. *)
(*******)

(*******)
(* Объявления констант. *)
(* Nodes — конечное множество узлов; None — значение «ещё не голосовал». *)
(* Follower, Candidate, Leader обозначают роли узлов. *)
(* RequestVote — вид сообщения с запросом голоса; *)
(* VoteGranted — вид сообщения с подтверждением голоса. *)
(* MaxTerm задаёт верхнюю границу сроков для исследования TLC. *)
(*******)
CONSTANTS Nodes, None,
          Follower, Candidate, Leader,
          RequestVote, VoteGranted,
          MaxTerm

(*******)
(* Объявления переменных. *)
(* nodeRole хранит роль каждого узла; currentTerm — его текущий срок. *)
(* votedFor хранит выбор узла в текущем сроке либо None; votesReceived — *)
(* множество узлов, чьи голоса получены в текущей кампании кандидата. *)
(* messages — неупорядоченное множество сообщений в сети: *)
(* порядок доставки не задан, совпадающие сообщения не различаются. *)
(* elected — накапливаемая история избраний: пары «срок, лидер». *)
(*******)
VARIABLES nodeRole, currentTerm,
          votedFor, votesReceived,
          messages, elected

(*******)
(* Кортеж всех переменных для шагов без изменения состояния (stuttering). *)
(*******)
vars == <<nodeRole, currentTerm, votedFor, votesReceived, messages, elected>>


(*******)
(* 2. Определения операторов. *)
(*******)

(*******)
(* 2.1. Операторы для конфигурации модели TLC. *)
(*******)

(*******)
(* Перестановки идентификаторов узлов позволяют TLC учитывать симметрию *)
(* и не исследовать отдельно состояния, отличающиеся лишь именами узлов. *)
(*******)
NodeSymmetry == Permutations(Nodes)

(*******)
(* Ограничение состояний для TLC, используемое через CONSTRAINT в .cfg. *)
(* Оно ограничивает исследование, но не входит в формулу Spec. *)
(*******)
TermConstraint == \A n \in Nodes : currentTerm[n] <= MaxTerm

(*******)
(* 2.2. Вспомогательные объявления типов. *)
(*******)

(*******)
(* Message — множество сообщений с полями вида, срока, отправителя *)
(* и получателя. *)
(*******)
Message == [kind: {RequestVote, VoteGranted}, term: Nat, from: Nodes, to: Nodes]

(*******)
(* 2.3. Вспомогательные операторы системы. *)
(*******)

(*******)
(* Обновление срока узла, только если новый срок больше текущего. *)
(*******)
UpdateTerm(node, term) ==
  /\ currentTerm[node] < term
  /\ currentTerm' = [currentTerm EXCEPT ![node] = term]

(*******)
(* Смена роли узла. *)
(*******)
SwitchTo(node, role) == nodeRole' = [nodeRole EXCEPT ![node] = role]

(*******)
(* Сброс отданного голоса и множества полученных голосов одного узла. *)
(*******)
ClearVotedFor(node) == votedFor' = [votedFor EXCEPT ![node] = None]
ClearVotesRcv(node) == votesReceived' = [votesReceived EXCEPT ![node] = {}]

(*******)
(* Голос за себя записывается и как отданный, и как единственный полученный. *)
(*******)
VoteForSelf(node) == /\ votedFor' = [votedFor EXCEPT ![node] = node]
                     /\ votesReceived' = [votesReceived EXCEPT ![node] = {node}]

(*******)
(* Полученные голоса образуют множество: повторный ответ одного узла *)
(* не увеличивает число голосов. *)
(*******)
AcceptVote(node, from) ==
  votesReceived' = [votesReceived EXCEPT ![node] = @ \cup {from}]

(*******)
(* Выдача голоса фиксирует выбор получателя запроса, удаляет запрос *)
(* из сети и добавляет ответ. Допустимость голосования проверяет *)
(* обработчик запроса. *)
(*******)
GrantVote(request) ==
  /\ votedFor' = [votedFor EXCEPT ![request.to] = request.from]
  /\ messages' =
       (messages \ {request})
         \cup {[kind |-> VoteGranted,
                term |-> request.term,
                from |-> request.to,
                to |-> request.from]}

(*******)
(* Игнорирование удаляет сообщение, не меняя локальное состояние *)
(* узлов и историю избраний. *)
(*******)
IgnoreMessage(msg) == /\ messages' = messages \ {msg}
                      /\ UNCHANGED <<nodeRole,
                                     currentTerm,
                                     votedFor,
                                     votesReceived,
                                     elected>>

(*******)
(* Проверка наличия голосов строго более чем половины всех узлов. *)
(*******)
VotesMajority(node) == 
  2 * Cardinality(votesReceived[node]) > Cardinality(Nodes)


(*******)
(* 2.4. Операторы действий системы. *)
(*******)

(*******)
(* Начало выборов. Узел, не являющийся лидером: *)
(* 1. Увеличивает свой срок на единицу. *)
(* 2. Становится кандидатом. *)
(* 3. Голосует за себя и заменяет множество полученных голосов на {node}. *)
(* 4. Отправляет остальным узлам запросы голоса с новым сроком. *)
(*******)
StartElection(node) == /\ nodeRole[node] # Leader
                       /\ UpdateTerm(node, currentTerm[node] + 1)
                       /\ SwitchTo(node, Candidate)
                       /\ VoteForSelf(node)
                       /\ messages' =
                            messages \cup
                              {[kind |-> RequestVote,
                                term |-> currentTerm[node] + 1,
                                from |-> node,
                                to |-> other]
                                : other \in Nodes \ {node}}
                       /\ UNCHANGED <<elected>>

(*******)
(* Избрание лидера. *)
(* Кандидат с большинством голосов становится лидером. Факт избрания *)
(* добавляется в историю и сохраняется при последующих изменениях роли. *)
(*******)
BecomeLeader(node) == /\ nodeRole[node] = Candidate
                      /\ VotesMajority(node)
                      /\ SwitchTo(node, Leader)
                      /\ elected' =
                           elected \cup
                             {[term |-> currentTerm[node],
                               leader |-> node]}
                      /\ UNCHANGED <<currentTerm,
                                     votedFor,
                                     votesReceived,
                                     messages>>

(*******)
(* Обработка запроса голоса. Получатель сравнивает срок запроса со своим: *)
(* - Меньший срок: игнорирует запрос. *)
(* - Больший срок: обновляет свой срок, становится последователем, *)
(*   очищает множество полученных голосов и голосует за отправителя. *)
(* - Совпадающий срок: выдаёт голос, только если ещё не голосовал *)
(*   либо уже голосовал за того же кандидата; иначе игнорирует запрос. *)
(* В одном сроке узел может голосовать только за одного кандидата. *)
(* Повторный ответ тому же кандидату это правило не нарушает. *)
(*******)
HandleRequestVote(msg) == 
  LET node == msg.to
      other == msg.from
      term == msg.term
  IN \/ /\ term > currentTerm[node]
        /\ UpdateTerm(node, term)
        /\ SwitchTo(node, Follower)
        /\ ClearVotesRcv(node)
        /\ GrantVote(msg)
        /\ UNCHANGED <<elected>>

     \/ /\ term = currentTerm[node]
        /\ IF votedFor[node] \in {None, other}
           THEN /\ GrantVote(msg)
                /\ UNCHANGED <<nodeRole,
                               currentTerm,
                               votesReceived,
                               elected>>
           ELSE IgnoreMessage(msg)

     \/ /\ term < currentTerm[node]
        /\ IgnoreMessage(msg)

(*******)
(* Обработка полученного голоса. Получатель сравнивает срок ответа со своим: *)
(* - Меньший срок: игнорирует ответ. *)
(* - Больший срок: обновляет свой срок, становится последователем, *)
(*   сбрасывает отданный и полученные голоса, удаляет ответ из сети. *)
(* - Совпадающий срок: учитывает голос, только если остаётся кандидатом; *)
(*   отправитель добавляется в множество полученных голосов. *)
(* Во всех случаях обработанный ответ удаляется из сети. *)
(*******)
HandleVoteGranted(msg) ==
  LET node == msg.to
      other == msg.from
      term == msg.term
  IN \/ /\ term > currentTerm[node]
        /\ UpdateTerm(node, term)
        /\ SwitchTo(node, Follower)
        /\ ClearVotesRcv(node)
        /\ ClearVotedFor(node)
        /\ messages' = messages \ {msg}
        /\ UNCHANGED <<elected>>

     \/ /\ term = currentTerm[node]
        /\ IF nodeRole[node] = Candidate
           THEN /\ AcceptVote(node, other)
                /\ messages' = messages \ {msg}
                /\ UNCHANGED <<nodeRole,
                               currentTerm,
                               votedFor,
                               elected>>
           ELSE IgnoreMessage(msg)

     \/ /\ term < currentTerm[node]
        /\ IgnoreMessage(msg)

(*******)
(* Обработка сообщения из сети. *)
(* Вид сообщения определяет, какой из двух обработчиков задаёт переход. *)
(*******)
HandleMessage(msg) == \/ /\ msg.kind = RequestVote
                       /\ HandleRequestVote(msg)
                    \/ /\ msg.kind = VoteGranted
                       /\ HandleVoteGranted(msg)


(*******)
(* 3. Начальное состояние и правила переходов. *)
(*******)

(*******)
(* Начальное состояние. *)
(* Изначально все узлы — последователи в нулевом сроке. *)
(* Отданных и полученных голосов нет, сеть и история избраний пусты. *)
(*******)
Init == /\ nodeRole      = [n \in Nodes |-> Follower]
        /\ currentTerm   = [n \in Nodes |-> 0]
        /\ votedFor      = [n \in Nodes |-> None]
        /\ votesReceived = [n \in Nodes |-> {}]
        /\ messages      = {}
        /\ elected       = {}


(*******)
(* Правила переходов. *)
(* На каждом шаге недетерминированно выбирается одно разрешённое действие: *)
(* начало выборов, избрание лидера или обработка одного сообщения из сети. *)
(*******)
Next == \/ \E n \in Nodes : \/ StartElection(n)
                            \/ BecomeLeader(n)
        \/ \E m \in messages : HandleMessage(m)


(*******)
(* 4. Темпоральная формула спецификации. *)
(*******)

(*******)
(* Начальное состояние Init и правила переходов Next. *)
(* Запись [][Next]_vars требует, чтобы каждый шаг был переходом Next *)
(* либо оставлял весь кортеж vars неизменным (шаг stuttering). *)
(* Условия справедливости не заданы: доставка сообщений и завершение *)
(* выборов не гарантируются; допустимо бесконечно не менять состояние. *)
(*******)
Spec == Init /\ [][Next]_vars


(*******)
(* 5. Проверяемые свойства. *)
(* TLC проверяет конкретную модель с выбранными константами *)
(* и ограничениями; это не доказательство для произвольного числа узлов *)
(* и неограниченного числа сроков. *)
(*******)

(*******)
(* TypeOK описывает допустимые значения переменных состояния. *)
(*******)
TypeOK == /\ nodeRole \in [Nodes -> {Follower, Candidate, Leader}]
          /\ currentTerm \in [Nodes -> Nat] 
          /\ votedFor \in [Nodes -> Nodes \cup {None}]
          /\ votesReceived \in [Nodes -> SUBSET Nodes]
          /\ messages \subseteq Message
          /\ elected \subseteq [term: Nat, leader: Nodes]

(*******)
(* Безопасность выборов Raft: в одном сроке не могут быть избраны *)
(* два разных лидера. Проверяется история избраний, а не только *)
(* текущие роли узлов: смена роли не скрывает прежнее избрание. *)
(*******)
ElectionSafety == ~\E e1, e2 \in elected : e1 # e2 /\ e1.term = e2.term

=============================================================================
