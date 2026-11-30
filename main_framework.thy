theory main_framework
  imports Main
begin


(* ========================================== *)
(* 1. Basic Structure   *)
(* ========================================== *)

type_synonym slot = nat
type_synonym party = string
type_synonym txs = unit
type_synonym hash = nat


record block =
  pred   :: "hash"
  slot_b :: slot
  txs_b  :: txs
  bid    :: party
  depth  :: nat   


type_synonym chain = "block list"
type_synonym parties ="party list"(*node*)

datatype message = BlockMsg block

(* global state *)
datatype progress = Ready | Delivered | Baked

record blocktree =
  block_tree :: "chain list"

(* local and global state *)
record local_state =
  id_ls :: party
  local_tree :: blocktree

record global_state =
  clock :: slot
  msg_buffer :: "(message * party * nat) list"
  state_map :: "party \<Rightarrow> local_state option"
  history :: "block list"
  exec_order :: "party list"
  prog :: progress

(* ========================================== *)
(* 2. Parameters       *)
(* ========================================== *)


locale Generic_Consensus_Protocols_Defs =
  fixes InitParties :: "party list"
    and Winner :: "party \<Rightarrow> slot \<Rightarrow> bool"
    and Honest :: "party \<Rightarrow> bool" 
    and corrupt :: "party \<Rightarrow> bool" 
    and Tx_select :: "slot \<Rightarrow> party \<Rightarrow> txs"
    and GenesisBlock :: block
    and HashBlock :: "block \<Rightarrow> hash"  
    and Adv_inject :: "slot \<Rightarrow> global_state \<Rightarrow> (message * party) list"
    and Adv_reorder :: "(message * party * nat) list \<Rightarrow> (message * party * nat) list"
    and Adv_delay :: "slot \<Rightarrow> message \<Rightarrow> party \<Rightarrow> nat"
    and MaxDelay :: nat
    and build_tree :: "block list \<Rightarrow> blocktree"
begin



(* ========================================== *)
(* 3. Core execute Logic         *)
(* ========================================== *)

(* ---- Validity ---- *)
definition valid_block :: "block \<Rightarrow> bool" where
  "valid_block b = Winner (bid b) (slot_b b)"


fun depth_sequential :: "chain \<Rightarrow> bool" where
  "depth_sequential [] = True"
| "depth_sequential [b] = (depth b = 0)" 
| "depth_sequential (b1#b2#bs) = ((depth b1 = depth b2 + 1) \<and> depth_sequential (b2#bs))"


fun slots_strict_decr :: "chain \<Rightarrow> bool" where
  "slots_strict_decr [] = False"
| "slots_strict_decr [b] = True"
| "slots_strict_decr (b1#b2#bs) = ((slot_b b1 > slot_b b2) \<and> slots_strict_decr (b2#bs))"


definition last_is_genesis :: "chain \<Rightarrow> bool" where
  "last_is_genesis c = (last c = GenesisBlock)"

(* chain_linked *)
fun chain_linked :: "chain \<Rightarrow> bool" where
  "chain_linked [] = True"
| "chain_linked [b] = True"
| "chain_linked (b1#b2#bs) = (pred b1 = HashBlock b2 \<and> chain_linked (b2#bs))"


(* valid_chain *)
definition valid_chain :: "chain \<Rightarrow> bool" where
  "valid_chain c =
     (c \<noteq> [] \<and> 
      last_is_genesis c \<and> 
      (\<forall>b\<in>set c. valid_block b) \<and> 
      slots_strict_decr c \<and> 
      depth_sequential c \<and>
      chain_linked c)"  



(* ---- select longest chain from blocktree *)
fun longest_chain :: "chain list \<Rightarrow> chain" where
  "longest_chain [] = []"
| "longest_chain (c#cs) =
     (let d = longest_chain cs in (if length c \<ge> length d then c else d))"


(* ---- Blocktree operation ---- *)
definition extend_tree :: "blocktree \<Rightarrow> block \<Rightarrow> blocktree" where
  "extend_tree t b =
     (let          
         extendable = [b # c .
                         c \<leftarrow> block_tree t,
                         c \<noteq> [] \<and> pred b = HashBlock (hd c)]
          in
         if extendable = []
         then t    else t\<lparr> block_tree := block_tree t @ extendable \<rparr>)"


definition extend_local_tree :: "local_state \<Rightarrow> block \<Rightarrow> local_state" where
  "extend_local_tree ls b =
       ls\<lparr> local_tree := extend_tree (local_tree ls) b \<rparr>"


definition allBlocks :: "blocktree \<Rightarrow> block set" where
  "allBlocks t = {b. \<exists>c\<in>set (block_tree t). b \<in> set c}"


definition bestChain :: "slot \<Rightarrow> blocktree \<Rightarrow> chain" where
  "bestChain sl t =
     longest_chain (filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> sl)) (block_tree t))"


(* find head hash *)
definition head_hash_opt :: "slot \<Rightarrow> local_state \<Rightarrow> hash option" where
  "head_hash_opt sl ls =
     (case bestChain sl (local_tree ls) of
        [] \<Rightarrow> None
      | b#_ \<Rightarrow> Some (HashBlock (hd (bestChain sl (local_tree ls)))))"


definition create_block :: "local_state \<Rightarrow> slot \<Rightarrow> txs \<Rightarrow> block" where
  "create_block ls sl txs =
     (let bc = bestChain sl (local_tree ls);
          (ph, d) = (case bc of 
                       [] \<Rightarrow> (HashBlock GenesisBlock, 1) 
                     | b#_ \<Rightarrow> (HashBlock (hd bc), depth (hd bc) + 1)) 
      in \<lparr> pred = ph, slot_b = sl, txs_b = txs, bid = id_ls ls, depth = d \<rparr>)"


definition tree0 :: blocktree where
  "tree0 = \<lparr> block_tree = [[GenesisBlock]] \<rparr>"


(* honest extend local state *)
definition honest_rcv :: "message list \<Rightarrow> local_state \<Rightarrow> local_state" where
  "honest_rcv msgs ls =
      foldl (\<lambda>acc m. case m of BlockMsg b \<Rightarrow> extend_local_tree acc b) ls msgs"


(* honest bake function *)
definition honest_bake :: "slot \<Rightarrow> local_state \<Rightarrow> (message list * local_state)" where
  "honest_bake sl ls =
     (if Winner (id_ls ls) sl
      then (let b   = create_block ls sl (Tx_select sl (id_ls ls));
                ls' = extend_local_tree ls b
            in ([BlockMsg b], ls'))
      else ([], ls))"

definition dec_nat :: "nat \<Rightarrow> nat" where
  "dec_nat d = (if d = 0 then 0 else d - 1)"

(*decrease message delay function*)
definition dec_delays :: "(message * party * nat) list \<Rightarrow> (message * party * nat) list" where
  "dec_delays = map (\<lambda>(m,p,d). (m,p, dec_nat d))"

(*get message from buffer*)
definition extract_ready :: "(message * party * nat) list \<Rightarrow> (message * party) list" where
  "extract_ready buf = map (\<lambda>(m,p,d). (m,p)) (filter (\<lambda>(m,p,d). d = 0) buf)"

(*remaim message that delays\<ge>1*)
definition keep_pending :: "(message * party * nat) list \<Rightarrow> (message * party * nat) list" where
  "keep_pending buf = filter (\<lambda>(m,p,d). d > 0) buf"


(*update local state map*)
definition update_state_map :: "('b \<Rightarrow> 'c option) \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> ('b \<Rightarrow> 'c option)" where
  "update_state_map sm p ls = sm(p := Some ls)"


(*deliver all message that delay=0 to local state*)
definition deliver_once :: "global_state \<Rightarrow> global_state" where
  "deliver_once gs =
     (let buf = msg_buffer gs;
          buf' = dec_delays buf;
          ready = extract_ready buf';
          pending = keep_pending buf';
          sm = state_map gs;
          sm' = foldl (\<lambda>acc (m,p). (case acc p of
                                       None \<Rightarrow> acc
                                     | Some ls \<Rightarrow> update_state_map acc p (honest_rcv [m] ls)))
                      sm ready
      in gs \<lparr> msg_buffer := pending, state_map := sm' \<rparr>)"


(*flood message to all party*)
definition flood_msgs :: "message list \<Rightarrow> global_state \<Rightarrow> global_state" where
  "flood_msgs ms gs =
     (let eps = exec_order gs;
          tuples = concat (map (\<lambda>p. map (\<lambda>m. (m,p,1)) ms) eps)
      in gs \<lparr> msg_buffer := msg_buffer gs @ tuples \<rparr>)"


(*adv party receive message*)
definition adv_rcv :: "slot \<Rightarrow> party \<Rightarrow> message list \<Rightarrow> local_state \<Rightarrow> local_state" where
  "adv_rcv sl p msgs ls =
     foldl (\<lambda>acc m. case m of BlockMsg b \<Rightarrow> extend_local_tree acc b) ls msgs"


(*adv party bake block*)
definition adv_bake :: "slot \<Rightarrow> party \<Rightarrow> local_state \<Rightarrow> (message list * local_state)" where
  "adv_bake sl p ls =
     (let b   = create_block ls sl (Tx_select  sl p);
          ls' = extend_local_tree ls b
      in ([BlockMsg b], ls'))"


(*interface*)
definition party_rcv :: "slot \<Rightarrow> party \<Rightarrow> message list \<Rightarrow> local_state \<Rightarrow> local_state" where
  "party_rcv sl p msgs ls =
     (if Honest p then honest_rcv msgs ls
      else adv_rcv sl p msgs ls)"

definition party_bake :: "slot \<Rightarrow> party \<Rightarrow> local_state \<Rightarrow> (message list * local_state)" where
  "party_bake sl p ls =
     (if Honest p then honest_bake sl ls
      else adv_bake sl p ls)"


(*flood and set delays*)
definition flood_with_delays :: "(message \<Rightarrow> party \<Rightarrow> nat) \<Rightarrow> message list \<Rightarrow> global_state \<Rightarrow> global_state" where
  "flood_with_delays delay_fun ms gs =
     (let eps = exec_order gs;
          tuples = concat (map (\<lambda>m. map (\<lambda>p. (m,p, delay_fun m p)) eps) ms)
      in gs \<lparr> msg_buffer := msg_buffer gs @ tuples \<rparr>)"

(*act that adv can do in a slot*)
definition adversary_act_once :: "global_state \<Rightarrow> global_state" where
  "adversary_act_once gs =
     (let sl = clock gs;
          injected = Adv_inject sl gs;
          with_delays = map (\<lambda>(m,p). (m,p, Adv_delay sl m p)) injected;
          buf' = msg_buffer gs @ with_delays;
          buf'' = Adv_reorder buf'
      in gs \<lparr> msg_buffer := buf'' \<rparr>)"


(*message deliver operation*)
definition deliver_once_mixed :: "global_state \<Rightarrow> global_state" where
  "deliver_once_mixed gs =
     (let buf = msg_buffer gs;
          buf' = dec_delays buf;
          ready = extract_ready buf';
          pending = keep_pending buf';
          sm = state_map gs;
          sl = clock gs;
          sm' = foldl (\<lambda>acc (m,p). (case acc p of
                                       None \<Rightarrow> acc
                                     | Some ls \<Rightarrow> update_state_map acc p (party_rcv sl p [m] ls)))
                      sm ready
      in gs \<lparr> msg_buffer := pending, state_map := sm' \<rparr>)"


(* execute step type*)
inductive step :: "global_state \<Rightarrow> global_state \<Rightarrow> bool" where
  deliver_step:
    "prog gs = Ready
     \<Longrightarrow> step gs (deliver_once_mixed (gs\<lparr> prog := Delivered \<rparr>))"
| adv_buf_step:
    "prog gs = Delivered
     \<Longrightarrow> step gs (adversary_act_once gs)"
| bake_step:
    "\<lbrakk> prog gs = Delivered;
       sm = state_map gs;
       parties = exec_order gs;
       folds = map (\<lambda>p. case sm p of None \<Rightarrow> ([], None) | Some ls \<Rightarrow> let (msgs, ls') = party_bake (clock gs) p ls in (msgs, Some ls')) parties;
       msgs = concat (map fst folds);
       sm_updates = foldl (\<lambda>acc p.
                              case sm p of None \<Rightarrow> acc
                              | Some ls \<Rightarrow> (let (_, ls') = party_bake (clock gs) p ls
                                           in update_state_map acc p ls'))
                         sm parties
     \<rbrakk> \<Longrightarrow>
     step gs (gs\<lparr> state_map := sm_updates,
               prog := Baked,
               msg_buffer := msg_buffer gs @
                              (concat (map (\<lambda>m. map (\<lambda>p. (m,p, Adv_delay (clock gs) m p)) (exec_order gs)) msgs)) \<rparr>)"
| inc_step:
    "prog gs = Baked \<Longrightarrow> step gs (gs\<lparr> clock := clock gs + 1, prog := Ready \<rparr>)"



inductive step_star :: "global_state \<Rightarrow> global_state \<Rightarrow> bool" ("_ \<Longrightarrow>* _") where
  refl: "s \<Longrightarrow>* s"
| trans: "step s s' \<Longrightarrow> s' \<Longrightarrow>* t \<Longrightarrow> s \<Longrightarrow>* t"


inductive round_step :: "global_state \<Rightarrow> global_state \<Rightarrow> bool" where
  round:
  "\<lbrakk> prog s = Ready;
     step s s1;
     prog s1 = Delivered;
     step s1 s2;
     prog s2 = Delivered;
     step s2 s3;
     prog s3 = Baked;
     step s3 t;
     prog t = Ready;
     clock t = clock s + 1
   \<rbrakk> \<Longrightarrow> round_step s t"


abbreviation round_star :: "global_state \<Rightarrow> global_state \<Rightarrow> bool"  where
  "round_star s t \<equiv> (round_step\<^sup>*\<^sup>*) s t"


abbreviation big_step :: "global_state \<Rightarrow> global_state \<Rightarrow> bool" (infix "\<Down>" 50) where
  "N \<Down> N' \<equiv> step_star N N'"


(* Big step with time *)
definition big_step_time :: "global_state \<Rightarrow> nat \<Rightarrow> global_state \<Rightarrow> bool" 
  ("_ \<Down>[_] _" [50, 0, 50] 50) where
  "N \<Down>[t] N' \<equiv> N \<Down> N' \<and> clock N' = clock N + t"


(* Initial state N0 *)
definition N0 :: global_state where
  "N0 \<equiv> \<lparr> clock = 0,
          msg_buffer = [],
          state_map = (\<lambda>p. if p \<in> set InitParties 
                           then Some \<lparr>id_ls = p, local_tree = tree0\<rparr> 
                           else None),
          history = [],
          exec_order = InitParties,
          prog = Ready \<rparr>" 


definition get_block :: "message \<Rightarrow> block" where
  "get_block msg \<equiv> (case msg of BlockMsg b \<Rightarrow> b)"


definition block_history :: "global_state \<Rightarrow> block list"where 
  "block_history N \<equiv> history N"


definition honest_block :: "block \<Rightarrow> bool" where 
  "honest_block b \<equiv> Honest (bid b)"


definition corrupt_block :: "block \<Rightarrow> bool" where 
   "corrupt_block b \<equiv> corrupt (bid b)"


definition honest_blocks :: "block list \<Rightarrow> block list" where 
   "honest_blocks c \<equiv> filter honest_block c"


definition honest_parties :: "global_state \<Rightarrow> parties" where
   "honest_parties gs \<equiv> filter Honest (exec_order gs)"


definition blocks :: "party \<Rightarrow> global_state \<Rightarrow> block list" where
    "blocks p N \<equiv> (case state_map N p of Some l \<Rightarrow> concat (block_tree (local_tree l)) | None \<Rightarrow> [])"


definition honest_tree :: "global_state \<Rightarrow> blocktree" where 
    "honest_tree N \<equiv> let all_blocks = concat (map (\<lambda>p. blocks p N) (honest_parties N)) in build_tree all_blocks"


definition honest_winners :: "global_state \<Rightarrow> parties" where 
    "honest_winners N \<equiv> filter (\<lambda>p. Winner p (clock N)) (honest_parties N)"


(* Ancestor Relation  --- *)
inductive is_ancestor :: "blocktree \<Rightarrow> hash \<Rightarrow> hash \<Rightarrow> bool" where
  direct: "\<lbrakk> b \<in> allBlocks t; pred b = p \<rbrakk> \<Longrightarrow> is_ancestor t p (HashBlock b)"
| trans:  "\<lbrakk> is_ancestor t a b; is_ancestor t b c \<rbrakk> \<Longrightarrow> is_ancestor t a c"


(*count chain depth*)
definition head_depth :: "chain \<Rightarrow> nat" where
  "head_depth c = (case c of [] \<Rightarrow> 0 | b#_ \<Rightarrow> depth b)"


(*whole block_tree*)
definition blocks_in_depth_range :: "blocktree \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> block set" where
  "blocks_in_depth_range t d1 d2 = {b \<in> allBlocks t. depth b \<ge> d1 \<and> depth b \<le> d2}"


(*one chain*)
definition chain_slice :: "chain \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> block set" where
  "chain_slice c d1 d2 = {b \<in> set c. depth b \<ge> d1 \<and> depth b \<le> d2}"


(*find deepest common ancestor LCA*)
definition common_prefix_depth :: "blocktree \<Rightarrow> chain \<Rightarrow> chain \<Rightarrow> nat" where
  "common_prefix_depth t c1 c2 = Max (depth ` (set c1 \<inter> set c2))"


definition local_tree_of :: "party \<Rightarrow> global_state \<Rightarrow> blocktree" where
  "local_tree_of p gs = (case state_map gs p of None \<Rightarrow> tree0 | Some ls \<Rightarrow> local_tree ls)"


(* whether LCA >present slot -k*)
definition stable_prefix_index :: "global_state \<Rightarrow> nat \<Rightarrow> bool" where
  "stable_prefix_index gs k \<equiv>
     let h_parties = honest_parties gs;
         chains = map (\<lambda>p. bestChain (clock gs) (local_tree_of p gs)) h_parties;
         tree = honest_tree gs
     in \<forall>c1 \<in> set chains. \<forall>c2 \<in> set chains.
          common_prefix_depth tree c1 c2 \<ge> (clock gs) - k"

(* exist one honest*)
definition is_successful_slot :: "slot \<Rightarrow> bool" where
  "is_successful_slot sl \<equiv> \<exists>p. Honest p \<and> Winner p sl"


definition count_successful_slots :: "slot \<Rightarrow> slot \<Rightarrow> nat" where
  "count_successful_slots start end_sl = card {sl. sl \<in> {start..<end_sl} \<and> is_successful_slot sl}"

(*only one honest*)
definition is_lucky_slot :: "slot \<Rightarrow> bool" where
  "is_lucky_slot sl \<equiv> 
     (\<exists>!p. Honest p \<and> Winner p sl) \<and> 
     (\<forall>p. corrupt p \<longrightarrow> \<not>Winner p sl)"


definition count_adversary_slots :: "slot \<Rightarrow> slot \<Rightarrow> nat" where
  "count_adversary_slots start end_sl = card {sl. sl \<in> {start..<end_sl} \<and> (\<exists>p. corrupt p \<and> Winner p sl)}"
end 


locale Generic_Consensus_Protocols = 
  Generic_Consensus_Protocols_Defs + 
  assumes WinnerGenesis: "Winner (bid GenesisBlock) (slot_b GenesisBlock)"
    and hash_injective: "\<forall>b1 b2. HashBlock b1 = HashBlock b2 \<longrightarrow> b1 = b2"
    and NonEmptyHonestParties: "\<exists>p. Honest p \<and> p \<in> set InitParties"
    and Honest_corrupt_complement: "\<forall>p. Honest p \<longleftrightarrow> (\<not> corrupt p)"
    and build_tree_path_completeness: 
      "\<And>c bs. valid_chain c \<Longrightarrow> set c \<subseteq> allBlocks (build_tree bs) \<Longrightarrow> c \<in> set (block_tree (build_tree bs))"
    and build_tree_minimal:
      "b \<in> allBlocks (build_tree bs) \<Longrightarrow> b \<in> set bs \<or> b = GenesisBlock"
    and build_tree_complete: "set bs \<subseteq> allBlocks (build_tree bs)"
    and GenesisDepth: "depth GenesisBlock = 0"
    and Honest_In_Init: "Honest p \<Longrightarrow> p \<in> set InitParties"
    and extend_tree_complete: 
      "pred b = HashBlock GenesisBlock \<or> (\<exists>p_blk \<in> allBlocks t. HashBlock p_blk = pred b) 
        \<Longrightarrow> b \<in> allBlocks (extend_tree t b)"
    and Honest_No_Equivocation: 
      "\<forall>(b1::block) (b2::block). Honest (bid b1) \<longrightarrow> Honest (bid b2) \<longrightarrow> 
       bid b1 = bid b2 \<longrightarrow> slot_b b1 = slot_b b2 \<longrightarrow> b1 = b2"
begin




(*proof part*)


(* ========================================== *)
(* 4. Verification Theorems        *)
(* ========================================== *)

(* Theorem 1: Chain Quality (CQ) *)

(* Lemma 1: Head depth equals length - 1 *)
lemma depth_sequential_length:
  assumes "depth_sequential c" "c \<noteq> []"
  shows "depth (hd c) = length c - 1"
using assms
proof (induct c rule: depth_sequential.induct)
  case 1 thus ?case by simp
next
  case (2 b)
  then have "depth b = 0" by simp
  moreover have "length [b] = 1" by simp
  ultimately show ?case by simp
next
  case (3 b1 b2 bs)
  have "depth_sequential (b2 # bs)" using 3(2) by simp
  have "depth b1 = depth b2 + 1" using 3(2) by simp
  have "depth (hd (b2 # bs)) = length (b2 # bs) - 1"
    using 3(1)[OF `depth_sequential (b2 # bs)`] by simp
  then have "depth b2 = length (b2 # bs) - 1" by simp
  then show ?case 
    using `depth b1 = depth b2 + 1` 
    by (simp add: diff_add_assoc)
qed


(* Lemma 2: Last element has depth 0 *)
lemma depth_sequential_last_zero:
  assumes "depth_sequential c" "c \<noteq> []"
  shows "depth (last c) = 0"
using assms
proof (induct c rule: depth_sequential.induct)
  case 1
  then show ?case by simp
next
  case (2 b)
  then show ?case by simp
next
  case (3 b1 b2 bs)
  then show ?case
  proof (cases bs)
    case Nil
    then show ?thesis using 3(2) by simp
  next
    case (Cons b3 rest)
    then have "depth_sequential (b2#bs)" using 3(2) by simp
    then show ?thesis using 3(1)[OF] Cons by simp
  qed
qed


(* Lemma 3: Depth uniqueness - same depth implies same block *)
lemma depth_sequential_all_le_head:
  assumes "depth_sequential c" "c \<noteq> []" "b \<in> set c"
  shows "depth b \<le> depth (hd c)"
using assms
proof (induct c)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  note Seq_Whole = Cons.prems(1)
  note B_In_Whole = Cons.prems(3)
  show ?case
  proof (cases "xs = []")
    case True
    then have "b = x" using B_In_Whole by simp
    then show ?thesis by simp
  next
    case False
    note XS_Not_Nil = False
    obtain y ys where XS_Def: "xs = y # ys" using XS_Not_Nil by (cases xs) auto
    have "depth_sequential (x # y # ys)" using Seq_Whole XS_Def by simp
    then have Head_Rel: "depth x = depth y + 1" 
         and  Tail_Seq: "depth_sequential (y # ys)" by simp_all
    show ?thesis
    proof (cases "b = x")
      case True
      then show ?thesis by simp
    next
      case False
      have B_Not_Head: "b \<noteq> x" using False .
      have In_Tail: "b \<in> set xs" using B_In_Whole B_Not_Head by simp
      have "depth b \<le> depth (hd xs)"
        apply (rule Cons.hyps)
        using Tail_Seq XS_Def apply simp 
        using XS_Not_Nil apply simp      
        using In_Tail apply simp        
        done
      have "depth (hd xs) = depth y" using XS_Def by simp
      then have "depth b \<le> depth y" using `depth b \<le> depth (hd xs)` by simp
      also have "... < depth x" using Head_Rel by simp
      finally show ?thesis by simp
    qed
  qed
qed



lemma depth_sequential_unique:
  assumes "depth_sequential c"
  assumes "b1 \<in> set c" "b2 \<in> set c"
  assumes "depth b1 = depth b2"
  shows "b1 = b2"
using assms
proof (induct c arbitrary: b1 b2 rule: depth_sequential.induct)
  case 1 thus ?case by simp
next
  case (2 b) thus ?case by auto
next
  case (3 b1' b2' bs)
  have Head_Rel: "depth b1' = depth b2' + 1" using 3(2) by simp
  have Seq_Tail: "depth_sequential (b2' # bs)" using 3(2) by simp
  show ?case
  proof (cases "b1 = b1'")
    case True
    note B1_Is_Head = True
    show ?thesis
    proof (cases "b2 = b1'")
      case True
      then show ?thesis using B1_Is_Head by simp
    next
      case False
      then have In_Tail: "b2 \<in> set (b2' # bs)" using 3(4) by auto
      have "b2' # bs \<noteq> []" by simp
      have "depth b2 \<le> depth (hd (b2' # bs))"
        using depth_sequential_all_le_head[OF Seq_Tail `b2' # bs \<noteq> []` In_Tail] .
      then have "depth b2 \<le> depth b2'" by simp
      also have "... < depth b1'" using Head_Rel by simp
      finally have "depth b2 < depth b1" using B1_Is_Head by simp
      then show ?thesis using 3(5) by simp (* 矛盾：depth b1 = depth b2 *)
    qed
  next
    case False
    have B1_In_Tail: "b1 \<in> set (b2' # bs)" using 3(3) False by auto
    show ?thesis
    proof (cases "b2 = b1'")
      case True
      have "b2' # bs \<noteq> []" by simp
      have "depth b1 \<le> depth b2'" 
        using depth_sequential_all_le_head[OF Seq_Tail `b2' # bs \<noteq> []` B1_In_Tail] by simp
      then have "depth b1 < depth b1'" using Head_Rel by simp
      then show ?thesis using 3(5) True by simp
    next
      case False
      have B2_In_Tail: "b2 \<in> set (b2' # bs)" using 3(4) False by auto
      show ?thesis
        using 3(1)[OF Seq_Tail B1_In_Tail B2_In_Tail 3(5)] .
    qed
  qed
qed


(* Lemma 4: Coverage - every depth in range has a block *)
lemma depth_sequential_covers:
  assumes "depth_sequential c" "c \<noteq> []"
  assumes "d \<le> depth (hd c)" "d \<ge> 0"
  shows "\<exists>b \<in> set c. depth b = d"
using assms
proof (induct c)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "d = depth x")
    case True
    then show ?thesis by auto
  next
    case False
    have "d < depth x" using Cons(4) False by simp
    show ?thesis
    proof (cases "xs = []")
      case True
      then have "depth x = 0" using Cons(2) by simp
      with `d < depth x` have "d < 0" by simp
      then show ?thesis using Cons(5) by simp 
    next
      case False
      obtain y ys where XS_Def: "xs = y # ys" using False by (cases xs) auto
      have "depth_sequential (x # xs)" using Cons(2) .
      then have "depth x = depth (hd xs) + 1" using XS_Def by simp
      have "d \<le> depth (hd xs)" using `d < depth x` `depth x = depth (hd xs) + 1` by simp
      have Seq_Tail: "depth_sequential xs" using Cons(2) XS_Def by simp
      have "\<exists>b \<in> set xs. depth b = d"
        apply (rule Cons.hyps)    
        apply (rule Seq_Tail)     
        apply (rule False)        
        apply (rule `d \<le> depth (hd xs)`) 
        apply (rule Cons(5))      
        done
      then show ?thesis by auto
    qed
  qed
qed



(* ========================================== *)
(* Main Helper Lemmas *)
(* ========================================== *)

lemma valid_chain_nonempty:
  assumes "valid_chain c"
  shows "c \<noteq> []"
  using assms unfolding valid_chain_def by simp


lemma valid_chain_depth_sequential:
  assumes "valid_chain c"
  shows "depth_sequential c"
  using assms unfolding valid_chain_def by simp


lemma valid_chain_last_genesis:
  assumes "valid_chain c"
  shows "last c = GenesisBlock"
  using assms unfolding valid_chain_def last_is_genesis_def by simp


lemma valid_chain_genesis_depth:
  assumes "valid_chain c"
  shows "depth (last c) = 0"
  using valid_chain_last_genesis[OF assms] GenesisDepth by simp


(* Lemma: Each depth appears at most once *)
lemma valid_chain_depth_unique:
  assumes "valid_chain c"
  assumes "b1 \<in> set c" "b2 \<in> set c"
  assumes "depth b1 = depth b2"
  shows "b1 = b2"
  using depth_sequential_unique[OF valid_chain_depth_sequential[OF assms(1)] assms(2-4)] .


(* Lemma: Each depth in range has exactly one block *)
lemma valid_chain_has_depth:
  assumes Valid: "valid_chain c"
  assumes InRange: "d \<le> head_depth c" "d \<ge> 0"
  shows "\<exists>!b. b \<in> set c \<and> depth b = d"
proof -
  have ne: "c \<noteq> []" using valid_chain_nonempty[OF Valid] .
  have seq: "depth_sequential c" using valid_chain_depth_sequential[OF Valid] .
  have "depth (hd c) = head_depth c" 
    unfolding head_depth_def using ne by (cases c) auto
  then have ex: "\<exists>b \<in> set c. depth b = d"
    using depth_sequential_covers[OF seq ne] InRange by auto
  have uniq: "\<forall>b1 b2. b1 \<in> set c \<and> depth b1 = d \<and> b2 \<in> set c \<and> depth b2 = d \<longrightarrow> b1 = b2"
    using valid_chain_depth_unique[OF Valid] by auto
  show ?thesis using ex uniq by auto
qed

(* ========================================== *)
(* Main Theorem: chain_slice_cardinality *)
(* ========================================== *)


lemma chain_slice_as_depth_set:
  "chain_slice c d1 d2 = {b \<in> set c. depth b \<in> {d1..d2}}"
  unfolding chain_slice_def by auto


lemma chain_slice_cardinality:
  fixes c :: chain and d_start d_end :: nat
  assumes Valid: "valid_chain c"
  assumes Range: "head_depth c \<ge> d_end" "d_start \<le> d_end"
  shows "card (chain_slice c d_start d_end) = d_end - d_start + 1"
proof -
  let ?S = "chain_slice c d_start d_end"
  let ?D = "{d_start..d_end}"
  have S_def: "?S = {b \<in> set c. depth b \<in> ?D}"
    unfolding chain_slice_def by auto
  have depth_bij: "\<forall>d \<in> ?D. \<exists>!b. b \<in> set c \<and> depth b = d"
  proof (rule ballI)
    fix d assume "d \<in> ?D"
    then have "d \<ge> 0" "d \<le> d_end" by auto
    then have "d \<le> head_depth c" using Range(1) by simp
    then show "\<exists>!b. b \<in> set c \<and> depth b = d"
      using valid_chain_has_depth[OF Valid _ `d \<ge> 0`] by simp
  qed
  have inj_depth: "inj_on depth ?S"
  proof (rule inj_onI)
    fix b1 b2
    assume "b1 \<in> ?S" "b2 \<in> ?S" "depth b1 = depth b2"
    then have "b1 \<in> set c" "b2 \<in> set c" 
      unfolding chain_slice_def by auto
    then show "b1 = b2"
      using valid_chain_depth_unique[OF Valid] `depth b1 = depth b2` by auto
  qed
  have image_eq: "depth ` ?S = ?D"
  proof (rule set_eqI, rule iffI)
    fix d assume "d \<in> depth ` ?S"
    then obtain b where "b \<in> ?S" "depth b = d" by auto
    then show "d \<in> ?D" unfolding chain_slice_def by auto
  next
    fix d assume "d \<in> ?D"
    from `d \<in> ?D` have "\<exists>!b. b \<in> set c \<and> depth b = d" 
      using depth_bij by simp
    then obtain b where "b \<in> set c" "depth b = d" by auto
    then have "b \<in> ?S" 
      using `d \<in> ?D` unfolding chain_slice_def by auto
    then show "d \<in> depth ` ?S" using `depth b = d` by auto
  qed
  have "card ?S = card (depth ` ?S)"
    using card_image[OF inj_depth] by simp
  also have "... = card ?D"
    using image_eq by simp
  also have "... = d_end - d_start + 1"
    using Range(2) by simp
  finally show ?thesis .
qed





 (*chain quality*)



theorem generic_chain_quality:
  fixes c :: chain and d_start d_end max_adv :: nat
  assumes Valid: "valid_chain c"
  assumes Range: "head_depth c \<ge> d_end" "d_start \<le> d_end"
  assumes Adv_Limit: "card {b \<in> chain_slice c d_start d_end. corrupt_block b} \<le> max_adv"
  shows "card {b \<in> chain_slice c d_start d_end. honest_block b} 
         \<ge> (d_end - d_start + 1) - max_adv"
proof -
  let ?S = "chain_slice c d_start d_end"
  have Total: "card ?S = d_end - d_start + 1" 
    using chain_slice_cardinality[OF Valid Range] .
  have Split: "?S = {b \<in> ?S. honest_block b} \<union> {b \<in> ?S. corrupt_block b}"
  proof -
    {  fix x assume "x \<in> ?S"
      have "honest_block x \<or> corrupt_block x"
        unfolding honest_block_def corrupt_block_def
        using Honest_corrupt_complement by auto  }
    then show ?thesis by auto
  qed
  have Disjoint: "{b \<in> ?S. honest_block b} \<inter> {b \<in> ?S. corrupt_block b} = {}" 
    unfolding honest_block_def corrupt_block_def
    using Honest_corrupt_complement by auto
  have Finite: "finite ?S"
    unfolding chain_slice_def by simp
  have "card ?S = card {b \<in> ?S. honest_block b} + card {b \<in> ?S. corrupt_block b}"
    using card_Un_disjoint[OF _ _ Disjoint] Split Finite 
    by (metis (no_types, lifting) finite_Un)
  then show ?thesis
    using Total Adv_Limit by simp
qed





(* Theorem 2: Chain Growth (CG) *)


lemma honest_bake_depth_increase:
  assumes "honest_bake sl ls = (msgs, ls')"
  assumes "BlockMsg b \<in> set msgs"
  shows "depth b = head_depth (bestChain sl (local_tree ls)) + 1"
proof -
  have "msgs \<noteq> []" using assms(2) by auto
  then have "Winner (id_ls ls) sl" 
    using assms(1) unfolding honest_bake_def by (auto split: if_split_asm)
  have "honest_bake sl ls = 
        ([BlockMsg (create_block ls sl (Tx_select sl (id_ls ls)))], 
         extend_local_tree ls (create_block ls sl (Tx_select sl (id_ls ls))))"
    using `Winner (id_ls ls) sl` unfolding honest_bake_def Let_def by simp
  then have "msgs = [BlockMsg (create_block ls sl (Tx_select sl (id_ls ls)))]"
    using assms(1) by simp
  then have "b = create_block ls sl (Tx_select sl (id_ls ls))"
    using assms(2) by simp
  let ?bc = "bestChain sl (local_tree ls)"
  show ?thesis
  proof (cases "?bc")
    case Nil
    then show ?thesis 
      using `b = create_block ls sl (Tx_select sl (id_ls ls))` 
      unfolding create_block_def head_depth_def by simp
  next
    case (Cons h t)
    then show ?thesis 
      using `b = create_block ls sl (Tx_select sl (id_ls ls))`
      unfolding create_block_def head_depth_def by simp
  qed
qed



lemma longest_chain_is_max:
  assumes "c \<in> set cs"
  shows "length (longest_chain cs) \<ge> length c"
using assms
proof (induct cs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "c = x")
    case True
    show ?thesis 
      unfolding longest_chain.simps Let_def
      using True by (auto split: if_split)
  next
    case False
    then have "c \<in> set xs" using Cons(2) by simp
    have IH: "length (longest_chain xs) \<ge> length c" using Cons(1)[OF `c \<in> set xs`] .
    
    show ?thesis
      unfolding longest_chain.simps Let_def
      using IH by (auto split: if_split)
  qed
qed



lemma valid_chain_extension:
  assumes Valid_Old: "valid_chain c"
  assumes Depth_Ok: "depth b = depth (hd c) + 1"
  assumes Slot_Ok: "slot_b b > slot_b (hd c)"
  assumes Winner_Ok: "valid_block b"
  assumes Link_Ok: "pred b = HashBlock (hd c)" 
  shows "valid_chain (b # c)"
proof -
  have "b # c \<noteq> []" by simp
  have "last (b # c) = GenesisBlock" 
    using Valid_Old valid_chain_def last_is_genesis_def valid_chain_nonempty 
    by (cases c) auto
  have "\<forall>x \<in> set (b # c). valid_block x"
    using Valid_Old Winner_Ok valid_chain_def by auto
  have "slots_strict_decr (b # c)"
    using Valid_Old Slot_Ok valid_chain_def valid_chain_nonempty 
    by (cases c) auto
  have "depth_sequential (b # c)"
    using Valid_Old Depth_Ok valid_chain_def valid_chain_nonempty 
    by (cases c) auto
  have "chain_linked (b # c)"
  proof (cases c)
    case Nil then show ?thesis by simp 
  next
    case (Cons h t)
    have "chain_linked c" using Valid_Old unfolding valid_chain_def by simp
    then have "chain_linked (h # t)" using Cons by simp   
    have "pred b = HashBlock h" using Link_Ok Cons by simp
    then show ?thesis using `chain_linked c` Cons by simp
  qed
  show ?thesis 
    unfolding valid_chain_def last_is_genesis_def
    using `b # c \<noteq> []` `last (b # c) = GenesisBlock` 
          `\<forall>x \<in> set (b # c). valid_block x`
          `slots_strict_decr (b # c)` `depth_sequential (b # c)`
          `chain_linked (b # c)`
    by simp
qed




lemma longest_chain_in_set:
  assumes "cs \<noteq> []"
  shows "longest_chain cs \<in> set cs"
using assms
proof (induct cs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "xs = []")
    case True then show ?thesis by simp
  next
    case False
    then have "longest_chain xs \<in> set xs" using Cons(1) by simp
    then show ?thesis 
      unfolding longest_chain.simps Let_def 
      by (auto split: if_split)
  qed
qed



lemma bestChain_in_tree:
  assumes "bestChain sl t \<noteq> []"
  shows "bestChain sl t \<in> set (block_tree t)"
proof -
  let ?candidates = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> sl)) (block_tree t)"
  have Cand_Not_Nil: "?candidates \<noteq> []"
  proof
    assume Empty: "?candidates = []"
    have "longest_chain ?candidates = []" using Empty by simp
    then have "bestChain sl t = []" unfolding bestChain_def by simp
    with assms show False by simp
  qed
  have "bestChain sl t \<in> set ?candidates"
    unfolding bestChain_def 
    using longest_chain_in_set[OF Cand_Not_Nil] .
  then show ?thesis by simp
qed



lemma bestChain_valid:
  assumes "bestChain sl t \<noteq> []"
  shows "valid_chain (bestChain sl t)"
proof -
  let ?candidates = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> sl)) (block_tree t)"
  have Cand_Not_Nil: "?candidates \<noteq> []" 
  proof
    assume "?candidates = []"
    then have "longest_chain ?candidates = []" by simp
    then have "bestChain sl t = []" unfolding bestChain_def by simp
    with assms show False by simp
  qed
  have "bestChain sl t \<in> set ?candidates"
    unfolding bestChain_def 
    using longest_chain_in_set[OF Cand_Not_Nil] .
  then show ?thesis by simp
qed



lemma valid_chain_slot_trans:
  assumes "valid_chain (b # c)"
  assumes "x \<in> set c"
  shows "slot_b x < slot_b b"
using assms
proof (induct c arbitrary: b)
  case Nil 
  then show ?case by simp
next
  case (Cons h t)
  have "slot_b b > slot_b h" 
    using Cons.prems(1) unfolding valid_chain_def by simp
  have "valid_chain (h # t)"
    using Cons.prems(1) 
    unfolding valid_chain_def last_is_genesis_def
    by simp
  show ?case
  proof (cases "x = h")
    case True then show ?thesis using `slot_b b > slot_b h` by simp
  next
    case False
    then have "x \<in> set t" using Cons.prems(2) by simp
    have "slot_b x < slot_b h"
      using Cons.hyps[OF `valid_chain (h # t)` `x \<in> set t`] .
    then show ?thesis using `slot_b b > slot_b h` by arith
  qed
qed




lemma extend_tree_best_chain_depth:
  fixes t :: blocktree and b :: block
  assumes Valid_Ext: "pred b = HashBlock (hd (bestChain (slot_b b) t))"
  assumes Slot: "slot_b b = sl"
  assumes Non_Empty: "bestChain sl t \<noteq> []"
  assumes Valid_Block: "valid_block b"
  assumes Depth_Order: "depth b = depth (hd (bestChain sl t)) + 1"
  assumes Slot_Order: "slot_b b > slot_b (hd (bestChain sl t))"
  shows "head_depth (bestChain sl (extend_tree t b)) \<ge> depth b"
proof -
  let ?old_best = "bestChain sl t"
  let ?new_chain = "b # ?old_best"
  let ?new_tree = "extend_tree t b"
  have Old_In_Tree: "?old_best \<in> set (block_tree t)"
    using bestChain_in_tree[OF Non_Empty] .
  have New_In_Tree: "?new_chain \<in> set (block_tree ?new_tree)"
    unfolding extend_tree_def 
    using Old_In_Tree Non_Empty Valid_Ext Slot 
    by (auto simp add: Let_def)
  have Old_Valid: "valid_chain ?old_best"
    using bestChain_valid[OF Non_Empty] . 
  have Link_Condition: "pred b = HashBlock (hd ?old_best)"
    using Valid_Ext Slot by simp
  have New_Valid: "valid_chain ?new_chain"
    using valid_chain_extension[OF Old_Valid Depth_Order Slot_Order Valid_Block Link_Condition] .
  have New_In_Candidates: "?new_chain \<in> set (filter (\<lambda>c. valid_chain c \<and> (\<forall>x\<in>set c. slot_b x \<le> sl)) (block_tree ?new_tree))"
  proof -
    have "slot_b b \<le> sl" using Slot by simp   
    have "\<forall>x \<in> set ?old_best. slot_b x < slot_b b"
      using valid_chain_slot_trans[OF New_Valid] by simp
    then have "\<forall>x \<in> set ?old_best. slot_b x \<le> sl" using Slot by auto    
    then have "\<forall>x \<in> set ?new_chain. slot_b x \<le> sl"
      using `slot_b b \<le> sl` by auto     
    show ?thesis 
      using New_In_Tree New_Valid `\<forall>x \<in> set ?new_chain. slot_b x \<le> sl` by simp
  qed
  let ?candidates_new = "filter (\<lambda>c. valid_chain c \<and> (\<forall>x\<in>set c. slot_b x \<le> sl)) (block_tree ?new_tree)"  
  have "length (longest_chain ?candidates_new) \<ge> length ?new_chain"
    using longest_chain_is_max[OF New_In_Candidates] .   
  then have Length_Ge: "length (bestChain sl ?new_tree) \<ge> length ?new_chain"
    unfolding bestChain_def .
  have Head_New: "head_depth ?new_chain = length ?new_chain - 1"
    using depth_sequential_length[of ?new_chain] New_Valid 
    unfolding valid_chain_def head_depth_def by simp
  have Best_Not_Nil: "bestChain sl ?new_tree \<noteq> []"
  proof
    assume Empty: "bestChain sl ?new_tree = []"
    then have "longest_chain ?candidates_new = []" 
      unfolding bestChain_def by simp
    then have "0 \<ge> length ?new_chain" 
      using `length (longest_chain ?candidates_new) \<ge> length ?new_chain` by simp
    then have "length ?new_chain = 0" by simp
    then show False by simp 
  qed    
  have Best_Valid: "valid_chain (bestChain sl ?new_tree)"
    using bestChain_valid[OF Best_Not_Nil] .
  have Best_Seq: "depth_sequential (bestChain sl ?new_tree)"
    using Best_Valid unfolding valid_chain_def by simp    
  have Head_Best: "head_depth (bestChain sl ?new_tree) = length (bestChain sl ?new_tree) - 1"
  proof -
    have "depth (hd (bestChain sl ?new_tree)) = length (bestChain sl ?new_tree) - 1"
      using depth_sequential_length[OF Best_Seq Best_Not_Nil] .
    then show ?thesis
      using Best_Not_Nil unfolding head_depth_def 
      by (cases "bestChain sl ?new_tree") auto
  qed
  have "length ?new_chain > 0" by simp  
  have "head_depth (bestChain sl ?new_tree) \<ge> head_depth ?new_chain"
    using Length_Ge Head_New Head_Best `length ?new_chain > 0` by arith    
  then show ?thesis
    unfolding head_depth_def by simp
qed




(*core lemma*)
lemma honest_bake_increases_depth_atom:
  fixes ls :: local_state and sl :: slot
  assumes "Winner (id_ls ls) sl"
  assumes "honest_bake sl ls = (msgs, ls')"
  assumes "msgs \<noteq> []" 
  assumes Non_Empty: "bestChain sl (local_tree ls) \<noteq> []"
  assumes Time_Monotonic: "slot_b (hd (bestChain sl (local_tree ls))) < sl"
  shows "head_depth (bestChain sl (local_tree ls')) \<ge> head_depth (bestChain sl (local_tree ls)) + 1"
proof -
  let ?t = "local_tree ls"
  let ?old_chain = "bestChain sl ?t"
  let ?b = "create_block ls sl (Tx_select sl (id_ls ls))" 
  have "msgs = [BlockMsg ?b]" 
    using assms unfolding honest_bake_def Let_def by (auto split: if_split_asm)  
  have LS_Prime: "ls' = extend_local_tree ls ?b"
    using assms unfolding honest_bake_def Let_def by (auto split: if_split_asm)    
  have New_Tree: "local_tree ls' = extend_tree ?t ?b"
    using LS_Prime unfolding extend_local_tree_def by simp
  have Valid_B: "valid_block ?b"
  proof -
    have Bid_Eq: "bid ?b = id_ls ls" 
      unfolding create_block_def Let_def 
      by (auto split: list.split prod.split)
    have Slot_Eq: "slot_b ?b = sl"
      unfolding create_block_def Let_def
      by (auto split: list.split prod.split)
    show ?thesis
      unfolding valid_block_def
      using Bid_Eq Slot_Eq assms(1) by simp
  qed    
  have Slot_B: "slot_b ?b = sl"
    unfolding create_block_def Let_def 
    by (auto split: list.split prod.split)    
  have Pred_Link: "pred ?b = HashBlock (hd ?old_chain)"
    using Non_Empty unfolding create_block_def Let_def 
    by (auto split: list.split prod.split)    
  have Depth_Rel: "depth ?b = depth (hd ?old_chain) + 1"
    using Non_Empty unfolding create_block_def Let_def 
    by (auto split: list.split prod.split)   
  have Slot_Strict: "slot_b ?b > slot_b (hd ?old_chain)"
    using Slot_B Time_Monotonic by simp
  have Prem_1: "pred ?b = HashBlock (hd (bestChain (slot_b ?b) ?t))"
    using Pred_Link Slot_B by simp    
  have Prem_2: "depth ?b = depth (hd (bestChain sl ?t)) + 1"
    using Depth_Rel by simp    
  have Prem_3: "slot_b ?b > slot_b (hd (bestChain sl ?t))"
    using Slot_Strict by simp
  have Growth: "head_depth (bestChain sl (extend_tree ?t ?b)) \<ge> depth ?b"
    using extend_tree_best_chain_depth[of ?b ?t] 
          Valid_B Prem_1 Prem_2 Prem_3 Slot_B Non_Empty
    by simp
  have "depth ?b = head_depth ?old_chain + 1"
    using Depth_Rel Non_Empty unfolding head_depth_def 
    by (auto split: list.split)    
  show ?thesis
    using Growth New_Tree `depth ?b = head_depth ?old_chain + 1`
    by simp
qed



lemma round_clock_inc:
  assumes "round_step S S'"
  shows "clock S' = clock S + 1"
using assms 
by (cases S S' rule: round_step.cases) auto



lemma foldl_update_irrelevant:
  assumes "p \<notin> set xs"
  shows "(foldl (\<lambda>acc x. update_state_map acc x (f x)) sm xs) p = sm p"
using assms
proof (induct xs arbitrary: sm)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "x \<noteq> p" using Cons(2) by auto
  have P_Not_In_Tail: "p \<notin> set xs" using Cons(2) by simp
  have "foldl (\<lambda>acc x. update_state_map acc x (f x)) sm (x # xs) = 
        foldl (\<lambda>acc x. update_state_map acc x (f x)) (update_state_map sm x (f x)) xs"
    by simp
  then have "(foldl (\<lambda>acc x. update_state_map acc x (f x)) sm (x # xs)) p = 
             (update_state_map sm x (f x)) p"
    using Cons(1)[OF P_Not_In_Tail] by simp
  also have "... = sm p"
    unfolding update_state_map_def using `x \<noteq> p` by simp    
  finally show ?case by simp
qed



lemma foldl_update_map_get:
  assumes "distinct ps" "p \<in> set ps"
  shows "(foldl (\<lambda>acc x. update_state_map acc x (f x)) sm ps) p = Some (f p)"
using assms
proof (induct ps arbitrary: sm)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  let ?update_func = "\<lambda>acc x. update_state_map acc x (f x)"  
  show ?case
  proof (cases "p = x")
    case True
    have "p \<notin> set xs" using Cons(2) True by simp
    have "foldl ?update_func sm (x # xs) = foldl ?update_func (update_state_map sm x (f x)) xs"
      by simp
    then have "(foldl ?update_func sm (x # xs)) p = (update_state_map sm x (f x)) p"
      using foldl_update_irrelevant[OF `p \<notin> set xs`] by simp
    also have "... = Some (f p)" 
      unfolding update_state_map_def using True by simp      
    finally show ?thesis .
  next
    case False
    then have In_Tail: "p \<in> set xs" using Cons(3) by simp
    have Distinct_Tail: "distinct xs" using Cons(2) by simp
    have "foldl ?update_func sm (x # xs) = foldl ?update_func (update_state_map sm x (f x)) xs"
      by simp     
    then have "(foldl ?update_func sm (x # xs)) p = Some (f p)"
      using Cons(1)[OF Distinct_Tail In_Tail] by simp      
    then show ?thesis .
  qed
qed


definition bake_logic :: "global_state \<Rightarrow> party \<Rightarrow> local_state" where
  "bake_logic gs p = (
     case state_map gs p of 
       None \<Rightarrow> undefined 
     | Some ls \<Rightarrow> snd (party_bake (clock gs) p ls)
   )"



lemma step_inc_preserves_state:
  assumes "step s s'" "prog s = Baked"
  shows "state_map s' = state_map s \<and> exec_order s' = exec_order s"
using assms
proof (cases s s' rule: step.cases)
  case deliver_step 
  then show ?thesis using assms(2) by simp
next
  case adv_buf_step 
  then show ?thesis using assms(2) by simp
next
  case bake_step 
  then show ?thesis using assms(2) by simp
next
  case inc_step 
  then show ?thesis by simp
qed



lemma foldl_cong_on_set:
  assumes "\<forall>x \<in> set xs. \<forall>acc. f acc x = g acc x"
  shows "foldl f z xs = foldl g z xs"
using assms 
proof (induct xs arbitrary: z)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "f z x = g z x" using Cons(2) by simp
  have "foldl f (f z x) xs = foldl g (f z x) xs"
    apply (rule Cons.hyps)
    using Cons(2) by auto
  then show ?case using `f z x = g z x` by simp
qed



lemma bake_step_update:
  fixes s s' :: global_state
  assumes "step s s'" "prog s = Delivered" 
  assumes Is_Bake: "prog s' = Baked" 
  assumes Distinct: "distinct (exec_order s)"
  assumes P_In: "p \<in> set (exec_order s)"
  assumes All_Alive: "\<forall>x \<in> set (exec_order s). state_map s x \<noteq> None"  
  shows "state_map s' p = Some (bake_logic s p)"
using assms(1)
proof (cases s s' rule: step.cases)
  case bake_step 
  let ?L = "\<lambda>acc x. (case state_map s x of None \<Rightarrow> acc 
                     | Some ls \<Rightarrow> (let (_, ls') = party_bake (clock s) x ls 
                                  in update_state_map acc x ls'))"
  let ?R = "\<lambda>acc x. update_state_map acc x (bake_logic s x)"
  have Lambda_Eq_On_Set: "\<forall>x \<in> set (exec_order s). \<forall>acc. ?L acc x = ?R acc x"
  proof (rule ballI, rule allI)
    fix x acc assume "x \<in> set (exec_order s)"
    then have "state_map s x \<noteq> None" using All_Alive by auto
    then obtain ls where "state_map s x = Some ls" by auto    
    then show "?L acc x = ?R acc x"
      unfolding bake_logic_def update_state_map_def
      by (auto split: prod.split)
  qed
  have "state_map s' = foldl ?L (state_map s) (exec_order s)"
    using bake_step by simp
  also have "... = foldl ?R (state_map s) (exec_order s)"
    using foldl_cong_on_set[OF Lambda_Eq_On_Set] .
  finally have "state_map s' p = (foldl ?R (state_map s) (exec_order s)) p" by simp
  also have "... = Some (bake_logic s p)"
    using foldl_update_map_get[OF Distinct P_In] .    
  finally show ?thesis .
next
  case deliver_step 
  then show ?thesis using `prog s = Delivered` by simp
next
  case adv_buf_step
  let ?sl = "clock s"
  let ?buf = "Adv_reorder (msg_buffer s @ map (\<lambda>(m, p). (m, p, Adv_delay ?sl m p)) (Adv_inject ?sl s))"
  have "s' = s(| msg_buffer := ?buf |)"
    using adv_buf_step unfolding adversary_act_once_def Let_def by simp
  then have "prog s' = prog s" by simp
  with `prog s = Delivered` `prog s' = Baked` show ?thesis by simp
next
  case inc_step 
  then have "prog s = Baked" by simp
  with `prog s = Delivered` show ?thesis by simp
qed



lemma honest_in_init:
  assumes "Honest p"
  shows "p \<in> set InitParties"
  using assms Honest_In_Init by simp



lemma step_preserves_exec_order:
  assumes "step s s'"
  shows "exec_order s' = exec_order s"
using assms
proof (cases s s' rule: step.cases)
  case deliver_step 
  then show ?thesis 
    unfolding deliver_once_mixed_def Let_def by simp
next
  case adv_buf_step 
  then show ?thesis 
    unfolding adversary_act_once_def Let_def by simp
next
  case bake_step 
  then show ?thesis by simp
next
  case inc_step 
  then show ?thesis by simp
qed



lemma extend_tree_monotonic:
  "allBlocks t \<subseteq> allBlocks (extend_tree t b)"
  unfolding extend_tree_def allBlocks_def
  by (auto simp: Let_def)



lemma honest_rcv_monotonic:
  "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree (honest_rcv msgs ls))"
proof (induct msgs arbitrary: ls)
  case Nil 
  then show ?case 
    unfolding honest_rcv_def by simp
next
  case (Cons m ms)
  obtain b where M_Def: "m = BlockMsg b" by (cases m)  
  let ?ls_step = "extend_local_tree ls b"
  have Step_Mono: "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree ?ls_step)"
    unfolding extend_local_tree_def using extend_tree_monotonic by simp
  have Fold_Step: "honest_rcv (m # ms) ls = honest_rcv ms ?ls_step"
    unfolding honest_rcv_def M_Def by simp
  have "allBlocks (local_tree ?ls_step) \<subseteq> allBlocks (local_tree (honest_rcv ms ?ls_step))"
    using Cons(1) .
  then show ?case
    using Step_Mono Fold_Step by simp
qed



lemma party_rcv_monotonic:
  assumes "Honest p"
  shows "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree (party_rcv sl p msgs ls))"
  unfolding party_rcv_def using assms honest_rcv_monotonic by simp



lemma foldl_tree_monotonic:
  fixes sm :: "party \<Rightarrow> local_state option"
  assumes "sm p = Some ls"
  assumes "Honest p"
  shows "allBlocks (local_tree ls) \<subseteq> 
         allBlocks (local_tree (the ((foldl (\<lambda>acc (m,q). 
           case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)) 
           sm xs) p)))"
using assms
proof (induct xs arbitrary: sm ls)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain m q where X_Def: "x = (m, q)" by force
  let ?F = "\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)"
  let ?sm_next = "?F sm x"  
  have Fold_Unfold: "foldl ?F sm (x # xs) = foldl ?F ?sm_next xs" by simp  
  show ?case
  proof (cases "q = p")
    case True
    let ?ls_new = "party_rcv sl p [m] ls"    
    have SM_Next_P: "?sm_next p = Some ?ls_new"
    proof -
      have "x = (m, p)" using X_Def True by simp
      have "sm p = Some ls" using Cons(2) .
      have "?sm_next = (case sm p of None \<Rightarrow> sm | Some l \<Rightarrow> update_state_map sm p (party_rcv sl p [m] l))"
        using `x = (m, p)` by simp
      also have "... = update_state_map sm p ?ls_new"
        using `sm p = Some ls` by simp
      finally show ?thesis 
        unfolding update_state_map_def by simp
    qed
    have Step_Mono: "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree ?ls_new)"
      using party_rcv_monotonic[OF Cons(3)] .
    have Rec_Mono: "allBlocks (local_tree ?ls_new) \<subseteq> allBlocks (local_tree (the ((foldl ?F ?sm_next xs) p)))"
      using Cons.hyps[where sm="?sm_next"]
      using SM_Next_P Cons(3) by simp
    have "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree (the ((foldl ?F ?sm_next xs) p)))"
      using Step_Mono Rec_Mono by simp      
    then show ?thesis using Fold_Unfold by simp
  next
    case False
    have SM_Next_P: "?sm_next p = sm p"
    proof -
      have "x = (m, q)" using X_Def by simp
      have "q \<noteq> p" using False .
      show ?thesis
      proof (cases "sm q")
        case None
        then have "?sm_next = sm" using `x = (m, q)` by simp
        then show ?thesis using Cons(2) by simp
      next
        case (Some l)
        then have "?sm_next = update_state_map sm q (party_rcv sl q [m] l)"
          using `x = (m, q)` by simp
        then show ?thesis 
          unfolding update_state_map_def using `q \<noteq> p` Cons(2) by simp
      qed
    qed
    have SM_Next_Is_LS: "?sm_next p = Some ls"
      using SM_Next_P Cons(2) by simp
    have IH_Result: "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree (the ((foldl ?F ?sm_next xs) p)))"
      using Cons.hyps[where sm="?sm_next"]
      using SM_Next_Is_LS Cons(3) by simp      
    then show ?thesis using Fold_Unfold by simp
  qed
qed


lemma foldl_update_preserves_some:
  fixes sm :: "party \<Rightarrow> local_state option"
  assumes "sm p \<noteq> None"
  shows "(foldl (\<lambda>acc (m,q). 
    case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)) 
    sm ready) p \<noteq> None"
using assms
proof (induct ready arbitrary: sm)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain m q where X_Def: "x = (m, q)" by force
  let ?F = "\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)"
  let ?sm_next = "?F sm x" 
  have SM_Next_Some: "?sm_next p \<noteq> None"
  proof (cases "q = p")
    case True
    obtain ls where "sm p = Some ls" using Cons(2) by auto
    then have "?sm_next = update_state_map sm p (party_rcv sl p [m] ls)"
      using X_Def True by simp
    then have "?sm_next p = Some (party_rcv sl p [m] ls)"
      unfolding update_state_map_def by simp
    then show ?thesis by simp
  next
    case False
    have "?sm_next p = sm p"
    proof (cases "sm q")
      case None then show ?thesis using X_Def by simp
    next
      case (Some l) 
      then have "?sm_next = update_state_map sm q (party_rcv sl q [m] l)"
        using X_Def by simp
      then show ?thesis unfolding update_state_map_def using False by simp
    qed
    then show ?thesis using Cons(2) by simp
  qed
  have Fold_Step: "(foldl ?F sm (x # xs)) p = (foldl ?F ?sm_next xs) p" by simp
  have Result_Not_None: "(foldl ?F ?sm_next xs) p \<noteq> None"
    using Cons.hyps[where sm="?sm_next"]
    using SM_Next_Some by simp   
  then show ?case using Fold_Step by simp
qed


lemma foldl_deliver_accumulates:
  fixes sm :: "party \<Rightarrow> local_state option"
  assumes "(BlockMsg b, p) \<in> set ready"
  assumes "Honest p"
  assumes "sm p = Some ls"
  assumes Parent_In: "pred b = HashBlock GenesisBlock \<or> (\<exists>p_blk \<in> allBlocks (local_tree ls). HashBlock p_blk = pred b)" 
  shows "b \<in> allBlocks (local_tree (the ((foldl (\<lambda>acc (m,q). 
    case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)) 
    sm ready) p)))"
proof -
  obtain pre post where Ready_Split: "ready = pre @ (BlockMsg b, p) # post"
    using split_list[OF assms(1)] by blast
  let ?F = "\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv sl q [m] l)"
  let ?sm_pre = "foldl ?F sm pre"
  have SM_Pre_Some: "?sm_pre p \<noteq> None"
  proof -
    have "sm p \<noteq> None" using assms(3) by simp
    thus ?thesis
    proof (induct pre arbitrary: sm)
      case Nil thus ?case by simp
    next
      case (Cons x xs)
      obtain m q where "x = (m,q)" by force
      have Next_Not_None: "(?F sm x) p \<noteq> None"
      proof (cases "q = p")
        case True thus ?thesis using `x=(m,q)` Cons(2) unfolding update_state_map_def by auto
      next
        case False 
        then show ?thesis using `x=(m,q)` Cons(2) unfolding update_state_map_def by (auto split: option.split)
      qed
      have "foldl ?F (?F sm x) xs p \<noteq> None"
        using Cons.hyps[of "?F sm x"] Next_Not_None by simp
      then show ?case by simp
    qed
  qed    
  then obtain ls_pre where LS_Pre: "?sm_pre p = Some ls_pre" by blast
  have "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree ls_pre)"
    using foldl_tree_monotonic[where sm=sm and p=p and ls=ls and sl=sl and xs=pre] 
          assms(2) assms(3) LS_Pre 
    by auto   
  then have Parent_In_Pre: "pred b = HashBlock GenesisBlock \<or> (\<exists>p_blk \<in> allBlocks (local_tree ls_pre). HashBlock p_blk = pred b)"
    using Parent_In by auto
  let ?sm_at_b = "?F ?sm_pre (BlockMsg b, p)"
  let ?ls_at_b = "party_rcv sl p [BlockMsg b] ls_pre" 
  have SM_At_B: "?sm_at_b p = Some ?ls_at_b"
    using LS_Pre unfolding update_state_map_def by simp
  have B_In_LS_At_B: "b \<in> allBlocks (local_tree ?ls_at_b)"
  proof -
    have "Honest p" using assms(2) .
    then have "?ls_at_b = extend_local_tree ls_pre b"
      unfolding party_rcv_def honest_rcv_def by simp
    also have "... = ls_pre\<lparr> local_tree := extend_tree (local_tree ls_pre) b \<rparr>"
      unfolding extend_local_tree_def by simp
    finally have Tree_Def: "local_tree ?ls_at_b = extend_tree (local_tree ls_pre) b" by simp   
    show ?thesis
      unfolding Tree_Def
      using extend_tree_complete[OF Parent_In_Pre] .
  qed
  let ?sm_final = "foldl ?F ?sm_at_b post"
  have Fold_Eq: "foldl ?F sm ready = ?sm_final"
    using Ready_Split by simp
  have "allBlocks (local_tree ?ls_at_b) \<subseteq> allBlocks (local_tree (the (?sm_final p)))"
    using foldl_tree_monotonic[where sm="?sm_at_b" and p=p and ls="?ls_at_b" and sl=sl and xs=post]
          SM_At_B assms(2) 
    by auto
  then show ?thesis
    unfolding Fold_Eq
    using B_In_LS_At_B by auto
qed





 


lemma honest_tree_covers_local:
  assumes "Honest p" "state_map S p = Some ls"
  assumes P_In_Exec: "p \<in> set (exec_order S)" 
  shows "allBlocks (local_tree ls) \<subseteq> allBlocks (honest_tree S)"
proof -
  have P_Honest: "p \<in> set (honest_parties S)"
    unfolding honest_parties_def using assms(1) P_In_Exec by simp
  have Blocks_Eq: "blocks p S = concat (block_tree (local_tree ls))"
    unfolding blocks_def using assms(2) by simp
  have Set_Inclusion: "set (blocks p S) \<subseteq> (\<Union>q\<in>set (honest_parties S). set (blocks q S))"
    using P_Honest by auto
  have AllBlocks_Eq: "allBlocks (local_tree ls) = set (concat (block_tree (local_tree ls)))"
    unfolding allBlocks_def by auto
  have "allBlocks (local_tree ls) \<subseteq> set (blocks p S)"
    using AllBlocks_Eq Blocks_Eq by simp
  also have "... \<subseteq> (\<Union>q\<in>set (honest_parties S). set (blocks q S))"
    using Set_Inclusion .
  also have "... = set (concat (map (\<lambda>q. blocks q S) (honest_parties S)))"
    by simp
  also have "... \<subseteq> allBlocks (honest_tree S)"
  proof -
    let ?bs = "concat (map (\<lambda>q. blocks q S) (honest_parties S))"
    have "honest_tree S = build_tree ?bs"
      unfolding honest_tree_def by simp
    have "set ?bs \<subseteq> allBlocks (build_tree ?bs)"
      using build_tree_complete[of ?bs] .      
    then show ?thesis 
      using `honest_tree S = build_tree ?bs` by simp
  qed    
  finally show ?thesis .
qed






lemma sync_deliver_honest_tree:
  fixes s s' :: global_state
  assumes Step: "step s s'" 
  assumes Prog: "prog s = Ready"
  assumes Sync: "MaxDelay = 0"
  assumes In_Buffer: "\<exists>p. Honest p \<and> (BlockMsg b, p, 0) \<in> set (msg_buffer s)"
  assumes All_Alive: "\<forall>p \<in> set InitParties. state_map s p \<noteq> None"
  assumes Exec_Valid: "set (exec_order s) = set InitParties"
  assumes Msg_Valid: "\<forall>p ls. Honest p \<and> state_map s p = Some ls \<and> (BlockMsg b, p, 0) \<in> set (msg_buffer s) \<longrightarrow> 
                      (pred b = HashBlock GenesisBlock \<or> (\<exists>p_blk \<in> allBlocks (local_tree ls). HashBlock p_blk = pred b))"
  shows "b \<in> allBlocks (honest_tree s')"
proof -
  obtain p where Honest_P: "Honest p" and Msg_P: "(BlockMsg b, p, 0) \<in> set (msg_buffer s)"
    using In_Buffer by auto
  have S_Prime: "s' = deliver_once_mixed (s(| prog := Delivered |))"
    using Step Prog unfolding step.simps by auto
  let ?buf = "msg_buffer s"
  let ?buf' = "dec_delays ?buf"
  let ?ready = "extract_ready ?buf'"  
  have In_Ready: "(BlockMsg b, p) \<in> set ?ready"
  proof -
    have "(BlockMsg b, p, 0) \<in> set ?buf" using Msg_P .
    then have "(BlockMsg b, p, 0) \<in> set ?buf'"
      unfolding dec_delays_def dec_nat_def by force
    then show ?thesis
      unfolding extract_ready_def by force
  qed
  have P_In_Init: "p \<in> set InitParties" 
    using honest_in_init[OF Honest_P] .    
  obtain ls where LS_Def: "state_map s p = Some ls"
    using All_Alive P_In_Init by auto
  have Parent_In: "pred b = HashBlock GenesisBlock \<or> (\<exists>p_blk \<in> allBlocks (local_tree ls). HashBlock p_blk = pred b)"
    using Msg_Valid Honest_P LS_Def Msg_P by auto
  let ?sm_prime = "state_map s'"  
  have SM_Prime_Eq: "?sm_prime = foldl (\<lambda>acc (m,q). 
    case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)) 
    (state_map s) ?ready"
  proof -
    have "s' = (let buf' = dec_delays (msg_buffer s) in 
                s(| prog := Delivered, msg_buffer := keep_pending buf', 
                    state_map := foldl (\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)) 
                    (state_map s) (extract_ready buf') |))"
      using S_Prime unfolding deliver_once_mixed_def by simp
    then show ?thesis by (simp add: Let_def)
  qed
  have B_In_Local: "b \<in> allBlocks (local_tree (the (?sm_prime p)))"
    unfolding SM_Prime_Eq
    using foldl_deliver_accumulates[where 
            sm="state_map s" and 
            b="b" and 
            p="p" and 
            ready="?ready" and 
            ls="ls" and 
            sl="clock s"] 
    using In_Ready Honest_P LS_Def Parent_In 
    by simp
  have SM_Not_None_Start: "state_map s p \<noteq> None"
    using LS_Def by auto    
  have SM_Not_None: "?sm_prime p \<noteq> None"
    unfolding SM_Prime_Eq
    using foldl_update_preserves_some[where 
            sm="state_map s" and 
            p="p" and 
            sl="clock s" and
            ready="?ready"] 
          SM_Not_None_Start
    by simp    
  then obtain ls' where LS_Prime: "?sm_prime p = Some ls'" by auto
  have "p \<in> set (exec_order s)" 
    using P_In_Init Exec_Valid by simp
  have "exec_order s' = exec_order s" 
    using step_preserves_exec_order[OF Step] .
  then have P_In_Exec_Prime: "p \<in> set (exec_order s')" 
    using `p \<in> set (exec_order s)` by simp    
  have Subset: "allBlocks (local_tree ls') \<subseteq> allBlocks (honest_tree s')"
    apply (rule honest_tree_covers_local[OF Honest_P])
    apply (rule LS_Prime)
    apply (rule P_In_Exec_Prime)
    done
  have "the (?sm_prime p) = ls'" using LS_Prime by simp
  then have "b \<in> allBlocks (local_tree ls')" using B_In_Local by simp  
  show ?thesis using Subset `b \<in> allBlocks (local_tree ls')` by auto
qed



lemma adv_step_preserves_map:
  assumes "step s s'" "prog s = Delivered" "prog s' = Delivered"
  shows "state_map s' = state_map s"
using assms
proof (cases s s' rule: step.cases)
  case adv_buf_step 
  then show ?thesis unfolding adversary_act_once_def Let_def by simp
next
  case deliver_step then show ?thesis using assms(2) by simp 
next
  case bake_step then show ?thesis using assms(3) by simp 
next
  case inc_step then show ?thesis using assms(2) by simp 
qed



lemma inc_step_preserves_map:
  assumes "step s s'" "prog s = Baked"
  shows "state_map s' = state_map s"
using assms
proof (cases s s' rule: step.cases)
  case inc_step then show ?thesis by simp
next
  case deliver_step then show ?thesis using assms(2) by simp
next
  case adv_buf_step then show ?thesis using assms(2) by simp
next
  case bake_step then show ?thesis using assms(2) by simp
qed


lemma round_step_time_inc:
  assumes "round_step N N'"
  shows "clock N' = clock N + 1"
using assms 
by (cases rule: round_step.cases) auto


definition tree_subset :: "blocktree \<Rightarrow> blocktree \<Rightarrow> bool" (infix "\<subseteq>\<^sub>t" 50) where
  "t1 \<subseteq>\<^sub>t t2 \<equiv> allBlocks t1 \<subseteq> allBlocks t2"


lemma party_bake_monotonic:
  assumes "party_bake sl p ls = (msgs, ls')"
  shows "allBlocks (local_tree ls) \<subseteq> allBlocks (local_tree ls')"
using assms
proof -
  have "local_tree ls' = local_tree ls \<or> (\<exists>b. local_tree ls' = extend_tree (local_tree ls) b)"
    using assms 
    unfolding party_bake_def honest_bake_def adv_bake_def extend_local_tree_def
    by (auto simp add: Let_def split: if_split_asm prod.split_asm)
  then show ?thesis
    using extend_tree_monotonic by (metis subset_refl)
qed



lemma bake_fold_mono_simplified:
  fixes sm :: "party \<Rightarrow> local_state option"
  assumes "sm p = Some ls_start"
  assumes "res_map = foldl (\<lambda>acc q. 
              case sm q of None \<Rightarrow> acc 
              | Some l \<Rightarrow> (let (msgs, l') = party_bake sl q l 
                           in update_state_map acc q l')) 
              sm parties"
  assumes "res_map p = Some ls_end"
  shows "allBlocks (local_tree ls_start) \<subseteq> allBlocks (local_tree ls_end)"
proof -
  let ?F = "\<lambda>acc q. case sm q of None \<Rightarrow> acc | Some l \<Rightarrow> (let (msgs, l') = party_bake sl q l in update_state_map acc q l')"
  have Behavior: "\<And>acc. (foldl ?F acc parties) p = 
         (if p \<in> set parties then Some (snd (party_bake sl p ls_start)) else acc p)"
  using assms(1)
  proof (induct parties)
    case Nil then show ?case by simp
  next
    case (Cons x xs)
    show ?case
    proof (cases "p = x")
      case True
      have Update_P: "(?F acc x) p = Some (snd (party_bake sl p ls_start))"
        using True Cons.prems unfolding update_state_map_def Let_def 
        by (auto split: prod.split)
      show ?thesis
        apply (subst foldl.simps(2)) 
        using Cons.hyps[of "?F acc x"] Cons.prems True Update_P 
        by auto 
    next
      case False
      have Update_Not_P: "(?F acc x) p = acc p"
      proof (cases "sm x")
        case None then show ?thesis by simp
      next
        case (Some l)
        obtain msgs l' where "party_bake sl x l = (msgs, l')" by force
        then show ?thesis 
          using Some False unfolding update_state_map_def Let_def by auto
      qed
      have IH: "(foldl ?F (?F acc x) xs) p = 
                (if p \<in> set xs then Some (snd (party_bake sl p ls_start)) else (?F acc x) p)"
        using Cons.hyps[of "?F acc x"] Cons.prems by simp
      show ?thesis
        apply (subst foldl.simps(2)) 
        apply (subst IH)              
        apply (subst Update_Not_P)    
        using False by simp           
    qed
  qed
  have Res_P_Val: "res_map p = (if p \<in> set parties then Some (snd (party_bake sl p ls_start)) else sm p)"
    using Behavior[of sm] assms(2) by simp
  have "ls_end = ls_start \<or> ls_end = snd (party_bake sl p ls_start)"
    using Res_P_Val assms(1) assms(3) by (auto split: if_split_asm)
  then have "ls_end = ls_start \<or> (\<exists>msgs. (msgs, ls_end) = party_bake sl p ls_start)"
    by (metis surjective_pairing)   
  then show ?thesis
    using party_bake_monotonic by (metis subset_refl)
qed


lemma step_honest_local_tree_mono:
  assumes "step s s'"
  assumes "Honest p"
  assumes "state_map s p = Some ls"
  assumes "state_map s' p = Some ls'"
  shows "local_tree ls \<subseteq>\<^sub>t local_tree ls'"
using assms
proof (cases s s' rule: step.cases)
  case (deliver_step)
  let ?buf' = "dec_delays (msg_buffer s)"
  let ?ready = "extract_ready ?buf'"
  
  have SM_Prime: "state_map s' = foldl (\<lambda>acc (m,q). 
           case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)) 
           (state_map s) ?ready"
  proof -
    have "state_map s' = state_map (deliver_once_mixed (s\<lparr>prog := Delivered\<rparr>))"
      using deliver_step by simp
    also have "... = foldl (\<lambda>acc (m,q). 
           case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock (s\<lparr>prog := Delivered\<rparr>)) q [m] l)) 
           (state_map (s\<lparr>prog := Delivered\<rparr>)) ?ready"
      unfolding deliver_once_mixed_def Let_def by simp
    also have "... = foldl (\<lambda>acc (m,q). 
           case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)) (state_map s) ?ready" 
    proof (rule foldl_cong)
      show "state_map (s\<lparr>prog := Delivered\<rparr>) = state_map s" by simp
      show "?ready = ?ready" by simp
      fix a x
      assume "x \<in> set ?ready"
      obtain m q where X_Eq: "x = (m, q)" by (cases x)
      have Clock_Eq: "clock (s\<lparr>prog := Delivered\<rparr>) = clock s" by simp
      show "(case x of (m, q) \<Rightarrow> (case a q of None \<Rightarrow> a | Some l \<Rightarrow> update_state_map a q (party_rcv (clock (s\<lparr>prog := Delivered\<rparr>)) q [m] l))) =
            (case x of (m, q) \<Rightarrow> (case a q of None \<Rightarrow> a | Some l \<Rightarrow> update_state_map a q (party_rcv (clock s) q [m] l)))"
        using X_Eq Clock_Eq by (simp split: option.split)
    qed
    finally show ?thesis .
  qed
  have "allBlocks (local_tree ls) \<subseteq> 
        allBlocks (local_tree (the ((foldl (\<lambda>acc (m,q). 
           case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)) 
           (state_map s) ?ready) p)))"
    apply (rule foldl_tree_monotonic)
    apply (rule assms(3))
    apply (rule assms(2))
    done   
  then show ?thesis 
    using SM_Prime assms(4) unfolding tree_subset_def by simp
next
  case (adv_buf_step)
  then have "ls = ls'" 
    using assms(3,4) unfolding adversary_act_once_def Let_def by simp
  then show ?thesis 
    unfolding tree_subset_def by simp
next
  case (bake_step)
  have SM_Prime: "state_map s' = foldl (\<lambda>acc q. 
                              case (state_map s) q of None \<Rightarrow> acc 
                              | Some l \<Rightarrow> (let (_, l') = party_bake (clock s) q l 
                                           in update_state_map acc q l')) 
                         (state_map s) (exec_order s)"
    using bake_step by simp   
  show ?thesis
    unfolding tree_subset_def
    apply (rule bake_fold_mono_simplified[where sm="state_map s" and sl="clock s" and p="p" and res_map="state_map s'"])
    apply (rule assms(3))
    using SM_Prime apply simp 
    apply (rule assms(4))
    done
next
  case (inc_step)
  then have "ls = ls'" using assms(3,4) by simp
  then show ?thesis unfolding tree_subset_def by simp
qed











lemma step_preserves_some:
  assumes "step s s'"
  assumes "state_map s p = Some ls"
  shows "\<exists>ls'. state_map s' p = Some ls'"
using assms
proof (cases s s' rule: step.cases)
  case (deliver_step)
  let ?update_func = "\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock (s\<lparr>prog := Delivered\<rparr>)) q [m] l)"
  let ?msg_list = "extract_ready (dec_delays (msg_buffer (s\<lparr>prog := Delivered\<rparr>)))"
  have SM_Def: "state_map s' = foldl ?update_func (state_map s) ?msg_list"
    using deliver_step unfolding deliver_once_mixed_def Let_def by simp
  have "state_map s p \<noteq> None \<Longrightarrow> state_map s' p \<noteq> None"
  proof -
    assume Init_Has_P: "state_map s p \<noteq> None"    
    have Step_Preserve: "\<And>(acc :: party \<Rightarrow> local_state option) (x :: message \<times> party). acc p \<noteq> None \<Longrightarrow> (?update_func acc x) p \<noteq> None"
    proof -
      fix acc :: "party \<Rightarrow> local_state option"
      fix x :: "message \<times> party"
      assume "acc p \<noteq> None"
      obtain m q where "x = (m,q)" by force
      
      show "(?update_func acc x) p \<noteq> None"
      proof (cases "acc q")
        case None then show ?thesis using `x=(m,q)` `acc p \<noteq> None` by simp
      next
        case (Some l)
        then show ?thesis 
          using `x=(m,q)` `acc p \<noteq> None`
          unfolding update_state_map_def 
          by auto 
      qed
    qed
    have Fold_Preserve: "\<And>(xs :: (message \<times> party) list) (acc :: party \<Rightarrow> local_state option). acc p \<noteq> None \<Longrightarrow> (foldl ?update_func acc xs) p \<noteq> None"
    proof -
      fix xs :: "(message \<times> party) list"
      fix acc :: "party \<Rightarrow> local_state option"
      assume "acc p \<noteq> None"
      thus "(foldl ?update_func acc xs) p \<noteq> None"
      proof (induct xs arbitrary: acc)
        case Nil then show ?case by simp
      next
        case (Cons x xs)
        have Next_Has_P: "(?update_func acc x) p \<noteq> None"
          using Cons.prems Step_Preserve by simp
        have IH: "(foldl ?update_func (?update_func acc x) xs) p \<noteq> None"
          using Cons.hyps[of "?update_func acc x"] Next_Has_P by simp
        then show ?case by simp
      qed
    qed     
    show ?thesis 
      using Fold_Preserve[where xs="?msg_list" and acc="state_map s", OF Init_Has_P] SM_Def 
      by ( simp)
  qed  
  then show ?thesis using assms(2) by auto
next
  case (bake_step)
  let ?update_func = "\<lambda>acc q. case (state_map s) q of None \<Rightarrow> acc | Some l \<Rightarrow> (let (_, l') = party_bake (clock s) q l in update_state_map acc q l')"
  let ?party_list = "exec_order s"
  have SM_Def: "state_map s' = foldl ?update_func (state_map s) ?party_list"
    using bake_step by simp
  have "state_map s p \<noteq> None \<Longrightarrow> state_map s' p \<noteq> None"
  proof -
    assume Init_Has_P: "state_map s p \<noteq> None"
    have Step_Preserve: "\<And>(acc :: party \<Rightarrow> local_state option) (q :: party). acc p \<noteq> None \<Longrightarrow> (?update_func acc q) p \<noteq> None"
    proof -
      fix acc :: "party \<Rightarrow> local_state option"
      fix q :: "party"
      assume "acc p \<noteq> None"
      show "(?update_func acc q) p \<noteq> None"
        using `acc p \<noteq> None`
        unfolding update_state_map_def Let_def
        by (auto split: option.split prod.split) 
    qed
    have Fold_Preserve: "\<And>(xs :: party list) (acc :: party \<Rightarrow> local_state option). acc p \<noteq> None \<Longrightarrow> (foldl ?update_func acc xs) p \<noteq> None"
    proof -
      fix xs :: "party list"
      fix acc :: "party \<Rightarrow> local_state option"
      assume "acc p \<noteq> None"
      thus "(foldl ?update_func acc xs) p \<noteq> None"
      proof (induct xs arbitrary: acc)
        case Nil then show ?case by simp
      next
        case (Cons x xs)
        have Next_Has_P: "(?update_func acc x) p \<noteq> None"
          using Cons.prems Step_Preserve by simp
        have IH: "(foldl ?update_func (?update_func acc x) xs) p \<noteq> None"
          using Cons.hyps[of "?update_func acc x"] Next_Has_P by simp
        then show ?case by simp
      qed
    qed
    show ?thesis 
      using Fold_Preserve[where xs="?party_list" and acc="state_map s", OF Init_Has_P] SM_Def 
      by (auto )
  qed  
  then show ?thesis using assms(2) by auto
next
  case (adv_buf_step)
  then show ?thesis using assms(2) unfolding adversary_act_once_def Let_def by simp
next
  case (inc_step)
  then show ?thesis using assms(2) by simp
qed



lemma round_honest_tree_subset:
  assumes "round_step N N'"
  assumes Gen_Invariant: "GenesisBlock \<in> allBlocks (honest_tree N')" 
  shows "honest_tree N \<subseteq>\<^sub>t honest_tree N'"
proof -
  obtain s1 s2 s3 where Steps:
    "step N s1" "step s1 s2" "step s2 s3" "step s3 N'"
    using assms(1) unfolding round_step.simps by blast
  have H_Parties: "honest_parties N = honest_parties N'"
  proof -
    have "exec_order N = exec_order s1" using step_preserves_exec_order[OF Steps(1)] by simp
    also have "... = exec_order s2" using step_preserves_exec_order[OF Steps(2)] by simp
    also have "... = exec_order s3" using step_preserves_exec_order[OF Steps(3)] by simp
    also have "... = exec_order N'" using step_preserves_exec_order[OF Steps(4)] by simp
    finally have "exec_order N = exec_order N'" .
    then show ?thesis unfolding honest_parties_def by simp
  qed
  have Block_Mono: "\<forall>p \<in> set (honest_parties N). set (blocks p N) \<subseteq> set (blocks p N')"
  proof
    fix p assume P_In: "p \<in> set (honest_parties N)"
    then have "Honest p" unfolding honest_parties_def by simp    
    show "set (blocks p N) \<subseteq> set (blocks p N')"
    proof (cases "state_map N p")
      case None
      then have "set (blocks p N) = {}" unfolding blocks_def by simp
      then show ?thesis by simp
    next
      case (Some ls0)
      obtain ls1 where S1: "state_map s1 p = Some ls1" 
        using step_preserves_some[OF Steps(1) Some] by blast
      obtain ls2 where S2: "state_map s2 p = Some ls2" 
        using step_preserves_some[OF Steps(2) S1] by blast
      obtain ls3 where S3: "state_map s3 p = Some ls3" 
        using step_preserves_some[OF Steps(3) S2] by blast
      obtain ls4 where S4: "state_map N' p = Some ls4" 
        using step_preserves_some[OF Steps(4) S3] by blast
      have T1: "local_tree ls0 \<subseteq>\<^sub>t local_tree ls1" 
        using step_honest_local_tree_mono[OF Steps(1) `Honest p` Some S1] .
      have T2: "local_tree ls1 \<subseteq>\<^sub>t local_tree ls2" 
        using step_honest_local_tree_mono[OF Steps(2) `Honest p` S1 S2] .
      have T3: "local_tree ls2 \<subseteq>\<^sub>t local_tree ls3" 
        using step_honest_local_tree_mono[OF Steps(3) `Honest p` S2 S3] .
      have T4: "local_tree ls3 \<subseteq>\<^sub>t local_tree ls4" 
        using step_honest_local_tree_mono[OF Steps(4) `Honest p` S3 S4] .
      have "local_tree ls0 \<subseteq>\<^sub>t local_tree ls4"
        using T1 T2 T3 T4 unfolding tree_subset_def by blast     
      have "set (blocks p N) = allBlocks (local_tree ls0)"
        unfolding blocks_def Some allBlocks_def by auto
      moreover have "set (blocks p N') = allBlocks (local_tree ls4)"
        unfolding blocks_def S4 allBlocks_def by auto      
      ultimately show ?thesis
        using `local_tree ls0 \<subseteq>\<^sub>t local_tree ls4` unfolding tree_subset_def by simp
    qed
  qed
  let ?UnionN = "\<Union>p\<in>set (honest_parties N). set (blocks p N)"
  let ?UnionN' = "\<Union>p\<in>set (honest_parties N'). set (blocks p N')"  
  have Unions_Mono: "?UnionN \<subseteq> ?UnionN'"
    using H_Parties Block_Mono by auto
  have LHS_Sub: "allBlocks (honest_tree N) \<subseteq> ?UnionN \<union> {GenesisBlock}"
  proof
    fix x assume "x \<in> allBlocks (honest_tree N)"
    let ?input = "concat (map (\<lambda>p. blocks p N) (honest_parties N))"   
    have "honest_tree N = build_tree ?input"
      unfolding honest_tree_def Let_def by simp      
    have X_In_Tree: "x \<in> allBlocks (build_tree ?input)"
      using `x \<in> allBlocks (honest_tree N)` `honest_tree N = build_tree ?input` by simp      
    have "x \<in> set ?input \<or> x = GenesisBlock"
      using build_tree_minimal[where b="x" and bs="?input"] X_In_Tree by auto      
    then show "x \<in> ?UnionN \<union> {GenesisBlock}" by auto
  qed
  have RHS_Sup: "?UnionN' \<subseteq> allBlocks (honest_tree N')"
  proof -
    let ?input_list = "concat (map (\<lambda>p. blocks p N') (honest_parties N'))"
    have "honest_tree N' = build_tree ?input_list" unfolding honest_tree_def by simp
    have "set ?input_list \<subseteq> allBlocks (honest_tree N')"
      using build_tree_complete[of ?input_list] unfolding `honest_tree N' = build_tree ?input_list` .
    then show ?thesis by auto
  qed
  have Gen_In_RHS: "GenesisBlock \<in> allBlocks (honest_tree N')"
    using Gen_Invariant .
  show ?thesis
    unfolding tree_subset_def
  proof
    fix x assume "x \<in> allBlocks (honest_tree N)"
    then have "x \<in> ?UnionN \<or> x = GenesisBlock" using LHS_Sub by auto
    then show "x \<in> allBlocks (honest_tree N')"
    proof
      assume "x \<in> ?UnionN"
      then have "x \<in> ?UnionN'" using Unions_Mono by auto
      then show ?thesis using RHS_Sup by auto
    next
      assume "x = GenesisBlock"
      then show ?thesis using Gen_In_RHS by simp
    qed
  qed
qed




lemma bestChain_monotonic_general:
  assumes Subset: "t1 \<subseteq>\<^sub>t t2"
  assumes Time: "sl1 \<le> sl2"
  assumes Valid1: "bestChain sl1 t1 \<noteq> []"
  assumes T2_Constructed: "\<exists>bs. t2 = build_tree bs" 
  shows "head_depth (bestChain sl2 t2) \<ge> head_depth (bestChain sl1 t1)"
proof -
  let ?c1 = "bestChain sl1 t1"
  let ?c2 = "bestChain sl2 t2" 
  have C1_Valid: "valid_chain ?c1" using bestChain_valid[OF Valid1] .
  have "set ?c1 \<subseteq> allBlocks t1"
  proof
    fix x assume "x \<in> set ?c1"
    have "?c1 \<in> set (block_tree t1)" using bestChain_in_tree[OF Valid1] .
    then show "x \<in> allBlocks t1" 
      unfolding allBlocks_def using `x \<in> set ?c1` by auto
  qed
  then have C1_In_T2_Blocks: "set ?c1 \<subseteq> allBlocks t2" 
    using Subset unfolding tree_subset_def by auto
  have C1_Candidate_In_T2: "?c1 \<in> set (block_tree t2)"
  proof -
    obtain bs where T2_Def: "t2 = build_tree bs" using T2_Constructed by blast
    have Subset_BS: "set ?c1 \<subseteq> allBlocks (build_tree bs)" 
      using C1_In_T2_Blocks T2_Def by simp      
    have "?c1 \<in> set (block_tree (build_tree bs))"
      apply (rule build_tree_path_completeness) 
      apply (rule C1_Valid)                     
      apply (rule Subset_BS)                    
      done     
    then show ?thesis using T2_Def by simp
  qed
  have C1_Time: "\<forall>b \<in> set ?c1. slot_b b \<le> sl1" 
  proof -
    let ?candidates = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> sl1)) (block_tree t1)"
    have Def: "?c1 = longest_chain ?candidates" 
      unfolding bestChain_def by simp
    have Cand_Not_Nil: "?candidates \<noteq> []"
    proof (rule ccontr)
      assume "\<not> ?candidates \<noteq> []"
      then have "?candidates = []" by simp
      then have "longest_chain ?candidates = []" by simp
      then have "?c1 = []" using Def by simp  
      then show False using Valid1 by simp 
    qed 
    have "longest_chain ?candidates \<in> set ?candidates" 
      using longest_chain_in_set[OF Cand_Not_Nil] .
    then have "?c1 \<in> set ?candidates" 
      unfolding Def .
    then show ?thesis by auto
  qed 
  then have "\<forall>b \<in> set ?c1. slot_b b \<le> sl2" using Time by auto
  let ?candidates2 = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> sl2)) (block_tree t2)"
  have "?c1 \<in> set ?candidates2"
    using C1_Candidate_In_T2 C1_Valid `\<forall>b \<in> set ?c1. slot_b b \<le> sl2` by simp
  have "length ?c2 \<ge> length ?c1"
  proof -
    have Eq: "?c2 = longest_chain ?candidates2" unfolding bestChain_def by simp
    have "length (longest_chain ?candidates2) \<ge> length ?c1"
      using longest_chain_is_max[OF `?c1 \<in> set ?candidates2`] .
    then show ?thesis using Eq by simp
  qed
  have "head_depth ?c2 = length ?c2 - 1"
  proof -
    have "length ?c1 > 0" using Valid1 by simp
    then have "length ?c2 > 0" using `length ?c2 \<ge> length ?c1` by arith
    then have C2_Not_Nil: "?c2 \<noteq> []" by simp  
    have "valid_chain ?c2" using bestChain_valid[OF C2_Not_Nil] .
    then have "depth_sequential ?c2" using valid_chain_depth_sequential by simp   
    have "depth (hd ?c2) = length ?c2 - 1" 
      using depth_sequential_length[OF `depth_sequential ?c2` C2_Not_Nil] .
    then show ?thesis 
      unfolding head_depth_def using C2_Not_Nil by (cases ?c2) auto
  qed
  have "head_depth ?c1 = length ?c1 - 1"
  proof (cases ?c1)
    case Nil then show ?thesis using Valid1 by simp
  next
    case (Cons h t)
    have "depth (hd ?c1) = length ?c1 - 1"
      using depth_sequential_length[OF _ Valid1] C1_Valid unfolding valid_chain_def by simp
    then show ?thesis
      using Cons unfolding head_depth_def by simp
  qed
  show ?thesis
  proof -
    have "length ?c1 > 0" using Valid1 by simp
    then have "length ?c2 > 0" 
      using `length ?c2 \<ge> length ?c1` by auto    
    have "length ?c2 - 1 \<ge> length ?c1 - 1"
      using `length ?c2 \<ge> length ?c1` by auto     
    then show ?thesis 
      using `head_depth ?c2 = length ?c2 - 1` `head_depth ?c1 = length ?c1 - 1` by simp
  qed
qed






lemma honest_tree_depth_mono:
  assumes "round_step N N'"
  assumes Gen_Invariant: "GenesisBlock \<in> allBlocks (honest_tree N')" 
  shows "head_depth (bestChain (clock N') (honest_tree N')) \<ge> 
         head_depth (bestChain (clock N) (honest_tree N))"
proof -
  have Tree_Mono: "honest_tree N \<subseteq>\<^sub>t honest_tree N'"
    using round_honest_tree_subset[OF assms(1) Gen_Invariant] .
  have Time_Mono: "clock N \<le> clock N'"
    using round_clock_inc[OF assms(1)] by simp
  have Constructed: "\<exists>bs. honest_tree N' = build_tree bs"
    unfolding honest_tree_def by auto
  show ?thesis
  proof (cases "bestChain (clock N) (honest_tree N) = []")
    case True
    then have "head_depth (bestChain (clock N) (honest_tree N)) = 0"
      unfolding head_depth_def by simp
    then show ?thesis by simp
  next
    case False
    show ?thesis
      using bestChain_monotonic_general[OF Tree_Mono Time_Mono False Constructed] .
  qed
qed


lemma sync_view_propagation:
  assumes Step: "round_step N N'"
  assumes Sync: "MaxDelay = 0"
  assumes Honest: "Honest p"
  assumes P_In: "p \<in> set (exec_order N)"
  assumes Buffer_Cover: "allBlocks (honest_tree N) \<subseteq> 
    allBlocks (local_tree (bake_logic (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p))"
  assumes Local_Tree_Valid: "\<exists>bs. local_tree (bake_logic (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p) = build_tree bs"  
  shows "head_depth (bestChain (clock N) (local_tree (bake_logic (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p))) 
         \<ge> head_depth (bestChain (clock N) (honest_tree N))"
proof -
  let ?s_delivered = "deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)"
  let ?ls_p = "bake_logic ?s_delivered p"
  let ?tree_p = "local_tree ?ls_p"
  let ?tree_global = "honest_tree N"
  let ?sl = "clock N"

  have Subset: "?tree_global \<subseteq>\<^sub>t ?tree_p"
    using Buffer_Cover unfolding tree_subset_def .
  have Time: "?sl \<le> ?sl" by simp
  show ?thesis
  proof (cases "bestChain ?sl ?tree_global = []")
    case True
    then have "head_depth (bestChain ?sl ?tree_global) = 0" 
      unfolding head_depth_def by simp
    then show ?thesis by simp
  next
    case False
    show ?thesis
      using bestChain_monotonic_general[OF Subset Time False Local_Tree_Valid] .
  qed
qed



lemma honest_bake_valid_extension:
  assumes "Honest p"
  assumes "Winner p sl"
  assumes "state_map s p = Some ls"
  assumes LS_ID: "id_ls ls = p"
  assumes "clock s = sl"
  assumes "bestChain sl (local_tree ls) \<noteq> []" 
  assumes Past_Blocks: "\<forall>b \<in> allBlocks (local_tree ls). slot_b b < sl"
  shows "\<exists>b. let (msgs, ls') = party_bake sl p ls in 
         b \<in> allBlocks (local_tree ls') \<and> 
         depth b = head_depth (bestChain sl (local_tree ls)) + 1 \<and>
         valid_chain (b # bestChain sl (local_tree ls))"
proof -
  let ?txs = "Tx_select sl p"
  let ?b = "create_block ls sl ?txs"
  let ?old_chain = "bestChain sl (local_tree ls)" 
  have "party_bake sl p ls = honest_bake sl ls"
    using assms(1) unfolding party_bake_def by simp 
  have "honest_bake sl ls = ([BlockMsg ?b], extend_local_tree ls ?b)"
    using assms(2) LS_ID unfolding honest_bake_def Let_def by simp    
  let ?ls' = "extend_local_tree ls ?b" 
  have Depth: "depth ?b = head_depth ?old_chain + 1"
    using assms(6) unfolding create_block_def head_depth_def 
    by (cases ?old_chain) (auto split: list.split prod.split)
  have In_Tree: "?b \<in> allBlocks (local_tree ?ls')"
  proof -
    let ?tree = "local_tree ls"
    let ?extendable = "[?b # c. c \<leftarrow> block_tree ?tree, c \<noteq> [] \<and> pred ?b = HashBlock (hd c)]"    
    have BC_Valid: "bestChain sl ?tree \<noteq> []" using assms(6) .
    let ?bc = "bestChain sl ?tree"  
    have BC_In: "?bc \<in> set (block_tree ?tree)" 
      using bestChain_in_tree[OF BC_Valid] .     
    have Match: "pred ?b = HashBlock (hd ?bc)"
      unfolding create_block_def Let_def using BC_Valid by (auto split: list.split)      
    have "?b # ?bc \<in> set ?extendable"
      using BC_In Match BC_Valid by force     
    have "?extendable \<noteq> []" using `?b # ?bc \<in> set ?extendable` by auto    
    have Extend_Def: "block_tree (extend_tree ?tree ?b) = block_tree ?tree @ ?extendable"
      unfolding extend_tree_def Let_def using `?extendable \<noteq> []` by auto      
    have "?b # ?bc \<in> set (block_tree (extend_tree ?tree ?b))"
      using Extend_Def `?b # ?bc \<in> set ?extendable` by simp     
    then have "\<exists>c \<in> set (block_tree (extend_tree ?tree ?b)). ?b \<in> set c"
      by force     
    then show ?thesis 
      unfolding extend_local_tree_def allBlocks_def by simp
  qed
  have "valid_chain (bestChain sl (local_tree ls))"
    using bestChain_valid assms(6) by simp    
  have "valid_block ?b"
    using assms(2) LS_ID unfolding valid_block_def create_block_def Let_def 
    by (auto split: list.split prod.split)    
  have "slot_b ?b = sl"
    unfolding create_block_def Let_def by (auto split: list.split prod.split)    
  have "valid_chain (?b # ?old_chain)"
  proof -
    have "depth ?b = depth (hd ?old_chain) + 1"
      using Depth assms(6) unfolding head_depth_def by (cases ?old_chain) auto
    moreover have "slot_b ?b > slot_b (hd ?old_chain)"
    proof -
      have "hd ?old_chain \<in> set ?old_chain" using assms(6) by auto
      have "?old_chain \<in> set (block_tree (local_tree ls))" 
        using bestChain_in_tree[OF assms(6)] .
      then have "hd ?old_chain \<in> allBlocks (local_tree ls)"
        unfolding allBlocks_def using `hd ?old_chain \<in> set ?old_chain` by auto     
      then have "slot_b (hd ?old_chain) < sl" using Past_Blocks by simp
      then show ?thesis using `slot_b ?b = sl` by simp
    qed
    moreover have "pred ?b = HashBlock (hd ?old_chain)"
      unfolding create_block_def Let_def using assms(6)
      by (auto split: list.split)   
    ultimately show ?thesis
      using valid_chain_extension[OF `valid_chain ?old_chain` _ _ `valid_block ?b`] 
      by simp
  qed
  show ?thesis
    using `party_bake sl p ls = honest_bake sl ls` 
          `honest_bake sl ls = ([BlockMsg ?b], ?ls')`
          In_Tree Depth `valid_chain (?b # ?old_chain)`
    by (auto simp: Let_def)
qed



lemma deliver_mixed_preserves_some:
  assumes "state_map s p = Some ls"
  shows "\<exists>ls'. state_map (deliver_once_mixed s) p = Some ls'"
proof -
  let ?update_func = "\<lambda>acc (m,q). case acc q of None \<Rightarrow> acc | Some l \<Rightarrow> update_state_map acc q (party_rcv (clock s) q [m] l)"
  let ?msg_list = "extract_ready (dec_delays (msg_buffer s))"  
  have SM_Def: "state_map (deliver_once_mixed s) = foldl ?update_func (state_map s) ?msg_list"
    unfolding deliver_once_mixed_def Let_def by simp
  have Step_Preserve: "\<And>(acc :: party \<Rightarrow> local_state option) (x :: message \<times> party). acc p \<noteq> None \<Longrightarrow> (?update_func acc x) p \<noteq> None"
  proof -
    fix acc :: "party \<Rightarrow> local_state option"
    fix x :: "message \<times> party"
    assume "acc p \<noteq> None"
    obtain m q where "x = (m,q)" by force
    show "(?update_func acc x) p \<noteq> None"
      using `acc p \<noteq> None` `x=(m,q)`
      unfolding update_state_map_def 
      by (auto split: option.split)
  qed
  have Fold_Preserve: "\<And>(xs :: (message \<times> party) list) (acc :: party \<Rightarrow> local_state option). acc p \<noteq> None \<Longrightarrow> (foldl ?update_func acc xs) p \<noteq> None"
  proof -
    fix xs :: "(message \<times> party) list"
    fix acc :: "party \<Rightarrow> local_state option"
    assume "acc p \<noteq> None"
    thus "(foldl ?update_func acc xs) p \<noteq> None"
    proof (induct xs arbitrary: acc)
      case Nil then show ?case by simp
    next
      case (Cons x xs)
      have Next_Has_P: "(?update_func acc x) p \<noteq> None"
        using Cons.prems Step_Preserve by simp      
      have IH: "(foldl ?update_func (?update_func acc x) xs) p \<noteq> None"
        using Cons.hyps[of "?update_func acc x"] Next_Has_P by simp       
      then show ?case by simp
    qed
  qed  
  show ?thesis 
  proof -
    have "state_map (deliver_once_mixed s) p \<noteq> None"
      using Fold_Preserve[where xs="?msg_list" and acc="state_map s"] assms SM_Def by simp
    then show ?thesis by auto
  qed
qed




lemma successful_slot_growth_step:
  assumes Step: "round_step N N'"
  assumes Sync: "MaxDelay = 0"
  assumes Succ: "is_successful_slot (clock N)"
  assumes Buffer_Cover_Pre: "\<forall>p \<in> set (honest_parties N). 
    allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree (the (state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)))"
  assumes Local_Tree_Valid_Pre: "\<forall>p \<in> set (honest_parties N). 
    \<exists>bs. local_tree (the (state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)) = build_tree bs"
  assumes BestChain_Not_Nil: "bestChain (clock N) (honest_tree N) \<noteq> []"
  assumes ID_Invariant: "\<forall>p ls. state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p = Some ls \<longrightarrow> id_ls ls = p"
  assumes Time_Invariant: "\<forall>p ls. state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p = Some ls \<longrightarrow> 
                           (bestChain (clock N) (local_tree ls) \<noteq> [] \<longrightarrow> slot_b (hd (bestChain (clock N) (local_tree ls))) < clock N)"
  assumes Exec_Invariant: "set (exec_order N) = set InitParties"
  assumes State_Update_Correct: "\<forall>p \<in> set (exec_order N). 
    state_map N' p = Some (bake_logic (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)"
  assumes Honest_Alive: "\<forall>p \<in> set (honest_parties N). state_map N p \<noteq> None"
  shows "head_depth (bestChain (clock N') (honest_tree N')) \<ge> 
         head_depth (bestChain (clock N) (honest_tree N)) + 1"
proof -
  obtain p where P_Win: "Winner p (clock N)" and P_Honest: "Honest p"
    using Succ unfolding is_successful_slot_def by auto    
  have P_In_Exec: "p \<in> set (exec_order N)" 
    using P_Honest Honest_In_Init Exec_Invariant by auto
  let ?gs_delivered = "deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)"
  obtain ls_pre where LS_Pre: "state_map ?gs_delivered p = Some ls_pre"
  proof -
    have "p \<in> set (honest_parties N)" 
      using P_Honest P_In_Exec unfolding honest_parties_def by simp
    then have "state_map N p \<noteq> None" 
      using Honest_Alive by simp      
    then have "state_map (N\<lparr>prog := Delivered\<rparr>) p \<noteq> None" by simp
    then obtain ls_temp where Temp: "state_map (N\<lparr>prog := Delivered\<rparr>) p = Some ls_temp" by auto   
    have "\<exists>ls'. state_map ?gs_delivered p = Some ls'"
      using deliver_mixed_preserves_some[OF Temp] .
    then show ?thesis using that by auto
  qed
  let ?depth_global = "head_depth (bestChain (clock N) (honest_tree N))"
  let ?depth_pre = "head_depth (bestChain (clock N) (local_tree ls_pre))"
  have View_Sync: "?depth_pre \<ge> ?depth_global"
  proof -
    have "p \<in> set (honest_parties N)" 
      using P_Honest P_In_Exec unfolding honest_parties_def by simp      
    have "allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree ls_pre)"
    proof -
      have "the (state_map ?gs_delivered p) = ls_pre" using LS_Pre by simp
      then have "allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree (the (state_map ?gs_delivered p)))"
        using Buffer_Cover_Pre `p \<in> set (honest_parties N)` by blast
      then show ?thesis using `the (state_map ?gs_delivered p) = ls_pre` by simp
    qed      
    have "\<exists>bs. local_tree ls_pre = build_tree bs"
    proof -
      have "the (state_map ?gs_delivered p) = ls_pre" using LS_Pre by simp
      then have "\<exists>bs. local_tree (the (state_map ?gs_delivered p)) = build_tree bs"
        using Local_Tree_Valid_Pre `p \<in> set (honest_parties N)` by blast
      then show ?thesis using `the (state_map ?gs_delivered p) = ls_pre` by simp
    qed   
    have Subset_Rel: "honest_tree N \<subseteq>\<^sub>t local_tree ls_pre"
      unfolding tree_subset_def using `allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree ls_pre)` .      
    show ?thesis
      apply (rule bestChain_monotonic_general[OF Subset_Rel])
      apply (simp)
      apply (rule BestChain_Not_Nil)
      apply (rule `\<exists>bs. local_tree ls_pre = build_tree bs`)
      done
  qed
  let ?ls_post = "bake_logic ?gs_delivered p"
  let ?depth_post = "head_depth (bestChain (clock N) (local_tree ?ls_post))"
  have Local_Growth: "?depth_post \<ge> ?depth_pre + 1"
  proof -
    have "id_ls ls_pre = p" using ID_Invariant LS_Pre by auto
    then have Win_ID: "Winner (id_ls ls_pre) (clock N)" using P_Win by simp
    have BC_Not_Nil: "bestChain (clock N) (local_tree ls_pre) \<noteq> []"
    proof -
      have "allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree ls_pre)"
      proof -
        have "p \<in> set (honest_parties N)" 
          using P_Honest P_In_Exec unfolding honest_parties_def by simp
        have "the (state_map ?gs_delivered p) = ls_pre" using LS_Pre by simp
        then have "allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree (the (state_map ?gs_delivered p)))"
          using Buffer_Cover_Pre `p \<in> set (honest_parties N)` by blast
        then show ?thesis using `the (state_map ?gs_delivered p) = ls_pre` by simp
      qed
      have "set (bestChain (clock N) (honest_tree N)) \<subseteq> allBlocks (honest_tree N)"
        using bestChain_in_tree[OF BestChain_Not_Nil] unfolding allBlocks_def by auto
      then have "set (bestChain (clock N) (honest_tree N)) \<subseteq> allBlocks (local_tree ls_pre)"
        using `allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree ls_pre)` by auto      
      obtain bs where Local_Constructed: "local_tree ls_pre = build_tree bs"
      proof -
        have "p \<in> set (honest_parties N)" 
          using P_Honest P_In_Exec unfolding honest_parties_def by simp
        have "the (state_map ?gs_delivered p) = ls_pre" using LS_Pre by simp
        then have "\<exists>bs. local_tree (the (state_map ?gs_delivered p)) = build_tree bs"
          using Local_Tree_Valid_Pre `p \<in> set (honest_parties N)` by blast
        then show ?thesis using LS_Pre that by auto
      qed
      have Chain_In_Local: "bestChain (clock N) (honest_tree N) \<in> set (block_tree (local_tree ls_pre))"
      proof -
        have Target: "bestChain (clock N) (honest_tree N) \<in> set (block_tree (build_tree bs))"
          apply (rule build_tree_path_completeness)
          apply (rule bestChain_valid[OF BestChain_Not_Nil])
          apply (rule `set (bestChain (clock N) (honest_tree N)) \<subseteq> allBlocks (local_tree ls_pre)`[unfolded Local_Constructed])
          done
        then show ?thesis using Local_Constructed by simp
      qed      
      have Time_Constr: "\<forall>b \<in> set (bestChain (clock N) (honest_tree N)). slot_b b \<le> clock N"
      proof -
        let ?candidates = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> clock N)) (block_tree (honest_tree N))"
        have Def: "bestChain (clock N) (honest_tree N) = longest_chain ?candidates"
          unfolding bestChain_def by simp
        have "?candidates \<noteq> []"
        proof (rule ccontr)
          assume "\<not> ?candidates \<noteq> []"
          then have "?candidates = []" by simp
          then have "longest_chain ?candidates = []" by simp
          then have "bestChain (clock N) (honest_tree N) = []" using Def by simp
          then show False using BestChain_Not_Nil by simp
        qed
        have "longest_chain ?candidates \<in> set ?candidates" 
          using longest_chain_in_set[OF `?candidates \<noteq> []`] .
        then have "bestChain (clock N) (honest_tree N) \<in> set ?candidates"
          unfolding Def .
        then show ?thesis by simp
      qed     
      let ?candidates = "filter (\<lambda>c. valid_chain c \<and> (\<forall>b\<in>set c. slot_b b \<le> clock N)) (block_tree (local_tree ls_pre))"     
      have "?candidates \<noteq> []"
      proof -
        let ?c = "bestChain (clock N) (honest_tree N)"
        have "?c \<in> set (block_tree (local_tree ls_pre))" using Chain_In_Local .
        have "valid_chain ?c" using bestChain_valid[OF BestChain_Not_Nil] .
        have "\<forall>b\<in>set ?c. slot_b b \<le> clock N" using Time_Constr .       
        have "?c \<in> set ?candidates"
          using `valid_chain ?c` `\<forall>b\<in>set ?c. slot_b b \<le> clock N` `?c \<in> set (block_tree (local_tree ls_pre))`
          by simp
        then show ?thesis using empty_iff by force
      qed      
      have Global_Len_Pos: "length (bestChain (clock N) (honest_tree N)) > 0" 
        using BestChain_Not_Nil by simp        
      have "bestChain (clock N) (honest_tree N) \<in> set ?candidates"
        using Chain_In_Local bestChain_valid[OF BestChain_Not_Nil] Time_Constr by simp     
      have "length (longest_chain ?candidates) >= length (bestChain (clock N) (honest_tree N))"
        using longest_chain_is_max[OF `bestChain (clock N) (honest_tree N) \<in> set ?candidates`] .        
      then have "length (longest_chain ?candidates) > 0" using Global_Len_Pos by arith
      then show ?thesis unfolding bestChain_def by auto
    qed      
    have Time_Mono: "slot_b (hd (bestChain (clock N) (local_tree ls_pre))) < clock N"
      using Time_Invariant LS_Pre BC_Not_Nil by simp
    have PB_Eq: "party_bake (clock N) p ls_pre = honest_bake (clock N) ls_pre"
      using P_Honest unfolding party_bake_def by simp
    obtain msgs ls_new where Bake_Res: "honest_bake (clock N) ls_pre = (msgs, ls_new)" 
      by force      
    have "msgs \<noteq> []" 
    proof -
      have "Winner (id_ls ls_pre) (clock N)" using Win_ID .
      let ?b = "create_block ls_pre (clock N) (Tx_select (clock N) (id_ls ls_pre))"     
      have "honest_bake (clock N) ls_pre = ([BlockMsg ?b], extend_local_tree ls_pre ?b)"
        unfolding honest_bake_def Let_def using `Winner (id_ls ls_pre) (clock N)` by simp      
      then have "(msgs, ls_new) = ([BlockMsg ?b], extend_local_tree ls_pre ?b)"
        using Bake_Res by simp       
      then show ?thesis by simp
    qed
    have "head_depth (bestChain (clock N) (local_tree ls_new)) \<ge> ?depth_pre + 1"
      using honest_bake_increases_depth_atom[OF Win_ID Bake_Res `msgs \<noteq> []` BC_Not_Nil Time_Mono] .    
    have "?ls_post = ls_new"
    proof -
      have "clock ?gs_delivered = clock N"
        unfolding deliver_once_mixed_def Let_def by simp
      then show ?thesis
        unfolding bake_logic_def using LS_Pre Bake_Res PB_Eq by simp
    qed    
    then show ?thesis using `head_depth (bestChain (clock N) (local_tree ls_new)) \<ge> ?depth_pre + 1` by simp
  qed
  have Global_Inclusion: "local_tree ?ls_post \<subseteq>\<^sub>t honest_tree N'" 
  proof -
    have "state_map N' p = Some ?ls_post" 
      using State_Update_Correct P_In_Exec by simp
    have "exec_order N' = exec_order N"
    proof -
      obtain s1 s2 s3 where Steps: 
          "step N s1" "step s1 s2" "step s2 s3" "step s3 N'"
          using Step unfolding round_step.simps by blast
      have "exec_order N = exec_order s1" using step_preserves_exec_order[OF Steps(1)] by simp
      also have "... = exec_order s2" using step_preserves_exec_order[OF Steps(2)] by simp
      also have "... = exec_order s3" using step_preserves_exec_order[OF Steps(3)] by simp
      also have "... = exec_order N'" using step_preserves_exec_order[OF Steps(4)] by simp
      finally show ?thesis by simp
    qed    
    then have "p \<in> set (exec_order N')" using P_In_Exec by simp
    show ?thesis
      using honest_tree_covers_local[OF P_Honest `state_map N' p = Some ?ls_post`] 
            `p \<in> set (exec_order N')` 
      unfolding tree_subset_def by simp
  qed
  have "head_depth (bestChain (clock N') (honest_tree N')) \<ge> ?depth_post"
  proof -
    have T_Mono: "clock N \<le> clock N'" using round_clock_inc[OF Step] by simp   
    have Post_Not_Nil: "bestChain (clock N) (local_tree ?ls_post) \<noteq> []"
    proof -
      have "head_depth (bestChain (clock N) (local_tree ?ls_post)) \<ge> 1"
        using Local_Growth by arith
      then show ?thesis 
        unfolding head_depth_def by (auto split: list.split)
    qed
    have Constructed: "\<exists>bs. honest_tree N' = build_tree bs"
      unfolding honest_tree_def by auto
    show ?thesis
      apply (rule bestChain_monotonic_general[OF _ T_Mono Post_Not_Nil Constructed])
      apply (rule Global_Inclusion)
      done
  qed
  show ?thesis
    using `head_depth (bestChain (clock N') (honest_tree N')) \<ge> ?depth_post`
          Local_Growth
          View_Sync
    by simp
qed




definition ValidState :: "global_state \<Rightarrow> bool" where
  "ValidState N \<equiv> 
    (MaxDelay = 0) \<and> 
    (\<forall>p \<in> set (honest_parties N). 
      allBlocks (honest_tree N) \<subseteq> allBlocks (local_tree (the (state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)))) \<and>
    (\<forall>p \<in> set (honest_parties N). 
      \<exists>bs. local_tree (the (state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)) = build_tree bs) \<and>
    (bestChain (clock N) (honest_tree N) \<noteq> []) \<and>
    (\<forall>p ls. state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p = Some ls \<longrightarrow> id_ls ls = p) \<and>
    (\<forall>p ls. state_map (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p = Some ls \<longrightarrow> 
       (bestChain (clock N) (local_tree ls) \<noteq> [] \<longrightarrow> slot_b (hd (bestChain (clock N) (local_tree ls))) < clock N)) \<and>
    (set (exec_order N) = set InitParties) \<and>
    (\<forall>p \<in> set (exec_order N). \<forall>N'. round_step N N' \<longrightarrow>
      state_map N' p = Some (bake_logic (deliver_once_mixed (N\<lparr>prog := Delivered\<rparr>)) p)) \<and>
    (\<forall>p \<in> set (honest_parties N). state_map N p \<noteq> None)"



lemma count_slots_split:
  assumes "t > 0"
  shows "count_successful_slots sl (sl + t) = 
         (if is_successful_slot sl then 1 else 0) + count_successful_slots (sl + 1) (sl + t)"
proof -
  let ?S = "{x. sl \<le> x \<and> x < sl + t \<and> is_successful_slot x}"
  let ?S_rest = "{x. sl + 1 \<le> x \<and> x < sl + t \<and> is_successful_slot x}"
  let ?sl_set = "if is_successful_slot sl then {sl} else {}"  
  have Split: "?S = ?sl_set \<union> ?S_rest"
  proof
    show "?S \<subseteq> ?sl_set \<union> ?S_rest"
    proof
      fix x assume "x \<in> ?S"
      then have "sl \<le> x" "x < sl + t" "is_successful_slot x" by auto
      show "x \<in> ?sl_set \<union> ?S_rest"
      proof (cases "x = sl")
        case True then show ?thesis using `is_successful_slot x` by auto
      next
        case False
        then have "sl < x" using `sl \<le> x` by auto
        then have "sl + 1 \<le> x" by arith
        then show ?thesis using `x < sl + t` `is_successful_slot x` by auto
      qed
    qed
  next
    show "?sl_set \<union> ?S_rest \<subseteq> ?S"
      using assms by auto
  qed    
  have Disjoint: "?sl_set \<inter> ?S_rest = {}" by auto 
  have Finite: "finite ?S" "finite ?sl_set" "finite ?S_rest"
  proof -
    have Bound: "?S \<subseteq> {sl..<sl+t}" by auto
    have Bound_Rest: "?S_rest \<subseteq> {sl+1..<sl+t}" by auto    
    show "finite ?S" using Bound finite_atLeastLessThan finite_subset by auto
    show "finite ?S_rest" using Bound_Rest finite_atLeastLessThan finite_subset by auto
    show "finite ?sl_set" by auto
  qed    
  have "card ?S = card ?sl_set + card ?S_rest"
    using card_Un_disjoint[OF Finite(2) Finite(3) Disjoint] Split by simp    
  also have "card ?sl_set = (if is_successful_slot sl then 1 else 0)"
    by auto    
  finally show ?thesis
    unfolding count_successful_slots_def by simp
qed



lemma round_star_decompose:
  assumes "round_star N N'"
  assumes "clock N < clock N'"
  shows "\<exists>N_next. round_step N N_next \<and> round_star N_next N'"
proof -
  from assms(1) show ?thesis
  proof (rule converse_rtranclpE)
    fix N_next
    assume "N = N'" 
    then have "clock N = clock N'" by simp
    then show ?thesis using assms(2) by simp 
  next
    fix N_next
    assume Step: "round_step N N_next" and Rest: "round_star N_next N'"
    then show ?thesis by blast
  qed
qed



lemma step_star_transitive:
  assumes "x \<Longrightarrow>* y" and "y \<Longrightarrow>* z"
  shows "x \<Longrightarrow>* z"
using assms
proof (induct x y rule: step_star.induct)
  case (refl s)
  then show ?case by simp
next
  case (trans s s' y)
  have "s' \<Longrightarrow>* z"
   apply (rule trans.hyps(3))
    apply (rule trans.prems)
    done
  show ?case
    apply (rule step_star.trans)
    apply (rule trans.hyps(1)) 
    apply (rule `s' \<Longrightarrow>* z`)   
    done
qed



lemma step_star_trans_subset:
  assumes Path: "N \<Longrightarrow>* N_next" "N_next \<Longrightarrow>* N'"
  assumes Invariant: "\<forall>s. ((N \<Longrightarrow>* s) \<and> (s \<Longrightarrow>* N')) \<longrightarrow> P s"
  shows "\<forall>s. ((N_next \<Longrightarrow>* s) \<and> (s \<Longrightarrow>* N')) \<longrightarrow> P s"
proof (rule allI, rule impI)
  fix s
  assume SubPath: "(N_next \<Longrightarrow>* s) \<and> (s \<Longrightarrow>* N')"  
  have "N \<Longrightarrow>* s"
    using Path(1) SubPath step_star_transitive by blast    
  have "s \<Longrightarrow>* N'" using SubPath by simp  
  show "P s"
    using Invariant `N \<Longrightarrow>* s` `s \<Longrightarrow>* N'` by blast
qed



lemma ValidState_implies_Gen_in_Tree:
  assumes "ValidState s"
  shows "GenesisBlock \<in> allBlocks (honest_tree s)"
proof -
  have "bestChain (clock s) (honest_tree s) \<noteq> []"
    using assms unfolding ValidState_def by simp
  then have "set (bestChain (clock s) (honest_tree s)) \<subseteq> allBlocks (honest_tree s)"
    using bestChain_in_tree unfolding allBlocks_def by auto
  moreover have "GenesisBlock \<in> set (bestChain (clock s) (honest_tree s))"
    using valid_chain_last_genesis[OF bestChain_valid[OF `bestChain (clock s) (honest_tree s) \<noteq> []`]] 
    by (metis last_in_set `bestChain (clock s) (honest_tree s) \<noteq> []`)
  ultimately show ?thesis by auto
qed



lemma round_star_time_mono:
  assumes "round_star s s'"
  shows "clock s \<le> clock s'"
using assms
proof (induct rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step y z)
  have "clock y \<le> clock z" using round_step_time_inc[OF step(2)] by simp
  then show ?case using step(3) by arith
qed



lemma round_implies_step_star:
  assumes "round_step N N'"
  shows "N \<Longrightarrow>* N'"
proof -
  obtain s1 s2 s3 where 
    "step N s1" "step s1 s2" "step s2 s3" "step s3 N'"
    using assms unfolding round_step.simps by blast
  then show ?thesis
    by (metis step_star.refl step_star.trans)
qed


lemma round_star_implies_step_star:
  assumes "round_star s s'"
  shows "s \<Longrightarrow>* s'"
using assms
proof (induct rule: rtranclp_induct)
  case base then show ?case by (rule step_star.refl)
next
  case (step y z)
  have "y \<Longrightarrow>* z" using round_implies_step_star[OF step(2)] .
  
  show ?case
    apply (rule step_star_transitive)
    apply (rule step(3))
    apply (rule `y \<Longrightarrow>* z`)
    done
qed



lemma round_star_decompose_strict:
  assumes "round_star N N'"
  assumes "N \<noteq> N'"
  shows "\<exists>N_next. round_step N N_next \<and> round_star N_next N'"
using assms(1)
proof (cases rule: converse_rtranclpE)
  case base
  then have "N = N'" .
  then show ?thesis using assms(2) by simp 
next
  case (step N_next) 
  then show ?thesis by blast
qed


(*chain_growth_proof*)


theorem generic_chain_growth:
  fixes N N' :: global_state and t :: nat
  assumes Rounds: "round_star N N'"
  assumes Time: "clock N' = clock N + t"
  assumes Invariants: "\<forall>s. ((N \<Longrightarrow>* s) \<and> (s \<Longrightarrow>* N')) \<longrightarrow> ValidState s" 
  shows "head_depth (bestChain (clock N') (honest_tree N')) \<ge> 
         head_depth (bestChain (clock N) (honest_tree N)) + 
         count_successful_slots (clock N) (clock N')"
using Rounds Time Invariants
proof (induct t arbitrary: N N')
  case 0
  then have "clock N' = clock N" by simp
  then have "count_successful_slots (clock N) (clock N') = 0"
    unfolding count_successful_slots_def by simp 
  have "N = N'"
  proof (rule ccontr)
    assume "N \<noteq> N'"
    then obtain N_next where Step: "round_step N N_next" and Rest: "round_star N_next N'"
      using "0" round_star_decompose_strict by metis      
    have "clock N_next = clock N + 1"
      using round_step_time_inc[OF Step] .      
    have "clock N_next \<le> clock N'"
      using round_star_time_mono[OF Rest] .      
    have "clock N < clock N'"
      using `clock N_next = clock N + 1` `clock N_next \<le> clock N'` by arith      
    then show False using `clock N' = clock N` by simp
  qed  
  then show ?case 
    using `count_successful_slots (clock N) (clock N') = 0` by simp
next
  case (Suc t')
  have "clock N < clock N'" using Suc.prems(2) by simp
  then have "N \<noteq> N'" by auto  
  obtain N_next where Step1: "round_step N N_next" 
                  and Rest: "round_star N_next N'"
    using Suc.prems(1) `N \<noteq> N'` round_star_decompose_strict by metis    
  have Clock_Next: "clock N_next = clock N + 1"
    using round_step_time_inc[OF Step1] .
  have Time_Rest: "clock N' = clock N_next + t'"
    using Suc.prems(2) Clock_Next by simp
  have Step_Star_1: "N \<Longrightarrow>* N_next" using round_implies_step_star[OF Step1] .  
  have Step_Star_Rest: "N_next \<Longrightarrow>* N'" 
    using round_star_implies_step_star[OF Rest] . 
  have Invariants_Rest: "\<forall>s. ((N_next \<Longrightarrow>* s) \<and> (s \<Longrightarrow>* N')) \<longrightarrow> ValidState s"
    using step_star_trans_subset[OF Step_Star_1 Step_Star_Rest Suc.prems(3)] .
  have IH: "head_depth (bestChain (clock N') (honest_tree N')) \<ge> 
            head_depth (bestChain (clock N_next) (honest_tree N_next)) + 
            count_successful_slots (clock N_next) (clock N')"
    using Suc.hyps[OF Rest Time_Rest Invariants_Rest] .
  have Valid_N: "ValidState N" 
  proof -
    have "N \<Longrightarrow>* N" by (rule step_star.refl)
    have "N \<Longrightarrow>* N'" using round_star_implies_step_star[OF Suc.prems(1)] .
    show ?thesis 
      using Suc.prems(3) `N \<Longrightarrow>* N` `N \<Longrightarrow>* N'` by blast
  qed
  have Sync_Condition: "MaxDelay = 0"
    using Valid_N unfolding ValidState_def by simp
  have Step_Growth: "head_depth (bestChain (clock N_next) (honest_tree N_next)) \<ge> 
                     head_depth (bestChain (clock N) (honest_tree N)) + 
                     (if is_successful_slot (clock N) then 1 else 0)"
  proof (cases "is_successful_slot (clock N)")
    case True
    have "head_depth (bestChain (clock N_next) (honest_tree N_next)) \<ge> 
          head_depth (bestChain (clock N) (honest_tree N)) + 1"
      using successful_slot_growth_step[OF Step1 Sync_Condition True] Valid_N Step1
      unfolding ValidState_def by blast
    then show ?thesis using True by simp
  next
    case False
    have "ValidState N_next" 
      using Invariants_Rest by (metis step_star.refl Step_Star_Rest)     
    have Gen_Inv: "GenesisBlock \<in> allBlocks (honest_tree N_next)"
      using ValidState_implies_Gen_in_Tree[OF `ValidState N_next`] .      
    have "head_depth (bestChain (clock N_next) (honest_tree N_next)) \<ge> 
          head_depth (bestChain (clock N) (honest_tree N))"
      using honest_tree_depth_mono[OF Step1 Gen_Inv] .
    then show ?thesis using False by simp
  qed
  have Count_Eq: "count_successful_slots (clock N) (clock N') = 
                  (if is_successful_slot (clock N) then 1 else 0) + 
                  count_successful_slots (clock N_next) (clock N')"
    using count_slots_split[of "Suc t'" "clock N"] Suc.prems(2) Clock_Next 
    by simp
  show ?case 
    using IH Step_Growth Count_Eq by linarith
qed








(*commom prefix proof part*)


definition chains_agree_at_slot :: "chain \<Rightarrow> chain \<Rightarrow> slot \<Rightarrow> bool" where
  "chains_agree_at_slot c1 c2 sl \<equiv> 
    (\<forall>b1 \<in> set c1. \<forall>b2 \<in> set c2. slot_b b1 = sl \<and> slot_b b2 = sl \<longrightarrow> b1 = b2)"




lemma chain_linked_suffix:
  assumes "chain_linked c"
  shows "chain_linked (dropWhile P c)"
using assms
proof (induct c)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "P x")
    case True
    then show ?thesis using Cons.hyps Cons.prems by (cases xs) auto
  next
    case False
    then show ?thesis using Cons.prems by simp
  qed
qed



lemma depth_sequential_suffix:
  assumes "depth_sequential c"
  shows "depth_sequential (dropWhile P c)"
using assms
proof (induct c)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "P x")
    case True
    then show ?thesis using Cons.hyps Cons.prems by (cases xs) auto
  next
    case False
    then show ?thesis using Cons.prems by simp
  qed
qed



lemma linked_chains_unique:
  assumes "chain_linked c1" "chain_linked c2"
  assumes "depth_sequential c1" "depth_sequential c2"
  assumes "hd c1 = hd c2"
  assumes "c1 \<noteq> []" "c2 \<noteq> []"
  shows "c1 = c2"
using assms
proof (induct c1 arbitrary: c2)
  case Nil 
  then show ?case by simp 
next
  case (Cons x xs)
  have "c2 \<noteq> []" using Cons.prems by auto
  have "hd (x # xs) = hd c2" using Cons.prems by auto
  have Linked_C1: "chain_linked (x # xs)" using Cons.prems by auto
  have Linked_C2: "chain_linked c2" using Cons.prems by auto
  have Seq_C1: "depth_sequential (x # xs)" using Cons.prems by auto
  have Seq_C2: "depth_sequential c2" using Cons.prems by auto  
  obtain y ys where C2_Def: "c2 = y # ys"
    using `c2 \<noteq> []` by (cases c2) auto    
  have "x = y" using `hd (x # xs) = hd c2` C2_Def by simp 
  show ?case
  proof (cases "xs = []")
    case True
    have "depth x = 0" using Seq_C1 True by simp
    have "ys = []"
    proof -
      { assume "ys \<noteq> []"
        have "depth y = depth (hd ys) + 1" 
          using Seq_C2 C2_Def `ys \<noteq> []` by (cases ys) auto
        then have "depth y > 0" by simp
        hence False using `depth x = 0` `x = y` by simp
      }
      then show ?thesis by blast
    qed
    then show ?thesis using C2_Def `x = y` True by simp
  next
    case False
    have "ys \<noteq> []"
    proof -
      { assume "ys = []"
        have "depth y = 0" using Seq_C2 C2_Def `ys = []` by simp
        moreover have "depth x > 0" 
          using Seq_C1 False by (cases xs) auto
        ultimately have False using `x = y` by simp
      }
      then show ?thesis by blast
    qed
    have IH_Linked1: "chain_linked xs" using Linked_C1 False by (cases xs) auto
    have IH_Linked2: "chain_linked ys" using Linked_C2 C2_Def `ys \<noteq> []` by (cases ys) auto
    have IH_Seq1: "depth_sequential xs" using Seq_C1 False by (cases xs) auto
    have IH_Seq2: "depth_sequential ys" using Seq_C2 C2_Def `ys \<noteq> []` by (cases ys) auto
    have "pred x = HashBlock (hd xs)" using Linked_C1 False by (cases xs) auto
    have "pred y = HashBlock (hd ys)" using Linked_C2 C2_Def `ys \<noteq> []` by (cases ys) auto    
    have "hd xs = hd ys"
      using hash_injective[rule_format] `pred x = HashBlock (hd xs)` `pred y = HashBlock (hd ys)` `x = y`
      by simp
    have "xs = ys"
      apply (rule Cons.hyps)
      apply (rule IH_Linked1)
      apply (rule IH_Linked2)
      apply (rule IH_Seq1)
      apply (rule IH_Seq2)
      apply (rule `hd xs = hd ys`)
      apply (rule False)
      apply (rule `ys \<noteq> []`)
      done      
    then show ?thesis using C2_Def `x = y` by simp
  qed
qed



lemma valid_chain_unique_history:
  assumes Valid: "valid_chain c1" "valid_chain c2"
  assumes Linked: "chain_linked c1" "chain_linked c2"
  assumes In1: "b \<in> set c1" 
  assumes In2: "b \<in> set c2"
  shows "dropWhile (\<lambda>x. x \<noteq> b) c1 = dropWhile (\<lambda>x. x \<noteq> b) c2"
proof -
  let ?s1 = "dropWhile (\<lambda>x. x \<noteq> b) c1"
  let ?s2 = "dropWhile (\<lambda>x. x \<noteq> b) c2"
  have NotNil1: "?s1 \<noteq> []" 
    using In1 unfolding dropWhile_eq_Nil_conv by auto   
  have NotNil2: "?s2 \<noteq> []" 
    using In2 unfolding dropWhile_eq_Nil_conv by auto
  have Hd1: "hd ?s1 = b" 
    using hd_dropWhile[OF NotNil1] by simp    
  have Hd2: "hd ?s2 = b" 
    using hd_dropWhile[OF NotNil2] by simp
  have L1: "chain_linked ?s1" 
    using chain_linked_suffix[OF Linked(1)] .
  have L2: "chain_linked ?s2"
    using chain_linked_suffix[OF Linked(2)] .
  have D1: "depth_sequential ?s1"
    using depth_sequential_suffix valid_chain_depth_sequential[OF Valid(1)] .
  have D2: "depth_sequential ?s2"
    using depth_sequential_suffix valid_chain_depth_sequential[OF Valid(2)] .
  show ?thesis
    apply (rule linked_chains_unique)
    using L1 L2 D1 D2 Hd1 Hd2 NotNil1 NotNil2 by simp_all
qed



lemma bestChain_is_linked: 
  assumes "bestChain sl t \<noteq> []"
  shows "chain_linked (bestChain sl t)"
proof -
  have "valid_chain (bestChain sl t)"
    using bestChain_valid[OF assms] .
  then show ?thesis
    unfolding valid_chain_def by simp
qed


(*fore common_prefix*)
theorem generic_common_prefix_sync:
  fixes N :: global_state and sl :: slot
  assumes Valid: "ValidState N"
  assumes Lucky: "is_lucky_slot sl"
  shows "\<forall>p1 \<in> set (honest_parties N). \<forall>p2 \<in> set (honest_parties N).
         chains_agree_at_slot (bestChain (clock N) (local_tree_of p1 N)) 
                              (bestChain (clock N) (local_tree_of p2 N)) sl"
proof (intro ballI)
  fix p1 p2
  assume P1_Honest: "p1 \<in> set (honest_parties N)"
  assume P2_Honest: "p2 \<in> set (honest_parties N)"  
  define c1 where "c1 = bestChain (clock N) (local_tree_of p1 N)"
  define c2 where "c2 = bestChain (clock N) (local_tree_of p2 N)"
  show "chains_agree_at_slot c1 c2 sl"
    unfolding chains_agree_at_slot_def
  proof (intro ballI impI)
    fix b1 b2
    assume B1_In: "b1 \<in> set c1"
    assume B2_In: "b2 \<in> set c2"
    assume Slots_Cond: "slot_b b1 = sl \<and> slot_b b2 = sl"
    have Slot_B1: "slot_b b1 = sl" using Slots_Cond by simp
    have Slot_B2: "slot_b b2 = sl" using Slots_Cond by simp
    have "valid_chain c1" 
    proof (cases "c1 = []")
      case True then show ?thesis using B1_In by simp 
    next
      case False then show ?thesis unfolding c1_def using bestChain_valid by simp
    qed      
    have Valid_B1: "valid_block b1"
      using B1_In `valid_chain c1` unfolding valid_chain_def by auto      
    have "valid_chain c2" 
    proof (cases "c2 = []")
      case True then show ?thesis using B2_In by simp 
    next
      case False then show ?thesis unfolding c2_def using bestChain_valid by simp
    qed      
    have Valid_B2: "valid_block b2"
      using B2_In `valid_chain c2` unfolding valid_chain_def by auto
    have No_Corrupt: "\<forall>p. corrupt p \<longrightarrow> \<not>Winner p sl"
      using Lucky unfolding is_lucky_slot_def by simp
    have Win_B1: "Winner (bid b1) sl"
      using Valid_B1 Slot_B1 unfolding valid_block_def by simp
    have Honest_B1: "Honest (bid b1)"
      using Win_B1 No_Corrupt Honest_corrupt_complement by blast
    have Win_B2: "Winner (bid b2) sl"
      using Valid_B2 Slot_B2 unfolding valid_block_def by simp
    have Honest_B2: "Honest (bid b2)"
      using Win_B2 No_Corrupt Honest_corrupt_complement by blast
    have Same_Bid: "bid b1 = bid b2"
    proof -
      obtain p_lucky where "Honest p_lucky \<and> Winner p_lucky sl" 
                       and Unique: "\<forall>q. Honest q \<and> Winner q sl \<longrightarrow> q = p_lucky"
        using Lucky unfolding is_lucky_slot_def by auto
      then have "bid b1 = p_lucky" using Unique Honest_B1 Win_B1 by simp
      moreover have "bid b2 = p_lucky" using Unique Honest_B2 Win_B2 by simp
      ultimately show ?thesis by simp
    qed
    have Same_Slot: "slot_b b1 = slot_b b2" 
      using Slot_B1 Slot_B2 by simp
    show "b1 = b2"
      using Honest_No_Equivocation 
            Honest_B1 Honest_B2 Same_Bid Same_Slot
      by metis
  qed
qed




lemma slots_decr_append:
  assumes "slots_strict_decr (pre @ b # post)"
  shows "\<forall>x \<in> set pre. slot_b x > slot_b b"
using assms
proof (induct pre)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have Sub_Sorted: "slots_strict_decr (xs @ b # post)"
    using Cons.prems by (cases "xs @ b # post") auto
  have Tail_Gt: "\<forall>z \<in> set xs. slot_b z > slot_b b"
    using Cons.hyps[OF Sub_Sorted] .
  have Head_Gt: "slot_b x > slot_b b"
  proof (cases "xs = []")
    case True
    then show ?thesis using Cons.prems by simp
  next
    case False
    let ?next = "hd (xs @ b # post)"
    have "slot_b x > slot_b ?next" 
      using Cons.prems by (cases "xs @ b # post") auto
    have "?next = hd xs" using False by simp
    have "slot_b (hd xs) > slot_b b"
      using Tail_Gt False by auto
    show ?thesis 
      using `slot_b x > slot_b ?next` `?next = hd xs` `slot_b (hd xs) > slot_b b` 
      by simp
  qed 
  show ?case using Head_Gt Tail_Gt by simp
qed



lemma dropWhile_slot_equiv:
  assumes Valid: "valid_chain c"
  assumes In: "b \<in> set c" and Slot: "slot_b b = sl"
  shows "dropWhile (\<lambda>x. slot_b x > sl) c = dropWhile (\<lambda>x. x \<noteq> b) c"
proof -
  obtain pre post where C_Def: "c = pre @ b # post"
    using split_list[OF In] by blast
  have Sorted: "slots_strict_decr c" 
    using Valid unfolding valid_chain_def by simp
  have Pre_Props: "\<forall>x \<in> set pre. slot_b x > sl"
    using slots_decr_append[OF Sorted[unfolded C_Def]] Slot by simp
  have B_Not_In_Pre: "b \<notin> set pre"
  proof
    assume "b \<in> set pre"
    then have "slot_b b > sl" using Pre_Props by simp
    then show False using Slot by simp
  qed
  have LHS: "dropWhile (\<lambda>x. slot_b x > sl) c = b # post"
  proof -
    have "dropWhile (\<lambda>x. slot_b x > sl) pre = []"
      using Pre_Props by (induct pre) auto
    moreover have "\<not> (slot_b b > sl)" using Slot by simp
    ultimately show ?thesis unfolding C_Def by simp
  qed
  have RHS: "dropWhile (\<lambda>x. x \<noteq> b) c = b # post"
  proof -
    have "dropWhile (\<lambda>x. x \<noteq> b) pre = []"
      using B_Not_In_Pre by (induct pre) auto
    moreover have "\<not> (b \<noteq> b)" by simp
    ultimately show ?thesis unfolding C_Def by simp
  qed
  show ?thesis using LHS RHS by simp
qed



(* finally_Common Prefix  Property *)
theorem generic_common_prefix:
  fixes N :: global_state and sl :: slot
  assumes Valid: "ValidState N"
  assumes Lucky: "is_lucky_slot sl"
  assumes Long_Enough: "\<forall>p \<in> set (honest_parties N). \<exists>b \<in> set (bestChain (clock N) (local_tree_of p N)). slot_b b = sl"
  shows "\<forall>p1 \<in> set (honest_parties N). \<forall>p2 \<in> set (honest_parties N).
         let c1 = bestChain (clock N) (local_tree_of p1 N) in
         let c2 = bestChain (clock N) (local_tree_of p2 N) in
         dropWhile (\<lambda>b. slot_b b > sl) c1 = dropWhile (\<lambda>b. slot_b b > sl) c2"
proof (intro ballI)
  fix p1 p2
  assume P1: "p1 \<in> set (honest_parties N)"
  assume P2: "p2 \<in> set (honest_parties N)" 
  define c1 where "c1 = bestChain (clock N) (local_tree_of p1 N)"
  define c2 where "c2 = bestChain (clock N) (local_tree_of p2 N)"
  obtain b1 where B1_In: "b1 \<in> set c1" and Slot1: "slot_b b1 = sl" 
    using Long_Enough P1 unfolding c1_def by auto   
  obtain b2 where B2_In: "b2 \<in> set c2" and Slot2: "slot_b b2 = sl" 
    using Long_Enough P2 unfolding c2_def by auto
  have C1_Not_Nil: "c1 \<noteq> []" using B1_In by auto
  have C2_Not_Nil: "c2 \<noteq> []" using B2_In by auto
  have VC1: "valid_chain c1" 
    using bestChain_valid[OF C1_Not_Nil[unfolded c1_def]] unfolding c1_def .    
  have VC2: "valid_chain c2" 
    using bestChain_valid[OF C2_Not_Nil[unfolded c2_def]] unfolding c2_def .
  have Agree: "chains_agree_at_slot c1 c2 sl"
    using generic_common_prefix_sync[OF Valid Lucky] P1 P2 
    unfolding c1_def c2_def by simp 
  have "b1 = b2" 
    using Agree B1_In B2_In Slot1 Slot2 
    unfolding chains_agree_at_slot_def by blast
  have Linked1: "chain_linked c1" using VC1 unfolding valid_chain_def by simp
  have Linked2: "chain_linked c2" using VC2 unfolding valid_chain_def by simp  
  have B1_In_C2: "b1 \<in> set c2" using B2_In `b1 = b2` by simp
  have Hist_Eq: "dropWhile (\<lambda>x. x \<noteq> b1) c1 = dropWhile (\<lambda>x. x \<noteq> b1) c2"
    using valid_chain_unique_history[OF VC1 VC2 Linked1 Linked2 B1_In B1_In_C2] 
    by simp
  have Eq1: "dropWhile (\<lambda>x. slot_b x > sl) c1 = dropWhile (\<lambda>x. x \<noteq> b1) c1"
    using dropWhile_slot_equiv[OF VC1 B1_In Slot1] .    
  have Eq2: "dropWhile (\<lambda>x. slot_b x > sl) c2 = dropWhile (\<lambda>x. x \<noteq> b1) c2"
    using dropWhile_slot_equiv[OF VC2 B2_In Slot2] `b1 = b2` by simp
  show "let c1 = bestChain (clock N) (local_tree_of p1 N) in
        let c2 = bestChain (clock N) (local_tree_of p2 N) in
        dropWhile (\<lambda>b. slot_b b > sl) c1 = dropWhile (\<lambda>b. slot_b b > sl) c2"
    unfolding Let_def c1_def[symmetric] c2_def[symmetric]
    using Hist_Eq Eq1 Eq2 by simp
qed



end
end
