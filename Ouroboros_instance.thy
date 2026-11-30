theory Ouroboros_instance
  imports main_framework Complex_Main
begin

(* ========================================== *)
(* PART 1: Ouroboros Protocol Instantiation   *)
(* ========================================== *)


(* 1.0 Concrete Genesis Block *)
definition ConcreteGenesisBlock :: block where
  "ConcreteGenesisBlock = \<lparr> pred = 0, slot_b = 0, txs_b = (), bid = ''Genesis'', depth = 0 \<rparr>"


(* 1.1 Stake Distribution & VRF Primitives *)
consts vrf_output :: "party \<Rightarrow> slot \<Rightarrow> real"


definition ouroboros_parties :: "party list" where
   "ouroboros_parties = [''Alice'', ''Bob'', ''Charlie'', ''Adversary'']"


consts stake_map :: "party \<Rightarrow> real"


definition total_stake :: real where
  "total_stake = sum_list (map stake_map ouroboros_parties)"


definition relative_stake :: "party \<Rightarrow> real" where
  "relative_stake p = stake_map p / total_stake"


definition honest_set :: "party set" where
  "honest_set = {''Alice'', ''Bob'', ''Charlie''}"


definition is_ouroboros_honest :: "party \<Rightarrow> bool" where
  "is_ouroboros_honest p \<longleftrightarrow> p \<in> honest_set"


definition is_ouroboros_corrupt :: "party \<Rightarrow> bool" where
  "is_ouroboros_corrupt p \<longleftrightarrow> p \<notin> honest_set"


(* 1.2 Ouroboros Praos Logic *)
consts active_slot_coeff :: real


definition phi :: "real \<Rightarrow> real" where
  "phi sigma = 1 - (1 - active_slot_coeff) powr sigma"


definition ouroboros_winner :: "party \<Rightarrow> slot \<Rightarrow> bool" where
  "ouroboros_winner p sl \<longleftrightarrow> 
     (if p = ''Genesis'' \<and> sl = 0 then True 
      else vrf_output p sl < phi (relative_stake p))"


(* 1.3 Other Concrete Implementations *)
axiomatization concrete_hash :: "block \<Rightarrow> hash" where
  concrete_hash_inj: "inj concrete_hash"


definition ouroboros_build_tree :: "block list \<Rightarrow> blocktree" where
  "ouroboros_build_tree bs = 
    \<lparr> block_tree = [c. c \<leftarrow> subseqs (ConcreteGenesisBlock # bs), 
                    c \<noteq> [] \<and> last c = ConcreteGenesisBlock \<and> distinct c] \<rparr>"


definition ouroboros_tx_select :: "slot \<Rightarrow> party \<Rightarrow> txs" where
  "ouroboros_tx_select s p = ()"


definition Delta :: nat where "Delta = 5"


definition ouroboros_max_delay :: nat where "ouroboros_max_delay = Delta"


definition ouroboros_adv_inject :: "slot \<Rightarrow> global_state \<Rightarrow> (message * party) list" where
 "ouroboros_adv_inject s gs = []"


fun get_sender :: "message \<Rightarrow> party" where
  "get_sender (BlockMsg b) = bid b"


definition ouroboros_adv_reorder :: "(message * party * nat) list \<Rightarrow> (message * party * nat) list" where 
  "ouroboros_adv_reorder buf = 
    (let adv_msgs = filter (\<lambda>(m, _, _). is_ouroboros_corrupt (get_sender m)) buf;     
         honest_msgs = filter (\<lambda>(m, _, _). is_ouroboros_honest (get_sender m)) buf
     in adv_msgs @ honest_msgs)"


definition ouroboros_adv_delay :: "slot \<Rightarrow> message \<Rightarrow> party \<Rightarrow> nat" where 
  "ouroboros_adv_delay s m p = (if is_ouroboros_honest (get_sender m) then Delta else 0)"


(* ========================================== *)
(* PART 2: Connecting to Layer 1 (Interpretation) *)
(* ========================================== *)



lemma global_depth_sequential_max_head:
  assumes "Generic_Consensus_Protocols_Defs.depth_sequential c" 
  assumes "c \<noteq> []"
  assumes "x \<in> set c"
  shows "depth x \<le> depth (hd c)"
using assms
proof (induct c rule: Generic_Consensus_Protocols_Defs.depth_sequential.induct)
  case 1 then show ?case by simp
next
  case (2 b) then show ?case by simp
next
  case (3 b1 b2 bs)
  have Seq_Tail: "Generic_Consensus_Protocols_Defs.depth_sequential (b2 # bs)" 
    using 3(2) by (simp add: Generic_Consensus_Protocols_Defs.depth_sequential.simps)
  have Head_Rel: "depth b1 = depth b2 + 1"
    using 3(2) by (simp add: Generic_Consensus_Protocols_Defs.depth_sequential.simps)  
  show ?case
  proof (cases "x = b1")
    case True then show ?thesis by simp
  next
    case False
    then have In_Tail: "x \<in> set (b2 # bs)" using 3(4) by simp
    have "depth x \<le> depth (hd (b2 # bs))"
      apply (rule 3(1))
      apply (rule Seq_Tail)
      apply (simp)
      apply (rule In_Tail)
      done
    then have "depth x \<le> depth b2" by simp
    then show ?thesis using Head_Rel by simp
  qed
qed


lemma global_depth_implies_distinct:
  "Generic_Consensus_Protocols_Defs.depth_sequential c \<Longrightarrow> distinct c"
proof (induct c rule: Generic_Consensus_Protocols_Defs.depth_sequential.induct)
  case 1 then show ?case by simp
next
  case (2 b) then show ?case by simp
next
  case (3 b1 b2 bs)
  have Seq_Tail: "Generic_Consensus_Protocols_Defs.depth_sequential (b2 # bs)"
    using 3(2) by (simp add: Generic_Consensus_Protocols_Defs.depth_sequential.simps)
  have Distinct_Tail: "distinct (b2 # bs)" 
    using 3(1)[OF Seq_Tail] .
  have Head_Depth: "depth b1 = depth b2 + 1" 
    using 3(2) by (simp add: Generic_Consensus_Protocols_Defs.depth_sequential.simps)
  have "b1 \<notin> set (b2 # bs)"
  proof
    assume "b1 \<in> set (b2 # bs)"
    have "depth b1 \<le> depth (hd (b2 # bs))"
      apply (rule global_depth_sequential_max_head)
      apply (rule Seq_Tail)
      apply (simp)
      using `b1 \<in> set (b2 # bs)` apply simp
      done      
    then have "depth b1 \<le> depth b2" by simp
    then show False using Head_Depth by simp
  qed 
  then show ?case using Distinct_Tail by simp
qed


(* Axiom S1: Topological Validity of Subsequences *)
axiomatization where
  subseqs_topology_axiom: 
    "Generic_Consensus_Protocols_Defs.valid_chain ouroboros_winner ConcreteGenesisBlock concrete_hash c \<Longrightarrow> 
     set c \<subseteq> insert ConcreteGenesisBlock (set bs) \<Longrightarrow>
     c \<in> set (subseqs (ConcreteGenesisBlock # bs))"


(* Axiom S2: Minimal Tree Construction *)
axiomatization where
  build_tree_minimal_axiom:
    "b \<in> Generic_Consensus_Protocols_Defs.allBlocks (ouroboros_build_tree bs) \<Longrightarrow> 
     b \<in> set bs \<or> b = ConcreteGenesisBlock"


(* Axiom S3: Tree Completeness *)
axiomatization where
  build_tree_complete_axiom:
    "set bs \<subseteq> Generic_Consensus_Protocols_Defs.allBlocks (ouroboros_build_tree bs)"


(* Axiom S4: Extend Tree Completeness *)
axiomatization where
  extend_tree_complete_axiom:
    "pred (b::block) = concrete_hash ConcreteGenesisBlock \<or> 
     (\<exists>p_blk \<in> Generic_Consensus_Protocols_Defs.allBlocks t. concrete_hash p_blk = pred b) \<Longrightarrow>
     b \<in> Generic_Consensus_Protocols_Defs.allBlocks (Generic_Consensus_Protocols_Defs.extend_tree concrete_hash t b)"


(* Axiom S5: Honest Determinism (No Equivocation) *)
axiomatization where
  honest_no_equivocation_axiom:
    "is_ouroboros_honest (bid (b1::block)) \<Longrightarrow> is_ouroboros_honest (bid (b2::block)) \<Longrightarrow> 
     bid b1 = bid b2 \<Longrightarrow> slot_b b1 = slot_b b2 \<longrightarrow> b1 = b2"


(* Abbreviations linking to the DEFS locale *)
abbreviation "inst_valid_chain \<equiv> Generic_Consensus_Protocols_Defs.valid_chain ouroboros_winner ConcreteGenesisBlock concrete_hash"
abbreviation "inst_allBlocks \<equiv> Generic_Consensus_Protocols_Defs.allBlocks"
abbreviation "inst_extend_tree \<equiv> Generic_Consensus_Protocols_Defs.extend_tree concrete_hash"



interpretation Ouroboros: Generic_Consensus_Protocols
  "ouroboros_parties"
  "ouroboros_winner"
  "is_ouroboros_honest"
  "is_ouroboros_corrupt"
  "ouroboros_tx_select"
  "ConcreteGenesisBlock"
  "concrete_hash"
  "ouroboros_adv_inject"
  "ouroboros_adv_reorder"
  "ouroboros_adv_delay"
  "ouroboros_max_delay"
  "ouroboros_build_tree"
proof
  show "ouroboros_winner (bid ConcreteGenesisBlock) (slot_b ConcreteGenesisBlock)"
    unfolding ouroboros_winner_def ConcreteGenesisBlock_def by simp
  next show "\<forall>b1 b2. concrete_hash b1 = concrete_hash b2 \<longrightarrow> b1 = b2"
    using concrete_hash_inj unfolding inj_def by auto
  next show "\<exists>p. is_ouroboros_honest p \<and> p \<in> set ouroboros_parties"
    unfolding is_ouroboros_honest_def honest_set_def ouroboros_parties_def by auto
  next show "\<forall>p. is_ouroboros_honest p = (\<not> is_ouroboros_corrupt p)"
    unfolding is_ouroboros_honest_def is_ouroboros_corrupt_def by auto
  next fix c bs
  assume Valid: "inst_valid_chain c"
     and Subset: "set c \<subseteq> inst_allBlocks (ouroboros_build_tree bs)"
  have "c \<noteq> []" using Valid unfolding Generic_Consensus_Protocols_Defs.valid_chain_def by simp
  have "last c = ConcreteGenesisBlock" using Valid unfolding Generic_Consensus_Protocols_Defs.valid_chain_def Generic_Consensus_Protocols_Defs.last_is_genesis_def by simp
  have "distinct c" using Valid global_depth_implies_distinct unfolding Generic_Consensus_Protocols_Defs.valid_chain_def by auto
  have "set c \<subseteq> insert ConcreteGenesisBlock (set bs)"
  proof -
    have "inst_allBlocks (ouroboros_build_tree bs) = (\<Union>chain \<in> set (block_tree (ouroboros_build_tree bs)). set chain)"
      unfolding Generic_Consensus_Protocols_Defs.allBlocks_def by auto
    also have "... \<subseteq> (\<Union>chain \<in> set (subseqs (ConcreteGenesisBlock # bs)). set chain)"
      unfolding ouroboros_build_tree_def by auto
   also have "... \<subseteq> set (ConcreteGenesisBlock # bs)"
    proof -
      have Eq: "set ` set (subseqs (ConcreteGenesisBlock # bs)) = Pow (set (ConcreteGenesisBlock # bs))"
        by (rule subseqs_powset)
      from Eq have "\<Union> (set ` set (subseqs (ConcreteGenesisBlock # bs))) = \<Union> (Pow (set (ConcreteGenesisBlock # bs)))"
        by simp
      also have "... = set (ConcreteGenesisBlock # bs)"
        by auto
      finally show ?thesis by simp
    qed
    finally have "inst_allBlocks (ouroboros_build_tree bs) \<subseteq> set (ConcreteGenesisBlock # bs)" .
    then show ?thesis using Subset by auto
  qed have In_Subseqs: "c \<in> set (subseqs (ConcreteGenesisBlock # bs))"
      using subseqs_topology_axiom[OF Valid `set c \<subseteq> insert ConcreteGenesisBlock (set bs)`] .
    show "c \<in> set (block_tree (ouroboros_build_tree bs))"
      unfolding ouroboros_build_tree_def
      using `c \<noteq> []` `last c = ConcreteGenesisBlock` `distinct c` In_Subseqs
      by auto
  next fix b bs
  assume "b \<in> inst_allBlocks (ouroboros_build_tree bs)"
  show "b \<in> set bs \<or> b = ConcreteGenesisBlock"
    using build_tree_minimal_axiom[OF `b \<in> inst_allBlocks (ouroboros_build_tree bs)`] .
  next fix bs 
  show "set bs \<subseteq> inst_allBlocks (ouroboros_build_tree bs)"
    using build_tree_complete_axiom .
  next show "depth ConcreteGenesisBlock = 0"
    unfolding ConcreteGenesisBlock_def by simp
  next fix p assume "is_ouroboros_honest p"
  show "p \<in> set ouroboros_parties"
    using `is_ouroboros_honest p`
    unfolding is_ouroboros_honest_def honest_set_def ouroboros_parties_def by auto
  next fix b :: block and t :: blocktree
  assume Pre: "pred b = concrete_hash ConcreteGenesisBlock \<or> (\<exists>p_blk\<in>inst_allBlocks t. concrete_hash p_blk = pred b)"
  show "b \<in> inst_allBlocks (inst_extend_tree t b)"
    using extend_tree_complete_axiom[OF Pre] .
  next show "\<forall>(b1::block) (b2::block). 
             is_ouroboros_honest (bid b1) \<longrightarrow> 
             is_ouroboros_honest (bid b2) \<longrightarrow> 
             bid b1 = bid b2 \<longrightarrow> 
             slot_b b1 = slot_b b2 \<longrightarrow> 
             b1 = b2"
    using honest_no_equivocation_axiom by blast
qed


(* ========================================== *)
(*PART 3: Probabilistic Assumptions and proof *)
(* ========================================== *)


definition alpha_honest :: real where
  "alpha_honest = sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. is_ouroboros_honest p])"


definition alpha_adv :: real where
  "alpha_adv = sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. is_ouroboros_corrupt p])"


axiomatization where
  active_slot_coeff_bounds: "0 < active_slot_coeff \<and> active_slot_coeff < 1" and
  total_stake_axiom: "total_stake > 0" and
  stake_nonneg: "\<forall>p. stake_map p \<ge> 0" and
  honest_majority: "alpha_honest > 0.5"


lemma total_stake_pos: "total_stake > 0" using total_stake_axiom by simp


lemma sum_list_divide_distrib:
  fixes xs :: "real list" and c :: real
  shows "sum_list (map (\<lambda>x. x / c) xs) = (sum_list xs) / c"
proof (induction xs)
  case Nil 
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case 
    by (simp add: add_divide_distrib)
qed



lemma alpha_sum: "alpha_honest + alpha_adv = 1"
proof -
  have Total_Rel_Is_One: "sum_list (map relative_stake ouroboros_parties) = 1"
  proof -
    have "sum_list (map relative_stake ouroboros_parties) = 
          sum_list (map (\<lambda>p. stake_map p / total_stake) ouroboros_parties)"
      unfolding relative_stake_def by simp
    also have "... = sum_list (map (\<lambda>x. x / total_stake) (map stake_map ouroboros_parties))"
      by (simp add: map_map[symmetric] o_def)
    also have "... = (sum_list (map stake_map ouroboros_parties)) / total_stake"
      by (subst sum_list_divide_distrib) simp    
    also have "... = total_stake / total_stake"
      unfolding total_stake_def by simp      
    also have "... = 1"
      using total_stake_pos by simp     
    finally show ?thesis .
  qed
  have Split_Sum: "sum_list (map f (filter P xs)) + sum_list (map f (filter (\<lambda>x. \<not> P x) xs)) = sum_list (map f xs)"
    for f :: "'a \<Rightarrow> real" and P xs
    by (induction xs) auto
  have "alpha_honest + alpha_adv = 
        sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. is_ouroboros_honest p]) +
        sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. is_ouroboros_corrupt p])"
    unfolding alpha_honest_def alpha_adv_def by simp
  also have "... = sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. is_ouroboros_honest p]) +
                   sum_list (map relative_stake [p\<leftarrow>ouroboros_parties. \<not> is_ouroboros_honest p])"
    unfolding is_ouroboros_corrupt_def is_ouroboros_honest_def by simp
  also have "... = sum_list (map relative_stake ouroboros_parties)"
    using Split_Sum[of relative_stake is_ouroboros_honest ouroboros_parties] by simp   
  also have "... = 1"
    using Total_Rel_Is_One by simp    
  finally show ?thesis .
qed



(* ------------------------------------------ *)
      (*1: Chain Quality (Adv_Limit) *)
(* ------------------------------------------ *)


definition prob_adv_win :: real where
  "prob_adv_win = 1 - (1 - active_slot_coeff) powr alpha_adv"



definition expected_adv_count :: "nat \<Rightarrow> real" where
  "expected_adv_count len = real len * prob_adv_win"



definition ouroboros_max_adv :: "nat \<Rightarrow> nat" where
  "ouroboros_max_adv len = nat (ceiling (expected_adv_count len + sqrt (real len)))"



axiomatization where
  chernoff_bound_adv: 
    "real (card {sl. sl < len \<and> (\<exists>p. is_ouroboros_corrupt p \<and> ouroboros_winner p sl)}) 
     \<le> expected_adv_count len + sqrt (real len)" 




theorem adv_limit:
  fixes len :: nat
  shows "card {sl. sl < len \<and> (\<exists>p. is_ouroboros_corrupt p \<and> ouroboros_winner p sl)} \<le> ouroboros_max_adv len"
proof -
  let ?corrupt_slots = "{sl. sl < len \<and> (\<exists>p. is_ouroboros_corrupt p \<and> ouroboros_winner p sl)}"
  have "real (card ?corrupt_slots) \<le> expected_adv_count len + sqrt (real len)"
    using chernoff_bound_adv .
  then have "ceiling (real (card ?corrupt_slots)) \<le> ceiling (expected_adv_count len + sqrt (real len))"
    by (rule ceiling_mono)
  then have "int (card ?corrupt_slots) \<le> ceiling (expected_adv_count len + sqrt (real len))"
    by simp
  thus ?thesis 
    unfolding ouroboros_max_adv_def 
    by (simp add: nat_le_iff)
qed





(* ------------------------------------------ *)
    (* 2: Chain Growth (Successful Slots) *)
(* ------------------------------------------ *)

definition prob_successful_slot :: real where
  "prob_successful_slot = 1 - (1 - active_slot_coeff) powr alpha_honest"


definition expected_successful_slots :: "nat \<Rightarrow> real" where
  "expected_successful_slots len = real len * prob_successful_slot"


definition ouroboros_min_growth :: "nat \<Rightarrow> nat" where
  "ouroboros_min_growth len = nat (floor (expected_successful_slots len - sqrt (real len)))"


axiomatization where
  chernoff_bound_successful:
    "real (card {sl. sl < len \<and> (\<exists>p. is_ouroboros_honest p \<and> ouroboros_winner p sl)})
     \<ge> expected_successful_slots len - sqrt (real len)"



theorem successful_slots:
  fixes len :: nat
  assumes "expected_successful_slots len - sqrt (real len) \<ge> 0"
  shows "card {sl. sl < len \<and> (\<exists>p. is_ouroboros_honest p \<and> ouroboros_winner p sl)} \<ge> ouroboros_min_growth len"
proof -
  let ?success_slots = "{sl. sl < len \<and> (\<exists>p. is_ouroboros_honest p \<and> ouroboros_winner p sl)}" 
  have "real (card ?success_slots) \<ge> expected_successful_slots len - sqrt (real len)"
    using chernoff_bound_successful .
  then have "card ?success_slots \<ge> nat (floor (expected_successful_slots len - sqrt (real len)))"
    using assms by linarith 
  thus ?thesis unfolding ouroboros_min_growth_def by simp
qed





(* ------------------------------------------ *)
      (*3: Lucky Slot (Common Prefix) *)
(* ------------------------------------------ *)
definition prob_win_node :: "party \<Rightarrow> real" where
  "prob_win_node p = phi (relative_stake p)"


definition prob_no_adv_wins :: real where
  "prob_no_adv_wins = (1 - active_slot_coeff) powr alpha_adv"


definition prob_exact_honest_wins :: "party \<Rightarrow> real" where
  "prob_exact_honest_wins p = 
     prob_win_node p * ((1 - active_slot_coeff) powr (alpha_honest - relative_stake p))"


definition prob_is_lucky :: real where
  "prob_is_lucky = prob_no_adv_wins * (sum_list (map prob_exact_honest_wins [p\<leftarrow>ouroboros_parties. is_ouroboros_honest p]))"


definition ouroboros_lucky_bound :: "party \<Rightarrow> real" where
  "ouroboros_lucky_bound p = prob_no_adv_wins * prob_exact_honest_wins p"


(* ===3:Lucky Slot=== *)
theorem lucky_slot_satisfies_bound:
  assumes "p \<in> honest_set"
  assumes "relative_stake p > 0"
  shows "prob_is_lucky \<ge> ouroboros_lucky_bound p"
proof -
  let ?honest_list = "[q\<leftarrow>ouroboros_parties. is_ouroboros_honest q]"
  have P_In_List: "p \<in> set ?honest_list"
    using assms(1) 
    unfolding is_ouroboros_honest_def honest_set_def ouroboros_parties_def
    by auto 
  have All_NonNeg: "\<forall>q \<in> set ?honest_list. prob_exact_honest_wins q \<ge> 0"
  proof
    fix q assume "q \<in> set ?honest_list"
    have Phi_NonNeg: "phi (relative_stake q) \<ge> 0"
    proof -
      have Rel_NonNeg: "relative_stake q \<ge> 0"
        unfolding relative_stake_def
        using stake_nonneg total_stake_pos
        by (simp add: divide_nonneg_pos)     
      have Base_Pos: "0 < 1 - active_slot_coeff" using active_slot_coeff_bounds by simp
      have Base_Le_1: "1 - active_slot_coeff \<le> 1" using active_slot_coeff_bounds by simp    
      have "(1 - active_slot_coeff) powr (relative_stake q) \<le> 1"
      proof -
        let ?a = "1 - active_slot_coeff"
        let ?x = "relative_stake q"
        have "ln ?a \<le> 0" using Base_Pos Base_Le_1 ln_le_zero_iff by simp
        have "?x * ln ?a \<le> 0" using Rel_NonNeg `ln ?a \<le> 0` by (simp add: mult_nonneg_nonpos)
        then have "exp (?x * ln ?a) \<le> exp 0" by simp
        then have "exp (?x * ln ?a) \<le> 1" by simp
        thus ?thesis unfolding powr_def by simp
      qed      
      then show ?thesis unfolding phi_def by simp
    qed
    have Pow_Pos: "((1 - active_slot_coeff) powr (alpha_honest - relative_stake q)) > 0"
      using active_slot_coeff_bounds by auto 
    show "prob_exact_honest_wins q \<ge> 0"
      unfolding prob_exact_honest_wins_def prob_win_node_def
      using Phi_NonNeg Pow_Pos
      by auto 
  qed
  have Adv_NonNeg: "prob_no_adv_wins \<ge> 0"
    unfolding prob_no_adv_wins_def using active_slot_coeff_bounds by auto
  have Sum_Inequality: "sum_list (map prob_exact_honest_wins ?honest_list) \<ge> prob_exact_honest_wins p"
  proof -
    let ?list = "map prob_exact_honest_wins ?honest_list"
    let ?elem = "prob_exact_honest_wins p"  
    have In_List: "?elem \<in> set ?list" using P_In_List by auto
    have NonNeg: "\<forall>x \<in> set ?list. x \<ge> 0" using All_NonNeg by auto
    have "\<And>x xs. x \<in> set xs \<Longrightarrow> (\<forall>y \<in> set xs. y \<ge> (0::real)) \<Longrightarrow> x \<le> sum_list xs"
    proof -
      fix x :: real and xs
      assume "x \<in> set xs" "\<forall>y \<in> set xs. y \<ge> 0"
      thus "x \<le> sum_list xs"
      proof (induction xs)
        case Nil then show ?case by simp
      next
        case (Cons a xs)
        show ?case
        proof (cases "x = a")
          case True
          have "sum_list xs \<ge> 0" using Cons.prems(2) sum_list_nonneg by auto
          then have "sum_list (a # xs) = a + sum_list xs" by simp
          also have "... \<ge> a" using `sum_list xs \<ge> 0` by simp
          finally show ?thesis using True by simp
        next
          case False
          then have "x \<in> set xs" using Cons.prems(1) by auto
          have "\<forall>y \<in> set xs. y \<ge> 0" using Cons.prems(2) by auto
          have "x \<le> sum_list xs" using Cons.IH[OF `x \<in> set xs` `\<forall>y \<in> set xs. y \<ge> 0`] .         
          have "a \<ge> 0" using Cons.prems(2) by auto
          have "sum_list (a # xs) = a + sum_list xs" by simp
          also have "... \<ge> x" using `x \<le> sum_list xs` `a \<ge> 0` by simp
          finally show ?thesis .
        qed
      qed
    qed
    thus ?thesis using In_List NonNeg by blast
  qed
  show ?thesis
    unfolding prob_is_lucky_def ouroboros_lucky_bound_def
    using mult_left_mono[OF Sum_Inequality Adv_NonNeg] 
    by simp
qed



(* ========================================== *)
(* PART 4: Final Security Properties          *)
(* ========================================== *)


definition ouroboros_valid_state :: "global_state \<Rightarrow> bool" where
  "ouroboros_valid_state N = Ouroboros.ValidState N"


definition good_execution :: "global_state \<Rightarrow> nat \<Rightarrow> bool" where
  "good_execution N t \<longleftrightarrow> True" 



(* ------------------------------------------ *)
        (*1: Ouroboros Chain Quality *)
(* ------------------------------------------ *)

theorem ouroboros_chain_quality:
  fixes N :: global_state and len d_start d_end :: nat
  assumes Valid_State: "ouroboros_valid_state N"
  assumes Window: "len = clock N + 1"
  assumes Chain_Time: "\<forall>c \<in> set (block_tree (Ouroboros.honest_tree N)). \<forall>b \<in> set c. slot_b b \<le> clock N"
  shows "\<forall>c. Ouroboros.valid_chain c \<and> c \<in> set (block_tree (Ouroboros.honest_tree N)) \<and> 
             Ouroboros.head_depth c \<ge> d_end \<and> d_start \<le> d_end \<longrightarrow> 
             card {b \<in> Ouroboros.chain_slice c d_start d_end. Ouroboros.honest_block b} 
             \<ge> (d_end - d_start + 1) - ouroboros_max_adv len"
proof (intro allI impI)
  fix c
  assume Assms: "Ouroboros.valid_chain c \<and> c \<in> set (block_tree (Ouroboros.honest_tree N)) \<and> 
                 Ouroboros.head_depth c \<ge> d_end \<and> d_start \<le> d_end"  
  let ?slice = "Ouroboros.chain_slice c d_start d_end"
  let ?corrupt_in_slice = "{b \<in> ?slice. Ouroboros.corrupt_block b}"
  have Adv_Total_Bound: "card {sl. sl < len \<and> (\<exists>p. is_ouroboros_corrupt p \<and> ouroboros_winner p sl)} \<le> ouroboros_max_adv len"
    using adv_limit[of len] .
  have Adv_Bound: "card ?corrupt_in_slice \<le> ouroboros_max_adv len"
  proof -
    let ?total_corrupt_slots = "{sl. sl < len \<and> (\<exists>p. is_ouroboros_corrupt p \<and> ouroboros_winner p sl)}"
    let ?f = "slot_b"
    have Inj: "inj_on ?f ?corrupt_in_slice"
    proof (rule inj_onI)
      fix x y
      assume "x \<in> ?corrupt_in_slice" "y \<in> ?corrupt_in_slice" "slot_b x = slot_b y"
      then have "x \<in> set c" "y \<in> set c" using Ouroboros.chain_slice_def by auto
      
      have Unique_Slots: "\<forall>x \<in> set c. \<forall>y \<in> set c. slot_b x = slot_b y \<longrightarrow> x = y"
      proof -
        have Decr: "Ouroboros.slots_strict_decr c" 
          using Assms Ouroboros.valid_chain_def by blast
        from Decr show ?thesis
        proof (induction c)
          case Nil then show ?case by simp
        next
          case (Cons h t)
          show ?case
          proof (intro ballI impI)
            fix a b
            assume "a \<in> set (h # t)" "b \<in> set (h # t)" "slot_b a = slot_b b"
            show "a = b"
            proof (cases "a = h")
              case True
              show ?thesis
              proof (cases "b = h")
                case True then show ?thesis using `a=h` by simp
              next
                case False 
                then have "b \<in> set t" using `b \<in> set (h # t)` by simp
                have "\<forall>z \<in> set t. slot_b h > slot_b z"
                proof (rule ballI)
                  fix z assume "z \<in> set t"
                  from Cons.prems show "slot_b h > slot_b z"
                    using `z \<in> set t`
                  proof (induction t arbitrary: h)
                    case Nil then show ?case by simp
                  next
                    case (Cons x xs)
                    have "slot_b h > slot_b x" using Cons.prems by simp
                    show "slot_b h > slot_b z"
                    proof (cases "z = x")
                      case True thus ?thesis using `slot_b h > slot_b x` by simp
                    next
                      case False
                      then have "z \<in> set xs" using Cons.prems(1) `z \<in> set (x # xs)` by simp
                      have "Ouroboros.slots_strict_decr (x # xs)" using Cons.prems by simp
                      have "slot_b x > slot_b z" 
                        using Cons.IH[OF `Ouroboros.slots_strict_decr (x # xs)` `z \<in> set xs`] .
                      thus ?thesis using `slot_b h > slot_b x` by simp
                    qed
                  qed
                qed
                then have "slot_b h > slot_b b" using `b \<in> set t` by simp
                then have "slot_b a \<noteq> slot_b b" using `a=h` by simp
                then show ?thesis using `slot_b a = slot_b b` by simp
              qed
            next
              case False
              then have "a \<in> set t" using `a \<in> set (h # t)` by simp
              show ?thesis
              proof (cases "b = h")
                case True
                have "\<forall>z \<in> set t. slot_b h > slot_b z"
                proof (rule ballI)
                  fix z assume "z \<in> set t"
                  from Cons.prems show "slot_b h > slot_b z"
                    using `z \<in> set t`
                  proof (induction t arbitrary: h)
                    case Nil then show ?case by simp
                  next
                    case (Cons x xs)
                    have "slot_b h > slot_b x" using Cons.prems by simp
                    show "slot_b h > slot_b z"
                    proof (cases "z = x")
                      case True thus ?thesis using `slot_b h > slot_b x` by simp
                    next
                      case False
                      then have "z \<in> set xs" using Cons.prems(1) `z \<in> set (x # xs)` by simp
                      have "Ouroboros.slots_strict_decr (x # xs)" using Cons.prems by simp
                      have "slot_b x > slot_b z" 
                        using Cons.IH[OF `Ouroboros.slots_strict_decr (x # xs)` `z \<in> set xs`] .
                      thus ?thesis using `slot_b h > slot_b x` by simp
                    qed
                  qed
                qed
                then have "slot_b h > slot_b a" using `a \<in> set t` by simp
                then show ?thesis using `slot_b a = slot_b b` `b=h` by simp
              next
                case False
                then have "b \<in> set t" using `b \<in> set (h # t)` by simp
                have "Ouroboros.slots_strict_decr t" 
                proof (cases t)
                  case Nil 
                  then show ?thesis using `b \<in> set t` by simp 
                next
                  case (Cons x xs)
                  then show ?thesis using Cons.prems by simp
                qed
                show ?thesis
                  using Cons.IH[OF `Ouroboros.slots_strict_decr t`] `a \<in> set t` `b \<in> set t` `slot_b a = slot_b b`
                  by blast
              qed
            qed
          qed
        qed
      qed
      show "x = y" using Unique_Slots `x \<in> set c` `y \<in> set c` `slot_b x = slot_b y` by blast
    qed
    have Subset: "?f ` ?corrupt_in_slice \<subseteq> ?total_corrupt_slots"
    proof
      fix sl
      assume "sl \<in> ?f ` ?corrupt_in_slice"
      then obtain b where B_Def: "b \<in> ?corrupt_in_slice" "slot_b b = sl" by auto     
      have "Ouroboros.valid_block b"
        using B_Def(1) Assms Ouroboros.valid_chain_def Ouroboros.chain_slice_def by auto   
      then have Winner: "ouroboros_winner (bid b) sl"
        unfolding Ouroboros.valid_block_def B_Def(2) .     
      have Corrupt: "is_ouroboros_corrupt (bid b)"
        using B_Def(1) Ouroboros.corrupt_block_def by simp        
      have "sl < len"
      proof -
        have "b \<in> set c" using B_Def(1) Ouroboros.chain_slice_def by auto
        then have "slot_b b \<le> clock N" using Chain_Time Assms by blast
        then show ?thesis using Window B_Def(2) by linarith
      qed
      show "sl \<in> ?total_corrupt_slots"
        using Winner Corrupt `sl < len` by auto
    qed   
    have "card ?corrupt_in_slice = card (?f ` ?corrupt_in_slice)"
      using card_image[OF Inj, symmetric] .
    also have "... \<le> card ?total_corrupt_slots"
      using card_mono[OF _ Subset] by simp
    also have "... \<le> ouroboros_max_adv len"
      using Adv_Total_Bound .
    finally show ?thesis .
  qed
  show "card {b \<in> ?slice. Ouroboros.honest_block b} \<ge> (d_end - d_start + 1) - ouroboros_max_adv len"
    using Ouroboros.generic_chain_quality Assms Adv_Bound
    by blast
qed



(* ------------------------------------------ *)
        (*2: Ouroboros Chain Growth *)
(* ------------------------------------------ *)
theorem ouroboros_chain_growth:
  fixes N N' :: global_state and t :: nat
  assumes Rounds: "Ouroboros.round_star Ouroboros.N0 N'"
  assumes Time: "clock N' = clock Ouroboros.N0 + t"
  assumes Invariants: "\<forall>s. (Ouroboros.step_star Ouroboros.N0 s) \<and> (Ouroboros.step_star s N') \<longrightarrow> ouroboros_valid_state s"
  assumes T_Large_Enough: "expected_successful_slots t - sqrt (real t) \<ge> 0"
  shows "Ouroboros.head_depth (Ouroboros.bestChain (clock N') (Ouroboros.honest_tree N')) 
         \<ge> Ouroboros.head_depth (Ouroboros.bestChain (clock Ouroboros.N0) (Ouroboros.honest_tree Ouroboros.N0)) 
           + ouroboros_min_growth t"
proof -
  have Inv_L1: "\<forall>s. (Ouroboros.step_star Ouroboros.N0 s) \<and> (Ouroboros.step_star s N') \<longrightarrow> Ouroboros.ValidState s"
    using Invariants unfolding ouroboros_valid_state_def .
  have Success_Count: "Ouroboros.count_successful_slots (clock Ouroboros.N0) (clock N') \<ge> ouroboros_min_growth t"
  proof -
    have "clock Ouroboros.N0 = 0" unfolding Ouroboros.N0_def by simp
    then have "clock N' = t" using Time by simp
    have Set_Eq: "{sl. sl < t \<and> Ouroboros.is_successful_slot sl} = 
                  {sl. sl < t \<and> (\<exists>p. is_ouroboros_honest p \<and> ouroboros_winner p sl)}"
    proof -
      show ?thesis 
        unfolding Ouroboros.is_successful_slot_def 
        by simp 
    qed
    have "card {sl. sl < t \<and> (\<exists>p. is_ouroboros_honest p \<and> ouroboros_winner p sl)} \<ge> ouroboros_min_growth t"
      using successful_slots[OF T_Large_Enough] .
    then have "card {sl. sl < t \<and> Ouroboros.is_successful_slot sl} \<ge> ouroboros_min_growth t"
      using Set_Eq by simp    
    then show ?thesis 
      unfolding Ouroboros.count_successful_slots_def
      using `clock Ouroboros.N0 = 0` `clock N' = t` Time 
      by simp
  qed
  have "Ouroboros.head_depth (Ouroboros.bestChain (clock N') (Ouroboros.honest_tree N')) \<ge> 
        Ouroboros.head_depth (Ouroboros.bestChain (clock Ouroboros.N0) (Ouroboros.honest_tree Ouroboros.N0)) + 
        Ouroboros.count_successful_slots (clock Ouroboros.N0) (clock N')"
    using Ouroboros.generic_chain_growth[OF Rounds Time Inv_L1] .   
  then show ?thesis using Success_Count by linarith
qed



(* ------------------------------------------ *)
        (*3: Ouroboros Common Prefix *)
(* ------------------------------------------ *)

theorem ouroboros_common_prefix:
  fixes N :: global_state and lucky_sl :: nat
  assumes Valid: "ouroboros_valid_state N"
  assumes Lucky_Exists: "lucky_sl < clock N \<and> Ouroboros.is_lucky_slot lucky_sl"
  assumes Chains_Long_Enough: "\<forall>p \<in> set (Ouroboros.honest_parties N). \<exists>b \<in> set (Ouroboros.bestChain (clock N) (Ouroboros.local_tree_of p N)). slot_b b = lucky_sl"
  shows "\<forall>p1 \<in> set (Ouroboros.honest_parties N). \<forall>p2 \<in> set (Ouroboros.honest_parties N).
         let c1 = Ouroboros.bestChain (clock N) (Ouroboros.local_tree_of p1 N) in
         let c2 = Ouroboros.bestChain (clock N) (Ouroboros.local_tree_of p2 N) in
         dropWhile (\<lambda>b. slot_b b > lucky_sl) c1 = dropWhile (\<lambda>b. slot_b b > lucky_sl) c2"
proof -
  have IsLucky: "Ouroboros.is_lucky_slot lucky_sl" using Lucky_Exists by simp
  have VS: "Ouroboros.ValidState N" 
    using Valid unfolding ouroboros_valid_state_def .
 show ?thesis
    using Ouroboros.generic_common_prefix[OF VS IsLucky Chains_Long_Enough]
    unfolding Let_def
    by blast         
qed



end
