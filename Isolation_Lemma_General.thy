theory Isolation_Lemma_General
  imports Isolation_Lemma_Core
          Discrete_Collision_Bound
begin

(* Generalized Isolation Lemma: independent nat-valued marginal PMFs,
   possibly with countably infinite support, and a per-coordinate
   point-mass bound q x. *)

lemma set_pmf_prob_eqI:
  assumes "set_pmf p \<inter> x = set_pmf p \<inter> y"
  shows "measure_pmf.prob p x = measure_pmf.prob p y"
  by (metis assms inf_commute measure_Int_set_pmf)

lemma PiE_dflt_restrict_coord:
  assumes xU: "x \<in> U"
  shows "PiE_dflt U dflt A \<inter> {w. w x = k} =
         PiE_dflt U dflt A \<inter> Pi U (\<lambda>y. if x = y then {k} else UNIV)"
proof (rule set_eqI)
  fix w
  have "w \<in> Pi U (\<lambda>y. if x = y then {k} else UNIV) \<longleftrightarrow> w x = k"
    using xU by (auto simp: Pi_iff)
  then show "w \<in> PiE_dflt U dflt A \<inter> {w. w x = k} \<longleftrightarrow>
             w \<in> PiE_dflt U dflt A \<inter> Pi U (\<lambda>y. if x = y then {k} else UNIV)"
    by simp
qed

definition w_pmf_marginals :: "('a \<Rightarrow> nat pmf) \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> nat) pmf" where
  "w_pmf_marginals \<mu> U = Pi_pmf U (0::nat) \<mu>"

lemma set_pmf_w_pmf_marginals:
  assumes "finite U"
  shows "set_pmf (w_pmf_marginals \<mu> U) = PiE_dflt U 0 (set_pmf \<circ> \<mu>)"
  unfolding w_pmf_marginals_def set_Pi_pmf[OF assms]
  ..

lemma prob_w_pmf_marginals_eq:
  assumes finU: "finite U"
      and xU: "x \<in> U"
  shows "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. w x = k} =
    measure_pmf.prob (\<mu> x) {k}"
proof -
  have "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. w x = k} =
    measure_pmf.prob (w_pmf_marginals \<mu> U) (Pi U (\<lambda>y. if x = y then {k} else UNIV))"
    by (intro set_pmf_prob_eqI)
      (simp add: set_pmf_w_pmf_marginals[OF finU] PiE_dflt_restrict_coord[OF xU])
  also have "... =
    (\<Prod>y\<in>U. measure_pmf.prob (\<mu> y) (if x = y then {k} else UNIV))"
    unfolding w_pmf_marginals_def
    unfolding measure_Pi_pmf_Pi[OF finU]
    by simp
  also have "... =
    measure_pmf.prob (\<mu> x) {k} *
    (\<Prod>y\<in>U - {x}. measure_pmf.prob (\<mu> y) UNIV)"
    by (simp add: prod.remove[OF finU xU] prod.neutral)
  also have "... = measure_pmf.prob (\<mu> x) {k}"
    using measure_pmf_UNIV by simp
  finally show ?thesis .
qed

lemma alpha_indep_var_Pi_pmf:
  fixes \<mu> :: "'a \<Rightarrow> nat pmf"
  assumes finU: "finite U"
      and Fsub: "F \<subseteq> Pow U"
      and xU: "x \<in> U"
  shows "prob_space.indep_var (measure_pmf (Pi_pmf U (0::nat) \<mu>))
           (count_space UNIV) (\<lambda>w. w x)
           (count_space UNIV) (\<lambda>w. alpha w F x)"
proof -
  let ?P = "Pi_pmf U (0::nat) \<mu>"
  have ps: "prob_space (measure_pmf ?P)"
    by (rule prob_space_measure_pmf)

  have indep_coords:
    "prob_space.indep_vars (measure_pmf (Pi_pmf U (0::nat) \<mu>))
       (\<lambda>_. count_space UNIV) (\<lambda>y w. w y) U"
    by (rule indep_vars_Pi_pmf[OF finU])

  have indep_split:
    "prob_space.indep_var (measure_pmf ?P)
       (Pi\<^sub>M {x} (\<lambda>_. count_space UNIV)) (\<lambda>\<omega>. restrict \<omega> {x})
       (Pi\<^sub>M (U - {x}) (\<lambda>_. count_space UNIV)) (\<lambda>\<omega>. restrict \<omega> (U - {x}))"
    by (rule prob_space.indep_var_restrict[OF ps indep_coords])
      (use xU in auto)

  have meas_x:
    "(\<lambda>f. f x) \<in> (Pi\<^sub>M {x} (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
    by (simp add: measurable_count_space_eq2)

  have meas_alpha:
    "(\<lambda>f. alpha (\<lambda>y. if y \<in> U - {x} then f y else 0) F x)
     \<in> (Pi\<^sub>M (U - {x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
    using alpha_measurable[OF finU Fsub xU] .

  have composed:
    "prob_space.indep_var (measure_pmf ?P)
       (count_space UNIV) ((\<lambda>f. f x) \<circ> (\<lambda>\<omega>. restrict \<omega> {x}))
       (count_space UNIV)
       ((\<lambda>f. alpha (\<lambda>y. if y \<in> U - {x} then f y else 0) F x)
         \<circ> (\<lambda>\<omega>. restrict \<omega> (U - {x})))"
    using prob_space.indep_var_compose[OF ps indep_split meas_x meas_alpha]
    by simp

  have eq1: "(\<lambda>f. f x) \<circ> (\<lambda>\<omega>. restrict \<omega> {x}) = (\<lambda>w. w x)"
    using xU by auto

  have eq2:
    "(\<lambda>f. alpha (\<lambda>y. if y \<in> U - {x} then f y else 0) F x)
      \<circ> (\<lambda>\<omega>. restrict \<omega> (U - {x})) = (\<lambda>w. alpha w F x)"
    using alpha_independent_of_coord[OF finU Fsub xU] by auto

  show ?thesis
    using composed unfolding eq1 eq2 .
qed

lemma alpha_indep_var_w_pmf_marginals:
  assumes "finite U"
      and "F \<subseteq> Pow U"
      and "x \<in> U"
  shows "prob_space.indep_var (measure_pmf (w_pmf_marginals \<mu> U))
           (count_space UNIV) (\<lambda>w. w x)
           (count_space UNIV) (\<lambda>w. alpha w F x)"
  unfolding w_pmf_marginals_def
  by (rule alpha_indep_var_Pi_pmf[OF assms])

lemma alpha_collision_prob_countable_marginals:
  assumes finU: "finite U"
      and Fsub: "F \<subseteq> Pow U"
      and xU: "x \<in> U"
      and qnonneg: "0 \<le> q"
      and qbound: "\<And>k. measure_pmf.prob (\<mu> x) {k} \<le> q"
  shows "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. alpha w F x = w x} \<le> q"
proof -
  have ev: "{w. alpha w F x = w x} = {s. s x = alpha s F x}"
  proof (rule set_eqI, rule iffI)
    fix w
    assume "w \<in> {w. alpha w F x = w x}"
    then show "w \<in> {s. s x = alpha s F x}" by simp
  next
    fix w
    assume "w \<in> {s. s x = alpha s F x}"
    then show "w \<in> {w. alpha w F x = w x}" by simp
  qed
  have "measure_pmf.prob (w_pmf_marginals \<mu> U) {s. s x = alpha s F x} \<le> q"
  proof (rule measure_pmf_indep_var_eq_le
           [where X="\<lambda>w. w x" and Y="\<lambda>w. alpha w F x" and q=q])
    show "prob_space.indep_var (measure_pmf (w_pmf_marginals \<mu> U))
            (count_space UNIV) (\<lambda>w. w x)
            (count_space UNIV) (\<lambda>w. alpha w F x)"
      by (rule alpha_indep_var_w_pmf_marginals[OF finU Fsub xU])
    show "0 \<le> q"
      by (rule qnonneg)
    fix k
    show "measure_pmf.prob (w_pmf_marginals \<mu> U) {s. s x = k} \<le> q"
    proof -
      have "measure_pmf.prob (w_pmf_marginals \<mu> U) {s. s x = k} =
            measure_pmf.prob (\<mu> x) {k}"
        by (rule prob_w_pmf_marginals_eq[where \<mu>=\<mu> and x=x, OF finU xU])
      also have "... \<le> q"
        by (rule qbound)
      finally show ?thesis .
    qed
  qed
  then show ?thesis
    using ev by simp
qed

theorem isolation_lemma_countable_marginals:
  fixes U :: "'a set"
    and F :: "'a set set"
    and \<mu> :: "'a \<Rightarrow> nat pmf"
    and q :: "'a \<Rightarrow> real"
  assumes finU: "finite U"
      and Fsub: "F \<subseteq> Pow U"
      and Fne: "F \<noteq> {}"
      and qnonneg: "\<forall>x\<in>U. 0 \<le> q x"
      and qbound: "\<forall>x\<in>U. \<forall>k. measure_pmf.prob (\<mu> x) {k} \<le> q x"
  shows "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. has_unique_minimizer F w}
         \<ge> 1 - (\<Sum>x\<in>U. q x)"
proof -
  have probx: "x \<in> U \<Longrightarrow>
    measure_pmf.prob (w_pmf_marginals \<mu> U) {w. alpha w F x = w x} \<le> q x" for x
    by (rule alpha_collision_prob_countable_marginals
          [where \<mu>=\<mu> and x=x and q="q x", OF finU Fsub])
      (use qnonneg qbound in auto)

  have bad_upper_bound:
    "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. \<not> has_unique_minimizer F w}
     \<le> (\<Sum>x\<in>U. q x)"
  proof -
    have "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. \<not> has_unique_minimizer F w}
         \<le> measure_pmf.prob (w_pmf_marginals \<mu> U) (\<Union>x\<in>U. {w. alpha w F x = w x})"
      using measure_pmf.finite_measure_mono
            not_unique_subset_alpha_collision[OF finU Fsub Fne]
      by auto
    also have "... \<le> (\<Sum>x\<in>U. measure_pmf.prob (w_pmf_marginals \<mu> U) {w. alpha w F x = w x})"
      using finU by (intro measure_UNION_le) auto
    also have "... \<le> (\<Sum>x\<in>U. q x)"
      by (intro sum_mono) (simp add: probx)
    finally show ?thesis .
  qed

  have "measure_pmf.prob (w_pmf_marginals \<mu> U) {w. has_unique_minimizer F w} =
    1 - measure_pmf.prob (w_pmf_marginals \<mu> U) {w. \<not> has_unique_minimizer F w}"
  proof -
    have set_eq:
      "{w. has_unique_minimizer F w} =
       space (measure_pmf (w_pmf_marginals \<mu> U)) - {w. \<not> has_unique_minimizer F w}"
      by auto
    have meas[simp]:
      "{w. \<not> has_unique_minimizer F w} \<in> sets (measure_pmf (w_pmf_marginals \<mu> U))"
      by auto
    show ?thesis
      using measure_pmf.prob_compl set_eq by auto
  qed
  also have "... \<ge> 1 - (\<Sum>x\<in>U. q x)"
    using bad_upper_bound by simp
  finally show ?thesis .
qed

definition w_pmf_set :: "nat set \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> nat) pmf" where
  "w_pmf_set W U = Pi_pmf U (0::nat) (\<lambda>_. pmf_of_set W)"

definition w_pmf_sets :: "('a \<Rightarrow> nat set) \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> nat) pmf" where
  "w_pmf_sets W U = Pi_pmf U (0::nat) (\<lambda>i. pmf_of_set (W i))"

lemma w_pmf_sets_eq_marginals:
  "w_pmf_sets W U = w_pmf_marginals (\<lambda>i. pmf_of_set (W i)) U"
  by (simp add: w_pmf_sets_def w_pmf_marginals_def)

lemma w_pmf_sets_const_eq:
  "w_pmf_sets (\<lambda>_. W0) U = w_pmf_set W0 U"
  by (simp add: w_pmf_sets_def w_pmf_set_def)

lemma pmf_of_set_le_inv_card:
  assumes "finite W" "W \<noteq> {}"
  shows "measure_pmf.prob (pmf_of_set W) {k} \<le> 1 / real (card W)"
proof -
  have eq: "measure_pmf.prob (pmf_of_set W) {k} =
    real (card (W \<inter> {k})) / real (card W)"
    using assms by (simp add: measure_pmf_of_set)
  show ?thesis
  proof (cases "k \<in> W")
    case True
    then have "W \<inter> {k} = {k}" by simp
    with eq show ?thesis
      using assms by simp
  next
    case False
    then have "W \<inter> {k} = {}" by simp
    with eq show ?thesis
      using assms by simp
  qed
qed

corollary isolation_lemma_variable_sets:
  fixes U :: "'a set"
    and F :: "'a set set"
    and W :: "'a \<Rightarrow> nat set"
  assumes finU: "finite U"
      and Fsub: "F \<subseteq> Pow U"
      and Fne: "F \<noteq> {}"
      and finW: "\<forall>x\<in>U. finite (W x)"
      and Wne: "\<forall>x\<in>U. W x \<noteq> {}"
  shows "measure_pmf.prob (w_pmf_sets W U) {w. has_unique_minimizer F w}
         \<ge> 1 - (\<Sum>x\<in>U. 1 / real (card (W x)))"
proof -
  let ?\<mu> = "\<lambda>i. pmf_of_set (W i)"
  let ?q = "\<lambda>x. 1 / real (card (W x))"
  have "measure_pmf.prob (w_pmf_marginals ?\<mu> U) {w. has_unique_minimizer F w}
        \<ge> 1 - (\<Sum>x\<in>U. ?q x)"
  proof (rule isolation_lemma_countable_marginals)
    show "finite U" by (rule finU)
    show "F \<subseteq> Pow U" by (rule Fsub)
    show "F \<noteq> {}" by (rule Fne)
    show "\<forall>x\<in>U. 0 \<le> ?q x"
      using finW Wne by simp
    show "\<forall>x\<in>U. \<forall>k. measure_pmf.prob (?\<mu> x) {k} \<le> ?q x"
      using finW Wne by (simp add: pmf_of_set_le_inv_card)
  qed
  then show ?thesis
    unfolding w_pmf_sets_eq_marginals by simp
qed

corollary isolation_lemma_uniform_set:
  fixes U :: "'a set"
    and F :: "'a set set"
    and W :: "nat set"
  assumes "finite U" "F \<subseteq> Pow U" "F \<noteq> {}" "finite W" "W \<noteq> {}"
  shows "measure_pmf.prob (w_pmf_set W U) {w. has_unique_minimizer F w}
         \<ge> 1 - real (card U) / real (card W)"
proof -
  have "measure_pmf.prob (w_pmf_sets (\<lambda>_. W) U) {w. has_unique_minimizer F w}
        \<ge> 1 - (\<Sum>x\<in>U. 1 / real (card W))"
    using assms
    by (intro isolation_lemma_variable_sets) auto
  moreover have "(\<Sum>x\<in>U. 1 / real (card W)) = real (card U) / real (card W)"
    using assms(1) by simp
  ultimately show ?thesis
    unfolding w_pmf_sets_const_eq by simp
qed

corollary isolation_lemma_variable_sets_min_card:
  assumes finU: "finite U"
      and Fsub: "F \<subseteq> Pow U"
      and Fne: "F \<noteq> {}"
      and finW: "\<forall>x\<in>U. finite (W x)"
      and Wne: "\<forall>x\<in>U. W x \<noteq> {}"
      and Nge: "N \<ge> 1"
      and minN: "\<forall>x\<in>U. N \<le> card (W x)"
  shows "measure_pmf.prob (w_pmf_sets W U) {w. has_unique_minimizer F w}
         \<ge> 1 - real (card U) / real N"
proof -
  have bound:
    "measure_pmf.prob (w_pmf_sets W U) {w. has_unique_minimizer F w}
     \<ge> 1 - (\<Sum>x\<in>U. 1 / real (card (W x)))"
    by (rule isolation_lemma_variable_sets[where W=W, OF finU Fsub Fne finW Wne])
  have sum_le:
    "(\<Sum>x\<in>U. 1 / real (card (W x))) \<le> (\<Sum>x\<in>U. 1 / real N)"
  proof (rule sum_mono)
    fix x assume xU: "x \<in> U"
    show "1 / real (card (W x)) \<le> 1 / real N"
      using Nge minN xU finW Wne
      by (intro frac_le) (auto simp: card_gt_0_iff)
  qed
  have sumN:
    "(\<Sum>x\<in>U. 1 / real N) = real (card U) / real N"
    using finU by simp
  have "1 - (\<Sum>x\<in>U. 1 / real (card (W x))) \<ge> 1 - real (card U) / real N"
    using sum_le sumN by simp
  with bound show ?thesis
    by simp
qed

end
