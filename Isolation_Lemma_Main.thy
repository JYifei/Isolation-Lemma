theory Isolation_Lemma_Main
  imports Isolation_Lemma_General
begin

(* Classical Isolation Lemma: independent uniform weights on {1..N}. *)
definition w_pmf :: "nat \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> nat) pmf" where
  "w_pmf N U =
     (Pi_pmf U (0::nat) (\<lambda>_. pmf_of_set {1..N}))"

lemma w_pmf_eq_w_pmf_marginals:
  "w_pmf N U = w_pmf_marginals (\<lambda>_. pmf_of_set {1..N}) U"
  by (simp add: w_pmf_def w_pmf_marginals_def)

(* Isolation lemma: P(unique minimizer) >= 1 - |U|/N *)
theorem isolation_lemma_main:
  fixes U :: "'a set" and F :: "'a set set" and N :: nat
  assumes "finite U" "F \<subseteq> Pow U" "F \<noteq> {}" "N \<ge> 1"
  shows
    "measure_pmf.prob (w_pmf N U) {w. has_unique_minimizer F w} \<ge> 1 - real (card U) / real N"
proof -
  let ?\<mu> = "\<lambda>_. pmf_of_set {1..N}"
  let ?q = "\<lambda>_ :: 'a. 1 / real N"
  have eq: "w_pmf N U = w_pmf_marginals ?\<mu> U"
    by (simp add: w_pmf_eq_w_pmf_marginals)
  have "measure_pmf.prob (w_pmf_marginals ?\<mu> U) {w. has_unique_minimizer F w}
        \<ge> 1 - (\<Sum>x\<in>U. ?q x)"
  proof (rule isolation_lemma_countable_marginals)
    show "finite U" by (rule assms(1))
    show "F \<subseteq> Pow U" by (rule assms(2))
    show "F \<noteq> {}" by (rule assms(3))
    show "\<forall>x\<in>U. 0 \<le> ?q x"
      using assms(4) by simp
    show "\<forall>x\<in>U. \<forall>k. measure_pmf.prob (?\<mu> x) {k} \<le> ?q x"
    proof (intro ballI allI)
      fix x k assume "x \<in> U"
      have fin: "finite {1..N}" by simp
      have ne: "{1..N} \<noteq> {}" using assms(4) by simp
      have "measure_pmf.prob (pmf_of_set {1..N}) {k}
            \<le> 1 / real (card {1..N})"
        by (rule pmf_of_set_le_inv_card[OF fin ne])
      also have "card {1..N} = N"
        using assms(4) by simp
      finally show "measure_pmf.prob (?\<mu> x) {k} \<le> ?q x"
        by simp
    qed
  qed
  moreover have "(\<Sum>x\<in>U. ?q x) = real (card U) / real N"
    using assms(1) by simp
  ultimately show ?thesis
    unfolding eq by simp
qed

end
