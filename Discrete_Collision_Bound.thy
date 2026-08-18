theory Discrete_Collision_Bound
  imports "HOL-Probability.Independent_Family"
          "HOL-Probability.Probability_Mass_Function"
begin

(* Independence plus a point-mass bound imply P(X = Y) <= q.
   Independent of Isolation Lemma; supports may be infinite. *)
lemma indep_var_eq_le:
  fixes X Y :: "'a \<Rightarrow> nat"
  assumes ps: "prob_space M"
      and indep: "prob_space.indep_var M (count_space UNIV) X (count_space UNIV) Y"
      and qnonneg: "0 \<le> q"
      and qbound: "\<And>k. measure M {s \<in> space M. X s = k} \<le> q"
  shows "measure M {s \<in> space M. X s = Y s} \<le> q"
proof -
  interpret prob_space M by (rule ps)
  have rvX: "random_variable (count_space UNIV) X"
    by (rule indep_var_rv1[OF indep])
  have rvY: "random_variable (count_space UNIV) Y"
    by (rule indep_var_rv2[OF indep])

  have Xk_sets: "{s \<in> space M. X s = k} \<in> sets M" for k
  proof -
    have "{s \<in> space M. X s = k} = X -` {k} \<inter> space M" by blast
    also have "... \<in> sets M"
      using rvX by (simp add: measurable_sets)
    finally show ?thesis .
  qed
  have Yk_sets: "{s \<in> space M. Y s = k} \<in> sets M" for k
  proof -
    have "{s \<in> space M. Y s = k} = Y -` {k} \<inter> space M" by blast
    also have "... \<in> sets M"
      using rvY by (simp add: measurable_sets)
    finally show ?thesis .
  qed
  have C_sets: "{s \<in> space M. X s = k \<and> Y s = k} \<in> sets M" for k
  proof -
    have "{s \<in> space M. X s = k \<and> Y s = k} =
      {s \<in> space M. X s = k} \<inter> {s \<in> space M. Y s = k}"
      by blast
    then show ?thesis
      using Xk_sets[of k] Yk_sets[of k] by simp
  qed

  have k_sets: "{k} \<in> sets (count_space UNIV)" for k
    by simp
  have splitk: "prob {s \<in> space M. X s = k \<and> Y s = k} =
    prob {s \<in> space M. X s = k} * prob {s \<in> space M. Y s = k}" for k
  proof -
    have "prob {s \<in> space M. X s \<in> {k} \<and> Y s \<in> {k}} =
      prob {s \<in> space M. X s \<in> {k}} * prob {s \<in> space M. Y s \<in> {k}}"
      by (rule prob_indep_random_variable[OF indep k_sets k_sets])
    moreover have "{s \<in> space M. X s \<in> {k} \<and> Y s \<in> {k}} =
      {s \<in> space M. X s = k \<and> Y s = k}"
      by blast
    moreover have "{s \<in> space M. X s \<in> {k}} = {s \<in> space M. X s = k}"
      by blast
    moreover have "{s \<in> space M. Y s \<in> {k}} = {s \<in> space M. Y s = k}"
      by blast
    ultimately show ?thesis
      by simp
  qed

  have C_le: "emeasure M {s \<in> space M. X s = k \<and> Y s = k}
      \<le> ennreal q * emeasure M {s \<in> space M. Y s = k}" for k
  proof -
    have "emeasure M {s \<in> space M. X s = k \<and> Y s = k} =
      ennreal (prob {s \<in> space M. X s = k} *
               prob {s \<in> space M. Y s = k})"
      using splitk C_sets[of k] by (simp add: emeasure_eq_measure)
    also have "... =
      ennreal (prob {s \<in> space M. X s = k}) *
      ennreal (prob {s \<in> space M. Y s = k})"
      by (simp add: ennreal_mult measure_nonneg)
    also have "... \<le> ennreal q * ennreal (prob {s \<in> space M. Y s = k})"
      using qbound[of k] qnonneg
      by (intro mult_right_mono) simp_all
    also have "... = ennreal q * emeasure M {s \<in> space M. Y s = k}"
      using Yk_sets[of k] by (simp add: emeasure_eq_measure)
    finally show ?thesis .
  qed

  have unionC:
    "(\<Union>k. {s \<in> space M. X s = k \<and> Y s = k}) = {s \<in> space M. X s = Y s}"
  proof
    show "(\<Union>k. {s \<in> space M. X s = k \<and> Y s = k}) \<subseteq> {s \<in> space M. X s = Y s}"
    proof
      fix s
      assume "s \<in> (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k})"
      then obtain k where "s \<in> space M" "X s = k" "Y s = k"
        by blast
      then show "s \<in> {s \<in> space M. X s = Y s}"
        by simp
    qed
  next
    show "{s \<in> space M. X s = Y s} \<subseteq> (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k})"
    proof
      fix s
      assume "s \<in> {s \<in> space M. X s = Y s}"
      then have "s \<in> space M" and "X s = Y s" by simp_all
      then have "s \<in> {t \<in> space M. X t = X s \<and> Y t = X s}"
        by simp
      then show "s \<in> (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k})"
        by blast
    qed
  qed

  have unionY:
    "(\<Union>k. {s \<in> space M. Y s = k}) = space M"
  proof
    show "(\<Union>k. {s \<in> space M. Y s = k}) \<subseteq> space M"
      by blast
  next
    show "space M \<subseteq> (\<Union>k. {s \<in> space M. Y s = k})"
    proof
      fix s
      assume "s \<in> space M"
      then have "s \<in> {t \<in> space M. Y t = Y s}"
        by simp
      then show "s \<in> (\<Union>k. {s \<in> space M. Y s = k})"
        by blast
    qed
  qed

  have disjC: "disjoint_family (\<lambda>k. {s \<in> space M. X s = k \<and> Y s = k})"
    unfolding disjoint_family_on_def
  proof (intro ballI impI)
    fix m n :: nat
    assume "m \<noteq> n"
    show "{s \<in> space M. X s = m \<and> Y s = m} \<inter>
          {s \<in> space M. X s = n \<and> Y s = n} = {}"
      using \<open>m \<noteq> n\<close> by blast
  qed

  have disjY: "disjoint_family (\<lambda>k. {s \<in> space M. Y s = k})"
    unfolding disjoint_family_on_def
  proof (intro ballI impI)
    fix m n :: nat
    assume "m \<noteq> n"
    show "{s \<in> space M. Y s = m} \<inter> {s \<in> space M. Y s = n} = {}"
      using \<open>m \<noteq> n\<close> by blast
  qed

  have intC:
    "emeasure M (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k}) =
     (\<integral>\<^sup>+ k. emeasure M {s \<in> space M. X s = k \<and> Y s = k} \<partial>count_space UNIV)"
    by (rule emeasure_UN_countable) (simp_all add: C_sets disjC)
  have intY:
    "emeasure M (\<Union>k. {s \<in> space M. Y s = k}) =
     (\<integral>\<^sup>+ k. emeasure M {s \<in> space M. Y s = k} \<partial>count_space UNIV)"
    by (rule emeasure_UN_countable) (simp_all add: Yk_sets disjY)

  have "emeasure M {s \<in> space M. X s = Y s} =
    emeasure M (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k})"
    by (simp add: unionC)
  also have "... =
    (\<integral>\<^sup>+ k. emeasure M {s \<in> space M. X s = k \<and> Y s = k} \<partial>count_space UNIV)"
    by (rule intC)
  also have "... \<le>
    (\<integral>\<^sup>+ k. ennreal q * emeasure M {s \<in> space M. Y s = k} \<partial>count_space UNIV)"
    by (rule nn_integral_mono) (rule C_le)
  also have "... =
    ennreal q * (\<integral>\<^sup>+ k. emeasure M {s \<in> space M. Y s = k} \<partial>count_space UNIV)"
    by (simp add: nn_integral_cmult)
  also have "... = ennreal q * emeasure M (\<Union>k. {s \<in> space M. Y s = k})"
    by (simp add: intY)
  also have "... = ennreal q * emeasure M (space M)"
    by (simp add: unionY)
  also have "... = ennreal q"
    by (simp add: emeasure_space_1)
  finally have "emeasure M {s \<in> space M. X s = Y s} \<le> ennreal q" .
  moreover have "{s \<in> space M. X s = Y s} \<in> sets M"
  proof -
    have "{s \<in> space M. X s = Y s} =
      (\<Union>k. {s \<in> space M. X s = k \<and> Y s = k})"
      by (simp add: unionC)
    also have "... \<in> sets M"
      using C_sets by (intro sets.countable_UN) (simp add: image_subset_iff)
    finally show ?thesis .
  qed
  ultimately have "ennreal (prob {s \<in> space M. X s = Y s}) \<le> ennreal q"
    by (simp add: emeasure_eq_measure)
  then show ?thesis
    using qnonneg by simp
qed

lemma measure_pmf_indep_var_eq_le:
  fixes X Y :: "'a \<Rightarrow> nat"
  assumes indep: "prob_space.indep_var (measure_pmf p)
                    (count_space UNIV) X (count_space UNIV) Y"
      and qnonneg: "0 \<le> q"
      and qbound: "\<And>k. measure_pmf.prob p {s. X s = k} \<le> q"
  shows "measure_pmf.prob p {s. X s = Y s} \<le> q"
proof -
  have "measure (measure_pmf p) {s \<in> space (measure_pmf p). X s = Y s} \<le> q"
  proof (rule indep_var_eq_le)
    show "prob_space (measure_pmf p)"
      by (rule prob_space_measure_pmf)
    show "prob_space.indep_var (measure_pmf p)
            (count_space UNIV) X (count_space UNIV) Y"
      by (rule indep)
    show "0 \<le> q"
      by (rule qnonneg)
    fix k
    show "measure (measure_pmf p) {s \<in> space (measure_pmf p). X s = k} \<le> q"
      using qbound[of k] by simp
  qed
  then show ?thesis
    by simp
qed

end
