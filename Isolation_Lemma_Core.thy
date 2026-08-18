theory Isolation_Lemma_Core
  imports "HOL-Probability.Product_PMF"
begin

(* Combinatorial core: a non-unique minimizer implies some coordinate
   collides with alpha. No probability distribution is assumed. *)

type_synonym 'a weight = "'a \<Rightarrow> nat"
  (* maps each element to a natural-number weight *)

definition wt :: "'a weight \<Rightarrow> 'a set \<Rightarrow> nat" where
  "wt w S = (\<Sum>x\<in>S. w x)"
  (* total weight of a set *)

definition minimizer :: "'a set set \<Rightarrow> 'a weight \<Rightarrow> 'a set \<Rightarrow> bool" where
  "minimizer F w A =
    (A \<in> F \<and> (\<forall>B \<in> F. wt w A \<le> wt w B))"
  (* A has minimal weight in F *)

definition has_unique_minimizer :: "'a set set \<Rightarrow> 'a weight \<Rightarrow> bool" where
  "has_unique_minimizer F w =
    (\<exists>!A \<in> F. minimizer F w A)"
  (* F has exactly one minimizer under w *)

(* nonempty family has at least one minimizer *)
lemma exist_minimizer:
  assumes "F \<noteq> {}"
  obtains A where "A \<in> F" "minimizer F w A"
proof -
  obtain S0 where "S0 \<in> F" using assms by auto
  define m where "m =(LEAST n. \<exists>S\<in>F. wt w S = n) "
  have "\<exists>S \<in> F. wt w S = m"
    unfolding m_def
    apply(rule LeastI_ex)
    using \<open> S0\<in> F \<close> by auto
  then obtain A where "A\<in>F" and Awt: "wt w A = m" by auto
  have "\<forall>B\<in>F. wt w A \<le> wt w B"
  proof 
    fix B assume "B\<in>F"
    have "m \<le> wt w B"
      unfolding m_def
      apply (rule Least_le)
      using \<open>B\<in>F\<close> by auto
    thus "wt w A \<le> wt w B"
      using Awt by simp
  qed
  then show ?thesis using \<open>A\<in>F\<close> that
    unfolding minimizer_def by blast
qed

(* non-uniqueness yields two distinct minimizers *)
lemma no_unique_minimizer:
  assumes "F \<noteq> {}" "\<not> has_unique_minimizer F w"
  obtains A B where "minimizer F w A" "minimizer F w B" "A \<noteq> B" "A \<in> F" "B \<in> F"
proof -
  obtain A where "A\<in>F" "minimizer F w A"
    using exist_minimizer [OF assms(1)] by auto
  then obtain B where "B \<in> F" "minimizer F w B" "B \<noteq> A" 
    using assms(2) unfolding has_unique_minimizer_def by auto
  then show ?thesis
    using \<open>A\<in>F\<close> \<open>minimizer F w A\<close> that by blast
qed

(* two distinct minimizers imply non-uniqueness *)
lemma two_minimizers_not_unique:
  assumes "minimizer F w A" "minimizer F w B" "A \<noteq> B" "A \<in> F" "B \<in> F"
  shows "\<not> has_unique_minimizer F w"
proof
  assume "has_unique_minimizer F w"
  then obtain X where "X \<in> F" "minimizer F w X"
    "\<forall>Y. Y \<in> F \<and> minimizer F w Y \<longrightarrow> Y = X"
    unfolding has_unique_minimizer_def by auto
  hence "A = X" "B = X" using assms(1,2,4,5) by auto
  thus False using assms(3) by simp
qed

(* non-unique iff there exist two distinct minimizers *)
lemma not_unique_iff_exist_two:
  assumes "F \<noteq> {}"
  shows "\<not> has_unique_minimizer F w \<longleftrightarrow>
    (\<exists>A B. A \<in> F \<and> B \<in> F \<and> minimizer F w A \<and> minimizer F w B \<and> A \<noteq> B)"
  by (metis assms no_unique_minimizer two_minimizers_not_unique)

(* all minimizers have equal weight *)
lemma minimizers_same_weight:
  assumes "minimizer F w A" "minimizer F w B"
  shows "wt w A = wt w B"
  using assms unfolding minimizer_def by (meson order_antisym le_cases order_trans)

(* alpha(x): least weight without x minus least residual weight with x *)
definition alpha :: "('a \<Rightarrow> nat) \<Rightarrow> 'a set set \<Rightarrow> 'a \<Rightarrow> nat" where
  "alpha w F x =
     (LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt w S = n)
   - (LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n)"

(* if B minimizes and x notin B, the outer LEAST equals wt w B *)
lemma minimizer_B_eq_least_not_in:
  assumes "minimizer F w B" "x \<notin> B"
  shows "(LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt w S = n) = wt w B"
proof -
  have B_inF: "B \<in> F" and B_le: "\<forall>S\<in>F. wt w B \<le> wt w S"
    using assms(1) unfolding minimizer_def by auto
  have witness: "\<exists>S\<in>F. x \<notin> S \<and> wt w S = wt w B"
    using B_inF assms(2) by auto
  have least: "\<And>n. (\<exists>S\<in>F. x \<notin> S \<and> wt w S = n) \<Longrightarrow> wt w B \<le> n"
    using B_le by auto
  show ?thesis
    apply (rule Least_equality)
    using witness least by auto
qed

(* if x in S then wt w S = wt w (S - {x}) + w x *)
lemma wt_split_point:
  assumes "finite S" "x \<in> S"
  shows "wt w S = wt w (S - {x}) + w x"
  using assms unfolding wt_def by (simp add: sum.remove)

(* if A minimizes and x in A, the residual LEAST equals wt w (A - {x}) *)
lemma minimizer_A_eq_least_in_residual:
  assumes "finite U" "F \<subseteq> Pow U" "minimizer F w A" "x \<in> A"
  shows "(LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n) = wt w (A - {x})"
proof -
  have A_inF: "A \<in> F" and A_le: "\<forall>S\<in>F. wt w A \<le> wt w S"
    using assms(3) unfolding minimizer_def by auto
  have AU: "A \<subseteq> U" using A_inF assms(2) by auto
  have finA: "finite A" using AU assms(1) finite_subset by auto
  have witness: "\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = wt w (A - {x})"
    using A_inF assms(4) by auto

  have least: "\<And>n. (\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n) \<Longrightarrow> wt w (A - {x}) \<le> n"
  proof - 
    fix n assume "\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n"
    then obtain S where Sin: "S\<in>F" and xin: "x\<in>S" and Sres: "wt w (S - {x}) = n" by auto

    have SU: "S \<subseteq> U" using Sin assms(2) by auto
    have finS: "finite S" using SU assms(1) finite_subset by auto
    have "wt w A \<le> wt w S" using A_le Sin by blast
    hence "wt w (A - {x}) + w x \<le> wt w (S - {x}) + w x"
      using wt_split_point[OF finA assms(4)] wt_split_point[OF finS xin] by simp
    thus "wt w (A - {x}) \<le> n" using Sres by simp
  qed
  show ?thesis
    apply (rule Least_equality)
    using witness apply blast
    using least by simp
qed

(* weights that agree on S give the same total weight *)
lemma wt_cong_on:
  assumes "\<And>y. y \<in> S \<Longrightarrow> w y = w' y"
  shows "wt w S = wt w' S"
  unfolding wt_def by (rule sum.cong) (use assms in auto)

(* alpha depends only on weights on U - {x} *)
lemma alpha_independent_of_coord:
  assumes "finite U" "F \<subseteq> Pow U" "x \<in> U"
  shows "\<forall>w w'. (\<forall>y\<in>U - {x}. w y = w' y) \<longrightarrow> alpha (w :: 'a \<Rightarrow> nat) F x = alpha w' F x"
proof (intro allI impI)
  fix w w' :: "'a \<Rightarrow> nat"
  assume agree: "\<forall>y\<in>U - {x}. w y = w' y"
  have F_sub: "F \<subseteq> Pow U" using assms by auto
  have eq1: "\<And>n. (\<exists>S\<in>F. x \<notin> S \<and> wt w S = n) \<longleftrightarrow> (\<exists>S\<in>F. x \<notin> S \<and> wt w' S = n)"
  proof(intro allI iffI)
    fix n :: nat
    assume "\<exists>S\<in>F. x \<notin> S \<and> wt w S = n"
    then obtain S where S: "S\<in>F" "x \<notin> S" "wt w S = n" by auto
    from F_sub S(1) have "S \<subseteq> U" by auto
    with S(2) have "S \<subseteq> U - {x}" by auto
    hence "wt w S = wt w' S" using agree
      by (metis Diff_iff diff_shunt empty_iff wt_cong_on) 
    show "\<exists>S\<in>F. x \<notin> S \<and> wt w' S = n"
      using S \<open>wt w S = wt w' S\<close> by auto
  next
    fix n :: nat
    assume "\<exists>S\<in>F. x \<notin> S \<and> wt w' S = n"
    then obtain S where S: "S\<in>F" "x \<notin> S" "wt w' S = n" by auto
    from F_sub S(1) have "S \<subseteq> U" by auto
    with S(2) have "S \<subseteq> U - {x}" by auto
    hence "wt w' S = wt w S" using agree
      by (metis Diff_iff diff_shunt empty_iff wt_cong_on) 
    show "\<exists>S\<in>F. x \<notin> S \<and> wt w S = n"
      using S \<open>wt w' S = wt w S\<close> by auto
  qed

  have eq2: "\<And>n. (\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n) \<longleftrightarrow> (\<exists>S\<in>F. x \<in> S \<and> wt w' (S - {x}) = n)"
  proof(intro allI iffI)
    fix n :: nat
    assume "\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n"
    then obtain S where S: "S\<in>F" "x \<in> S" "wt w (S - {x}) = n" by auto
    from F_sub S(1) have "S \<subseteq> U" by auto
    hence "S - {x} \<subseteq> U - {x}" by auto
    hence "wt w (S - {x}) = wt w' (S - {x})" using agree
      by (metis Diff_iff diff_shunt empty_iff wt_cong_on) 
    show "\<exists>S\<in>F. x \<in> S \<and> wt w' (S - {x}) = n"
      using S \<open>wt w (S - {x}) = wt w' (S - {x})\<close> by auto
  next
    fix n :: nat
    assume "\<exists>S\<in>F. x \<in> S \<and> wt w' (S - {x}) = n"
    then obtain S where S: "S\<in>F" "x \<in> S" "wt w' (S - {x}) = n" by auto
    from F_sub S(1) have "S \<subseteq> U" by auto
    hence "S - {x} \<subseteq> U - {x}" by auto
    hence "wt w' (S - {x}) = wt w (S - {x})" using agree
      by (metis Diff_iff diff_shunt empty_iff wt_cong_on) 
    show "\<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n"
      using S \<open>wt w' (S - {x}) = wt w (S - {x})\<close> by auto
  qed
  have A:
    "(LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt w S = n)
     = (LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt w' S = n)"
    by (simp add: eq1)

  have B:
    "(LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n)
     = (LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt w' (S - {x}) = n)"
    by (simp add: eq2)

  show "alpha w F x = alpha w' F x"
    unfolding alpha_def by (simp add: A B)
qed


(* two minimizers and x in A - B imply alpha w F x = w x *)
lemma two_minimizers_alpha_eq:
  assumes "finite U" "F \<subseteq> Pow U"
          "A \<in> F" "B \<in> F"
          "minimizer F w A" "minimizer F w B"
          "x \<in> A - B"
  shows "alpha w F x = w x"
proof -
  have x_in: "x \<in> A" and x_out: "x \<notin> B" using assms(7) by auto
  have Least_out: "(LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt w S = n) = wt w B"
    by (simp add: assms(6) minimizer_B_eq_least_not_in x_out)
  have Least_in: "(LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt w (S - {x}) = n) = wt w (A - {x})"
    using assms(1,2,5) minimizer_A_eq_least_in_residual x_in
    by fastforce
  have eqAB: "wt w A = wt w B"
    using assms(5,6) minimizers_same_weight by auto
  have finA: "finite A" using assms(1,2,3)
    by (meson Pow_iff rev_finite_subset subset_iff)
  have splitA: "wt w A = wt w (A - {x}) + w x"
    by (simp add: finA wt_split_point x_in)
  show ?thesis
    by (metis (mono_tags, lifting) Least_in Least_out
        add_diff_cancel_left' alpha_def eqAB
        splitA)
qed

(* alpha is measurable in the U - {x} coordinates *)
lemma alpha_measurable:
  assumes "finite U" "F \<subseteq> Pow U" "x \<in> U"
  shows "(\<lambda>f. alpha (\<lambda>y. if y \<in> U-{x} then f y else 0) F x) 
         \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
proof - 
  have wt_meas: "\<And>S. finite S \<Longrightarrow> S \<subseteq> U \<Longrightarrow>
    (\<lambda>f. wt (\<lambda>y. if y \<in> U-{x} then f y else (0::nat)) S) 
    \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
  proof -
    fix S :: "'a set"
    assume "finite S" "S \<subseteq> U"
    have "(\<lambda>f. wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S) 
        = (\<lambda>f. \<Sum>y\<in>S. if y \<in> U-{x} then f y else 0)"
      unfolding wt_def by auto
    also have "... \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
    proof (rule measurable_sum_nat)
      fix y assume "y \<in> S"
      show "(\<lambda>f. if y \<in> U-{x} then f y else 0) 
            \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
      proof (cases "y \<in> U-{x}")
        case True
        then show ?thesis
          by (auto simp: measurable_count_space_eq2)
      next
        case False
        then have eq: "(\<lambda>f. if y \<in> U-{x} then f y else 0) = (\<lambda>f. 0)"
          by auto
        show ?thesis
          unfolding eq
          by (rule measurable_count_space_const)
      qed
    qed
    then show "(\<lambda>f. wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S) 
            \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
      by (simp add: wt_def) 
  qed

  have pred_for_S: "\<And>S n. S \<in> F \<Longrightarrow>
    Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
      (\<lambda>f. x \<notin> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S = n)"
  proof -
    fix S n assume "S \<in> F"
    from assms(2) \<open>S \<in> F\<close> have "S \<subseteq> U" by auto
    from assms(1) \<open>S \<subseteq> U\<close> have "finite S"
      by (simp add: finite_subset)
    show "Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
            (\<lambda>f. x \<notin> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S = n)"
      using wt_meas[OF \<open>finite S\<close> \<open>S \<subseteq> U\<close>]
      by (auto intro: Measurable.pred_intros_logic simp: measurable_count_space_eq2)
  qed
  have finite_F: "finite F"
    using assms(1,2) finite_subset by auto  
  have pred_exist_1: "\<And>n. Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
                        (\<lambda>f. \<exists>S\<in>F. x \<notin> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S = n)"
  proof -
    fix n
    show "Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
            (\<lambda>f. \<exists>S\<in>F. x \<notin> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S = n)"
      apply (rule Measurable.pred_intros_finite(4)[OF finite_F])
      using pred_for_S by auto
  qed

  have least_1_meas: "(\<lambda>f. LEAST n. \<exists>S\<in>F. x \<notin> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) S = n)
                     \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
    using Measurable.measurable_Least[OF pred_exist_1] .

  have pred_for_S_2: "\<And>S n. S \<in> F \<Longrightarrow>
    Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
      (\<lambda>f. x \<in> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) (S-{x}) = n)"
  proof -
    fix S n assume "S \<in> F"
    from assms(2) \<open>S \<in> F\<close> have "S \<subseteq> U" by auto
    from assms(1) \<open>S \<subseteq> U\<close> have "finite S"
      by (simp add: finite_subset)
    have "finite (S-{x})" using \<open>finite S\<close> by auto
    have "S-{x} \<subseteq> U" using \<open>S \<subseteq> U\<close> by auto
    
    show "Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
            (\<lambda>f. x \<in> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) (S-{x}) = n)"
      using wt_meas[OF \<open>finite (S-{x})\<close> \<open>S-{x} \<subseteq> U\<close>]
      by (auto intro: Measurable.pred_intros_logic simp: measurable_count_space_eq2)
  qed
  
  have pred_exist_2: "\<And>n. Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
                        (\<lambda>f. \<exists>S\<in>F. x \<in> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) (S-{x}) = n)"
  proof -
    fix n
    show "Measurable.pred (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV))
            (\<lambda>f. \<exists>S\<in>F. x \<in> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) (S-{x}) = n)"
      apply (rule Measurable.pred_intros_finite(4)[OF finite_F])
      using pred_for_S_2 by auto
  qed
  
  have least_2_meas: "(\<lambda>f. LEAST n. \<exists>S\<in>F. x \<in> S \<and> wt (\<lambda>y. if y \<in> U-{x} then f y else 0) (S-{x}) = n)
                     \<in> (Pi\<^sub>M (U-{x}) (\<lambda>_. count_space UNIV)) \<rightarrow>\<^sub>M (count_space UNIV)"
    using Measurable.measurable_Least[OF pred_exist_2] .

  show ?thesis
    unfolding alpha_def
    using least_1_meas least_2_meas
    by (simp add: measurable_count_space_eq2)
qed

(* If the minimizer is not unique, some coordinate collides with alpha. *)
lemma not_unique_imp_collision:
  assumes "finite U" "F \<subseteq> Pow U" "F \<noteq> {}" "\<not> has_unique_minimizer F w"
  obtains x where "x \<in> U" "alpha w F x = w x"
proof -
  from assms(4) obtain A B where
    Ain: "A \<in> F" and Bin: "B \<in> F"
    and Amin: "minimizer F w A" and Bmin: "minimizer F w B"
    and neq: "A \<noteq> B"
    using not_unique_iff_exist_two[OF assms(3)] by blast
  from neq have "A - B \<noteq> {} \<or> B - A \<noteq> {}" by blast
  then consider (AB) "A - B \<noteq> {}" | (BA) "B - A \<noteq> {}" by blast
  then show ?thesis
  proof cases
    case AB
    then obtain x where xAB: "x \<in> A - B" by blast
    have "A \<subseteq> U" using Ain assms(2) by blast
    with xAB have "x \<in> U" by blast
    moreover have "alpha w F x = w x"
      using two_minimizers_alpha_eq[OF assms(1,2) Ain Bin Amin Bmin xAB] .
    ultimately show ?thesis using that by blast
  next
    case BA
    then obtain x where xBA: "x \<in> B - A" by blast
    have "B \<subseteq> U" using Bin assms(2) by blast
    with xBA have "x \<in> U" by blast
    moreover have "alpha w F x = w x"
      using two_minimizers_alpha_eq[OF assms(1,2) Bin Ain Bmin Amin xBA] .
    ultimately show ?thesis using that by blast
  qed
qed

lemma not_unique_subset_alpha_collision:
  assumes "finite U" "F \<subseteq> Pow U" "F \<noteq> {}"
  shows "{w. \<not> has_unique_minimizer F w} \<subseteq> (\<Union>x\<in>U. {w. alpha w F x = w x})"
proof
  fix w
  assume "w \<in> {w. \<not> has_unique_minimizer F w}"
  then have "\<not> has_unique_minimizer F w" by simp
  then obtain x where "x \<in> U" "alpha w F x = w x"
    by (rule not_unique_imp_collision[OF assms])
  then show "w \<in> (\<Union>x\<in>U. {w. alpha w F x = w x})"
    by blast
qed

end
