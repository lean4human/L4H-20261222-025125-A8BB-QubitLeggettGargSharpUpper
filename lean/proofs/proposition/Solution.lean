import Target

open scoped Matrix

theorem tt_LGI_formula (E : tt_Experiment) :
    tt_LGI E = tt_u E 2 +
      E.a * (tt_r E 2 - E.n 2) + E.b * (E.w 2 - tt_dot3 E.w (tt_u E)) := by
  simp [tt_LGI,tt_corr,tt_p12,tt_p23,tt_p13,tt_p1,tt_p2,
    tt_transition12,tt_transition23,tt_sign]
  ring

theorem tt_dot_square_le (v w : tt_V3) :
    tt_dot3 v w ^ 2 ≤ tt_normSq v * tt_normSq w := by
  unfold tt_dot3 tt_normSq
  nlinarith only [sq_nonneg (v 0*w 1-v 1*w 0),
    sq_nonneg (v 0*w 2-v 2*w 0), sq_nonneg (v 1*w 2-v 2*w 1)]

theorem tt_qubit_LGI_upper (E : tt_Experiment) (h : tt_Valid E) :
    tt_LGI E ≤ 3/2 := by
  let x := tt_u E 2
  let d : tt_V3 := fun i => (if i = 2 then 1 else 0) - tt_u E i
  let g : tt_V3 := fun i => E.R 2 i - (if i = 2 then 1 else 0)
  have hcol : tt_normSq (tt_u E) = 1 := by
    have hh := congrArg (fun M : tt_R3 => M 2 2) h.2.1
    simp [Matrix.mul_apply,Fin.sum_univ_three,tt_u,tt_normSq] at hh ⊢
    nlinarith only [hh]
  have hrows : E.R * E.R.transpose = 1 := mul_eq_one_comm.mp h.2.1
  have hrow : E.R 2 0^2+E.R 2 1^2+E.R 2 2^2=1 := by
    have hh := congrArg (fun M : tt_R3 => M 2 2) hrows
    simp [Matrix.mul_apply,Fin.sum_univ_three] at hh
    nlinarith only [hh]
  have hd : tt_normSq d = 2-2*x := by
    unfold tt_normSq d x
    norm_num
    unfold tt_normSq at hcol
    nlinarith only [hcol]
  have hg : tt_normSq g = 2-2*x := by
    unfold tt_normSq g x tt_u
    norm_num
    nlinarith only [hrow]
  have hnon : 0 ≤ 2-2*x := by
    rw [← hd]
    unfold tt_normSq
    positivity
  let s := Real.sqrt (2-2*x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = 2-2*x := Real.sq_sqrt hnon
  have hdotd : E.w 2 - tt_dot3 E.w (tt_u E) = tt_dot3 E.w d := by
    simp [tt_dot3,d]
    ring
  have hdotg : tt_r E 2-E.n 2 = tt_dot3 E.n g := by
    simp [tt_dot3,g,tt_r,tt_t,tt_u]
    ring
  have hwbound : |tt_dot3 E.w d| ≤ s := by
    have hh := tt_dot_square_le E.w d
    rw [h.2.2.2.1,one_mul,hd,← hss] at hh
    exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by simpa [sq_abs] using hh)
  have hnbound : |tt_dot3 E.n g| ≤ s := by
    have hh := tt_dot_square_le E.n g
    rw [hg,← hss] at hh
    have hmul := mul_le_mul_of_nonneg_right h.1 (sq_nonneg s)
    rw [one_mul] at hmul
    exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by simpa [sq_abs] using hh.trans hmul)
  have hab : E.a * tt_dot3 E.n g ≤ |E.a| * s := by
    calc
      E.a * tt_dot3 E.n g ≤ |E.a * tt_dot3 E.n g| := le_abs_self _
      _ = |E.a| * |tt_dot3 E.n g| := abs_mul _ _
      _ ≤ |E.a| * s := mul_le_mul_of_nonneg_left hnbound (abs_nonneg _)
  have hbb : E.b * tt_dot3 E.w d ≤ E.b * s :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hwbound) h.2.2.2.2.1
  have hconv := mul_le_mul_of_nonneg_right h.2.2.2.2.2 hs
  rw [one_mul,add_mul] at hconv
  rw [tt_LGI_formula,hdotd,hdotg]
  change x + E.a * tt_dot3 E.n g + E.b * tt_dot3 E.w d ≤ 3/2
  nlinarith only [hab,hbb,hconv,hss,sq_nonneg (s-1)]

noncomputable def optimalQubitLGI : tt_Experiment :=
  let s := Real.sqrt 3 / 2
  { n := 0
    R := !![1/2,0,s;0,1,0;-s,0,1/2]
    w := ![-s,0,1/2]
    a := 0
    b := 1 }

theorem tt_LGI_attained : tt_Valid optimalQubitLGI ∧ tt_LGI optimalQubitLGI=3/2 := by
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · norm_num [optimalQubitLGI,tt_normSq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [optimalQubitLGI,Matrix.mul_apply,Fin.sum_univ_three] <;> nlinarith only [hs]
  · simp [optimalQubitLGI,Matrix.det_fin_three]
    nlinarith only [hs]
  · simp [optimalQubitLGI,tt_normSq]
    nlinarith only [hs]
  · norm_num [optimalQubitLGI]
  · norm_num [optimalQubitLGI]
  · rw [tt_LGI_formula]
    simp [optimalQubitLGI,tt_u,tt_dot3]
    nlinarith only [hs]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨tt_qubit_LGI_upper,⟨optimalQubitLGI,tt_LGI_attained⟩⟩

