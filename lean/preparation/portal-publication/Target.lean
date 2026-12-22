import Mathlib

open scoped Matrix


abbrev tt_V3 := Fin 3 → ℝ
abbrev tt_R3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def tt_normSq (v : tt_V3) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

noncomputable def tt_dot3 (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1 + v 2*w 2

noncomputable def tt_transverseDot (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1

structure tt_Experiment where
  n : tt_V3
  R : tt_R3
  w : tt_V3
  a : ℝ
  b : ℝ

noncomputable def tt_Valid (E : tt_Experiment) : Prop :=
  tt_normSq E.n ≤ 1 ∧ E.R.transpose * E.R = 1 ∧ E.R.det = 1 ∧
  tt_normSq E.w = 1 ∧ 0 ≤ E.b ∧ |E.a| + E.b ≤ 1

noncomputable def tt_u (E : tt_Experiment) : tt_V3 := fun i => E.R i 2

noncomputable def tt_t (E : tt_Experiment) : tt_V3 := fun i => E.R i 0 * E.n 0 + E.R i 1 * E.n 1

noncomputable def tt_r (E : tt_Experiment) : tt_V3 := fun i => tt_t E i + E.n 2 * tt_u E i

noncomputable def tt_sign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def tt_p1 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.n 2)/2

noncomputable def tt_p2 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * tt_r E 2)/2

noncomputable def tt_p3 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.a + tt_sign s * E.b * tt_dot3 E.w (tt_r E))/2

noncomputable def tt_transition12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := (1 + tt_sign s₁*tt_sign s₂*tt_u E 2)/2

noncomputable def tt_transition23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := (1 + tt_sign s₃*E.a + tt_sign s₂*tt_sign s₃*E.b*E.w 2)/2

noncomputable def tt_p12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := tt_p1 E s₁ * tt_transition12 E s₁ s₂

noncomputable def tt_p23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := tt_p2 E s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p123 (E : tt_Experiment) (s₁ s₂ s₃ : Bool) : ℝ := tt_p12 E s₁ s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p13 (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ :=
  tt_p1 E s₁ * (1 + tt_sign s₃ * E.a + tt_sign s₁ * tt_sign s₃ * E.b * tt_dot3 E.w (tt_u E))/2

noncomputable def tt_corr (p : Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, tt_sign a*tt_sign b*p a b

noncomputable def tt_LGI (E : tt_Experiment) : ℝ :=
  tt_corr (tt_p12 E) + tt_corr (tt_p23 E) - tt_corr (tt_p13 E)

def wishpool_target_prop : Prop :=
  (∀ E : tt_Experiment, tt_Valid E → tt_LGI E ≤ 3/2) ∧
  (∃ E : tt_Experiment, tt_Valid E ∧ tt_LGI E = 3/2)
