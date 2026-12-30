import Mathlib

/-!
Finite reversible Markov chains in continuous time: a logarithmic Sobolev inequality with constant `α`
implies exponential decay of relative entropy, `KL(μ_t ‖ π) ≤ exp(-4αt) KL(μ_0 ‖ π)`, and the
Poincaré inequality holds with constant `2α` (Diaconis and Saloff-Coste 1996).
-/

namespace AppliedTheorems.LogSobolevDecay

open Finset Filter Topology
open scoped Matrix.Norms.Operator

section LogSobolev
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- a finite reversible Markov chain in continuous time: jump rates `Q`, reversible law `π` -/
structure RevChain (V : Type*) [Fintype V] where
  Q : V → V → ℝ
  π : V → ℝ
  Q_nonneg : ∀ x y, 0 ≤ Q x y
  π_pos : ∀ x, 0 < π x
  π_sum : ∑ x, π x = 1
  rev : ∀ x y, π x * Q x y = π y * Q y x

variable (C : RevChain V)

noncomputable def dform (f g : V → ℝ) : ℝ := (1/2) * ∑ x, ∑ y, C.π x * C.Q x y * ((f y - f x) * (g y - g x))
noncomputable def mean (f : V → ℝ) : ℝ := ∑ x, C.π x * f x
noncomputable def var (f : V → ℝ) : ℝ := ∑ x, C.π x * (f x - mean C f)^2
noncomputable def ent (h : V → ℝ) : ℝ := (∑ x, C.π x * (h x * Real.log (h x))) - mean C h * Real.log (mean C h)
/-- the logarithmic Sobolev inequality with constant `α` -/
def LSI (α : ℝ) : Prop := ∀ f : V → ℝ, α * ent C (fun x => f x ^ 2) ≤ dform C f f

/-- generator matrix -/
noncomputable def gen : Matrix V V ℝ := fun x y => C.Q x y - if x = y then ∑ z, C.Q x z else 0
/-- distribution at time `t` started from `μ` -/
noncomputable def law (μ : V → ℝ) (t : ℝ) : V → ℝ := Matrix.vecMul μ (NormedSpace.exp (t • gen C))
noncomputable def KL (μ : V → ℝ) : ℝ := ∑ x, μ x * Real.log (μ x / C.π x)

omit [DecidableEq V] in
lemma phi_bound (u : ℝ) (hu : |u| ≤ 1/2) :
    |(1+u) * Real.log (1+u) - u - u^2/2| ≤ 4 * |u|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [sum_range_succ, range_zero, sum_empty, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  set r := -u + u^2/2 + Real.log (1+u) with hr
  have e : (1+u) * Real.log (1+u) - u - u^2/2 = -(u^3/2) + (1+u) * r := by rw [hr]; ring
  have h3 : |r| ≤ 2 * |u|^3 := by
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : (0:ℝ) ≤ |u|^3 := by positivity
    nlinarith
  have h4 : |1+u| ≤ 3/2 := by
    have := abs_le.1 hu
    rw [abs_le]; constructor <;> linarith
  have h5 : |-(u^3/2)| = |u|^3/2 := by rw [abs_neg, abs_div, abs_pow]; norm_num
  have h6 : |(1+u) * r| ≤ 3/2 * (2 * |u|^3) := by
    rw [abs_mul]; exact mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
  have : (0:ℝ) ≤ |u|^3 := by positivity
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [h5]; linarith

omit [DecidableEq V] in
lemma phi_limit (w : ℝ → ℝ) (c : ℝ) (hw : Tendsto w (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun e => ((1 + e * w e) * Real.log (1 + e * w e) - e * w e) / e^2) (𝓝[≠] 0) (𝓝 (c^2/2)) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun e => e * w e) (𝓝[≠] 0) (𝓝 0) := by simpa using he.mul hw
  have main : Tendsto (fun e => ((1 + e * w e) * Real.log (1 + e * w e) - e * w e) / e^2 - (w e)^2/2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hb : Tendsto (fun e => 4 * |e * w e| * (w e)^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hu.abs.const_mul 4).mul (hw.pow 2)
    refine squeeze_zero_norm' ?_ hb
    have : ∀ᶠ e in 𝓝[≠] (0:ℝ), |e * w e| ≤ 1/2 := by
      have := hu.abs
      rw [abs_zero] at this
      exact this.eventually_le_const (by norm_num)
    filter_upwards [this, self_mem_nhdsWithin] with e h1 h2
    have h2' : e ≠ 0 := h2
    have he2 : 0 < e^2 := by positivity
    have key := phi_bound (e * w e) h1
    have eq : ((1 + e * w e) * Real.log (1 + e * w e) - e * w e) / e^2 - (w e)^2/2
        = ((1 + e * w e) * Real.log (1 + e * w e) - e * w e - (e * w e)^2/2) / e^2 := by
      field_simp
    rw [eq, Real.norm_eq_abs, abs_div, abs_of_pos he2, div_le_iff₀ he2]
    refine key.trans (le_of_eq ?_)
    have : |e * w e|^3 = |e * w e| * ((w e)^2 * e^2) := by
      rw [pow_succ', sq_abs]; ring
    rw [this]; ring
  have := main.add ((hw.pow 2).div_const 2)
  simpa using this

/-- log-Sobolev constant at most half the spectral gap -/
theorem two_alpha_le_gap (α : ℝ) (hα : 0 ≤ α) (h : LSI C α) (f : V → ℝ) :
    2 * α * var C f ≤ dform C f f := by
  set g : V → ℝ := fun x => f x - mean C f with hg
  have hmg : ∑ x, C.π x * g x = 0 := by
    simp only [hg, mul_sub, sum_sub_distrib, ← sum_mul, C.π_sum, one_mul]
    exact sub_self _
  have hvar : var C f = ∑ x, C.π x * (g x)^2 := rfl
  have hd : dform C f f = dform C g g := by
    unfold dform
    simp only [hg, sub_sub_sub_cancel_right]
  set W := var C f with hW
  let F : ℝ → ℝ := fun e => ent C (fun x => (1 + e * g x)^2)
  have hmean : ∀ e, mean C (fun x => (1 + e * g x)^2) = 1 + e * (e * W) := by
    intro e
    have : ∀ x, C.π x * (1 + e * g x)^2
        = C.π x + 2 * e * (C.π x * g x) + e^2 * (C.π x * (g x)^2) := fun x => by ring
    unfold mean
    simp only [this, sum_add_distrib, ← mul_sum, C.π_sum, hmg, ← hvar]
    ring
  have hF : ∀ e, F e / e^2
      = (∑ x, C.π x * (((1 + e * (g x * (2 + e * g x))) * Real.log (1 + e * (g x * (2 + e * g x)))
            - e * (g x * (2 + e * g x))) / e^2))
        - ((1 + e * (e * W)) * Real.log (1 + e * (e * W)) - e * (e * W)) / e^2 := by
    intro e
    have h1 : ∀ x, 1 + e * (g x * (2 + e * g x)) = (1 + e * g x)^2 := fun x => by ring
    have h2 : ∑ x, C.π x * (e * (g x * (2 + e * g x))) = e * (e * W) := by
      have : ∀ x, C.π x * (e * (g x * (2 + e * g x)))
          = 2 * e * (C.π x * g x) + e^2 * (C.π x * (g x)^2) := fun x => by ring
      simp only [this, sum_add_distrib, ← mul_sum, hmg, ← hvar]
      ring
    simp only [F, ent, hmean, h1]
    have h3 : ∀ x, C.π x * (((1 + e * g x)^2 * Real.log ((1 + e * g x)^2)
          - e * (g x * (2 + e * g x))) / e^2)
        = (C.π x * ((1 + e * g x)^2 * Real.log ((1 + e * g x)^2))
            - C.π x * (e * (g x * (2 + e * g x)))) / e^2 := fun x => by ring
    simp only [h3, ← sum_div, sum_sub_distrib, h2]
    ring
  have he : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun e => F e / e^2) (𝓝[≠] 0) (𝓝 (2 * W)) := by
    have l1 : ∀ x, Tendsto (fun e => g x * (2 + e * g x)) (𝓝[≠] 0) (𝓝 (2 * g x)) := by
      intro x
      have := ((he.mul_const (g x)).const_add 2).const_mul (g x)
      simpa [mul_comm] using this
    have l2 : Tendsto (fun e => e * W) (𝓝[≠] 0) (𝓝 0) := by simpa using he.mul_const W
    have s := (tendsto_finsetSum univ (fun x _ => (phi_limit _ _ (l1 x)).const_mul (C.π x))).sub
      (phi_limit _ _ l2)
    have e2 : (∑ x, C.π x * ((2 * g x)^2/2)) - (0:ℝ)^2/2 = 2 * W := by
      have : ∀ x, C.π x * ((2 * g x)^2/2) = 2 * (C.π x * (g x)^2) := fun x => by ring
      simp only [this, ← mul_sum, ← hvar]; ring
    rw [e2] at s
    exact s.congr (fun e => (hF e).symm)
  have hle : ∀ᶠ e in 𝓝[≠] (0:ℝ), α * (F e / e^2) ≤ dform C g g := by
    filter_upwards [self_mem_nhdsWithin] with e h2
    have h2' : e ≠ 0 := h2
    have he2 : 0 < e^2 := by positivity
    have := h (fun x => 1 + e * g x)
    have hq : dform C (fun x => 1 + e * g x) (fun x => 1 + e * g x) = e^2 * dform C g g := by
      have : ∀ x y, C.π x * C.Q x y * ((1 + e * g y - (1 + e * g x)) * (1 + e * g y - (1 + e * g x)))
          = e^2 * (C.π x * C.Q x y * ((g y - g x) * (g y - g x))) := fun x y => by ring
      unfold dform
      simp only [this, ← mul_sum]
      ring
    rw [hq] at this
    rw [← mul_div_assoc, div_le_iff₀ he2, mul_comm (dform C g g)]
    exact this
  have := le_of_tendsto (lim.const_mul α) hle
  rw [hd]
  linarith

lemma gen_mulVec (h : V → ℝ) (x : V) :
    ∑ y, gen C x y * h y = ∑ y, C.Q x y * (h y - h x) := by
  unfold gen
  simp only [sub_mul, mul_sub, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
    sum_mul]

lemma gen_rev (x y : V) : C.π x * gen C x y = C.π y * gen C y x := by
  unfold gen
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), sub_zero, sub_zero, C.rev]

/-- summation by parts -/
lemma parts (f h : V → ℝ) : ∑ x, C.π x * (f x * ∑ y, C.Q x y * (h y - h x)) = - dform C f h := by
  have a : ∑ x, C.π x * (f x * ∑ y, C.Q x y * (h y - h x))
      = ∑ x, ∑ y, C.π x * C.Q x y * (f x * (h y - h x)) := by
    simp only [mul_sum]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
  have b : ∑ x, ∑ y, C.π x * C.Q x y * (f x * (h y - h x))
      = ∑ x, ∑ y, C.π x * C.Q x y * (f y * (h x - h y)) := by
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by rw [C.rev]))
  have c : (∑ x, ∑ y, C.π x * C.Q x y * (f x * (h y - h x)))
      + (∑ x, ∑ y, C.π x * C.Q x y * (f y * (h x - h y)))
      = - ∑ x, ∑ y, C.π x * C.Q x y * ((f y - f x) * (h y - h x)) := by
    simp only [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
  rw [a]
  unfold dform
  linarith

lemma log_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b)^2 ≤ (a - b) * (Real.log a - Real.log b) := by
  wlog hab : b ≤ a generalizing a b
  · have := this b a hb ha (le_of_not_ge hab)
    nlinarith [this]
  set u := Real.sqrt a with hu
  set v := Real.sqrt b with hv
  have hu0 : 0 < u := Real.sqrt_pos.2 ha
  have hv0 : 0 < v := Real.sqrt_pos.2 hb
  have huv : v ≤ u := Real.sqrt_le_sqrt hab
  have eu : a = u^2 := (Real.sq_sqrt ha.le).symm
  have ev : b = v^2 := (Real.sq_sqrt hb.le).symm
  have hlog : 2 * (u - v) / (u + v) ≤ Real.log u - Real.log v := by
    have hx : 0 ≤ (u - v)/v := div_nonneg (by linarith) hv0.le
    have := Real.le_log_one_add_of_nonneg hx
    have e1 : 1 + (u - v)/v = u / v := by field_simp; ring
    have e2 : 2 * ((u - v)/v) / ((u - v)/v + 2) = 2 * (u - v) / (u + v) := by
      have : (u - v)/v + 2 = (u+v)/v := by field_simp; ring
      rw [this]; field_simp
    rw [e1, e2, Real.log_div hu0.ne' hv0.ne'] at this
    exact this
  rw [eu, ev, Real.log_pow, Real.log_pow]
  rw [div_le_iff₀ (by linarith)] at hlog
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (u - v) by linarith)]

lemma exp_entries (A : Matrix V V ℝ) (hA : ∀ x y, 0 ≤ A x y) (x y : V) :
    (1 : Matrix V V ℝ) x y ≤ NormedSpace.exp A x y := by
  have hpow : ∀ n : ℕ, ∀ x y, 0 ≤ (A^n) x y := by
    intro n
    induction n with
    | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg (fun z _ => mul_nonneg (ih x z) (hA z y))
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hs' := Pi.hasSum.1 (Pi.hasSum.1 hs x) y
  have := le_hasSum hs' 0 (fun n _ => by
    show 0 ≤ (((n.factorial : ℝ)⁻¹ • A^n) x y)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow n x y))
  have e : ((Nat.factorial 0 : ℝ)⁻¹ • A^0) x y = (1 : Matrix V V ℝ) x y := by simp
  exact e ▸ this

lemma law_pos (μ : V → ℝ) (hμ : ∀ x, 0 < μ x) (t : ℝ) (ht : 0 ≤ t) (y : V) : 0 < law C μ t y := by
  set c : ℝ := ∑ x, ∑ z, C.Q x z with hc
  set B : Matrix V V ℝ := t • (gen C + c • 1) with hB
  have hBn : ∀ x z, 0 ≤ B x z := by
    intro x z
    rw [hB, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    refine smul_nonneg ht ?_
    unfold gen
    have h1 : ∑ w, C.Q x w ≤ c := by
      rw [hc]
      exact single_le_sum (f := fun x => ∑ z, C.Q x z)
        (fun _ _ => sum_nonneg (fun _ _ => C.Q_nonneg _ _)) (mem_univ x)
    have h2 := C.Q_nonneg x z
    split
    · simp; linarith
    · simpa using h2
  have hsplit : t • gen C = B + (-(t*c)) • (1 : Matrix V V ℝ) := by
    rw [hB, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have hexp : NormedSpace.exp (t • gen C) = Real.exp (-(t*c)) • NormedSpace.exp B := by
    have hcm : Commute B ((-(t*c)) • (1 : Matrix V V ℝ)) := (Commute.one_right B).smul_right _
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcm]
    have : NormedSpace.exp ((-(t*c)) • (1 : Matrix V V ℝ)) = Real.exp (-(t*c)) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
    rw [this, mul_smul_comm, mul_one]
  have hent : ∀ x z, 0 ≤ NormedSpace.exp B x z := fun x z =>
    le_trans (by rw [Matrix.one_apply]; split <;> norm_num) (exp_entries B hBn x z)
  have hdiag : 1 ≤ NormedSpace.exp B y y := by simpa using exp_entries B hBn y y
  unfold law Matrix.vecMul dotProduct
  rw [hexp]
  refine sum_pos' (fun x _ => ?_) ⟨y, mem_univ _, ?_⟩
  · show 0 ≤ μ x * (Real.exp (-(t*c)) * NormedSpace.exp B x y)
    exact mul_nonneg (hμ x).le (mul_nonneg (Real.exp_pos _).le (hent x y))
  · show 0 < μ y * (Real.exp (-(t*c)) * NormedSpace.exp B y y)
    exact mul_pos (hμ y) (mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos hdiag))

lemma law_deriv (μ : V → ℝ) (t : ℝ) (y : V) :
    HasDerivAt (fun s => law C μ s y) (∑ x, law C μ t x * gen C x y) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen C) t
  have hent : ∀ x, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • gen C) x y)
      ((NormedSpace.exp (t • gen C) * gen C) x y) t := by
    intro x
    let ev : Matrix V V ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M x y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have := HasDerivAt.fun_sum (u := univ) (fun x _ => (hent x).const_mul (μ x))
  have e : (∑ x, μ x * (NormedSpace.exp (t • gen C) * gen C) x y)
      = ∑ x, law C μ t x * gen C x y := by
    have := congrFun (Matrix.vecMul_vecMul μ (NormedSpace.exp (t • gen C)) (gen C)) y
    exact this.symm
  rw [e] at this
  exact this

lemma law_sum (μ : V → ℝ) (t : ℝ) : ∑ y, law C μ t y = ∑ y, μ y := by
  have hd : ∀ s, HasDerivAt (fun s => ∑ y, law C μ s y) 0 s := by
    intro s
    have := HasDerivAt.fun_sum (u := univ) (fun y _ => law_deriv C μ s y)
    have z : ∑ y, ∑ x, law C μ s x * gen C x y = 0 := by
      rw [sum_comm]
      refine sum_eq_zero (fun x _ => ?_)
      have := gen_mulVec C (fun _ => 1) x
      simp only [mul_one, sub_self, mul_zero, sum_const_zero] at this
      rw [← mul_sum, this, mul_zero]
    rwa [z] at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [this]
  simp [law, NormedSpace.exp_zero]

lemma decay_pos (α : ℝ) (hα : 0 ≤ α) (h : LSI C α) (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (hμ1 : ∑ x, μ x = 1) (t : ℝ) (ht : 0 ≤ t) :
    KL C (law C μ t) ≤ Real.exp (-(4*α*t)) * KL C μ := by
  set D : ℝ → V → ℝ := fun s x => law C μ s x / C.π x with hD
  set K : ℝ → ℝ := fun s => KL C (law C μ s) with hK
  have hKd : ∀ s, 0 ≤ s → ∃ d, HasDerivAt K d s ∧ d ≤ -(4*α) * K s := by
    intro s hs
    have hDpos : ∀ x, 0 < D s x := fun x => div_pos (law_pos C μ hμ s hs x) (C.π_pos x)
    have hDd : ∀ x, HasDerivAt (fun r => D r x) (∑ y, C.Q x y * (D s y - D s x)) s := by
      intro x
      have := (law_deriv C μ s x).div_const (C.π x)
      have e : (∑ z, law C μ s z * gen C z x) / C.π x = ∑ y, C.Q x y * (D s y - D s x) := by
        rw [← gen_mulVec C (D s) x, div_eq_iff (C.π_pos x).ne', sum_mul]
        refine sum_congr rfl (fun z _ => ?_)
        have r := gen_rev C x z
        have pz := (C.π_pos z).ne'
        simp only [hD]
        rw [div_eq_mul_inv]
        have : gen C x z * (law C μ s z * (C.π z)⁻¹) * C.π x
            = (C.π x * gen C x z) * (law C μ s z * (C.π z)⁻¹) := by ring
        rw [this, r]
        field_simp
      rwa [e] at this
    have hKeq : K = fun r => ∑ x, C.π x * (D r x * Real.log (D r x)) := by
      funext r
      refine sum_congr rfl (fun x _ => ?_)
      have := (C.π_pos x).ne'
      simp only [hD]
      field_simp
    set L : V → ℝ := fun x => ∑ y, C.Q x y * (D s y - D s x) with hL
    have hd : HasDerivAt K (∑ x, C.π x * ((Real.log (D s x) + 1) * L x)) s := by
      rw [hKeq]
      refine HasDerivAt.fun_sum (fun x _ => ?_)
      exact ((Real.hasDerivAt_mul_log (hDpos x).ne').comp s (hDd x)).const_mul _
    refine ⟨_, hd, ?_⟩
    have e1 : ∑ x, C.π x * ((Real.log (D s x) + 1) * L x)
        = - dform C (fun x => Real.log (D s x) + 1) (D s) :=
      parts C (fun x => Real.log (D s x) + 1) (D s)
    have e2 : 4 * dform C (fun x => Real.sqrt (D s x)) (fun x => Real.sqrt (D s x))
        ≤ dform C (fun x => Real.log (D s x) + 1) (D s) := by
      unfold dform
      rw [mul_left_comm, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => ?_)) (by norm_num)
      rw [mul_sum]
      refine sum_le_sum (fun y _ => ?_)
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.π_pos x).le (C.Q_nonneg x y))
      have := log_mean (D s y) (D s x) (hDpos y) (hDpos x)
      rw [add_sub_add_right_eq_sub]
      nlinarith [this]
    have hm : mean C (D s) = 1 := by
      unfold mean
      rw [← hμ1, ← law_sum C μ s]
      refine sum_congr rfl (fun x _ => ?_)
      have := (C.π_pos x).ne'
      simp only [hD]
      field_simp
    have e3 : ent C (fun x => Real.sqrt (D s x) ^ 2) = K s := by
      have : (fun x => Real.sqrt (D s x) ^ 2) = D s := by
        funext x; exact Real.sq_sqrt (hDpos x).le
      rw [this, ent, hm, Real.log_one, mul_zero, sub_zero, hKeq]
    have e4 := h (fun x => Real.sqrt (D s x))
    rw [e3] at e4
    rw [e1]
    linarith
  set G : ℝ → ℝ := fun s => Real.exp (4*α*s) * K s with hG
  have hGd : ∀ s, 0 ≤ s → ∃ d, HasDerivAt G d s ∧ d ≤ 0 := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := hKd s hs
    have he : HasDerivAt (fun r => Real.exp (4*α*r)) (Real.exp (4*α*s) * (4*α)) s := by
      have := ((hasDerivAt_id s).const_mul (4*α)).exp
      simpa using this
    refine ⟨_, he.mul hd, ?_⟩
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (4*α*s)).le
    nlinarith [this]
  have anti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hGd s hs
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d, hd, _⟩ := hGd s (le_of_lt hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d, hd, hle⟩ := hGd s (le_of_lt hs)
      rw [hd.deriv]; exact hle
  have := anti (Set.self_mem_Ici) ht ht
  have h0 : G 0 = KL C μ := by
    simp [hG, hK, law, NormedSpace.exp_zero]
  rw [h0] at this
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- the relative entropy to equilibrium decays exponentially, from every initial distribution -/
theorem KL_decay (α : ℝ) (hα : 0 ≤ α) (h : LSI C α) (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (t : ℝ) (ht : 0 ≤ t) :
    KL C (law C μ t) ≤ Real.exp (-(4*α*t)) * KL C μ := by
  set m : ℝ → V → ℝ := fun e x => (1-e) * μ x + e * C.π x with hm
  have hKL : ∀ ν : V → ℝ, KL C ν = ∑ x, C.π x * ((ν x / C.π x) * Real.log (ν x / C.π x)) := by
    intro ν
    refine sum_congr rfl (fun x _ => ?_)
    have := (C.π_pos x).ne'
    field_simp
  have hcont : ∀ ν : ℝ → V → ℝ, (∀ x, Continuous (fun e => ν e x)) → Continuous (fun e => KL C (ν e)) := by
    intro ν hν
    simp only [hKL]
    refine continuous_finsetSum _ (fun x _ => continuous_const.mul ?_)
    exact Real.continuous_mul_log.comp ((hν x).div_const _)
  have hmc : ∀ x, Continuous (fun e => m e x) := fun x => by
    simp only [hm]; fun_prop
  have hlc : ∀ x, Continuous (fun e => law C (m e) t x) := by
    intro x
    unfold law Matrix.vecMul dotProduct
    exact continuous_finsetSum _ (fun y _ => (hmc y).mul continuous_const)
  have h0 : m 0 = μ := by funext x; simp [hm]
  have t1 : Tendsto (fun e => KL C (law C (m e) t)) (𝓝[>] 0) (𝓝 (KL C (law C μ t))) := by
    have := ((hcont (fun e => law C (m e) t) hlc).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at this
  have t2 : Tendsto (fun e => Real.exp (-(4*α*t)) * KL C (m e)) (𝓝[>] 0)
      (𝓝 (Real.exp (-(4*α*t)) * KL C μ)) := by
    have := (((hcont m hmc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul
      (Real.exp (-(4*α*t)))
    rwa [h0] at this
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he
  refine decay_pos C α hα h (m e) (fun x => ?_) ?_ t ht
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [he.2]) (hμ x)) (mul_pos he.1 (C.π_pos x))
  · simp only [hm, sum_add_distrib, ← mul_sum, hμ1, C.π_sum]; ring

/-- the two-point chain -/
noncomputable def twoPoint : RevChain (Fin 2) where
  Q := fun x y => if x = y then 0 else 1
  π := fun _ => 1/2
  Q_nonneg := fun x y => by split <;> norm_num
  π_pos := fun _ => by norm_num
  π_sum := by simp
  rev := fun x y => by simp [eq_comm]

/-- the hypothesis can be met with a positive constant -/
theorem lsi_nonvacuous : LSI twoPoint (1/2) := by
  intro f
  have hQ : dform twoPoint f f = (f 0 - f 1)^2 / 2 := by
    simp [dform, twoPoint, Fin.sum_univ_two]; ring
  have hm : mean twoPoint (fun x => f x ^ 2) = (f 0 ^ 2 + f 1 ^ 2)/2 := by
    simp [mean, twoPoint, Fin.sum_univ_two]; ring
  have he : ent twoPoint (fun x => f x ^ 2)
      = (f 0 ^ 2 * Real.log (f 0 ^2) + f 1 ^ 2 * Real.log (f 1 ^2))/2
        - (f 0 ^ 2 + f 1 ^ 2)/2 * Real.log ((f 0 ^ 2 + f 1 ^ 2)/2) := by
    unfold ent
    rw [hm]
    simp [twoPoint, Fin.sum_univ_two]; ring
  rw [hQ, he]
  set a := f 0 with ha
  set b := f 1 with hb
  set m := (a^2 + b^2)/2 with hmd
  rcases eq_or_lt_of_le (show 0 ≤ m by positivity) with h0 | h0
  · have a0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have b0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [← h0, a0, b0]; simp
  have key : ∀ x : ℝ, 0 ≤ x → x * Real.log x - x * Real.log m ≤ x * (x/m - 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h]; simp
    have := Real.log_le_sub_one_of_pos (div_pos h h0)
    rw [Real.log_div h.ne' h0.ne'] at this
    have := mul_le_mul_of_nonneg_left this hx
    linarith
  have k1 := key (a^2) (sq_nonneg _)
  have k2 := key (b^2) (sq_nonneg _)
  have s : a^2 * (a^2/m - 1) + b^2 * (b^2/m - 1) ≤ 2 * (a - b)^2 := by
    have e : a^2 * (a^2/m - 1) + b^2 * (b^2/m - 1) = (a^4 + b^4)/m - 2*m := by
      rw [show 2*m = a^2 + b^2 by rw [hmd]; ring]; ring
    rw [e, sub_le_iff_le_add, div_le_iff₀ h0, hmd]
    nlinarith [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a-b)), sq_nonneg (a-b), sq_nonneg (a+b),
      mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a-b))]
  have e2 : (a^2 + b^2)/2 = m := rfl
  have e3 : m * Real.log m = (a^2 * Real.log m + b^2 * Real.log m)/2 := by rw [hmd]; ring
  rw [e3]
  linarith

end LogSobolev

end AppliedTheorems.LogSobolevDecay
