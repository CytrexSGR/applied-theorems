import Mathlib

/-!
Transient growth of `x' = A x`: of numerical abscissa, peak of `‖exp(tA)‖`, H₂ norm and H∞ norm none is
a function of another, shown for all twelve ordered pairs inside one family of 2×2 matrices.
-/

namespace AppliedTheorems.NormsIndependent

section Main


open Matrix Real MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- The test family `M b g = [[-1, g], [0, -b]]`, spectral abscissa `-1` for `b ≥ 1`. -/
def M (b g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1, g; 0, -b]

/-- Numerical abscissa. -/
noncomputable def omega (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sSup {r | ∃ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 ∧ r = v ⬝ᵥ A *ᵥ v}
/-- Transient amplification `sup_{t ≥ 0} ‖exp (t A)‖` (operator 2-norm). -/
noncomputable def peak (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sSup ((fun t : ℝ => ‖NormedSpace.exp (t • A)‖) '' Ici 0)
/-- H₂ norm with `B = C = I`: `∫₀^∞ ‖exp (t A)‖_F² dt`, square root. -/
noncomputable def H2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  √(∫ t in Ioi (0:ℝ), ∑ i, ∑ j, (NormedSpace.exp (t • A) i j) ^ 2)
/-- H∞ norm with `B = C = I`: `sup_ν ‖(iν - A)⁻¹‖`. -/
noncomputable def Hinf (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ⨆ ν : ℝ, ‖((Complex.I * ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofRealHom)⁻¹‖

/-! ### Operator norm of upper triangular 2×2 matrices -/

section Norm
variable {𝕜 : Type*} [RCLike 𝕜]

lemma norm_vec (v : EuclideanSpace 𝕜 (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma tri_le (a c d : 𝕜) (s c' d' a' : ℝ) (hs : 0 ≤ s) (ha : ‖a‖ ≤ a') (hc : ‖c‖ ≤ c')
    (hd : ‖d‖ ≤ d')
    (q : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (a' * x + c' * y) ^ 2 + (d' * y) ^ 2 ≤ s ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖(!![a, c; 0, d] : Matrix (Fin 2) (Fin 2) 𝕜)‖ ≤ s := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hs (norm_nonneg _))
  rw [mul_pow, norm_vec, norm_vec v]
  have e0 : (toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) !![a, c; 0, d] v) 0 = a * v 0 + c * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) !![a, c; 0, d] v) 1 = d * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e0, e1]
  have h0 : ‖a * v 0 + c * v 1‖ ≤ a' * ‖v 0‖ + c' * ‖v 1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have h1 : ‖d * v 1‖ ≤ d' * ‖v 1‖ := by
    rw [norm_mul]; gcongr
  refine le_trans ?_ (q _ _ (norm_nonneg _) (norm_nonneg _))
  gcongr

lemma tri_ge (a c d x y s : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) (hs : 0 ≤ s)
    (h : s ^ 2 * (x ^ 2 + y ^ 2) ≤ (a * x + c * y) ^ 2 + (d * y) ^ 2) :
    s ≤ ‖(!![(a:𝕜), c; 0, d] : Matrix (Fin 2) (Fin 2) 𝕜)‖ := by
  set v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(x:𝕜), (y:𝕜)] with hv
  rw [Matrix.cstar_norm_def]
  set L := toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) !![(a:𝕜), c; 0, d] with hL
  have nv : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [norm_vec]; simp [hv, RCLike.norm_ofReal, sq_abs]
  have nLv : ‖L v‖ ^ 2 = (a * x + c * y) ^ 2 + (d * y) ^ 2 := by
    have e0 : (L v) 0 = ((a * x + c * y : ℝ) : 𝕜) := by
      simp [hL, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> (push_cast; ring)
    have e1 : (L v) 1 = ((d * y : ℝ) : 𝕜) := by
      simp [hL, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> (push_cast; ring)
    rw [norm_vec, e0, e1, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs]
  have h1 : (s * ‖v‖) ^ 2 ≤ (‖L‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, nv]
    refine h.trans ?_
    rw [← nLv]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
  have h2 := le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have vpos : 0 < ‖v‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at nv
    nlinarith
  exact le_of_mul_le_mul_right h2 vpos

end Norm

/-! ### Numerical abscissa -/

lemma omega_eq {b g w : ℝ} (hb : 1 ≤ b) (hw : -1 ≤ w) (h : (w + 1) * (w + b) = g ^ 2 / 4) :
    omega (M b g) = w := by
  have q : ∀ v : Fin 2 → ℝ, v ⬝ᵥ M b g *ᵥ v = -v 0 ^ 2 + g * v 0 * v 1 - b * v 1 ^ 2 := by
    intro v
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  unfold omega
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases hw.eq_or_lt with e | lt
    · refine ⟨![1, 0], by simp, ?_⟩
      rw [q]; simp [← e]
    · have w1 : 0 < w + 1 := by linarith
      set N := √((g / 2) ^ 2 + (w + 1) ^ 2) with hN
      have Npos : 0 < N := Real.sqrt_pos.2 (by positivity)
      have N2 : N ^ 2 = (g / 2) ^ 2 + (w + 1) ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨![g / 2 / N, (w + 1) / N], ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow (g / 2), div_pow (w + 1), ← add_div, ← N2, div_self (by positivity)]
      · rw [q]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have key : -(g / 2) ^ 2 + g * (g / 2) * (w + 1) - b * (w + 1) ^ 2 = w * N ^ 2 := by
          rw [N2]; linear_combination (-(w + 1)) * h
        field_simp
        linear_combination (-4 : ℝ) * key
  · rintro r ⟨v, hv, rfl⟩
    rw [q]
    have : 0 ≤ (w + 1) * v 0 ^ 2 - g * v 0 * v 1 + (w + b) * v 1 ^ 2 := by
      rcases hw.eq_or_lt with e | lt
      · have g0 : g = 0 := by
          rw [← e] at h
          have : g ^ 2 = 0 := by linarith
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        rw [g0, ← e]
        have : 0 ≤ (-1 + b) * v 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      · have w1 : 0 < w + 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := w + 1) ?_ w1
        have e : (w + 1) * ((w + 1) * v 0 ^ 2 - g * v 0 * v 1 + (w + b) * v 1 ^ 2)
            = ((w + 1) * v 0 - g / 2 * v 1) ^ 2 := by
          linear_combination (v 1 ^ 2) * h
        rw [e]; positivity
    have e : w = w * (v 0 ^ 2 + v 1 ^ 2) := by rw [hv, mul_one]
    nlinarith

/-! ### The matrix exponential -/

noncomputable def κ (b t : ℝ) : ℝ :=
  if b = 1 then t * exp (-t) else (exp (-t) - exp (-(b * t))) / (b - 1)

lemma exp_M (b g t : ℝ) :
    NormedSpace.exp (t • M b g) = !![exp (-t), g * κ b t; 0, exp (-(b * t))] := by
  by_cases hb : b = 1
  · subst hb
    set N : Matrix (Fin 2) (Fin 2) ℝ := !![0, t * g; 0, 0] with hN
    have split : t • M 1 g = Matrix.diagonal (fun _ => -t) + N := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, hN, Matrix.diagonal]
    have com : Commute (Matrix.diagonal (fun _ : Fin 2 => -t)) N := by
      have : Matrix.diagonal (fun _ : Fin 2 => -t) = (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [smul_one_eq_diagonal]
      rw [this]; exact (Commute.one_left N).smul_left _
    have N2 : N ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hN, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have expN : NormedSpace.exp N = 1 + N := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      change ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • N ^ n = 1 + N
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ]
      · intro n hn
        have : 2 ≤ n := by simp at hn; omega
        rw [pow_eq_zero_of_le this N2, smul_zero]
    rw [split, Matrix.exp_add_of_commute _ _ com, expN, Matrix.exp_diagonal]
    have : NormedSpace.exp (fun _ : Fin 2 => -t) = fun _ => exp (-t) := by
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [this]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hN, κ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
  · have hb' : 1 - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    have hb'' : b - 1 ≠ 0 := sub_ne_zero.2 hb
    set S : Matrix (Fin 2) (Fin 2) ℝ := !![1, g / (1 - b); 0, 1] with hS
    set S' : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(g / (1 - b)); 0, 1] with hS'
    have SS : S * S' = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hS, hS', Matrix.mul_apply, Fin.sum_univ_two]
    have Sinv : S⁻¹ = S' := Matrix.inv_eq_right_inv SS
    have SU : IsUnit S := IsUnit.of_mul_eq_one _ SS
    have dg : ∀ p q : ℝ, Matrix.diagonal ![p, q] = !![p, 0; 0, q] := by
      intro p q
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have conj : t • M b g = S * Matrix.diagonal ![-t, -(b * t)] * S⁻¹ := by
      rw [Sinv, dg, hS, hS', M, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      all_goals (field_simp; try ring)
    rw [conj, Matrix.exp_conj _ _ SU, Matrix.exp_diagonal, Sinv]
    have : NormedSpace.exp ![-t, -(b * t)] = ![exp (-t), exp (-(b * t))] := by
      funext i
      rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
      fin_cases i <;> rfl
    rw [this, dg, hS, hS', Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [κ, hb]
    all_goals (field_simp; try ring)

/-! ### Peak -/

lemma κ_nonneg {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) : 0 ≤ κ b t := by
  unfold κ
  split_ifs with h
  · positivity
  · have : 0 < b - 1 := sub_pos.2 (lt_of_le_of_ne hb (Ne.symm h))
    refine div_nonneg (sub_nonneg.2 (exp_le_exp.2 ?_)) this.le
    nlinarith

lemma κ_le_one {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) : κ b t ≤ 1 := by
  have h1 : t * exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp t]
  unfold κ
  split_ifs with h
  · exact h1
  · have : 0 < b - 1 := sub_pos.2 (lt_of_le_of_ne hb (Ne.symm h))
    rw [div_le_one this]
    have e : exp (-(b * t)) = exp (-t) * exp (-((b - 1) * t)) := by
      rw [← exp_add]; congr 1; ring
    have h2 := add_one_le_exp (-((b - 1) * t))
    have h3 : exp (-t) * (1 - exp (-((b - 1) * t))) ≤ exp (-t) * ((b - 1) * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h4 : (b - 1) * (t * exp (-t)) ≤ (b - 1) * 1 := mul_le_mul_of_nonneg_left h1 this.le
    rw [e]; nlinarith

lemma exp_norm_le {b g t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) {k : ℝ} (hk : |g| * κ b t ≤ k) :
    ‖NormedSpace.exp (t • M b g)‖ ≤ 1 + k := by
  have k0 : 0 ≤ k := le_trans (mul_nonneg (abs_nonneg _) (κ_nonneg hb ht)) hk
  rw [exp_M]
  refine tri_le _ _ _ (1 + k) k 1 1 (by linarith) ?_ ?_ ?_ fun x y hx hy => ?_
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]; linarith
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (κ_nonneg hb ht)]; exact hk
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith
  · nlinarith [mul_nonneg k0 (sq_nonneg (x - y)), mul_nonneg k0 (sq_nonneg x),
      mul_nonneg (mul_nonneg k0 k0) (sq_nonneg x), mul_nonneg k0 (sq_nonneg y),
      mul_nonneg hx hy]

lemma peak_bdd {b g : ℝ} (hb : 1 ≤ b) :
    BddAbove ((fun t : ℝ => ‖NormedSpace.exp (t • M b g)‖) '' Ici 0) := by
  refine ⟨1 + |g|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine exp_norm_le hb ht ?_
  exact mul_le_of_le_one_right (abs_nonneg _) (κ_le_one hb ht)

lemma one_le_peak {b g : ℝ} (hb : 1 ≤ b) : 1 ≤ peak (M b g) := by
  refine le_csSup (peak_bdd hb) ⟨0, mem_Ici.2 le_rfl, ?_⟩
  simp

/-- The flow of `M b g` applied to `(x, y)`, squared length. -/
noncomputable def len (b g x y t : ℝ) : ℝ :=
  (exp (-t) * x + g * κ b t * y) ^ 2 + (exp (-(b * t)) * y) ^ 2

lemma hasDeriv_κ (b t : ℝ) : HasDerivAt (κ b) (exp (-(b * t)) - κ b t) t := by
  have e1 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  by_cases h : b = 1
  · subst h
    have : κ 1 = fun t => t * exp (-t) := by funext s; simp [κ]
    rw [this]
    refine ((hasDerivAt_id t).mul e1).congr_deriv ?_
    simp; ring
  · have e2 : HasDerivAt (fun t : ℝ => exp (-(b * t))) (exp (-(b * t)) * -b) t := by
      simpa using ((hasDerivAt_id t).const_mul b).neg.exp
    have : κ b = fun t => (exp (-t) - exp (-(b * t))) / (b - 1) := by funext s; simp [κ, h]
    rw [this]
    refine ((e1.sub e2).div_const _).congr_deriv ?_
    have : b - 1 ≠ 0 := sub_ne_zero.2 h
    field_simp
    ring

lemma hasDeriv_len (b g x y t : ℝ) :
    HasDerivAt (len b g x y)
      (2 * (-(exp (-t) * x + g * κ b t * y) ^ 2
        + g * (exp (-t) * x + g * κ b t * y) * (exp (-(b * t)) * y)
        - b * (exp (-(b * t)) * y) ^ 2)) t := by
  have e1 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have e2 : HasDerivAt (fun t : ℝ => exp (-(b * t))) (exp (-(b * t)) * -b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).neg.exp
  have u := (e1.mul_const x).add (((hasDeriv_κ b t).const_mul g).mul_const y)
  have v := e2.mul_const y
  refine ((u.pow 2).add (v.pow 2)).congr_deriv ?_
  simp only [Pi.add_apply]
  push_cast
  ring

lemma len_zero (b g x y : ℝ) : len b g x y 0 = x ^ 2 + y ^ 2 := by
  have : κ b 0 = 0 := by simp [κ]
  simp [len, this]

/-- `ω ≤ 0` (i.e. `g² ≤ 4b`): the semigroup is a contraction and the peak is exactly 1. -/
lemma peak_contraction {b g : ℝ} (hb : 1 ≤ b) (h : g ^ 2 ≤ 4 * b) : peak (M b g) = 1 := by
  refine le_antisymm (csSup_le (nonempty_Ici.image _) ?_) (one_le_peak hb)
  rintro _ ⟨t, ht, rfl⟩
  have anti : ∀ x y : ℝ, len b g x y t ≤ x ^ 2 + y ^ 2 := by
    intro x y
    have : Antitone (len b g x y) := by
      refine antitone_of_hasDerivAt_nonpos (fun s => hasDeriv_len b g x y s) fun s => ?_
      set p := exp (-s) * x + g * κ b s * y
      set q := exp (-(b * s)) * y
      have : g ^ 2 * q ^ 2 ≤ 4 * b * q ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      show 2 * (-p ^ 2 + g * p * q - b * q ^ 2) ≤ 0
      nlinarith [sq_nonneg (p - g / 2 * q)]
    rw [← len_zero b g x y]; exact this ht
  change ‖NormedSpace.exp (t • M b g)‖ ≤ 1
  rw [exp_M, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_vec, norm_vec v]
  simp only [Real.norm_eq_abs, sq_abs]
  refine le_trans (le_of_eq ?_) (anti (v 0) (v 1))
  have e0 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![exp (-t), g * κ b t; 0, exp (-(b * t))] v) 0 = exp (-t) * v 0 + g * κ b t * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![exp (-t), g * κ b t; 0, exp (-(b * t))] v) 1 = exp (-(b * t)) * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e0, e1, len]

/-- `ω > 0` with `g > 0` (i.e. `g > 0` and `g² > 4b`): there is transient growth, the peak
exceeds 1. -/
lemma one_lt_peak {b g : ℝ} (hb : 1 ≤ b) (hg : 0 < g) (h : 4 * b < g ^ 2) : 1 < peak (M b g) := by
  set x := g / 2 with hx
  have d0 : HasDerivAt (len b g x 1) (2 * (-x ^ 2 + g * x - b)) 0 := by
    refine (hasDeriv_len b g x 1 0).congr_deriv ?_
    have : κ b 0 = 0 := by simp [κ]
    simp [this]
  have pos : 0 < 2 * (-x ^ 2 + g * x - b) := by rw [hx]; nlinarith
  have ex : ∃ t, 0 < t ∧ x ^ 2 + 1 < len b g x 1 t := by
    by_contra hc
    push Not at hc
    have hs := d0.tendsto_slope_zero_right
    have : 2 * (-x ^ 2 + g * x - b) ≤ 0 := by
      refine le_of_tendsto hs ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0:ℝ) < t := ht
      rw [zero_add, len_zero, smul_eq_mul, one_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht'.le) (sub_nonpos.2 (hc t ht'))
    linarith
  obtain ⟨t, ht, hlt⟩ := ex
  set s := √(len b g x 1 t / (x ^ 2 + 1)) with hs
  have x1 : 0 < x ^ 2 + 1 := by positivity
  have len0 : 0 ≤ len b g x 1 t := by unfold len; positivity
  have s1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one, one_pow, one_lt_div x1]; exact hlt
  have le : s ≤ ‖NormedSpace.exp (t • M b g)‖ := by
    rw [exp_M]
    have s2 : s ^ 2 * (x ^ 2 + 1 ^ 2) = len b g x 1 t := by
      rw [hs, Real.sq_sqrt (div_nonneg len0 x1.le), one_pow, div_mul_cancel₀ _ x1.ne']
    refine tri_ge (𝕜 := ℝ) (exp (-t)) (g * κ b t) (exp (-(b * t))) x 1 s (by positivity)
      (Real.sqrt_nonneg _) ?_
    rw [s2, len]
  exact lt_of_lt_of_le (s1.trans_le le) (le_csSup (peak_bdd hb) ⟨t, mem_Ici.2 ht.le, rfl⟩)

/-! ### H₂ -/

lemma int_exp {a : ℝ} (ha : 0 < a) : ∫ t in Ioi (0:ℝ), exp (-a * t) = 1 / a := by
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero, neg_div_neg_eq]

lemma H2_eq {b g : ℝ} (hb : 1 ≤ b) (hbg : b = 1 → g = 0) :
    H2 (M b g) = √(1 / 2 + 1 / (2 * b) + g ^ 2 / (2 * b * (b + 1))) := by
  unfold H2
  congr 1
  have F : ∀ t : ℝ, ∑ i, ∑ j, (NormedSpace.exp (t • M b g) i j) ^ 2
      = exp (-2 * t) + exp (-(2 * b) * t) + (g * κ b t) ^ 2 := by
    intro t
    have a : exp (-t) ^ 2 = exp (-2 * t) := by rw [sq, ← exp_add]; congr 1; ring
    have c : exp (-(b * t)) ^ 2 = exp (-(2 * b) * t) := by rw [sq, ← exp_add]; congr 1; ring
    simp [exp_M, Fin.sum_univ_two, a, c]
    ring
  simp_rw [F]
  have i2 : IntegrableOn (fun t : ℝ => exp (-2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have i2b : IntegrableOn (fun t : ℝ => exp (-(2 * b) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  by_cases h : b = 1
  · have g0 := hbg h
    subst h g0
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_div, mul_one]
    rw [integral_add i2 i2, int_exp two_pos]
  have b1 : b - 1 ≠ 0 := sub_ne_zero.2 h
  have i1b : IntegrableOn (fun t : ℝ => exp (-(1 + b) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have G : ∀ t : ℝ, (g * κ b t) ^ 2 = (g / (b - 1)) ^ 2 *
      (exp (-2 * t) - 2 * exp (-(1 + b) * t) + exp (-(2 * b) * t)) := by
    intro t
    have a : exp (-2 * t) = exp (-t) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    have c : exp (-(2 * b) * t) = exp (-(b * t)) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    have d : exp (-(1 + b) * t) = exp (-t) * exp (-(b * t)) := by
      rw [← exp_add]; congr 1; ring
    rw [a, c, d, κ, if_neg h]
    field_simp
    ring
  simp_rw [G]
  have I1 : IntegrableOn (fun t : ℝ => exp (-2 * t) - 2 * exp (-(1 + b) * t)) (Ioi 0) :=
    i2.sub (i1b.const_mul 2)
  have I2 : IntegrableOn (fun t : ℝ => exp (-2 * t) - 2 * exp (-(1 + b) * t)
      + exp (-(2 * b) * t)) (Ioi 0) := I1.add i2b
  have I3 : IntegrableOn (fun t : ℝ => exp (-2 * t) + exp (-(2 * b) * t)) (Ioi 0) := i2.add i2b
  rw [integral_add I3 (I2.const_mul _), integral_add i2 i2b, integral_const_mul,
    integral_add I1 i2b, integral_sub i2 (i1b.const_mul 2), integral_const_mul,
    int_exp two_pos, int_exp (show (0:ℝ) < 2 * b by linarith),
    int_exp (show (0:ℝ) < 1 + b by linarith)]
  have h1 : (1 + b) ≠ 0 := by linarith
  have h2 : b ≠ 0 := by linarith
  have h3 : b + 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### H∞ -/

lemma resolvent {b g ν : ℝ} (hb : 1 ≤ b) :
    ((Complex.I * ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M b g).map Complex.ofRealHom)⁻¹
      = !![(Complex.I * ν + 1)⁻¹, (g:ℂ) * (Complex.I * ν + 1)⁻¹ * (Complex.I * ν + b)⁻¹;
          0, (Complex.I * ν + b)⁻¹] := by
  have h1 : Complex.I * ν + 1 ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have h2 : Complex.I * ν + b ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  field_simp
  ring

lemma inv_le {ν b : ℝ} (hb : 0 < b) : ‖(Complex.I * ν + b)⁻¹‖ ≤ b⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hb ?_
  have := Complex.re_le_norm (Complex.I * ν + b)
  simpa using this

lemma res_le {b g s ν : ℝ} (hb : 1 ≤ b) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (q : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (1 * x + g / b * y) ^ 2 + (b⁻¹ * y) ^ 2 ≤ s ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖((Complex.I * ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M b g).map Complex.ofRealHom)⁻¹‖ ≤ s := by
  have b0 : 0 < b := by linarith
  have h1 : ‖(Complex.I * ν + 1)⁻¹‖ ≤ 1 := by
    simpa using inv_le (ν := ν) (b := 1) one_pos
  have h2 := inv_le (ν := ν) b0
  rw [resolvent hb]
  refine tri_le _ _ _ s (g / b) b⁻¹ 1 hs h1 ?_ h2 q
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg, div_eq_mul_inv]
  refine mul_le_mul ?_ h2 (norm_nonneg _) hg
  exact mul_le_of_le_one_right hg h1

lemma Hinf_bdd {b g : ℝ} (hb : 1 ≤ b) (hg : 0 ≤ g) : BddAbove (range fun ν : ℝ =>
    ‖((Complex.I * ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M b g).map Complex.ofRealHom)⁻¹‖) := by
  have b0 : 0 < b := by linarith
  refine ⟨2 + g / b, ?_⟩
  rintro _ ⟨ν, rfl⟩
  have c0 : 0 ≤ g / b := div_nonneg hg b0.le
  have d1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have d0 : 0 ≤ b⁻¹ := inv_nonneg.2 b0.le
  refine res_le hb hg (by linarith) fun x y hx hy => ?_
  have : (b⁻¹ * y) ^ 2 ≤ y ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg d0 hy) (mul_le_of_le_one_left hy d1) 2
  nlinarith [mul_nonneg c0 (sq_nonneg (x - y)), mul_nonneg c0 (sq_nonneg x),
    mul_nonneg c0 (sq_nonneg y), mul_nonneg (mul_nonneg c0 c0) (sq_nonneg x), mul_nonneg hx hy]

lemma Hinf_le {b g s : ℝ} (hb : 1 ≤ b) (hg : 0 ≤ g) (hs : 1 ≤ s)
    (h1 : (g / b) ^ 2 + b⁻¹ ^ 2 ≤ s ^ 2)
    (h2 : (g / b) ^ 2 ≤ (s ^ 2 - 1) * (s ^ 2 - (g / b) ^ 2 - b⁻¹ ^ 2)) :
    Hinf (M b g) ≤ s := by
  refine ciSup_le fun ν => res_le hb hg (by linarith) fun x y _ _ => ?_
  set c := g / b
  set d := b⁻¹
  have d1 : d ≤ 1 := inv_le_one_of_one_le₀ hb
  have d0 : 0 ≤ d := inv_nonneg.2 (by linarith)
  have s2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have key : 0 ≤ (s ^ 2 - 1) * x ^ 2 - 2 * c * x * y + (s ^ 2 - c ^ 2 - d ^ 2) * y ^ 2 := by
    rcases s2.eq_or_lt with e | lt
    · have c0 : c = 0 := by
        rw [← e, sub_self, zero_mul] at h2
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
      rw [c0, ← e]
      have : d ^ 2 ≤ 1 := pow_le_one₀ d0 d1
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sq_nonneg y)]
    · refine nonneg_of_mul_nonneg_right (a := s ^ 2 - 1) ?_ (sub_pos.2 lt)
      nlinarith [sq_nonneg ((s ^ 2 - 1) * x - c * y),
        mul_nonneg (sub_nonneg.2 h2) (sq_nonneg y)]
  nlinarith

lemma Hinf_ge {b g s x y : ℝ} (hb : 1 ≤ b) (hg : 0 ≤ g) (hs : 0 ≤ s) (hxy : 0 < x ^ 2 + y ^ 2)
    (h : s ^ 2 * (x ^ 2 + y ^ 2) ≤ (x + g / b * y) ^ 2 + (b⁻¹ * y) ^ 2) :
    s ≤ Hinf (M b g) := by
  refine le_trans ?_ (le_ciSup (Hinf_bdd hb hg) 0)
  rw [resolvent hb]
  have e : (!![(Complex.I * ((0:ℝ):ℂ) + 1)⁻¹,
        (g:ℂ) * (Complex.I * ((0:ℝ):ℂ) + 1)⁻¹ * (Complex.I * ((0:ℝ):ℂ) + b)⁻¹;
        0, (Complex.I * ((0:ℝ):ℂ) + b)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)
      = !![((1:ℝ):ℂ), ((g / b : ℝ) : ℂ); 0, ((b⁻¹ : ℝ) : ℂ)] := by
    push_cast
    simp [div_eq_mul_inv]
  rw [e]
  exact tri_ge (𝕜 := ℂ) 1 (g / b) b⁻¹ x y s hxy hs (by rwa [one_mul])

lemma Hinf_eq {b g s : ℝ} (hb : 1 ≤ b) (hg : 0 < g) (hs : 1 < s)
    (h1 : (g / b) ^ 2 + b⁻¹ ^ 2 ≤ s ^ 2)
    (h2 : (s ^ 2 - 1) * (s ^ 2 - (g / b) ^ 2 - b⁻¹ ^ 2) = (g / b) ^ 2) :
    Hinf (M b g) = s := by
  refine le_antisymm (Hinf_le hb hg.le hs.le h1 h2.ge) ?_
  have s2 : 0 < s ^ 2 - 1 := by nlinarith
  refine Hinf_ge (x := g / b) (y := s ^ 2 - 1) hb hg.le (by linarith) (by positivity) ?_
  refine le_of_eq ?_
  linear_combination (s ^ 2 - 1) * h2

lemma Hinf_diag {b : ℝ} (hb : 1 ≤ b) : Hinf (M b 0) = 1 := by
  have d0 : 0 ≤ b⁻¹ := inv_nonneg.2 (by linarith)
  have d1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  refine le_antisymm (Hinf_le hb le_rfl le_rfl ?_ ?_) ?_
  · simpa using pow_le_one₀ d0 d1
  · simp
  · exact Hinf_ge (x := 1) (y := 0) hb le_rfl zero_le_one (by norm_num) (by simp)

lemma one_lt_Hinf {b g : ℝ} (hb : 1 ≤ b) (hg : 0 < g) : 1 < Hinf (M b g) := by
  have b0 : 0 < b := by linarith
  set c := g / b with hc
  have c0 : 0 < c := div_pos hg b0
  set s := √(((1 + c * c) ^ 2 + (b⁻¹ * c) ^ 2) / (1 + c ^ 2)) with hs
  have s1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]
    nlinarith [sq_nonneg (b⁻¹ * c), pow_pos c0 2, pow_pos c0 4]
  refine s1.trans_le (Hinf_ge (x := 1) (y := c) hb hg.le (by positivity) (by positivity) ?_)
  rw [hs, Real.sq_sqrt (by positivity), ← hc, one_pow, div_mul_cancel₀]
  positivity

/-! ### The twelve non-functional dependences -/

/-- `Y` is not a function of `X` on the class of the family (`b ≥ 1`, spectral abscissa `-1`). -/
def NotFn (X Y : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∃ b g b' g' : ℝ, 1 ≤ b ∧ 1 ≤ b' ∧ X (M b g) = X (M b' g') ∧ Y (M b g) ≠ Y (M b' g')

lemma NotFn.symm' {X Y : Matrix (Fin 2) (Fin 2) ℝ → ℝ} {b g b' g' : ℝ} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hX : X (M b g) = X (M b' g')) (hY : Y (M b g) ≠ Y (M b' g')) : NotFn X Y :=
  ⟨b, g, b', g', hb, hb', hX, hY⟩

lemma H2_diag1 : H2 (M 1 0) = 1 := by
  rw [H2_eq le_rfl (fun _ => rfl)]; norm_num

lemma H2_diag2 : H2 (M 2 0) ≠ 1 := by
  rw [H2_eq (by norm_num) (by norm_num)]
  rw [Ne, Real.sqrt_eq_one]; norm_num

lemma om_diag {b : ℝ} (hb : 1 ≤ b) : omega (M b 0) = -1 := omega_eq hb le_rfl (by norm_num)

lemma peak_diag {b : ℝ} (hb : 1 ≤ b) : peak (M b 0) = 1 := peak_contraction hb (by nlinarith)

lemma sqrt2_bounds : (7:ℝ) / 5 < √2 ∧ √2 < 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma om_H2 : NotFn omega H2 :=
  NotFn.symm' (b := 1) (g := 0) (b' := 2) (g' := 0) le_rfl one_le_two
    (by rw [om_diag le_rfl, om_diag one_le_two])
    (by rw [H2_diag1]; exact H2_diag2.symm)

lemma peak_H2 : NotFn peak H2 :=
  NotFn.symm' (b := 1) (g := 0) (b' := 2) (g' := 0) le_rfl one_le_two
    (by rw [peak_diag le_rfl, peak_diag one_le_two])
    (by rw [H2_diag1]; exact H2_diag2.symm)

lemma Hinf_H2 : NotFn Hinf H2 :=
  NotFn.symm' (b := 1) (g := 0) (b' := 2) (g' := 0) le_rfl one_le_two
    (by rw [Hinf_diag le_rfl, Hinf_diag one_le_two])
    (by rw [H2_diag1]; exact H2_diag2.symm)

lemma om_M21 : omega (M 2 1) = (-3 + √2) / 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine omega_eq one_le_two (by linarith [sqrt2_bounds.1]) ?_
  linear_combination (1 / 4 : ℝ) * h

lemma peak_M21 : peak (M 2 1) = 1 := peak_contraction one_le_two (by norm_num)

lemma peak_om : NotFn peak omega :=
  NotFn.symm' (b := 2) (g := 0) (b' := 2) (g' := 1) one_le_two one_le_two
    (by rw [peak_diag one_le_two, peak_M21])
    (by rw [om_diag one_le_two, om_M21]; intro h; linarith [sqrt2_bounds.1])

lemma peak_Hinf : NotFn peak Hinf :=
  NotFn.symm' (b := 2) (g := 0) (b' := 2) (g' := 1) one_le_two one_le_two
    (by rw [peak_diag one_le_two, peak_M21])
    (by rw [Hinf_diag one_le_two]; exact (one_lt_Hinf one_le_two one_pos).ne)

lemma om_M23 : omega (M 2 (√3)) = -1 / 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine omega_eq one_le_two (by norm_num) ?_
  rw [h]; norm_num

lemma H2_M23 : H2 (M 2 (√3)) = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [H2_eq one_le_two (by norm_num), h]; norm_num

lemma H2_om : NotFn H2 omega :=
  NotFn.symm' (b := 1) (g := 0) (b' := 2) (g' := √3) le_rfl one_le_two
    (by rw [H2_diag1, H2_M23])
    (by rw [om_diag le_rfl, om_M23]; norm_num)

lemma H2_Hinf : NotFn H2 Hinf :=
  NotFn.symm' (b := 1) (g := 0) (b' := 2) (g' := √3) le_rfl one_le_two
    (by rw [H2_diag1, H2_M23])
    (by rw [Hinf_diag le_rfl]; exact (one_lt_Hinf one_le_two (by positivity)).ne)

lemma H2_peak : NotFn H2 peak := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 24 by norm_num)
  have e : H2 (M 5 (√24)) = 1 := by
    rw [H2_eq (by norm_num) (by norm_num), h]; norm_num
  refine NotFn.symm' (b := 1) (g := 0) (b' := 5) (g' := √24) le_rfl (by norm_num)
    (by rw [H2_diag1, e]) ?_
  rw [peak_diag le_rfl]
  exact (one_lt_peak (by norm_num) (by positivity) (by rw [h]; norm_num)).ne

lemma om_Hinf : NotFn omega Hinf := by
  have e1 : omega (M 1 2) = 0 := omega_eq le_rfl (by norm_num) (by norm_num)
  have e2 : omega (M 4 4) = 0 := omega_eq (by norm_num) (by norm_num) (by norm_num)
  have h1 : Hinf (M 1 2) = 1 + √2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have l := sqrt2_bounds.1
    refine Hinf_eq le_rfl two_pos (by linarith) ?_ ?_
    · norm_num; nlinarith
    · norm_num
      linear_combination (√2 ^ 2 + 4 * √2 + 2) * h
  have h2 : Hinf (M 4 4) ≤ 3 / 2 :=
    Hinf_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine NotFn.symm' (b := 1) (g := 2) (b' := 4) (g' := 4) le_rfl (by norm_num)
    (by rw [e1, e2]) ?_
  intro h
  rw [h1] at h
  linarith [sqrt2_bounds.1]

lemma om_peak : NotFn omega peak := by
  have e1 : omega (M 1 4) = 1 := omega_eq le_rfl (by norm_num) (by norm_num)
  have e2 : omega (M 199 40) = 1 := omega_eq (by norm_num) (by norm_num) (by norm_num)
  refine NotFn.symm' (b := 1) (g := 4) (b' := 199) (g' := 40) le_rfl (by norm_num)
    (by rw [e1, e2]) ?_
  have small : peak (M 199 40) ≤ 1 + 40 / 198 := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine exp_norm_le (by norm_num) ht ?_
    have : κ 199 t ≤ 1 / 198 := by
      rw [κ, if_neg (by norm_num), show (199:ℝ) - 1 = 198 by norm_num]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith [mem_Ici.1 ht])
      linarith [exp_pos (-(199 * t))]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 40)]
    linarith
  have big : 4 * exp (-1) ≤ peak (M 1 4) := by
    have le : 4 * exp (-1) ≤ ‖NormedSpace.exp ((1:ℝ) • M 1 4)‖ := by
      rw [exp_M]
      refine tri_ge (𝕜 := ℝ) (exp (-1)) (4 * κ 1 1) (exp (-(1 * 1))) 0 1 _ (by norm_num)
        (by positivity) ?_
      have : κ 1 1 = exp (-1) := by simp [κ]
      rw [this]
      nlinarith [sq_nonneg (exp (-(1 * 1) : ℝ))]
    exact le.trans (le_csSup (peak_bdd le_rfl) ⟨1, mem_Ici.2 zero_le_one, rfl⟩)
  have e : (7:ℝ) / 20 < exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  intro h
  rw [h] at big
  linarith

lemma Hinf_J : Hinf (M 1 (3 / 2)) = 2 :=
  Hinf_eq le_rfl (by norm_num) one_lt_two (by norm_num) (by norm_num)

lemma Hinf_om : NotFn Hinf omega := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have l : (2:ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e2 : Hinf (M 2 (3 * √5 / 2)) = 2 := by
    refine Hinf_eq one_le_two (by positivity) one_lt_two ?_ ?_
    · rw [div_pow, div_pow, mul_pow, h]; norm_num
    · rw [div_pow, div_pow, mul_pow, h]; norm_num
  refine NotFn.symm' (b := 1) (g := 3 / 2) (b' := 2) (g' := 3 * √5 / 2) le_rfl one_le_two
    (by rw [Hinf_J, e2]) ?_
  have o1 : omega (M 1 (3 / 2)) = -1 / 4 := omega_eq le_rfl (by norm_num) (by norm_num)
  have o2 : omega (M 2 (3 * √5 / 2)) = 1 / 4 := by
    refine omega_eq one_le_two (by norm_num) ?_
    rw [div_pow, mul_pow, h]; norm_num
  rw [o1, o2]; norm_num

lemma Hinf_peak : NotFn Hinf peak := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1197 by norm_num)
  have e2 : Hinf (M 10 (√1197 / 2)) = 2 := by
    refine Hinf_eq (by norm_num) (by positivity) one_lt_two ?_ ?_
    · rw [div_pow, div_pow, h]; norm_num
    · rw [div_pow, div_pow, h]; norm_num
  refine NotFn.symm' (b := 1) (g := 3 / 2) (b' := 10) (g' := √1197 / 2) le_rfl (by norm_num)
    (by rw [Hinf_J, e2]) ?_
  rw [peak_contraction le_rfl (by norm_num)]
  refine (one_lt_peak (by norm_num) (by positivity) ?_).ne
  rw [div_pow, h]; norm_num

/-- For every ordered pair of `ω`, `peak`, `H₂`, `H∞` there are two matrices `[[-1,g],[0,-b]]`, `b ≥ 1`,
which agree in the first quantity and differ in the second. -/
theorem none_function_of_another :
    ∀ i j : Fin 4, i ≠ j → NotFn (![omega, peak, H2, Hinf] i) (![omega, peak, H2, Hinf] j) := by
  intro i j hne
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hne
    | exact om_peak | exact om_H2 | exact om_Hinf
    | exact peak_om | exact peak_H2 | exact peak_Hinf
    | exact H2_om | exact H2_peak | exact H2_Hinf
    | exact Hinf_om | exact Hinf_peak | exact Hinf_H2

/-- Along the one-parameter family `b = 2`, `g ≥ 0` alone, `H₂` determines `g` and hence all other
quantities, while `peak` agrees at `g = 0` and `g = 1` although `H₂` differs. -/
theorem one_parameter_family :
    (∀ g g' : ℝ, 0 ≤ g → 0 ≤ g' → H2 (M 2 g) = H2 (M 2 g') → g = g') ∧
      peak (M 2 0) = peak (M 2 1) ∧ H2 (M 2 0) ≠ H2 (M 2 1) := by
  refine ⟨fun g g' hg hg' h => ?_, ?_, ?_⟩
  · rw [H2_eq one_le_two (by norm_num), H2_eq one_le_two (by norm_num),
      Real.sqrt_inj (by positivity) (by positivity)] at h
    exact (pow_left_inj₀ hg hg' two_ne_zero).1 (by linarith)
  · rw [peak_diag one_le_two, peak_M21]
  · rw [H2_eq one_le_two (by norm_num), H2_eq one_le_two (by norm_num), Ne,
      Real.sqrt_inj (by positivity) (by positivity)]
    norm_num

end Main

end AppliedTheorems.NormsIndependent
