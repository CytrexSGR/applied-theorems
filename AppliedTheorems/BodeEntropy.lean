import Mathlib

/-!
Discrete-time Bode sensitivity integral for `S(u) = c ∏ (1 - a u) / D(u)`, `u = z⁻¹`, with `D` zero-free
analytic on a disc of radius `> 1` and no `a` on the unit circle (so integrators in the loop are not
covered). For a disturbance spectrum `‖G‖²`, `G` zero-free analytic on that disc, the limits of the
entropy per sample (the textbook Gaussian determinant formula applied to the Toeplitz covariance) for
`‖S G‖²` and `‖G‖²` exist, and their difference equals `(1/2π) ∫ log ‖S‖ = log ‖S(0)‖ + Σ_{‖a‖>1} log ‖a‖`.
In a feedback loop `S = 1/(1+L)` without unstable cancellations the `a` with `‖a‖ > 1` are the unstable
open-loop poles; the loop itself is not modelled. The entropy reading applies to real processes; this is
not assumed because the identities do not need it.
-/

namespace AppliedTheorems.BodeEntropy

section Bode
open Finset Filter Topology Real Complex Matrix ComplexConjugate

/-- Covariance matrix (Toeplitz) of a stationary process with spectral density `W`, where
`W (e^{-iω})` is the density at frequency `ω`. -/
noncomputable def toep (W : ℂ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k =>
    circleAverage (fun u => (W u : ℂ) * (conj u ^ (j:ℕ) * u ^ (k:ℕ))) 0 1

/-- Differential entropy of a centred Gaussian vector with covariance `C` (textbook formula). -/
noncomputable def gaussEnt (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1/2 * Real.log ((2 * π * Real.exp 1) ^ n * C.det.re)

lemma avg_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    circleAverage f 0 1 = (2 * π)⁻¹ • ∫ ω in (-π)..π, f (Complex.exp (-(ω:ℂ) * I)) := by
  have hper : Function.Periodic (fun θ : ℝ => f (circleMap 0 1 θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 1 θ]
  have h1 : ∫ ω in (-π)..π, f (Complex.exp (-(ω:ℂ) * I))
      = ∫ θ in (-π)..π, f (circleMap 0 1 θ) := by
    have := intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun θ : ℝ => f (circleMap 0 1 θ))
    rw [neg_neg] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun ω _ => ?_
    simp [circleMap]
  have h2 := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h2
  rw [circleAverage_def, h1, h2]

/-- The entries of `toep` are the usual Fourier coefficients of the spectral density. -/
theorem toeplitz_fourier (W : ℂ → ℝ) (n : ℕ) (j k : Fin n) :
    toep W n j k = (2 * π)⁻¹ • ∫ ω in (-π)..π,
      (W (Complex.exp (-(ω:ℂ) * I)) : ℂ) * Complex.exp ((((j:ℕ):ℂ) - ((k:ℕ):ℂ)) * ω * I) := by
  unfold toep
  rw [Matrix.of_apply, avg_symm]
  congr 1
  refine intervalIntegral.integral_congr fun ω _ => ?_
  have e : conj (Complex.exp (-(ω:ℂ) * I)) = Complex.exp (ω * I) := by
    rw [← Complex.exp_conj]; simp
  rw [e, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  ring

lemma norm_one_of_mem {u : ℂ} (hu : u ∈ Metric.sphere (0:ℂ) |1|) : ‖u‖ = 1 := by
  simpa using hu

lemma sphere_sub_ball {R : ℝ} (hR : 1 < R) : Metric.sphere (0:ℂ) |1| ⊆ Metric.ball 0 R := by
  intro u hu
  rw [mem_ball_zero_iff, norm_one_of_mem hu]; exact hR

variable {H : ℂ → ℂ} {R : ℝ}

noncomputable def Qf (H : ℂ → ℂ) {n : ℕ} (c : Fin n → ℂ) : ℝ :=
  circleAverage (fun u => ‖H u‖^2 * ‖∑ k, c k * u ^ (k:ℕ)‖^2) 0 1

lemma cont_sphere (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) :
    ContinuousOn H (Metric.sphere 0 |1|) :=
  hH.continuousOn.mono (sphere_sub_ball hR)

lemma quad (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) {n : ℕ} (c : Fin n → ℂ) :
    ∑ j, conj (c j) * (toep (fun u => ‖H u‖^2) n *ᵥ c) j = (Qf H c : ℂ) := by
  have hc := cont_sphere hR hH
  set F : Fin n → Fin n → ℂ → ℂ := fun j k u =>
    (conj (c j) * c k) • (((‖H u‖^2 : ℝ) : ℂ) * (conj u ^ (j:ℕ) * u ^ (k:ℕ))) with hF
  have hFc : ∀ j k, ContinuousOn (F j k) (Metric.sphere 0 |1|) := by
    intro j k
    have h1 : ContinuousOn (fun u => ((‖H u‖^2 : ℝ) : ℂ)) (Metric.sphere (0:ℂ) |1|) :=
      Complex.continuous_ofReal.comp_continuousOn (hc.norm.pow 2)
    exact (h1.mul (Continuous.continuousOn (by fun_prop))).const_smul (conj (c j) * c k)
  have h1 : ∑ j, conj (c j) * (toep (fun u => ‖H u‖^2) n *ᵥ c) j
      = ∑ j, ∑ k, circleAverage (F j k) 0 1 := by
    refine sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show F j k = fun u => (conj (c j) * c k) •
      (((‖H u‖^2 : ℝ) : ℂ) * (conj u ^ (j:ℕ) * u ^ (k:ℕ))) from rfl, circleAverage_fun_smul,
      smul_eq_mul]
    simp only [toep, Matrix.of_apply]
    ring
  have h2 : ∑ j, ∑ k, circleAverage (F j k) 0 1 = circleAverage (fun u => ∑ j, ∑ k, F j k u) 0 1 := by
    rw [circleAverage_fun_sum]
    · refine sum_congr rfl fun j _ => ?_
      rw [circleAverage_fun_sum]
      exact fun k _ => (hFc j k).circleIntegrable'
    · exact fun j _ => (continuousOn_finsetSum _ fun k _ => hFc j k).circleIntegrable'
  have h3 : ∀ u, ∑ j, ∑ k, F j k u
      = ((‖H u‖^2 * ‖∑ k, c k * u ^ (k:ℕ)‖^2 : ℝ) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul]
    have : ((‖∑ k, c k * u ^ (k:ℕ)‖^2 : ℝ) : ℂ)
        = conj (∑ k, c k * u ^ (k:ℕ)) * ∑ k, c k * u ^ (k:ℕ) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [this, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hF, smul_eq_mul, map_mul, map_pow]
    ring
  rw [h1, h2]
  unfold Qf
  have h4 : CircleIntegrable (fun u => ‖H u‖^2 * ‖∑ k, c k * u ^ (k:ℕ)‖^2) 0 1 :=
    ((hc.norm.pow 2).mul (Continuous.continuousOn (by fun_prop))).circleIntegrable'
  have := Complex.ofRealCLM.circleAverage_comp_comm h4
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at this
  simp only [h3]
  exact this

lemma toep_herm (W : ℂ → ℝ) (n : ℕ) (j k : Fin n) : conj (toep W n j k) = toep W n k j := by
  simp only [toep, Matrix.of_apply, circleAverage_def, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma form_symm (W : ℂ → ℝ) {n : ℕ} (x y : Fin n → ℂ) :
    ∑ j, conj (x j) * (toep W n *ᵥ y) j = conj (∑ j, conj (y j) * (toep W n *ᵥ x) j) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.conj_conj, toep_herm, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma norm_reverse {n : ℕ} (c : Fin (n+1) → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖∑ k, c k * u ^ (k:ℕ)‖ = ‖∑ k : Fin (n+1), conj (c k) * u ^ (n - (k:ℕ))‖ := by
  have h1 : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have e : ∑ k, c k * u ^ (k:ℕ)
      = u ^ n * conj (∑ k : Fin (n+1), conj (c k) * u ^ (n - (k:ℕ))) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hk : (k:ℕ) ≤ n := Nat.le_of_lt_succ k.2
    have : u ^ n = u ^ (k:ℕ) * u ^ (n - (k:ℕ)) := by rw [← pow_add]; congr 1; omega
    rw [map_mul, map_pow, Complex.conj_conj, this]
    calc c k * u ^ (k:ℕ) = c k * u ^ (k:ℕ) * (u * conj u) ^ (n - (k:ℕ)) := by
          rw [h1, one_pow, mul_one]
      _ = _ := by rw [mul_pow]; ring
  rw [e, norm_mul, norm_pow, hu, one_pow, one_mul, Complex.norm_conj]

/-- Prediction error is at least `‖H 0‖²` (mean value property). -/
lemma Q_lower (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) {n : ℕ}
    (c : Fin (n+1) → ℂ) (hc : c (Fin.last n) = 1) : ‖H 0‖^2 ≤ Qf H c := by
  set P : ℂ → ℂ := fun u => ∑ k : Fin (n+1), conj (c k) * u ^ (n - (k:ℕ)) with hP
  set F : ℂ → ℂ := fun u => (H u * P u)^2 with hF
  have hPd : Differentiable ℂ P := by rw [hP]; fun_prop
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R) := (hH.mul hPd.differentiableOn).pow 2
  have hsub : Metric.closedBall (0:ℂ) |1| ⊆ Metric.ball 0 R := by
    refine Metric.closedBall_subset_ball ?_; simpa using hR
  have hmv : circleAverage F 0 1 = F 0 := by
    refine DiffContOnCl.circleAverage ?_
    exact (hFd.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hP0 : P 0 = 1 := by
    simp only [hP]
    rw [Fin.sum_univ_castSucc, sum_eq_zero, hc]
    · simp
    · intro i _
      rw [zero_pow, mul_zero]
      have := i.2
      simp only [Fin.val_castSucc]; omega
  have h1 : ‖H 0‖^2 = ‖circleAverage F 0 1‖ := by
    rw [hmv]; simp [hF, hP0]
  rw [h1]
  have h2 : ‖circleAverage F 0 1‖ ≤ circleAverage (fun u => ‖F u‖) 0 1 := by
    rw [circleAverage_def, circleAverage_def, norm_smul, smul_eq_mul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)
  refine h2.trans_eq ?_
  unfold Qf
  refine circleAverage_congr_sphere fun u hu => ?_
  simp only [hF, hP, norm_pow, norm_mul]
  rw [norm_reverse c (norm_one_of_mem hu), mul_pow]

/-- There are predictors (truncations of `1/H`) with error tending to `‖H 0‖²`. -/
lemma Q_upper (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (h0 : ∀ z ∈ Metric.ball (0:ℂ) R, H z ≠ 0) :
    ∃ c : (n : ℕ) → Fin (n+1) → ℂ, (∀ n, c n (Fin.last n) = 1) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Qf H (c n) ≤ ‖H 0‖^2 + ε := by
  have h00 : H 0 ≠ 0 := h0 0 (Metric.mem_ball_self (by linarith))
  set G : ℂ → ℂ := fun z => H 0 / H z with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 R) := (differentiableOn_const _).div hH h0
  set ρ : NNReal := ⟨(1 + R)/2, by linarith⟩ with hρ
  set r' : NNReal := ⟨(3 + R)/4, by linarith⟩ with hr'
  have hρR : (ρ:ℝ) < R := by show (1 + R)/2 < R; linarith
  have hρ0 : 0 < ρ := by
    show (0:ℝ) < (1+R)/2; linarith
  have hps := (hGd.mono (Metric.closedBall_subset_ball hρR)).hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries G 0 ρ with hp
  have hr'ρ : (r' : ENNReal) < ρ := by
    have : r' < ρ := by
      show (3+R)/4 < (1+R)/2; linarith
    exact_mod_cast this
  have hunif := hps.tendstoUniformlyOn' hr'ρ
  set q : ℕ → ℂ := fun m => p.coeff m with hq
  have hq0 : q 0 = 1 := by
    have := hps.coeff_zero (fun _ => (1:ℂ))
    simp only [hq, FormalMultilinearSeries.coeff]
    rw [show (1 : Fin 0 → ℂ) = fun _ => 1 from rfl, this, hG]
    exact div_self h00
  have hpart : ∀ N z, p.partialSum N z = ∑ m ∈ range N, q m * z ^ m := by
    intro N z
    unfold FormalMultilinearSeries.partialSum
    refine sum_congr rfl fun m _ => ?_
    rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  refine ⟨fun n k => conj (q (n - (k:ℕ))), fun n => by simp [hq0], fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ u ∈ Metric.sphere (0:ℂ) |1|, ‖H u‖ ≤ M :=
    (isCompact_sphere (0:ℂ) |1|).exists_bound_of_continuousOn (cont_sphere hR hH)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  have hcont : Continuous fun t : ℝ => (‖H 0‖ + M * t)^2 := by fun_prop
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hcont 0 ε hε
  have hev := Metric.tendstoUniformlyOn_iff.1 hunif (δ/2) (by positivity)
  have hev' := (tendsto_add_atTop_nat 1).eventually hev
  filter_upwards [hev'] with n hn
  have hδ' := hδε (δ/2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [Real.dist_eq] at hδ'
  have hb : (‖H 0‖ + M * (δ/2))^2 ≤ ‖H 0‖^2 + ε := by
    have := (abs_lt.1 hδ').2
    simp only [mul_zero, add_zero] at this
    linarith
  refine le_trans ?_ hb
  unfold Qf
  refine circleAverage_mono_on_of_le_circle ?_ fun u hu => ?_
  · exact (((cont_sphere hR hH).norm.pow 2).mul
      (Continuous.continuousOn (by fun_prop))).circleIntegrable'
  have hu1 := norm_one_of_mem hu
  have hsum : ∑ k : Fin (n+1), conj (conj (q (n - (k:ℕ)))) * u ^ (n - (k:ℕ))
      = p.partialSum (n+1) u := by
    rw [hpart]
    simp only [Complex.conj_conj]
    rw [Fin.sum_univ_eq_sum_range (fun k => q (n - k) * u ^ (n - k)) (n+1),
      ← sum_range_reflect (fun m => q m * u ^ m) (n+1)]
    simp
  rw [norm_reverse _ hu1, hsum, ← mul_pow, ← norm_mul]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hur : u ∈ Metric.ball (0:ℂ) r' := by
    rw [mem_ball_zero_iff, hu1]; show 1 < (3+R)/4; linarith
  have hd := hn u hur
  rw [sub_zero, dist_eq_norm] at hd
  have huR : u ∈ Metric.ball (0:ℂ) R := sphere_sub_ball hR hu
  have hHG : H u * G u = H 0 := by
    simp only [hG]; rw [mul_div_cancel₀ _ (h0 u huR)]
  have e : H u * p.partialSum (n+1) u = H 0 - H u * (G u - p.partialSum (n+1) u) := by
    rw [mul_sub, hHG]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul (hM u hu) hd.le (norm_nonneg _) hM0
  linarith

/-- One step of the determinant recursion: `det T_{n+1} = σ² det T_n`, where `σ²` is the
optimal one-step prediction error. -/
lemma step (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) (n : ℕ)
    (hdet : (toep (fun u => ‖H u‖^2) n).det ≠ 0) :
    ∃ c : Fin (n+1) → ℂ, c (Fin.last n) = 1 ∧
      (toep (fun u => ‖H u‖^2) (n+1)).det
        = (Qf H c : ℂ) * (toep (fun u => ‖H u‖^2) n).det ∧
      ∀ c' : Fin (n+1) → ℂ, c' (Fin.last n) = 1 → Qf H c ≤ Qf H c' := by
  set W : ℂ → ℝ := fun u => ‖H u‖^2 with hW
  set T := toep W (n+1) with hT
  set A := toep W n with hA
  have hTA : ∀ i k : Fin n, T i.castSucc k.castSucc = A i k := fun i k => rfl
  set b : Fin n → ℂ := fun i => T i.castSucc (Fin.last n) with hb
  set x : Fin n → ℂ := -(A⁻¹ *ᵥ b) with hx
  set c : Fin (n+1) → ℂ := Fin.snoc x 1 with hc
  have hclast : c (Fin.last n) = 1 := by simp [hc]
  have hAx : A *ᵥ x = -b := by
    rw [hx, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  have hzero : ∀ i : Fin n, (T *ᵥ c) i.castSucc = 0 := by
    intro i
    have h1 : (T *ᵥ c) i.castSucc = (A *ᵥ x) i + b i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp only [hc, Fin.snoc_castSucc, Fin.snoc_last, mul_one, hTA, hb]
    rw [h1, hAx]; simp
  have hform : ∀ y : Fin (n+1) → ℂ,
      ∑ j, conj (y j) * (T *ᵥ c) j = conj (y (Fin.last n)) * (T *ᵥ c) (Fin.last n) := by
    intro y
    rw [Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
    exact fun i _ => by rw [hzero i, mul_zero]
  have hQ : (T *ᵥ c) (Fin.last n) = (Qf H c : ℂ) := by
    rw [← quad hR hH c, ← hW, ← hT, hform c, hclast, map_one, one_mul]
  refine ⟨c, hclast, ?_, fun c' hc' => ?_⟩
  · set M := T.updateCol (Fin.last n) (fun k => ∑ i, c i • T k i) with hM
    have h1 : M.det = T.det := by
      rw [hM, Matrix.det_updateCol_sum, hclast, one_smul]
    have hcol : ∀ k, M k (Fin.last n) = (T *ᵥ c) k := by
      intro k
      rw [hM, Matrix.updateCol_self]
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
    have hsub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = A := by
      ext i k
      rw [Matrix.submatrix_apply, Fin.succAbove_last, hM,
        Matrix.updateCol_ne (Fin.castSucc_lt_last k).ne]
      exact hTA i k
    rw [← h1, Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc, sum_eq_zero,
      zero_add, hcol, hQ, hsub]
    · rw [Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    · intro i _
      rw [hcol, hzero]; simp
  · set e : Fin (n+1) → ℂ := c' - c with he
    have helast : e (Fin.last n) = 0 := by simp [he, hc', hclast]
    have hce : c' = c + e := by simp [he]
    have h1 : ∑ j, conj (e j) * (T *ᵥ c) j = 0 := by rw [hform, helast, map_zero, zero_mul]
    have h2 : ∑ j, conj (c j) * (T *ᵥ e) j = 0 := by
      rw [hT, form_symm, ← hT, h1, map_zero]
    have h3 : (Qf H c' : ℂ) = (Qf H c : ℂ) + (Qf H e : ℂ) := by
      rw [← quad hR hH c', ← quad hR hH c, ← quad hR hH e, ← hW, ← hT, hce]
      simp only [Matrix.mulVec_add, Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib,
        h1, h2, add_zero, zero_add]
    have h4 : Qf H c' = Qf H c + Qf H e := by exact_mod_cast h3
    have h5 : 0 ≤ Qf H e := circleAverage_nonneg_of_nonneg fun u _ => by positivity
    linarith

/-- Szegő's limit theorem for spectral densities `‖H‖²` with `H` zero-free analytic on a disc of
radius `> 1`. -/
theorem szego (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (h0 : ∀ z ∈ Metric.ball (0:ℂ) R, H z ≠ 0) :
    (∀ n, 0 < (toep (fun u => ‖H u‖^2) n).det.re) ∧
    Tendsto (fun n : ℕ => Real.log (toep (fun u => ‖H u‖^2) n).det.re / n) atTop
      (𝓝 (Real.log (‖H 0‖^2))) := by
  set W : ℂ → ℝ := fun u => ‖H u‖^2 with hW
  have h00 : 0 < ‖H 0‖^2 := by
    have := h0 0 (Metric.mem_ball_self (by linarith))
    positivity
  have hdet0 : (toep W 0).det = 1 := Matrix.det_fin_zero
  have hne : ∀ n, (toep W n).det ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hdet0]; exact one_ne_zero
    | succ n ih =>
      obtain ⟨c, hc, he, -⟩ := step hR hH n ih
      rw [he]
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) ih
      exact (h00.trans_le (Q_lower hR hH c hc)).ne'
  have hstep := fun n => step hR hH n (hne n)
  choose c hc he hopt using hstep
  set s : ℕ → ℝ := fun n => Qf H (c n) with hs
  have hslow : ∀ n, ‖H 0‖^2 ≤ s n := fun n => Q_lower hR hH _ (hc n)
  have hspos : ∀ n, 0 < s n := fun n => h00.trans_le (hslow n)
  have hprod : ∀ n, (toep W n).det = ((∏ k ∈ range n, s k : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simp [hdet0]
    | succ n ih =>
      rw [he n, ← hW, ih, prod_range_succ]; push_cast; ring
  have hre : ∀ n, (toep W n).det.re = ∏ k ∈ range n, s k := fun n => by
    rw [hprod, Complex.ofReal_re]
  refine ⟨fun n => by rw [hre]; exact prod_pos fun k _ => hspos k, ?_⟩
  have hsT : Tendsto s atTop (𝓝 (‖H 0‖^2)) := by
    obtain ⟨c', hc', hup⟩ := Q_upper hR hH h0
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hup (ε/2) (by positivity)] with n hn
    have h1 : s n ≤ ‖H 0‖^2 + ε/2 := (hopt n (c' n) (hc' n)).trans hn
    have h2 := hslow n
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hlog : Tendsto (fun n => Real.log (s n)) atTop (𝓝 (Real.log (‖H 0‖^2))) :=
    (Real.continuousAt_log h00.ne').tendsto.comp hsT
  refine hlog.cesaro.congr fun n => ?_
  rw [hre, Real.log_prod fun k _ => (hspos k).ne', inv_mul_eq_div]

lemma rate_tendsto (hR : 1 < R) (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (h0 : ∀ z ∈ Metric.ball (0:ℂ) R, H z ≠ 0) :
    Tendsto (fun n : ℕ => gaussEnt n (toep (fun u => ‖H u‖^2) n) / n) atTop
      (𝓝 (1/2 * Real.log (2 * π * Real.exp 1) + Real.log ‖H 0‖)) := by
  obtain ⟨hpos, ht⟩ := szego hR hH h0
  have h2 := (ht.const_mul (1/2)).const_add (1/2 * Real.log (2 * π * Real.exp 1))
  have e : 1/2 * Real.log (‖H 0‖^2) = Real.log ‖H 0‖ := by
    rw [Real.log_pow]; push_cast; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold gaussEnt
  have hb : (0:ℝ) < 2 * π * Real.exp 1 := by positivity
  rw [Real.log_mul (pow_ne_zero _ hb.ne') (hpos n).ne', Real.log_pow]
  field_simp

/-- Reflection of the factor `1 - a u` into the minimum-phase one. -/
noncomputable def refl (a u : ℂ) : ℂ := if ‖a‖ < 1 then 1 - a * u else (‖a‖:ℂ) * (1 - u / conj a)

lemma norm_refl (a u : ℂ) (hu : ‖u‖ = 1) : ‖refl a u‖ = ‖1 - a * u‖ := by
  unfold refl
  split_ifs with h
  · rfl
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have ha' : conj a ≠ 0 := by simpa using ha
  have h1 : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have e1 : ‖1 - a * u‖ = ‖u - conj a‖ := by
    have : u - conj a = u * conj (1 - a * u) := by
      rw [map_sub, map_one, map_mul]
      linear_combination (conj a) * h1
    rw [this, norm_mul, hu, one_mul, Complex.norm_conj]
  have e2 : ‖a‖ * ‖1 - u / conj a‖ = ‖u - conj a‖ := by
    have : u - conj a = -(conj a * (1 - u / conj a)) := by field_simp; ring
    rw [this, norm_neg, norm_mul, Complex.norm_conj]
  rw [norm_mul, Complex.norm_real, norm_norm, e2, e1]

lemma refl_radius (Z : Multiset ℂ) (hZ : ∀ a ∈ Z, ‖a‖ ≠ 1) (R0 : ℝ) (hR0 : 1 < R0) :
    ∃ R, 1 < R ∧ R ≤ R0 ∧ ∀ a ∈ Z, ∀ u ∈ Metric.ball (0:ℂ) R, refl a u ≠ 0 := by
  induction Z using Multiset.induction with
  | empty => exact ⟨R0, hR0, le_rfl, fun a ha => by simp at ha⟩
  | cons a Z ih =>
    obtain ⟨R, hR, hRR, h⟩ := ih fun b hb => hZ b (Multiset.mem_cons_of_mem hb)
    have ha1 := hZ a (Multiset.mem_cons_self _ _)
    have key : ∃ r, 1 < r ∧ ∀ u ∈ Metric.ball (0:ℂ) r, refl a u ≠ 0 := by
      rcases lt_or_gt_of_ne ha1 with hl | hg
      · rcases eq_or_ne a 0 with rfl | ha0
        · exact ⟨2, one_lt_two, fun u _ => by simp [refl]⟩
        have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
        refine ⟨‖a‖⁻¹, (one_lt_inv₀ hpos).2 hl, fun u hu h0 => ?_⟩
        rw [refl, if_pos hl, sub_eq_zero] at h0
        have := congrArg norm h0
        rw [norm_one, norm_mul] at this
        rw [mem_ball_zero_iff] at hu
        have h2 := mul_lt_mul_of_pos_left hu hpos
        rw [mul_inv_cancel₀ hpos.ne', ← this] at h2
        exact lt_irrefl _ h2
      · refine ⟨‖a‖, hg, fun u hu h0 => ?_⟩
        have ha0 : a ≠ 0 := by rintro rfl; simp at hg; linarith
        have ha' : conj a ≠ 0 := by simpa using ha0
        rw [refl, if_neg (not_lt.2 hg.le), mul_eq_zero] at h0
        rcases h0 with h0 | h0
        · exact ha0 (by simpa using h0)
        rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq ha'] at h0
        rw [mem_ball_zero_iff, h0, Complex.norm_conj] at hu
        exact lt_irrefl _ hu
    obtain ⟨r, hr, h'⟩ := key
    refine ⟨min R r, lt_min hR hr, (min_le_left _ _).trans hRR, fun b hb u hu => ?_⟩
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact h' u (Metric.ball_subset_ball (min_le_right _ _) hu)
    · exact h b hb u (Metric.ball_subset_ball (min_le_left _ _) hu)

lemma refl_prod_diff (Z : Multiset ℂ) : Differentiable ℂ fun u => (Z.map fun a => refl a u).prod := by
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    have : Differentiable ℂ (refl a) := by
      unfold refl; split_ifs <;> fun_prop
    simpa using this.fun_mul ih

/-- Main theorem. Sensitivity `S(u) = c ∏ (1 - a u) / D(u)`, `u = z⁻¹`, stable (`D` zero-free on a disc of
radius `> 1`), zeros `a` anywhere off the unit circle (`‖a‖ > 1` are the unstable open-loop poles),
disturbance spectrum `‖G‖²` with `G` zero-free analytic on that disc. -/

theorem bode_entropy (c : ℂ) (hc : c ≠ 0) (Z : Multiset ℂ)
    (hZ : ∀ a ∈ Z, ‖a‖ ≠ 1) (D G : ℂ → ℂ) (R0 : ℝ) (hR0 : 1 < R0)
    (hD : DifferentiableOn ℂ D (Metric.ball 0 R0)) (hD0 : ∀ z ∈ Metric.ball (0:ℂ) R0, D z ≠ 0)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R0)) (hG0 : ∀ z ∈ Metric.ball (0:ℂ) R0, G z ≠ 0)
    (S : ℂ → ℂ) (hS : S = fun u => c * (Z.map fun a => 1 - a * u).prod / D u) :
    ∃ he hd : ℝ,
      Tendsto (fun n : ℕ => gaussEnt n (toep (fun u => ‖S u‖^2 * ‖G u‖^2) n) / n) atTop (𝓝 he) ∧
      Tendsto (fun n : ℕ => gaussEnt n (toep (fun u => ‖G u‖^2) n) / n) atTop (𝓝 hd) ∧
      he - hd = (2 * π)⁻¹ * ∫ ω in (-π)..π, Real.log ‖S (Complex.exp (-(ω:ℂ) * I))‖ ∧
      he - hd = Real.log ‖S 0‖ + ((Z.filter fun a => 1 < ‖a‖).map fun a => Real.log ‖a‖).sum := by
  obtain ⟨R, hR, hRR, href⟩ := refl_radius Z hZ R0 hR0
  have hsub : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 R0 := Metric.ball_subset_ball hRR
  have h0mem : (0:ℂ) ∈ Metric.ball (0:ℂ) R := Metric.mem_ball_self (by linarith)
  set He : ℂ → ℂ := fun u => c * (Z.map fun a => refl a u).prod * G u / D u with hHe
  have hHed : DifferentiableOn ℂ He (Metric.ball 0 R) :=
    ((((refl_prod_diff Z).differentiableOn).const_mul c).mul (hG.mono hsub)).div (hD.mono hsub)
      (fun z hz => hD0 z (hsub hz))
  have hHe0 : ∀ z ∈ Metric.ball (0:ℂ) R, He z ≠ 0 := by
    intro z hz
    refine div_ne_zero (mul_ne_zero (mul_ne_zero hc ?_) (hG0 z (hsub hz))) (hD0 z (hsub hz))
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 h
    exact href a ha z hz h
  have hnorm : ∀ u ∈ Metric.sphere (0:ℂ) |1|, ‖S u‖ * ‖G u‖ = ‖He u‖ := by
    intro u hu
    have hp : ‖(Z.map fun a => 1 - a * u).prod‖ = ‖(Z.map fun a => refl a u).prod‖ := by
      have e : ∀ f : ℂ → ℂ, ‖(Z.map f).prod‖ = (Z.map fun a => ‖f a‖).prod := by
        intro f
        have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (Z.map f)
        simpa [Multiset.map_map, Function.comp_def] using this
      rw [e, e]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => (norm_refl a u (norm_one_of_mem hu)).symm)
    simp only [hS, hHe, norm_div, norm_mul, hp]
    ring
  have hW : ∀ n, toep (fun u => ‖S u‖^2 * ‖G u‖^2) n = toep (fun u => ‖He u‖^2) n := by
    intro n
    ext j k
    simp only [toep, Matrix.of_apply]
    refine circleAverage_congr_sphere fun u hu => ?_
    simp only [← hnorm u hu, mul_pow]
  have hG' : DifferentiableOn ℂ G (Metric.ball 0 R) := hG.mono hsub
  have hG0' : ∀ z ∈ Metric.ball (0:ℂ) R, G z ≠ 0 := fun z hz => hG0 z (hsub hz)
  have hdiff : (1/2 * Real.log (2 * π * Real.exp 1) + Real.log ‖He 0‖)
      - (1/2 * Real.log (2 * π * Real.exp 1) + Real.log ‖G 0‖)
      = Real.log ‖He 0‖ - Real.log ‖G 0‖ := by ring
  have hmean : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) →
      (∀ z ∈ Metric.ball (0:ℂ) R, F z ≠ 0) →
      circleAverage (fun u => Real.log ‖F u‖) 0 1 = Real.log ‖F 0‖ ∧
        CircleIntegrable (fun u => Real.log ‖F u‖) 0 1 := by
    intro F hF hF0
    have hcl : Metric.closedBall (0:ℂ) |1| ⊆ Metric.ball 0 R := by
      refine Metric.closedBall_subset_ball ?_; simpa using hR
    constructor
    · exact ((hF.analyticOnNhd Metric.isOpen_ball).mono hcl).circleAverage_log_norm_of_ne_zero
        fun u hu => hF0 u (hcl hu)
    · exact ((cont_sphere hR hF).norm.log fun u hu =>
        norm_ne_zero_iff.2 (hF0 u (sphere_sub_ball hR hu))).circleIntegrable'
  have hint : circleAverage (fun u => Real.log ‖S u‖) 0 1
      = Real.log ‖He 0‖ - Real.log ‖G 0‖ := by
    rw [← (hmean He hHed hHe0).1, ← (hmean G hG' hG0').1,
      ← circleAverage_fun_sub (hmean He hHed hHe0).2 (hmean G hG' hG0').2]
    refine circleAverage_congr_sphere fun u hu => ?_
    have h1 : ‖G u‖ ≠ 0 := norm_ne_zero_iff.2 (hG0' u (sphere_sub_ball hR hu))
    have h2 : ‖He u‖ ≠ 0 := norm_ne_zero_iff.2 (hHe0 u (sphere_sub_ball hR hu))
    have h3 : ‖S u‖ ≠ 0 := by
      intro h; rw [← hnorm u hu, h, zero_mul] at h2; exact h2 rfl
    simp only [← hnorm u hu, Real.log_mul h3 h1]; ring
  refine ⟨_, _, (rate_tendsto hR hHed hHe0).congr fun n => by rw [hW],
    rate_tendsto hR hG' hG0', ?_, ?_⟩
  · rw [hdiff, ← hint, avg_symm, smul_eq_mul]
  · rw [hdiff]
    have hD00 : ‖D 0‖ ≠ 0 := norm_ne_zero_iff.2 (hD0 0 (hsub h0mem))
    have hG00 : ‖G 0‖ ≠ 0 := norm_ne_zero_iff.2 (hG0 0 (hsub h0mem))
    have hS0 : S 0 = c / D 0 := by simp [hS]
    have hprod : ‖(Z.map fun a => refl a 0).prod‖
          = Real.exp (((Z.filter fun a => 1 < ‖a‖).map fun a => Real.log ‖a‖).sum) := by
      clear hS hS0 hnorm hW hint hHed hHe0 hHe hdiff href
      induction Z using Multiset.induction with
      | empty => simp
      | cons a Z ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          ih (fun b hb => hZ b (Multiset.mem_cons_of_mem hb))]
        have ha1 := hZ a (Multiset.mem_cons_self _ _)
        rcases lt_or_gt_of_ne ha1 with hl | hg
        · have h2 : ¬ 1 < ‖a‖ := not_lt.2 hl.le
          simp [Multiset.filter_cons, refl, hl, h2]
        · have h2 : ¬ ‖a‖ < 1 := not_lt.2 hg.le
          have h3 : ‖refl a 0‖ = ‖a‖ := by simp [refl, h2]
          rw [Multiset.filter_cons, ite_eq_left hg, Multiset.map_add, Multiset.sum_add,
            Multiset.map_singleton, Multiset.sum_singleton, Real.exp_add,
            Real.exp_log (by linarith), h3]
    have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    rw [hS0]
    simp only [hHe, norm_div, norm_mul, hprod]
    rw [Real.log_div (mul_ne_zero (mul_ne_zero hc' (Real.exp_pos _).ne') hG00) hD00,
      Real.log_mul (mul_ne_zero hc' (Real.exp_pos _).ne') hG00,
      Real.log_mul hc' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hc' hD00]
    ring

/-- Satisfiable instance with an unstable pole: deadbeat loop `S = 1 - 2 z⁻¹`, white disturbance:
the entropy rate difference is `log 2`. -/
theorem bode_unstable_example :
    ∃ he hd : ℝ,
      Tendsto (fun n : ℕ => gaussEnt n (toep (fun u => ‖1 - 2 * u‖^2 * ‖(1:ℂ)‖^2) n) / n)
        atTop (𝓝 he) ∧
      Tendsto (fun n : ℕ => gaussEnt n (toep (fun _ => ‖(1:ℂ)‖^2) n) / n) atTop (𝓝 hd) ∧
      he - hd = Real.log 2 := by
  obtain ⟨he, hd, h1, h2, -, h4⟩ := bode_entropy 1 one_ne_zero {2}
    (by simp) (fun _ => 1) (fun _ => 1) 2 one_lt_two (differentiableOn_const _)
    (fun _ _ => one_ne_zero) (differentiableOn_const _) (fun _ _ => one_ne_zero)
    (fun u => 1 - 2 * u) (by funext u; simp)
  refine ⟨he, hd, h1, h2, ?_⟩
  rw [h4]
  simp [Multiset.filter_singleton]

end Bode

end AppliedTheorems.BodeEntropy
