import Mathlib

/-!
# Lossless release of two staircase mechanisms

## Setting

The query `u` is any real number, and `u`, `u'` are adjacent iff `|u - u'| ≤ 1`.  Mechanisms are
Borel probability measures depending on `u`; where a mechanism may depend on `u` in any measurable way it
is a Markov kernel.  `IsDP ε P` is `ε`-differential privacy of `u ↦ P u`.
`staircase q g` is the noise `V(q,g)`: the symmetric law on the line with density proportional to
`q ^ ⌈|v| - g⌉`, where `q ∈ (0,1)` and `g ∈ [0,1]`.  `IsRelease κ μ₁ μ₂ ε` says that `κ` is a
Markov kernel `u ↦ law of (Y₁,Y₂)` with `Yᵢ ∼ u + μᵢ` for every `u` such that the pair is jointly
`ε`-DP.

## What is proved

* `saturation` (and the measure form `saturation_measure`).  Let `g₂ ∈ (0,1)`.  If
  `u ↦ (u + V₁, u + V₂)` is jointly `(-log q₂)`-DP and `V₂ ∼ V(q₂,g₂)`, then `V₁ - V₂` is
  independent of `V₂`.
* `classification` (Theorem 1).  Let `q₁, q₂ ∈ (0,1)`, `g₁ ∈ [0,1]`, and `g₂ ∈ (0,1)`
  irrational.  A release of `V(q₁,g₁)` and `V(q₂,g₂)` at joint level `-log q₂` exists, with any coupling and any measurable dependence on `u`, iff `(q₁,g₁) = (q₂,g₂)`.
* `eq_of_postprocessing`.  The special case of a post-processing kernel which does not look at
  `u`.  This case is not new in method: it follows from the convolution criterion of Boll and
  Torgersen together with inclusion of the zero sets of characteristic functions.
* Corollary B, for a loss `L` as in `IsLoss` (continuous, strictly increasing, unbounded and
  nonnegative on `[0,∞)`, with `∑ qᵏ L(k+1)` finite for all `q ∈ (0,1)`):
  - `optimal_additive`: among all additive `e`-DP noises (not assumed symmetric) the worst case
    loss `sup_u E L(|Y - u|)` is minimised by `V(e^-e, g_L(e^-e))` and by no other noise
    (`worstCost_additive` identifies the worst case loss with `cost`);
  - `optValue_le_worstCost`: no `e`-DP mechanism, additive or not, has a smaller worst case loss;
  - `no_optimal_release`: if `0 < e₁ < e₂` and `g_L(e^-e₂)` is irrational, there is no release
    with `(Y₁,Y₂)` jointly `e₂`-DP, `Y₁` `e₁`-DP and both `Yᵢ` worst case optimal.  Here the
    marginal mechanisms need not be additive;
  - `excess_cost`: under the same hypotheses there is `c > 0` such that every such release has
    excess cost at least `c` in one of the two answers.
  `g_L` is `gOpt L`, the solution in `(0,1)` of the equation `IsThreshold`; it exists
  (`isThreshold_gOpt`) and is the only one (`isThreshold_unique`).  `irrational_gOpt_example`
  shows that the irrationality hypothesis can be met.
* Complement C, for `L(x) = x`, where `g_L(e^-e) = 1 / (1 + e^{e/2})` (`gOpt_id`,
  `absRelease_iff_optimal`):
  - `absRelease_necessary`: if `0 < e₁ < e₂`, `g_L(e^-e₂) = p/m` and a release of the two optimal
    noises exists, then `g_L(e^-e₁) = a/m` with an integer `p < a < m/2` (for every representation
    `p/m`, so in particular for lowest terms);
  - `countable_absRelease`: the pairs `(e₁,e₂)`, `0 < e₁ < e₂`, with a release are countable;
  - `absRelease_example`: `(log (9/4), log 16)` has a release, in fact by post-processing
    (`staircase_example_conv`).
* Remark, on the exponential mechanism with score `-⌈|y - u| - g⌉`, that is, the law `expMech t g u`
  with density proportional to `exp (-t ⌈|y - u| - g⌉)`:
  - `expMech_no_release`: for irrational `g` and any `0 < t₁ < t₂` there is no jointly `t₂`-DP
    coupling of the mechanisms at `t₁` and `t₂`;
  - `expMech_postprocessing`: for `g ∈ {0, 1/2, 1}` post-processing exists.
  This is **not** a new resolution of the question whether exponential mechanisms support
  lossless multiple release.  That question, posed by Andersson, Retschmeier, Nelson and Pagh,
  was already answered in the negative by Retschmeier (PhD thesis 2026, Lemma 6.35) with an
  example on three outputs, for release by post-processing of the least private answer.  The statement
  here adds one family on the real line and also excludes couplings that depend on `u`, measured
  against the exact privacy level `t₂` of the finer mechanism.

## What is not proved

* The query is real valued and unrestricted.  Bounded or integer valued queries are not covered;
  for integer queries geometric mechanisms do allow release.
* One dimension only.  Ordinary differential privacy with adjacency `|u - u'| ≤ 1`, not metric
  (Lipschitz) privacy.
* "Lossless" means that the joint privacy level equals the level of the finer release.  Nothing is
  said about approximate `(ε,δ)` privacy.
* The constant `c` in `excess_cost` is not quantified.
* Theorem 1 needs `g₂` irrational.  For rational `g₂` there is no classification.  There are only
  necessary conditions (`num_zeros_of_release`, and Complement C for the absolute loss) and some
  cases with a release: equal parameters, `g₁ = g₂ ∈ {0, 1/2, 1}` with `q₂ < q₁`
  (`staircase_eq_conv`), and one example for the absolute loss (`staircase_example_conv`).

## Proof idea

* A staircase law is a mixture of uniform laws, which gives its characteristic function; up to a
  positive factor it is `(sin (g w) + q sin ((1 - g) w)) / w`.
* Saturation: the privacy inequality of `V(q,g)` is tight between neighbouring level sets, and a
  sum of two measures obeying the same bound must inherit this tightness.  So the two densities
  relative to `V(q,g)` agree on adjacent level intervals, hence are constant.
* Theorem 1: averaging a release over translations of `u` and taking a weak limit gives noise
  `(V₁,V₂)` with the same marginals and the same joint privacy.  Saturation gives
  `V₁ = V₂ + W` with `W` independent of `V₂`, so every zero of the characteristic function of
  `V(q₂,g₂)` is a zero of that of `V(q₁,g₁)`.  For irrational `g₂` this is turned, through the
  closure of a cyclic subgroup of the two dimensional torus, into proportionality of the two
  phase functions, and then into equality of the parameters.
* Corollary B: fold the density at the origin and cut it into unit pieces.  A likelihood ratio
  inequality replaces the pieces by a geometric sequence, a bathtub argument fixes the profile,
  and saturation gives uniqueness.  The bound `c` comes from tightness and a weak limit.
* Complement C: the zero set argument for rational parameters gives the necessary condition.  The
  example is an explicit independent noise obtained from a fixed point equation on the integers.

## Sources

* S. Geng, P. Viswanath, *The optimal mechanism in differential privacy*, arXiv 1212.1186
  (optimality of staircase noise).
* G. Boll (1955) and E. Torgersen (1972), convolution criterion for comparison of translation
  experiments (the post-processing special case).
* Wang et al., arXiv 2606.15543, Remark 4.1 and Appendix F: numerical observation that no additive
  residual turns one particular staircase law into another.
* F. Koufogiannis, S. Han, G. Pappas, *Gradual release of sensitive data under differential
  privacy*, arXiv 1504.00429: conjecture on gradual release, stated for Lipschitz privacy.
  Staircase noise is not Lipschitz private, so nothing here contradicts their Laplace result.
* Andersson, Retschmeier, Nelson, Pagh, arXiv 2505.22449: the question on
  lossless multiple release for the exponential mechanism.
* M. Retschmeier, *The Power of Input Perturbation for Data Privacy*, PhD thesis, 2026,
  Section 6.7.2, Lemma 6.35: negative answer to that question.
-/

namespace AppliedTheorems.StaircaseLosslessRelease

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

/-! ## Definitions -/

/-- The level `⌈|v| - g⌉` of the point `v`. -/
def level (g v : ℝ) : ℤ := ⌈|v| - g⌉

/-- The unnormalised staircase density `q ^ ⌈|v| - g⌉`. -/
def weight (q g v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (q ^ level g v)

/-- `V(q,g)`: the symmetric noise law with density proportional to `q ^ ⌈|v| - g⌉`. -/
def staircase (q g : ℝ) : Measure ℝ :=
  (∫⁻ v, weight q g v)⁻¹ • volume.withDensity (weight q g)

/-- `ε`-differential privacy of a mechanism `u ↦ P u` with a real query `u`,
where `u` and `u'` are adjacent iff `|u - u'| ≤ 1`. -/
def IsDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P : ℝ → Measure Ω) : Prop :=
  ∀ u u' : ℝ, |u - u'| ≤ 1 → ∀ B : Set Ω, MeasurableSet B →
    P u B ≤ ENNReal.ofReal (Real.exp ε) * P u' B

/-- The additive noise mechanism `u ↦ law of u + X` with `X ∼ μ`. -/
def additive (μ : Measure ℝ) (u : ℝ) : Measure ℝ := μ.map (u + ·)

/-- Quasi invariance under the shifts `d s` with `|s| ≤ 1`. -/
def ShiftBound {E : Type*} [Add E] [MeasurableSpace E] (C : ℝ≥0∞) (d : ℝ → E)
    (μ : Measure E) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ A : Set E, MeasurableSet A → μ ((d s + ·) ⁻¹' A) ≤ C * μ A

/-- The diagonal shift of the plane. -/
def diag (s : ℝ) : ℝ × ℝ := (s, s)

/-- `sin (g w) + q sin ((1 - g) w)`, the numerator of the characteristic function of `V(q,g)`. -/
def num (q g w : ℝ) : ℝ := Real.sin (g * w) + q * Real.sin ((1 - g) * w)

/-- `|1 - q e^{iw}|^2`. -/
def pois (q w : ℝ) : ℝ := 1 - 2 * q * Real.cos w + q ^ 2

lemma pois_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (w : ℝ) : 0 < pois q w := by
  unfold pois
  have h1 := Real.cos_le_one w
  have h2 : 0 < (1 - q) ^ 2 := by
    have : 0 < 1 - q := by linarith [hq.2]
    positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * q by linarith [hq.1])]

lemma den_pos {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    0 < g + q * (1 - g) := by
  rcases hg with ⟨h0, h1⟩
  nlinarith [hq.1, hq.2]

/-! ## The staircase law as a mixture of uniform laws -/

lemma measurable_level (g : ℝ) : Measurable (level g) := by
  unfold level; fun_prop

lemma measurable_weight (q g : ℝ) : Measurable (weight q g) :=
  (measurable_of_countable (fun n : ℤ => ENNReal.ofReal (q ^ n))).comp (measurable_level g)

lemma weight_ne_top (q g v : ℝ) : weight q g v ≠ ⊤ := ENNReal.ofReal_ne_top

lemma weight_pos {q : ℝ} (hq : 0 < q) (g v : ℝ) : 0 < weight q g v :=
  ENNReal.ofReal_pos.2 (zpow_pos hq _)

lemma hasSum_tail {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    HasSum (fun k : ℕ => if m ≤ k then (1 - q) * q ^ k else 0) (q ^ m) := by
  have h1 : (1 - q) ≠ 0 := by linarith [hq.2]
  have h := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left (q ^ m * (1 - q))
  rw [mul_assoc, mul_inv_cancel₀ h1, mul_one] at h
  rw [← hasSum_nat_add_iff' m]
  have h0 : (∑ i ∈ Finset.range m, if m ≤ i then (1 - q) * q ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ite_eq_right]; simpa using hi
  rw [h0, sub_zero]
  refine h.congr_fun fun k => ?_
  rw [ite_eq_left (Nat.le_add_left _ _), pow_add]; ring

lemma weight_eq_tsum {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv : v ≠ 0) :
    weight q g v = ∑' k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) *
      (Icc (-((k : ℝ) + g)) (k + g)).indicator 1 v := by
  have hn : 0 ≤ level g v := by
    have : (-1 : ℤ) < level g v := by
      unfold level
      rw [Int.lt_ceil]
      have := abs_pos.2 hv
      push_cast; linarith [hg.2]
    omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  have hmem : ∀ k : ℕ, v ∈ Icc (-((k : ℝ) + g)) (k + g) ↔ m ≤ k := by
    intro k
    rw [mem_Icc, ← abs_le]
    have : level g v ≤ (k : ℤ) ↔ |v| ≤ k + g := by
      unfold level
      rw [Int.ceil_le, sub_le_iff_le_add]
      norm_cast
    rw [← this, hm]; exact Int.ofNat_le
  have h1q : (0 : ℝ) ≤ 1 - q := by linarith [hq.2]
  have e : ∀ k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) *
      (Icc (-((k : ℝ) + g)) (k + g)).indicator 1 v
      = ENNReal.ofReal (if m ≤ k then (1 - q) * q ^ k else 0) := by
    intro k
    by_cases h : m ≤ k
    · rw [indicator_of_mem ((hmem k).2 h), ite_eq_left h]; simp
    · rw [indicator_of_notMem (mt (hmem k).1 h), ite_eq_right h]; simp
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ (hasSum_tail hq m).summable,
    (hasSum_tail hq m).tsum_eq]
  · unfold weight; rw [hm, zpow_natCast]
  · intro k
    split
    · exact mul_nonneg h1q (pow_nonneg hq.1.le _)
    · exact le_rfl

lemma lintegral_mul_weight {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v * weight q g v = ∑' k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) *
      ∫⁻ v in Icc (-((k : ℝ) + g)) (k + g), F v := by
  have h : ∀ᵐ v : ℝ, F v * weight q g v = ∑' k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) *
      (Icc (-((k : ℝ) + g)) (k + g)).indicator F v := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
    rw [weight_eq_tsum hq hg hv, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases h : v ∈ Icc (-((k : ℝ) + g)) (k + g)
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one, mul_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero]
  rw [lintegral_congr_ae h, lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ (hF.indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc]
  · exact fun k => ((hF.indicator measurableSet_Icc).const_mul _).aemeasurable

lemma hasSum_mass {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (g : ℝ) :
    HasSum (fun k : ℕ => (1 - q) * q ^ k * (2 * (k + g))) (2 * (g + q / (1 - q))) := by
  have h1 : (1 - q) ≠ 0 := by linarith [hq.2]
  have hn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (2 * (1 - q))
  have b := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left (2 * (1 - q) * g)
  have c := a.add b
  have e : 2 * (1 - q) * (q / (1 - q) ^ 2) + 2 * (1 - q) * g * (1 - q)⁻¹
      = 2 * (g + q / (1 - q)) := by
    field_simp; ring
  rw [e] at c
  exact c.congr_fun fun k => by ring

lemma lintegral_weight {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    ∫⁻ v, weight q g v = ENNReal.ofReal (2 * (g + q / (1 - q))) := by
  have h := lintegral_mul_weight hq hg (F := fun _ => 1) measurable_const
  simp only [one_mul, setLIntegral_one] at h
  have h1q : (0 : ℝ) ≤ 1 - q := by linarith [hq.2]
  rw [h, ← (hasSum_mass hq g).tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ (hasSum_mass hq g).summable]
  · refine tsum_congr fun k => ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (mul_nonneg h1q (pow_nonneg hq.1.le _))]
    congr 2; ring
  · intro k
    have : (0 : ℝ) ≤ k + g := add_nonneg (Nat.cast_nonneg _) hg.1
    exact mul_nonneg (mul_nonneg h1q (pow_nonneg hq.1.le _)) (by linarith)

lemma mass_pos {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    0 < 2 * (g + q / (1 - q)) := by
  have : 0 < q / (1 - q) := div_pos hq.1 (by linarith [hq.2])
  linarith [hg.1]

lemma staircase_eq {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    staircase q g = (ENNReal.ofReal (2 * (g + q / (1 - q))))⁻¹ •
      volume.withDensity (weight q g) := by
  rw [staircase, lintegral_weight hq hg]

lemma isProbabilityMeasure_staircase {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hg : g ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (staircase q g) := by
  refine ⟨?_⟩
  unfold staircase
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel]
  · rw [lintegral_weight hq hg]
    exact (ENNReal.ofReal_pos.2 (mass_pos hq hg)).ne'
  · rw [lintegral_weight hq hg]
    exact ENNReal.ofReal_ne_top

/-! ## The characteristic function -/

lemma integral_Icc_cexp {w a : ℝ} (hw : w ≠ 0) (ha : 0 ≤ a) :
    ∫ x in Icc (-a) a, Complex.exp (w * x * Complex.I)
      = ((2 * Real.sin (a * w) / w : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hc : (w : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  have e : (fun x : ℝ => Complex.exp (w * x * Complex.I))
      = fun x : ℝ => Complex.exp ((w * Complex.I) * x) := by
    funext x; ring_nf
  rw [e, integral_exp_mul_complex hc, div_eq_iff hc]
  have e1 : (w : ℂ) * Complex.I * (a : ℂ) = ((a * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : (w : ℂ) * Complex.I * ((-a : ℝ) : ℂ) = ((-(a * w) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring

lemma hasSum_sin {q g w : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => q ^ k * Real.sin ((k + g) * w)) (num q g w / pois q w) := by
  have hz : ‖(q : ℂ) * Complex.exp (w * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq.1.le]
    exact hq.2
  have h := (hasSum_geometric_of_norm_lt_one hz).mul_left (Complex.exp ((g * w : ℝ) * Complex.I))
  have h' := Complex.hasSum_im h
  have e : ∀ k : ℕ, (Complex.exp ((g * w : ℝ) * Complex.I) *
      ((q : ℂ) * Complex.exp (w * Complex.I)) ^ k).im = q ^ k * Real.sin ((k + g) * w) := by
    intro k
    have : Complex.exp ((g * w : ℝ) * Complex.I) * ((q : ℂ) * Complex.exp (w * Complex.I)) ^ k
        = ((q ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) + g) * w : ℝ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      push_cast; ring_nf
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp only [e] at h'
  have e2 : (Complex.exp ((g * w : ℝ) * Complex.I) *
      (1 - (q : ℂ) * Complex.exp (w * Complex.I))⁻¹).im = num q g w / pois q w := by
    have hre : (1 - (q : ℂ) * Complex.exp (w * Complex.I)).re = 1 - q * Real.cos w := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (1 - (q : ℂ) * Complex.exp (w * Complex.I)).im = -(q * Real.sin w) := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hns : Complex.normSq (1 - (q : ℂ) * Complex.exp (w * Complex.I)) = pois q w := by
      rw [Complex.normSq_apply, hre, him, pois]
      linear_combination (q ^ 2) * Real.sin_sq_add_cos_sq w
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hns, hre, him,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, num]
    have : (1 - g) * w = w - g * w := by ring
    rw [this, Real.sin_sub]
    ring
  rwa [e2] at h'

/-- The characteristic function of `V(q,g)`. -/
theorem charFun_staircase {q g w : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1)
    (hw : w ≠ 0) :
    charFun (staircase q g) w
      = (((1 - q) ^ 2 / (g + q * (1 - g)) * (num q g w / (w * pois q w)) : ℝ) : ℂ) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith [hq.2]
  have hZ := mass_pos hq hg
  let I : ℕ → Set ℝ := fun k => Icc (-((k : ℝ) + g)) (k + g)
  let F : ℕ → ℝ → ℂ := fun k =>
    (I k).indicator fun x => ((1 - q) * q ^ k : ℝ) • Complex.exp (w * x * Complex.I)
  have hkg : ∀ k : ℕ, (0 : ℝ) ≤ k + g := fun k => add_nonneg (Nat.cast_nonneg _) hg.1
  have hc : ∀ k : ℕ, 0 ≤ (1 - q) * q ^ k := fun k => mul_nonneg h1q.le (pow_nonneg hq.1.le _)
  have hae : ∀ᵐ x : ℝ, (weight q g x).toReal • Complex.exp (w * x * Complex.I)
      = ∑' k, F k x := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    have e : ∀ k : ℕ, F k x = (ENNReal.ofReal ((1 - q) * q ^ k) *
        (I k).indicator 1 x).toReal • Complex.exp (w * x * Complex.I) := by
      intro k
      by_cases h : x ∈ I k
      · simp [F, indicator_of_mem h, ENNReal.toReal_ofReal h1q.le,
          ENNReal.toReal_ofReal (pow_nonneg hq.1.le k), ENNReal.ofReal_mul h1q.le]
      · simp [F, indicator_of_notMem h]
    simp_rw [e]
    have hsum : ∑' k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) * (I k).indicator 1 x ≠ ⊤ := by
      rw [← weight_eq_tsum hq hg hx]; exact weight_ne_top _ _ _
    rw [(ENNReal.summable_toReal hsum).tsum_smul_const, ← ENNReal.tsum_toReal_eq,
      ← weight_eq_tsum hq hg hx]
    · intro k
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      by_cases h : x ∈ I k
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
  have hF : ∀ k, AEStronglyMeasurable (F k) volume := fun k =>
    (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Icc
  have hnorm : ∑' k, ∫⁻ x, ‖F k x‖ₑ ≠ ⊤ := by
    have e : ∀ k : ℕ, ∫⁻ x, ‖F k x‖ₑ
        = ENNReal.ofReal ((1 - q) * q ^ k * (2 * (k + g))) := by
      intro k
      have : (fun x => ‖F k x‖ₑ)
          = (I k).indicator (fun _ => ENNReal.ofReal ((1 - q) * q ^ k)) := by
        funext x
        by_cases h : x ∈ I k
        · simp only [F, indicator_of_mem h, ← ofReal_norm, norm_smul]
          rw [Real.norm_of_nonneg (hc k), ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        · simp [F, indicator_of_notMem h]
      rw [this, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (hc k)]
      congr 2; ring
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg _ (hasSum_mass hq g).summable]
    · exact ENNReal.ofReal_ne_top
    · intro k
      exact mul_nonneg (hc k) (by linarith [hkg k])
  have hint : ∀ k : ℕ, ∫ x, F k x
      = (((1 - q) * (2 / w)) * (q ^ k * Real.sin ((k + g) * w)) : ℝ) := by
    intro k
    simp only [F, I]
    rw [integral_indicator measurableSet_Icc, integral_smul, integral_Icc_cexp hw (hkg k),
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; ring
  have hmain : ∫ x, (weight q g x).toReal • Complex.exp (w * x * Complex.I)
      = (((1 - q) * (2 / w) * (num q g w / pois q w) : ℝ) : ℂ) := by
    rw [integral_congr_ae hae, integral_tsum hF hnorm]
    simp_rw [hint]
    rw [← Complex.ofReal_tsum, ((hasSum_sin (g := g) (w := w) hq).mul_left _).tsum_eq]
  rw [charFun_apply_real, staircase_eq hq hg, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (measurable_weight q g)
      (Eventually.of_forall fun x => (weight_ne_top q g x).lt_top), hmain,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hD := den_pos hq hg
  have hP := pois_pos hq w
  have e : g + q / (1 - q) = (g + q * (1 - g)) / (1 - q) := by field_simp; ring
  rw [e]
  field_simp

/-! ## Saturation: a private decomposition of staircase noise is proportional -/

/-- `f` equals `c` almost everywhere on `S`. -/
def Cst (f : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (S : Set ℝ) : Prop := ∀ᵐ x, x ∈ S → f x = c

lemma Cst.mono {f c S T} (h : Cst f c S) (hT : T ⊆ S) : Cst f c T := by
  filter_upwards [h] with x hx hxT using hx (hT hxT)

lemma Cst.eq {f c c' S T} (h : Cst f c S) (h' : Cst f c' T) (hne : volume (S ∩ T) ≠ 0) :
    c = c' := by
  by_contra hcc
  apply hne
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h, h'] with x hx hx' hm
  exact hcc (by rw [← hx hm.1, hx' hm.2])

/-- The relation that saturation of the privacy inequality imposes. -/
def Rel (g : ℝ) (f : ℝ → ℝ≥0∞) : Prop :=
  ∀ᵐ p : ℝ × ℝ, |p.2 - p.1| ≤ 1 → level g p.1 = level g p.2 - 1 → f p.1 = f p.2

lemma cst_of_rect {g : ℝ} {f : ℝ → ℝ≥0∞} (hR : Rel g f) {a b a' b' : ℝ} (hab : a < b)
    (hab' : a' < b') (n : ℤ) (hI : ∀ x ∈ Ioo a b, level g x = n)
    (hJ : ∀ x ∈ Ioo a' b', level g x = n + 1) (hd : ∀ w ∈ Ioo a b, ∀ x ∈ Ioo a' b', |x - w| ≤ 1) :
    ∃ c, Cst f c (Ioo a b) ∧ Cst f c (Ioo a' b') := by
  have hvol : ∀ {a b : ℝ}, a < b → volume (Ioo a b) ≠ 0 := by
    intro a b h
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero]
    linarith
  have h' : ∀ᵐ w, ∀ᵐ x, w ∈ Ioo a b → x ∈ Ioo a' b' → f w = f x := by
    have h : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume,
        p.1 ∈ Ioo a b → p.2 ∈ Ioo a' b' → f p.1 = f p.2 := by
      rw [← Measure.volume_eq_prod]
      filter_upwards [hR] with p hp h1 h2
      exact hp (hd _ h1 _ h2) (by rw [hI _ h1, hJ _ h2]; ring)
    exact Measure.ae_ae_of_ae_prod h
  obtain ⟨w₀, hw₀, h₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hvol hab) (ae_restrict_of_ae h')
  have hJc : Cst f (f w₀) (Ioo a' b') := by
    filter_upwards [h₀] with x hx hxm using (hx hw₀ hxm).symm
  refine ⟨f w₀, ?_, hJc⟩
  filter_upwards [h'] with w hw hwm
  have : ∀ᵐ x ∂volume.restrict (Ioo a' b'), f w = f w₀ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw, hJc] with x h1 h2 hxm
    rw [h1 hwm hxm, h2 hxm]
  obtain ⟨x, -, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hvol hab') this
  exact hx

lemma level_zero {g x : ℝ} (hg : g < 1) (hx : |x| < g) : level g x = 0 := by
  unfold level
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith [abs_nonneg x]

lemma level_shell {g x : ℝ} (hg : 0 ≤ g) (k : ℕ) (hx : x ∈ Ioo (g + k) (g + k + 1)) :
    level g x = k + 1 := by
  have h0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith [hx.1]
  unfold level
  rw [abs_of_nonneg h0, Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith [hx.1, hx.2]

lemma cst_halfline {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hR : Rel g f) :
    ∃ c, Cst f c (Ioi (max (g - 1) (-g))) := by
  obtain ⟨hg0, hg1⟩ := hg
  set δ := min g (1 - g) with hδ
  have hδ0 : 0 < δ := lt_min hg0 (by linarith)
  have hδg : δ ≤ g := min_le_left _ _
  have hδg' : δ ≤ 1 - g := min_le_right _ _
  set e : ℕ → ℝ := fun n => δ / (n + 2) with he
  have he0 : ∀ n, 0 < e n := fun n => div_pos hδ0 (by positivity)
  have he2 : ∀ n, e n ≤ δ / 2 := fun n => by
    apply div_le_div_of_nonneg_left hδ0.le two_pos
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have helim : ∀ t > 0, ∃ n, e n < t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (δ / t)
    refine ⟨n, ?_⟩
    rw [he]
    simp only
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht] at hn
    nlinarith
  have hvol : ∀ {a b : ℝ}, a < b → volume (Ioo a b) ≠ 0 := by
    intro a b h
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero]
    linarith
  -- the two families of rectangles around the breakpoint `g`
  have r1 : ∀ n, ∃ c, Cst f c (Ioo (g - e n) g) ∧ Cst f c (Ioo g (g + 1 - e n)) := by
    intro n
    have := he0 n; have := he2 n
    refine cst_of_rect hR (by linarith) (by linarith) 0 ?_ ?_ ?_
    · intro x hx
      refine level_zero hg1 (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
    · intro x hx
      exact level_shell hg0.le 0 ⟨by simpa using hx.1, by push_cast; linarith [hx.2]⟩
    · intro w hw x hx
      rw [abs_le]; constructor <;> linarith [hw.1, hw.2, hx.1, hx.2]
  have r2 : ∀ n, ∃ c, Cst f c (Ioo (max (g - 1 + e n) (-g)) g) ∧ Cst f c (Ioo g (g + e n)) := by
    intro n
    have := he0 n; have := he2 n
    refine cst_of_rect hR (max_lt (by linarith) (by linarith)) (by linarith) 0 ?_ ?_ ?_
    · intro x hx
      refine level_zero hg1 (abs_lt.2 ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩)
    · intro x hx
      exact level_shell hg0.le 0 ⟨by simpa using hx.1, by push_cast; linarith [hx.2]⟩
    · intro w hw x hx
      have := (le_max_left _ _).trans_lt hw.1
      rw [abs_le]; constructor <;> linarith [hw.2, hx.1, hx.2]
  choose c1 h1 h1' using r1
  choose c2 h2 h2' using r2
  have h12 : ∀ n, c1 n = c2 n := by
    intro n
    have := he0 n; have := he2 n
    refine (h1 n).eq (h2 n) ?_
    have hsub : Ioo (g - e n) g ⊆ Ioo (max (g - 1 + e n) (-g)) g :=
      Ioo_subset_Ioo_left (max_le (by linarith) (by linarith))
    rw [inter_eq_self_of_subset_left hsub]
    exact hvol (by linarith)
  have hmono : ∀ n, e n ≤ e 0 := by
    intro n
    apply div_le_div_of_nonneg_left hδ0.le (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast; linarith
  have h10 : ∀ n, c1 n = c1 0 := by
    intro n
    have := he0 n
    refine (h1 n).eq (h1 0) ?_
    rw [inter_eq_self_of_subset_left (Ioo_subset_Ioo_left (by linarith [hmono n]))]
    exact hvol (by linarith)
  set c := c1 0 with hc
  have hR1 : Cst f c (Ioo g (g + 1)) := by
    have : ∀ᵐ x, ∀ n, x ∈ Ioo g (g + 1 - e n) → f x = c := by
      rw [ae_all_iff]
      intro n
      rw [← h10 n]; exact h1' n
    filter_upwards [this] with x hx hxm
    obtain ⟨n, hn⟩ := helim (g + 1 - x) (by linarith [hxm.2])
    exact hx n ⟨hxm.1, by linarith⟩
  have hL : Cst f c (Ioo (max (g - 1) (-g)) g) := by
    have : ∀ᵐ x, ∀ n, x ∈ Ioo (max (g - 1 + e n) (-g)) g → f x = c := by
      rw [ae_all_iff]
      intro n
      rw [← h10 n, h12 n]; exact h2 n
    filter_upwards [this] with x hx hxm
    have hx1 := (le_max_left _ _).trans_lt hxm.1
    obtain ⟨n, hn⟩ := helim (x - (g - 1)) (by linarith)
    exact hx n ⟨max_lt (by linarith) ((le_max_right _ _).trans_lt hxm.1), hxm.2⟩
  have hstep : ∀ k : ℕ, Cst f c (Ioo (g + k) (g + k + 1)) := by
    intro k
    induction k with
    | zero => simpa using hR1
    | succ k ih =>
      have r : ∀ n, Cst f c (Ioo (g + k + 1) (g + k + 1 + 1 - e n)) := by
        intro n
        have := he0 n; have := he2 n
        obtain ⟨c', hI, hJ⟩ : ∃ c', Cst f c' (Ioo (g + k + 1 - e n) (g + k + 1)) ∧
            Cst f c' (Ioo (g + k + 1) (g + k + 1 + 1 - e n)) := by
          refine cst_of_rect hR (by linarith) (by linarith) (k + 1) ?_ ?_ ?_
          · intro x hx
            exact level_shell hg0.le k ⟨by linarith [hx.1], hx.2⟩
          · intro x hx
            have := level_shell (x := x) hg0.le (k + 1)
              ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
            rw [this]; push_cast; ring
          · intro w hw x hx
            rw [abs_le]; constructor <;> linarith [hw.1, hw.2, hx.1, hx.2]
        have : c' = c := by
          refine hI.eq ih ?_
          have hsub : Ioo (g + k + 1 - e n) (g + k + 1) ⊆ Ioo (g + k) (g + k + 1) :=
            Ioo_subset_Ioo_left (by linarith)
          rw [inter_eq_self_of_subset_left hsub]
          exact hvol (by linarith)
        rwa [this] at hJ
      have : ∀ᵐ x, ∀ n, x ∈ Ioo (g + k + 1) (g + k + 1 + 1 - e n) → f x = c :=
        ae_all_iff.2 r
      filter_upwards [this] with x hx hxm
      push_cast at hxm
      rw [← add_assoc] at hxm
      obtain ⟨n, hn⟩ := helim (g + k + 1 + 1 - x) (by linarith [hxm.2])
      exact hx n ⟨hxm.1, by linarith⟩
  refine ⟨c, ?_⟩
  have hbr : ∀ᵐ x : ℝ, x ∉ range (fun k : ℕ => g + k) :=
    (countable_range _).ae_notMem _
  filter_upwards [hL, ae_all_iff.2 hstep, hbr] with x hx1 hx2 hx3 hxm
  rcases lt_trichotomy x g with h | h | h
  · exact hx1 ⟨hxm, h⟩
  · exact absurd ⟨0, by simp [h]⟩ hx3
  · have h0 : 0 ≤ x - g := by linarith
    set k := ⌊x - g⌋₊ with hk
    have a := Nat.floor_le h0
    have b := Nat.lt_floor_add_one (x - g)
    rw [← hk] at a b
    refine hx2 k ⟨lt_of_le_of_ne (by linarith) ?_, by linarith⟩
    exact fun h => hx3 ⟨k, h⟩

lemma cst_univ {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hR : Rel g f) :
    ∃ c, ∀ᵐ x, f x = c := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  have hR' : Rel g (fun x => f (-x)) := by
    have h2 : MeasurePreserving (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x))
        volume volume := by
      rw [Measure.volume_eq_prod]; exact hneg.prod hneg
    filter_upwards [h2.quasiMeasurePreserving.ae hR] with p hp h1 h2
    have e : ∀ x, level g (-x) = level g x := fun x => by simp [level]
    simp only [Prod.map_fst, Prod.map_snd, e] at hp
    refine hp ?_ h2
    rwa [neg_sub_neg, abs_sub_comm]
  obtain ⟨c, hc⟩ := cst_halfline hg hR
  obtain ⟨c', hc'⟩ := cst_halfline hg hR'
  set m := max (g - 1) (-g) with hm
  have hm0 : m < 0 := max_lt (by linarith [hg.2]) (by linarith [hg.1])
  have hc'' : Cst f c' (Iio (-m)) := by
    filter_upwards [hneg.quasiMeasurePreserving.ae hc'] with x hx hxm
    have := hx (show -x ∈ Ioi m by
      have : x < -m := hxm
      show m < -x
      linarith)
    simpa using this
  have hcc : c = c' := by
    refine hc.eq hc'' ?_
    rw [Ioi_inter_Iio, Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero]
    linarith
  refine ⟨c, ?_⟩
  filter_upwards [hc, hc''] with x h1 h2
  by_cases h : m < x
  · exact h1 h
  · rw [hcc]
    exact h2 (show x < -m by linarith)

lemma weight_drop {q g x y : ℝ} (hq : 0 < q) (h : level g x = level g y - 1) :
    weight q g x = ENNReal.ofReal q⁻¹ * weight q g y := by
  unfold weight
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hq.le), h, zpow_sub_one₀ hq.ne', mul_comm]

/-- **Saturation, measure form.** If `V(q,g)` with `g ∈ (0,1)` is the sum of two measures which
are both quasi invariant with the privacy factor `q⁻¹` of `V(q,g)`, then both are multiples of
`V(q,g)`. -/
theorem saturation_measure {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Ioo (0 : ℝ) 1)
    {μ₁ μ₂ : Measure ℝ} (hsum : μ₁ + μ₂ = staircase q g)
    (h₁ : ShiftBound (ENNReal.ofReal q⁻¹) id μ₁)
    (h₂ : ShiftBound (ENNReal.ofReal q⁻¹) id μ₂) :
    μ₁ = μ₁ univ • staircase q g := by
  have hg' : g ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hg
  have := isProbabilityMeasure_staircase hq hg'
  set V := staircase q g with hV
  set z : ℝ≥0∞ := (ENNReal.ofReal (2 * (g + q / (1 - q))))⁻¹ with hz
  have hz0 : z ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hzt : z ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (mass_pos hq hg')).ne'
  set h : ℝ → ℝ≥0∞ := fun x => z * weight q g x with hh
  have hhm : Measurable h := (measurable_weight q g).const_mul _
  have hVd : V = volume.withDensity h := by
    rw [hV, staircase_eq hq hg', ← hz]
    exact (withDensity_smul z (measurable_weight q g)).symm
  have hh0 : ∀ x, h x ≠ 0 := fun x => mul_ne_zero hz0 (weight_pos hq.1 g x).ne'
  have hht : ∀ x, h x ≠ ⊤ := fun x => ENNReal.mul_ne_top hzt (weight_ne_top _ _ _)
  have hac : volume ≪ V := by
    rw [hVd]
    exact withDensity_absolutelyContinuous' hhm.aemeasurable (Eventually.of_forall hh0)
  have : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_of_le V (hsum ▸ Measure.le_add_right le_rfl)
  have : IsFiniteMeasure μ₂ :=
    isFiniteMeasure_of_le V (hsum ▸ Measure.le_add_left le_rfl)
  have ac₁ : μ₁ ≪ V := Measure.absolutelyContinuous_of_le (hsum ▸ Measure.le_add_right le_rfl)
  have ac₂ : μ₂ ≪ V := Measure.absolutelyContinuous_of_le (hsum ▸ Measure.le_add_left le_rfl)
  set f₁ := μ₁.rnDeriv V with hf₁
  set f₂ := μ₂.rnDeriv V with hf₂
  have hf₁m : Measurable f₁ := Measure.measurable_rnDeriv _ _
  have hf₂m : Measurable f₂ := Measure.measurable_rnDeriv _ _
  have hone : ∀ᵐ x, f₁ x + f₂ x = 1 := by
    apply hac.ae_le
    have a := Measure.rnDeriv_add μ₁ μ₂ V
    rw [hsum] at a
    filter_upwards [a, Measure.rnDeriv_self V] with x h1 h2
    rw [← h2, h1]; rfl
  have htr : ∀ s : ℝ, MeasurePreserving (fun x : ℝ => x - s) volume volume :=
    fun s => measurePreserving_sub_right volume s
  have key : ∀ (μ : Measure ℝ) (f : ℝ → ℝ≥0∞), Measurable f → μ = V.withDensity f →
      ShiftBound (ENNReal.ofReal q⁻¹) id μ → ∀ s : ℝ, |s| ≤ 1 →
      ∀ᵐ y, h (y - s) * f (y - s) ≤ ENNReal.ofReal q⁻¹ * (h y * f y) := by
    intro μ f hf hμ hb s hs
    have hμ' : μ = volume.withDensity (h * f) := by
      rw [hμ, hVd, withDensity_mul _ hhm hf]
    have hm : Measurable fun y => h (y - s) * f (y - s) :=
      (hhm.comp (measurable_id.sub_const s)).mul (hf.comp (measurable_id.sub_const s))
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun A hA _ => ?_
    have hA' : MeasurableSet ((id s + ·) ⁻¹' A) := measurable_const_add s hA
    have hb' := hb s hs A hA
    rw [hμ', withDensity_apply _ hA', withDensity_apply _ hA] at hb'
    rw [lintegral_const_mul (ENNReal.ofReal q⁻¹) (f := fun y => h y * f y) (hhm.mul hf)]
    refine le_trans (le_of_eq ?_) hb'
    have hmp : MeasurePreserving (fun y : ℝ => s + y) volume volume :=
      measurePreserving_add_left volume s
    have := hmp.setLIntegral_comp_preimage hA hm
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have d₁ : μ₁ = V.withDensity f₁ := (Measure.withDensity_rnDeriv_eq _ _ ac₁).symm
  have d₂ : μ₂ = V.withDensity f₂ := (Measure.withDensity_rnDeriv_eq _ _ ac₂).symm
  have hst : ∀ s : ℝ, |s| ≤ 1 →
      ∀ᵐ y, level g (y - s) = level g y - 1 → f₁ (y - s) = f₁ y := by
    intro s hs
    filter_upwards [key μ₁ f₁ hf₁m d₁ h₁ s hs, key μ₂ f₂ hf₂m d₂ h₂ s hs, hone,
      (htr s).quasiMeasurePreserving.ae hone] with y k1 k2 o1 o2 hl
    have hw : h (y - s) = ENNReal.ofReal q⁻¹ * h y := by
      simp only [hh, weight_drop hq.1 hl]; ring
    have hc0 : ENNReal.ofReal q⁻¹ * h y ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 hq.1)).ne' (hh0 y)
    have hct : ENNReal.ofReal q⁻¹ * h y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hht y)
    have cancel : ∀ f : ℝ → ℝ≥0∞,
        h (y - s) * f (y - s) ≤ ENNReal.ofReal q⁻¹ * (h y * f y) → f (y - s) ≤ f y := by
      intro f k
      refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 ?_
      calc ENNReal.ofReal q⁻¹ * h y * f (y - s) = h (y - s) * f (y - s) := by rw [← hw]
        _ ≤ ENNReal.ofReal q⁻¹ * (h y * f y) := k
        _ = ENNReal.ofReal q⁻¹ * h y * f y := (mul_assoc _ _ _).symm
    replace k1 := cancel f₁ k1
    replace k2 := cancel f₂ k2
    refine le_antisymm k1 (le_of_not_gt fun hlt => ?_)
    have : f₁ (y - s) + f₂ (y - s) < f₁ y + f₂ y :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.one_ne_top (o2 ▸ le_add_self))
        hlt k2
    rw [o1, o2] at this
    exact lt_irrefl _ this
  have hRel : Rel g f₁ := by
    have h2 : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume,
        |p.2| ≤ 1 → level g (p.1 + p.2) = level g p.1 - 1 → f₁ (p.1 + p.2) = f₁ p.1 := by
      have hm : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ 1 →
          level g (p.1 + p.2) = level g p.1 - 1 → f₁ (p.1 + p.2) = f₁ p.1} := by
        have l := measurable_level g
        refine MeasurableSet.imp (measurableSet_le (by fun_prop) measurable_const)
          (MeasurableSet.imp (measurableSet_eq_fun (l.comp (by fun_prop))
            ((l.comp measurable_fst).sub_const 1))
            (measurableSet_eq_fun (hf₁m.comp (by fun_prop)) (hf₁m.comp measurable_fst)))
      rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
      refine Eventually.of_forall fun t => ?_
      by_cases ht : |t| ≤ 1
      · filter_upwards [hst (-t) (by rwa [abs_neg])] with y hy _ hl
        rw [sub_neg_eq_add] at hy
        exact hy hl
      · exact Eventually.of_forall fun y h => absurd h ht
    have h3 := (measurePreserving_prod_sub volume volume).quasiMeasurePreserving.ae h2
    have h4 := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h3
    unfold Rel
    rw [Measure.volume_eq_prod]
    filter_upwards [h4] with p hp hd hl
    simp only [Prod.fst_swap, Prod.snd_swap, add_sub_cancel] at hp
    exact hp (by rwa [abs_sub_comm]) hl
  obtain ⟨c, hc⟩ := cst_univ hg hRel
  have hμ : μ₁ = c • V := by
    rw [d₁, ← withDensity_const]
    have hVac : V ≪ volume := by
      rw [hVd]; exact withDensity_absolutelyContinuous _ _
    exact withDensity_congr_ae (hVac.ae_le hc)
  have : μ₁ univ = c := by
    rw [hμ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [this]; exact hμ

/-- The joint privacy of a pair as quasi invariance of its law under diagonal shifts. -/
lemma isDP_pair_iff (ε : ℝ) (lam : Measure (ℝ × ℝ)) :
    IsDP ε (fun u => lam.map (fun v => (u + v.1, u + v.2)))
      ↔ ShiftBound (ENNReal.ofReal (Real.exp ε)) diag lam := by
  have hm : ∀ u : ℝ, Measurable fun v : ℝ × ℝ => (u + v.1, u + v.2) := fun u => by fun_prop
  constructor
  · intro h s hs A hA
    have := h s 0 (by simpa using hs) A hA
    rw [Measure.map_apply (hm s) hA, Measure.map_apply (hm 0) hA] at this
    simp only [zero_add, Prod.mk.eta, preimage_id'] at this
    exact this
  · intro h u u' hu B hB
    rw [Measure.map_apply (hm u) hB, Measure.map_apply (hm u') hB]
    have := h (u - u') hu _ (hm u' hB)
    have e : (fun v => (u + v.1, u + v.2)) ⁻¹' B
        = (fun x => diag (u - u') + x) ⁻¹' ((fun v => (u' + v.1, u' + v.2)) ⁻¹' B) := by
      ext v
      simp only [mem_preimage, diag, Prod.fst_add, Prod.snd_add]
      ring_nf
    rw [e]; exact this

lemma isDP_additive_iff (ε : ℝ) (μ : Measure ℝ) :
    IsDP ε (additive μ) ↔ ShiftBound (ENNReal.ofReal (Real.exp ε)) id μ := by
  have hm : ∀ u : ℝ, Measurable fun v : ℝ => u + v := fun u => measurable_const_add u
  unfold additive
  constructor
  · intro h s hs A hA
    have := h s 0 (by simpa using hs) A hA
    rw [Measure.map_apply (hm s) hA, Measure.map_apply (hm 0) hA] at this
    simpa only [zero_add, preimage_id', id_eq] using this
  · intro h u u' hu B hB
    rw [Measure.map_apply (hm u) hB, Measure.map_apply (hm u') hB]
    have := h (u - u') hu _ (hm u' hB)
    have e : (fun v => u + v) ⁻¹' B
        = (fun x => id (u - u') + x) ⁻¹' ((fun v => u' + v) ⁻¹' B) := by
      ext v
      simp only [mem_preimage, id_eq]
      ring_nf
    rw [e]; exact this

lemma ofReal_exp_neg_log {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (Real.exp (-Real.log q)) = ENNReal.ofReal q⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hq]

/-- **Saturation lemma.** If the pair `(u + V₁, u + V₂)` is jointly `(-log q)`-DP and
`V₂ ∼ V(q,g)`, `g ∈ (0,1)`, then `V₁ - V₂` is independent of `V₂`. -/
theorem saturation {q g : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Ioo (0 : ℝ) 1)
    (lam : Measure (ℝ × ℝ)) [IsProbabilityMeasure lam]
    (hsnd : lam.map Prod.snd = staircase q g)
    (hdp : IsDP (-Real.log q) (fun u => lam.map (fun v => (u + v.1, u + v.2)))) :
    IndepFun (fun v => v.1 - v.2) Prod.snd lam := by
  rw [isDP_pair_iff, ofReal_exp_neg_log hq.1] at hdp
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B A hB hA
  have hD : Measurable fun v : ℝ × ℝ => v.1 - v.2 := by fun_prop
  set S : Set (ℝ × ℝ) := (fun v => v.1 - v.2) ⁻¹' B with hS
  have hSm : MeasurableSet S := hD hB
  have happ : ∀ (T : Set (ℝ × ℝ)) (C : Set ℝ), MeasurableSet C →
      (lam.restrict T).map Prod.snd C = lam (Prod.snd ⁻¹' C ∩ T) := by
    intro T C hC
    rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
  have hsum : (lam.restrict S).map Prod.snd + (lam.restrict Sᶜ).map Prod.snd = staircase q g := by
    rw [← Measure.map_add _ _ measurable_snd, Measure.restrict_add_restrict_compl hSm, hsnd]
  have hsb : ∀ T : Set (ℝ × ℝ), MeasurableSet T → (∀ s, (diag s + ·) ⁻¹' T = T) →
      ShiftBound (ENNReal.ofReal q⁻¹) id ((lam.restrict T).map Prod.snd) := by
    intro T hT hinv s hs C hC
    have hC' : MeasurableSet ((id s + ·) ⁻¹' C) := measurable_const_add s hC
    rw [happ T _ hC', happ T _ hC]
    have := hdp s hs (Prod.snd ⁻¹' C ∩ T) ((measurable_snd hC).inter hT)
    rwa [preimage_inter, hinv s] at this
  have hinv : ∀ s, (diag s + ·) ⁻¹' S = S := by
    intro s
    ext v
    simp [hS, diag, add_sub_add_left_eq_sub]
  have h := saturation_measure hq hg hsum (hsb S hSm hinv)
    (hsb Sᶜ hSm.compl fun s => by rw [preimage_compl, hinv s])
  have h2 := congrArg (fun m : Measure ℝ => m A) h
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [happ S A hA, happ S univ MeasurableSet.univ, preimage_univ, univ_inter, ← hsnd,
    Measure.map_apply measurable_snd hA, inter_comm] at h2
  exact h2

/-! ## Translation averaging -/

/-- The uniform probability measure on `[-T, T]`. -/
def unif (T : ℝ) : Measure ℝ := (ENNReal.ofReal (2 * T))⁻¹ • volume.restrict (Icc (-T) T)

lemma isProbabilityMeasure_unif {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (unif T) := by
  refine ⟨?_⟩
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show T - -T = 2 * T by ring, ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- Recentre a pair of answers at the query value. -/
def recentre (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1 - t, y.2 - t)

/-- The law of `(Y₁ - t, Y₂ - t)` with the query `t` uniform on `[-T, T]`. -/
def avg (κ : Kernel ℝ (ℝ × ℝ)) (T : ℝ) : Measure (ℝ × ℝ) :=
  (unif T ⊗ₘ κ).map fun p => recentre p.1 p.2

lemma measurable_recentre : Measurable fun p : ℝ × (ℝ × ℝ) => recentre p.1 p.2 := by
  unfold recentre; fun_prop

lemma measurable_recentre' (t : ℝ) : Measurable (recentre t) := by unfold recentre; fun_prop

lemma isProbabilityMeasure_avg (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (avg κ T) := by
  have := isProbabilityMeasure_unif hT
  exact (Measure.isProbabilityMeasure_map_iff measurable_recentre.aemeasurable).2 inferInstance

lemma lintegral_avg (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] {T : ℝ} (hT : 0 < T)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂avg κ T = ∫⁻ t, ∫⁻ y, F (recentre t y) ∂κ t ∂unif T := by
  have := isProbabilityMeasure_unif hT
  have hm : Measurable fun p : ℝ × (ℝ × ℝ) => F (recentre p.1 p.2) := hF.comp measurable_recentre
  rw [avg, lintegral_map hF measurable_recentre, Measure.lintegral_compProd hm]

lemma avg_apply (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] {T : ℝ} (hT : 0 < T)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    avg κ T A = ∫⁻ t, κ t (recentre t ⁻¹' A) ∂unif T := by
  rw [← lintegral_indicator_one hA, lintegral_avg κ hT (measurable_one.indicator hA)]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_indicator_one (measurable_recentre' t hA)]
  rfl

/-- The averaged law is almost quasi invariant. -/
lemma avg_shift (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] {T : ℝ} (hT : 0 < T) (C : ℝ≥0∞)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (h : ∀ t t', |t - t'| ≤ 1 → κ t (recentre t' ⁻¹' E) ≤ C * κ t' (recentre t' ⁻¹' E))
    {s : ℝ} (hs : |s| ≤ 1) :
    avg κ T ((diag s + ·) ⁻¹' E)
      ≤ C * (avg κ T E + (ENNReal.ofReal (2 * T))⁻¹) := by
  have hE' : MeasurableSet ((diag s + ·) ⁻¹' E) := measurable_const_add _ hE
  set f : ℝ → ℝ≥0∞ := fun τ => κ τ (recentre τ ⁻¹' E) with hf
  have hfm : Measurable f :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_recentre hE)
  have hf1 : ∀ τ, f τ ≤ 1 := fun τ => prob_le_one
  have step : avg κ T ((diag s + ·) ⁻¹' E) ≤ C * ∫⁻ t, f (t - s) ∂unif T := by
    rw [avg_apply κ hT hE', ← lintegral_const_mul C (f := fun t => f (t - s))
      (hfm.comp (measurable_id.sub_const s))]
    refine lintegral_mono fun t => ?_
    have e : recentre t ⁻¹' ((diag s + ·) ⁻¹' E) = recentre (t - s) ⁻¹' E := by
      ext y
      have : diag s + recentre t y = recentre (t - s) y := by
        ext <;> simp [diag, recentre] <;> ring
      simp only [mem_preimage, this]
    simp only [e, hf]
    exact h t (t - s) (by simpa using hs)
  refine step.trans (mul_le_mul_right ?_ C)
  rw [avg_apply κ hT hE]
  simp only [unif, lintegral_smul_measure, smul_eq_mul]
  have hmp : MeasurePreserving (fun t : ℝ => t - s) volume volume :=
    measurePreserving_sub_right volume s
  have himg : (fun t : ℝ => t - s) ⁻¹' Icc (-T - s) (T - s) = Icc (-T) T := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have e : ∫⁻ t in Icc (-T) T, f (t - s) = ∫⁻ τ in Icc (-T - s) (T - s), f τ := by
    rw [← himg]
    exact hmp.setLIntegral_comp_preimage measurableSet_Icc hfm
  have hd : volume (Icc (-T - s) (T - s) \ Icc (-T) T) ≤ 1 := by
    have hs' := abs_le.1 hs
    rcases le_total 0 s with h0 | h0
    · refine (measure_mono (t := Ico (-T - s) (-T)) ?_).trans ?_
      · rintro x ⟨⟨a, b⟩, c⟩
        refine ⟨a, lt_of_not_ge fun hx => c ⟨hx, by linarith⟩⟩
      · rw [Real.volume_Ico, ENNReal.ofReal_le_one]; linarith
    · refine (measure_mono (t := Ioc T (T - s)) ?_).trans ?_
      · rintro x ⟨⟨a, b⟩, c⟩
        refine ⟨lt_of_not_ge fun hx => c ⟨by linarith, hx⟩, b⟩
      · rw [Real.volume_Ioc, ENNReal.ofReal_le_one]; linarith
  have key : ∫⁻ τ in Icc (-T - s) (T - s), f τ ≤ (∫⁻ τ in Icc (-T) T, f τ) + 1 := by
    rw [← lintegral_inter_add_sdiff f (Icc (-T - s) (T - s)) (measurableSet_Icc (a := -T) (b := T))]
    refine add_le_add (lintegral_mono_set inter_subset_right) ?_
    refine (lintegral_mono fun τ => hf1 τ).trans ?_
    rw [setLIntegral_one]; exact hd
  calc (ENNReal.ofReal (2 * T))⁻¹ * ∫⁻ t in Icc (-T) T, f (t - s)
      ≤ (ENNReal.ofReal (2 * T))⁻¹ * ((∫⁻ τ in Icc (-T) T, f τ) + 1) := by
        rw [e]; exact mul_le_mul_right key _
    _ = (ENNReal.ofReal (2 * T))⁻¹ * (∫⁻ τ in Icc (-T) T, f τ) + (ENNReal.ofReal (2 * T))⁻¹ := by
        rw [mul_add, mul_one]

/-! ## Weak limits -/

lemma shiftBound_limit {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure Y) (Q : ProbabilityMeasure Y) (h : Tendsto P atTop (𝓝 Q))
    (S : Y → Y) (hS : Continuous S) (C : ℝ≥0∞) (hC : C ≠ ⊤) (δ : ℕ → ℝ≥0∞)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n A, MeasurableSet A →
      (P n : Measure Y) (S ⁻¹' A) ≤ C * ((P n : Measure Y) A + δ n))
    (A : Set Y) (hA : MeasurableSet A) :
    (Q : Measure Y) (S ⁻¹' A) ≤ C * (Q : Measure Y) A := by
  have closed : ∀ K : Set Y, IsClosed K →
      (Q : Measure Y) (S ⁻¹' K) ≤ C * (Q : Measure Y) K := by
    intro K hK
    have step : ∀ r > (0 : ℝ),
        (Q : Measure Y) (S ⁻¹' K) ≤ C * (Q : Measure Y) (Metric.cthickening r K) := by
      intro r hr
      set F := Metric.cthickening r K with hF
      have hFc : IsClosed F := Metric.isClosed_cthickening
      refine (measure_mono (preimage_mono (Metric.self_subset_thickening hr K))).trans ?_
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
        (Metric.isOpen_thickening.preimage hS)).trans ?_
      have h1 : ∀ n, (P n : Measure Y) (S ⁻¹' Metric.thickening r K)
          ≤ C * ((P n : Measure Y) F + δ n) := fun n =>
        (measure_mono (preimage_mono (Metric.thickening_subset_cthickening r K))).trans
          (hb n F hFc.measurableSet)
      refine le_trans Filter.liminf_le_limsup ((limsup_le_limsup (Eventually.of_forall h1)).trans ?_)
      rw [ENNReal.limsup_const_mul_of_ne_top hC]
      refine mul_le_mul_right ?_ C
      refine le_of_eq_of_le
        (ENNReal.limsup_add_of_right_tendsto_zero hδ fun n => (P n : Measure Y) F) ?_
      exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hFc
    have lim : Tendsto (fun n : ℕ => C * (Q : Measure Y) (Metric.cthickening (1 / (n + 1)) K))
        atTop (𝓝 (C * (Q : Measure Y) K)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr hC)
      have t := tendsto_measure_cthickening_of_isClosed (μ := (Q : Measure Y)) (s := K)
        ⟨1, one_pos, measure_ne_top _ _⟩ hK
      exact t.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' lim fun n => step _ (by positivity)
  have hmap : ∀ B : Set Y, MeasurableSet B →
      (Q : Measure Y).map S B = (Q : Measure Y) (S ⁻¹' B) :=
    fun B hB => Measure.map_apply hS.measurable hB
  have : IsFiniteMeasure ((Q : Measure Y).map S) := inferInstance
  rw [← hmap A hA, hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup₂_le fun K hKA => iSup_le fun hK => ?_
  rw [hmap K hK.measurableSet]
  exact (closed K hK).trans (mul_le_mul_right (measure_mono hKA) C)

lemma lintegral_limit {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] (P : ℕ → ProbabilityMeasure Y) (Q : ProbabilityMeasure Y)
    (h : Tendsto P atTop (𝓝 Q)) (f : Y → ℝ) (hf : Continuous f) (hf0 : 0 ≤ f)
    (c : ℕ → ℝ≥0∞) (c' : ℝ≥0∞) (hc : Tendsto c atTop (𝓝 c'))
    (hb : ∀ n, ∫⁻ y, ENNReal.ofReal (f y) ∂(P n : Measure Y) ≤ c n) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂(Q : Measure Y) ≤ c' := by
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (P n : Measure Y)) hf hf0
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans ?_
  rw [← hc.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hb)

/-- The averaged laws with windows `[-(n+1), n+1]`. -/
def avgP (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨avg κ (n + 1), isProbabilityMeasure_avg κ (by positivity)⟩

lemma tendsto_window :
    Tendsto (fun n : ℕ => (ENNReal.ofReal (2 * ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * ((n : ℝ) + 1))) atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    exact (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop two_pos
  simpa using this.inv

/-- A subsequential limit of the translation averages is exactly quasi invariant. -/
lemma exists_average_limit (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (ht1 : IsTightMeasureSet (range fun n => (avgP κ n : Measure (ℝ × ℝ)).map Prod.fst))
    (ht2 : IsTightMeasureSet (range fun n => (avgP κ n : Measure (ℝ × ℝ)).map Prod.snd))
    (hj : ∀ t t', |t - t'| ≤ 1 → ∀ E, MeasurableSet E → κ t E ≤ C * κ t' E) :
    ∃ (lam : ProbabilityMeasure (ℝ × ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => avgP κ (φ n)) atTop (𝓝 lam) ∧ ShiftBound C diag (lam : Measure (ℝ × ℝ)) := by
  have ht : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ range (avgP κ)} := by
    have e : {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ range (avgP κ)}
        = range fun n => (avgP κ n : Measure (ℝ × ℝ)) := by
      ext m; simp
    rw [e]
    refine IsTightMeasureSet.prodMk ?_ ?_
    · rw [← range_comp]; exact ht1
    · rw [← range_comp]; exact ht2
  obtain ⟨lam, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := avgP κ) fun n => subset_closure (mem_range_self n)
  refine ⟨lam, φ, hφ, hlim, fun s hs A hA => ?_⟩
  refine shiftBound_limit (fun n => avgP κ (φ n)) lam hlim (fun z => diag s + z)
    (continuous_const.add continuous_id) C hC _ (tendsto_window.comp hφ.tendsto_atTop)
    (fun n E hE => ?_) A hA
  exact avg_shift κ (by positivity) C hE
    (fun t t' h => hj t t' h _ (measurable_recentre' t' hE)) hs

/-- Quasi invariance of a marginal passes to the limit of the averages. -/
lemma marginal_limit (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (π : ℝ × ℝ → ℝ) (hπ : Continuous π) (hrec : ∀ t y, π (recentre t y) = π y - t)
    (hsh : ∀ s z, π (diag s + z) = s + π z)
    (hm : ∀ t t', |t - t'| ≤ 1 → ∀ B, MeasurableSet B → (κ t).map π B ≤ C * (κ t').map π B)
    (lam : ProbabilityMeasure (ℝ × ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => avgP κ (φ n)) atTop (𝓝 lam)) :
    ShiftBound C id ((lam : Measure (ℝ × ℝ)).map π) := by
  intro s hs A hA
  have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hπ
  have := shiftBound_limit _ _ h' (fun x => s + x) (continuous_const.add continuous_id) C hC
    _ (tendsto_window.comp hφ.tendsto_atTop) (fun n E hE => ?_) A hA
  · exact this
  · have hE' : MeasurableSet ((fun x => s + x) ⁻¹' E) := measurable_const_add s hE
    change (avg κ _).map π _ ≤ C * ((avg κ _).map π E + _)
    rw [Measure.map_apply hπ.measurable hE', Measure.map_apply hπ.measurable hE]
    have e : π ⁻¹' ((fun x => s + x) ⁻¹' E) = (diag s + ·) ⁻¹' (π ⁻¹' E) := by
      ext z; simp [hsh]
    rw [e]
    refine avg_shift κ (by positivity) C (hπ.measurable hE) (fun t t' h => ?_) hs
    have e' : recentre t' ⁻¹' (π ⁻¹' E) = π ⁻¹' ((fun x => x - t') ⁻¹' E) := by
      ext y; simp [hrec]
    have hE'' : MeasurableSet ((fun x => x - t') ⁻¹' E) := measurable_id.sub_const t' hE
    have := hm t t' h _ hE''
    rw [Measure.map_apply hπ.measurable hE'', Measure.map_apply hπ.measurable hE''] at this
    rwa [e']

/-! ## Zero sets of the numerators -/

/-- The argument of `e^{igw} (1 - q e^{-iw})`. -/
def phase (q g w : ℝ) : ℝ := g * w + Real.arctan (q * Real.sin w / (1 - q * Real.cos w))

lemma one_sub_cos_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (w : ℝ) : 0 < 1 - q * Real.cos w := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one w) hq.1.le, hq.2]

lemma num_eq_phase {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (g w : ℝ) :
    num q g w = Real.sqrt (pois q w) * Real.sin (phase q g w) := by
  have ha := one_sub_cos_pos hq w
  set x := q * Real.sin w / (1 - q * Real.cos w) with hx
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr : Real.sqrt (pois q w) = (1 - q * Real.cos w) * Real.sqrt (1 + x ^ 2) := by
    have e : pois q w = (1 - q * Real.cos w) ^ 2 * (1 + x ^ 2) := by
      rw [hx, pois]
      field_simp
      linear_combination -(q ^ 2) * Real.sin_sq_add_cos_sq w
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  rw [phase, ← hx, hr, Real.sin_add, Real.sin_arctan, Real.cos_arctan, num,
    show (1 - g) * w = w - g * w by ring, Real.sin_sub]
  have : x * (1 - q * Real.cos w) = q * Real.sin w := by
    rw [hx, div_mul_cancel₀ _ ha.ne']
  field_simp
  linear_combination -(Real.cos (g * w)) * this

lemma num_eq_zero_iff {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (g w : ℝ) :
    num q g w = 0 ↔ ∃ j : ℤ, (j : ℝ) * Real.pi = phase q g w := by
  rw [num_eq_phase hq, mul_eq_zero, or_iff_right (Real.sqrt_pos.2 (pois_pos hq w)).ne',
    Real.sin_eq_zero_iff]

lemma phase_period (q g w : ℝ) (n : ℤ) :
    phase q g (w + n * (2 * Real.pi)) = phase q g w + n * (2 * Real.pi) * g := by
  simp only [phase, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

/-- The derivative of `phase`. -/
def dphase (q g w : ℝ) : ℝ := g + q * (Real.cos w - q) / pois q w

lemma hasStrictDerivAt_phase {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (g w : ℝ) :
    HasStrictDerivAt (phase q g) (dphase q g w) w := by
  have ha := one_sub_cos_pos hq w
  have h1 := (Real.hasStrictDerivAt_sin w).const_mul q
  have h2 := ((Real.hasStrictDerivAt_cos w).const_mul q).const_sub 1
  have h3 := (h1.div h2 ha.ne').arctan
  have h4 := ((hasStrictDerivAt_id w).const_mul g).add h3
  refine h4.congr_deriv ?_
  have hP := (pois_pos hq w).ne'
  have e : 1 + (q * Real.sin w / (1 - q * Real.cos w)) ^ 2
      = pois q w / (1 - q * Real.cos w) ^ 2 := by
    rw [pois]
    field_simp
    linear_combination (q ^ 2) * Real.sin_sq_add_cos_sq w
  rw [dphase, mul_one]
  congr 1
  simp only [Pi.div_apply]
  rw [e]
  field_simp
  linear_combination -(q ^ 2) * Real.sin_sq_add_cos_sq w

lemma continuous_phase {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (g : ℝ) : Continuous (phase q g) :=
  continuous_iff_continuousAt.2 fun w => (hasStrictDerivAt_phase hq g w).hasDerivAt.continuousAt

/-- If every zero of the numerator of `V(q₂,g₂)` with irrational `g₂` is a zero of the numerator
of `V(q₁,g₁)`, then `phase q₁ g₁` is near `0` a constant real multiple of `phase q₂ g₂`. -/
lemma phase_proportional {q₁ q₂ g₁ g₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ g₂) (hirr : Irrational g₂)
    (h : ∀ w, num q₂ g₂ w = 0 → num q₁ g₁ w = 0) :
    ∃ r : ℝ, ∀ᶠ β in 𝓝 (0 : ℝ), phase q₁ g₁ β = r * phase q₂ g₂ β := by
  have hpi := Real.pi_ne_zero
  set F₁ := phase q₁ g₁ with hF₁
  set F₂ := phase q₂ g₂ with hF₂
  have c₁ : Continuous F₁ := continuous_phase hq₁ g₁
  have F₁0 : F₁ 0 = 0 := by simp [hF₁, phase]
  have F₂0 : F₂ 0 = 0 := by simp [hF₂, phase]
  -- the hypothesis on the circle `ℝ / ℤ`
  have coe0 : ∀ x : ℝ, (x : UnitAddCircle) = 0 ↔ ∃ m : ℤ, (m : ℝ) = x := by
    intro x
    rw [AddCircle.coe_eq_zero_iff]
    simp
  have two : ∀ (n : ℤ) (g : ℝ), (2 : ℕ) • (n • (g : UnitAddCircle))
      = ((2 * (n * g) : ℝ) : UnitAddCircle) := by
    intro n g
    rw [two_mul, two_nsmul, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  have hyp : ∀ (β : ℝ) (n : ℤ),
      ((F₂ β / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • (n • (g₂ : UnitAddCircle)) = 0 →
      ((F₁ β / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • (n • (g₁ : UnitAddCircle)) = 0 := by
    intro β n hβ
    rw [two, ← AddCircle.coe_add, coe0] at hβ ⊢
    obtain ⟨j, hj⟩ := hβ
    have z₂ : num q₂ g₂ (β + n * (2 * Real.pi)) = 0 := by
      rw [num_eq_zero_iff hq₂]
      refine ⟨j, ?_⟩
      rw [phase_period, ← hF₂, hj]
      field_simp
    obtain ⟨k, hk⟩ := (num_eq_zero_iff hq₁ _ _).1 (h _ z₂)
    refine ⟨k, ?_⟩
    rw [phase_period, ← hF₁] at hk
    field_simp
    linear_combination hk
  set H : AddSubgroup (UnitAddCircle × UnitAddCircle) :=
    (AddSubgroup.zmultiples ((g₁ : UnitAddCircle), (g₂ : UnitAddCircle))).topologicalClosure
    with hH
  have Hc : IsCompact (H : Set (UnitAddCircle × UnitAddCircle)) :=
    (AddSubgroup.isClosed_topologicalClosure _).isCompact
  have pos : ∀ᶠ β in 𝓝 (0 : ℝ), 0 < dphase q₂ g₂ β := by
    have hc : Continuous (dphase q₂ g₂) := by
      unfold dphase
      refine continuous_const.add (Continuous.div (by fun_prop) ?_ fun w => (pois_pos hq₂ w).ne')
      unfold pois; fun_prop
    refine hc.continuousAt.eventually_const_lt ?_
    have : pois q₂ 0 = (1 - q₂) ^ 2 := by simp [pois]; ring
    rw [dphase, this, Real.cos_zero]
    have : 0 < 1 - q₂ := by linarith [hq₂.2]
    have : 0 < q₂ * (1 - q₂) / (1 - q₂) ^ 2 := div_pos (mul_pos hq₂.1 this) (by positivity)
    linarith
  -- the hypothesis passes to the closure of the orbit
  have closure : ∀ β, 0 < dphase q₂ g₂ β → ∀ p ∈ H,
      ((F₂ β / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • p.2 = 0 →
      ((F₁ β / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • p.1 = 0 := by
    intro β hd p hp h2
    by_contra h1
    let Ψ : ℝ × UnitAddCircle → UnitAddCircle :=
      fun z => ((F₁ z.1 / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • z.2
    have hΨ : Continuous Ψ :=
      ((AddCircle.continuous_mk' 1).comp ((c₁.comp continuous_fst).div_const _)).add
        (continuous_snd.nsmul 2)
    have hne : ∀ᶠ z in 𝓝 (β, p.1), Ψ z ≠ 0 := hΨ.continuousAt.eventually_ne h1
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hne
    let c : ℝ → UnitAddCircle := fun x => ((-(x / Real.pi) : ℝ) : UnitAddCircle)
    have copen : IsOpenMap c := by
      have e : c = (fun x : ℝ => (x : UnitAddCircle)) ∘
          ((Homeomorph.mulRight₀ Real.pi⁻¹ (inv_ne_zero hpi)).trans (Homeomorph.neg ℝ)) := by
        funext x
        simp [c, div_eq_mul_inv]
      rw [e]
      exact QuotientAddGroup.isOpenMap_coe.comp (Homeomorph.isOpenMap _)
    have hW : (c ∘ F₂) '' U ∈ 𝓝 (c (F₂ β)) := by
      have m := (hasStrictDerivAt_phase hq₂ g₂ β).map_nhds_eq hd.ne'
      have : 𝓝 (c (F₂ β)) ≤ Filter.map (c ∘ F₂) (𝓝 β) := by
        rw [← Filter.map_map, hF₂, m]
        exact copen.nhds_le _
      exact this (image_mem_map hU)
    have e2 : (2 : ℕ) • p.2 = c (F₂ β) := by
      simp only [c, AddCircle.coe_neg]
      exact eq_neg_of_add_eq_zero_right h2
    have hO : {p' : UnitAddCircle × UnitAddCircle | p'.1 ∈ V ∧ (2 : ℕ) • p'.2 ∈ (c ∘ F₂) '' U}
        ∈ 𝓝 p := by
      refine Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hV) ?_
      have : Continuous fun p' : UnitAddCircle × UnitAddCircle => (2 : ℕ) • p'.2 :=
        continuous_snd.nsmul 2
      exact this.continuousAt.preimage_mem_nhds (by rwa [e2])
    have hp' : p ∈ _root_.closure (AddSubgroup.zmultiples
        ((g₁ : UnitAddCircle), (g₂ : UnitAddCircle)) : Set (UnitAddCircle × UnitAddCircle)) := by
      rw [← AddSubgroup.topologicalClosure_coe]; exact hp
    obtain ⟨p', ⟨hv, β', hβ', e'⟩, hz⟩ := mem_closure_iff_nhds.1 hp' _ hO
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have := hyp β' n (by
      simp only [Prod.smul_snd] at e'
      rw [← e']
      simp only [Function.comp, c, AddCircle.coe_neg, add_neg_cancel])
    exact hUV (show (β', (n • ((g₁ : UnitAddCircle), (g₂ : UnitAddCircle))).1) ∈ U ×ˢ V from
      ⟨hβ', hv⟩) this
  have surj : ∀ x : UnitAddCircle, ∃ y, (y, x) ∈ H := by
    have hcl : IsClosed (Prod.snd '' (H : Set (UnitAddCircle × UnitAddCircle))) :=
      (Hc.image continuous_snd).isClosed
    have hd : DenseRange (fun n : ℤ => n • (g₂ : UnitAddCircle)) := by
      have := (AddCircle.denseRange_zsmul_coe_iff (a := g₂) (p := 1)).2 (by simpa using hirr)
      exact this
    have : range (fun n : ℤ => n • (g₂ : UnitAddCircle))
        ⊆ Prod.snd '' (H : Set (UnitAddCircle × UnitAddCircle)) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n • ((g₁ : UnitAddCircle), (g₂ : UnitAddCircle)),
        AddSubgroup.le_topologicalClosure _ (AddSubgroup.zsmul_mem_zmultiples _ _), rfl⟩
    intro x
    obtain ⟨p, hp, rfl⟩ := closure_minimal this hcl (hd x)
    exact ⟨p.1, hp⟩
  have fibre : ∀ y, (y, (0 : UnitAddCircle)) ∈ H → (2 : ℕ) • y = 0 := by
    intro y hy
    have := closure 0 pos.self_of_nhds (y, 0) hy (by simp [F₂0])
    simpa [F₁0] using this
  choose Y hY using surj
  set χ : UnitAddCircle → UnitAddCircle := fun x => (2 : ℕ) • Y x with hχ
  have graph : ∀ p ∈ H, χ p.2 = (2 : ℕ) • p.1 := by
    intro p hp
    have hmem := H.sub_mem (hY p.2) hp
    rw [show (Y p.2, p.2) - p = (Y p.2 - p.1, 0) from Prod.ext rfl (sub_self _)] at hmem
    have := fibre _ hmem
    rwa [nsmul_sub, sub_eq_zero] at this
  have χadd : ∀ a b, χ (a + b) = χ a + χ b := by
    intro a b
    have := graph _ (H.add_mem (hY a) (hY b))
    simpa [hχ, nsmul_add] using this
  have χ0 : χ 0 = 0 := by
    have := graph 0 H.zero_mem
    simpa using this
  have χcont : Continuous χ := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have e : χ ⁻¹' C = Prod.snd '' ((H : Set (UnitAddCircle × UnitAddCircle)) ∩
        (fun p => (2 : ℕ) • p.1) ⁻¹' C) := by
      ext x
      constructor
      · intro hx
        exact ⟨(Y x, x), ⟨hY x, hx⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
        rw [mem_preimage, graph p hp]; exact hpC
    rw [e]
    exact ((Hc.inter_right (hC.preimage (continuous_fst.nsmul 2))).image continuous_snd).isClosed
  -- lift the character to the line
  let χc : C(ℝ, UnitAddCircle) :=
    ⟨fun t => χ (t : UnitAddCircle), χcont.comp (AddCircle.continuous_mk' 1)⟩
  obtain ⟨f, ⟨f0, fl⟩, funiq⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    χc 0 0 (by simp [χc, χ0])
  have fl' : ∀ t : ℝ, (f t : UnitAddCircle) = χ t := fun t => congrFun fl t
  have fadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    let k : C(ℝ, ℝ) := ⟨fun t => f (a + t) - f a, by fun_prop⟩
    have : k = f := by
      refine funiq k ⟨by simp [k], ?_⟩
      funext t
      change ((f (a + t) - f a : ℝ) : UnitAddCircle) = χ t
      rw [AddCircle.coe_sub, fl', fl', AddCircle.coe_add, χadd, add_sub_cancel_left]
    have := congrArg (fun m : C(ℝ, ℝ) => m b) this
    simp only [k, ContinuousMap.coe_mk] at this
    linarith
  have flin : ∀ t : ℝ, f t = t * f 1 := by
    intro t
    have := map_real_smul (AddMonoidHom.mk' f fadd) f.continuous t 1
    simpa using this
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℝ) = f 1 := by
    rw [← coe0, fl', AddCircle.coe_period, χ0]
  refine ⟨s / 2, ?_⟩
  set u : ℝ → ℝ := fun β => (F₁ β - s / 2 * F₂ β) / Real.pi with hu
  have uint : ∀ᶠ β in 𝓝 (0 : ℝ), ∃ m : ℤ, (m : ℝ) = u β := by
    filter_upwards [pos] with β hβ
    set t : ℝ := -(F₂ β / Real.pi) / 2 with ht
    have e2 : ((F₂ β / Real.pi : ℝ) : UnitAddCircle) + (2 : ℕ) • (t : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, coe0]
      exact ⟨0, by rw [ht, nsmul_eq_mul]; push_cast; ring⟩
    have h1 := closure β hβ (Y t, t) (hY _) e2
    have e3 : (2 : ℕ) • Y (t : UnitAddCircle) = ((t * s : ℝ) : UnitAddCircle) := by
      change χ t = _
      rw [← fl', flin, hs]
    rw [e3, ← AddCircle.coe_add, coe0] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨m, ?_⟩
    rw [hm, ht, hu]
    field_simp
    ring
  have ucont : Continuous u :=
    (c₁.sub (continuous_const.mul (continuous_phase hq₂ g₂))).div_const _
  have usmall : ∀ᶠ β in 𝓝 (0 : ℝ), |u β| < 1 := by
    have : |u 0| < 1 := by simp [hu, F₁0, F₂0]
    exact ucont.abs.continuousAt.eventually_lt_const this
  filter_upwards [uint, usmall] with β ⟨m, hm⟩ hβ
  rw [← hm, ← Int.cast_abs] at hβ
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hβ)
  rw [this, Int.cast_zero] at hm
  have := (div_eq_zero_iff.1 hm.symm).resolve_right hpi
  linarith

open Polynomial in
/-- **For irrational `g₂`, zero set inclusion forces equal parameters.** -/
theorem eq_of_num_zeros {q₁ q₂ g₁ g₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ g₂) (hirr : Irrational g₂)
    (h : ∀ w, num q₂ g₂ w = 0 → num q₁ g₁ w = 0) : q₁ = q₂ ∧ g₁ = g₂ := by
  obtain ⟨r, hr⟩ := phase_proportional hq₁ hq₂ h0 hirr h
  have hd : ∀ᶠ β in 𝓝 (0 : ℝ), dphase q₁ g₁ β = r * dphase q₂ g₂ β := by
    filter_upwards [hr.eventually_nhds] with β hβ
    have a := (hasStrictDerivAt_phase hq₁ g₁ β).hasDerivAt
    have b := ((hasStrictDerivAt_phase hq₂ g₂ β).hasDerivAt.const_mul r)
    exact a.unique (b.congr_of_eventuallyEq hβ)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hd
  set A : ℝ → ℝ[X] := fun q => C (1 + q ^ 2) - C (2 * q) * X with hA
  set P : ℝ[X] := C (g₁ - r * g₂) * (A q₁ * A q₂) + C q₁ * (X - C q₁) * A q₂
    - C (r * q₂) * (X - C q₂) * A q₁ with hP
  have hP0 : P = 0 := by
    refine eq_zero_of_infinite_isRoot P ?_
    set ε := min δ Real.pi with hε
    have hε0 : 0 < ε := lt_min hδ Real.pi_pos
    have inf : (Real.cos '' Ioo 0 ε).Infinite := by
      refine (Ioo_infinite hε0).image (Real.injOn_cos.mono fun x hx => ?_)
      exact ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
    refine inf.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : dist w 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hw.1]
      exact hw.2.trans_le (min_le_left _ _)
    have e := hδ' hw'
    have p1 := (pois_pos hq₁ w).ne'
    have p2 := (pois_pos hq₂ w).ne'
    have a1 : (A q₁).eval (Real.cos w) = pois q₁ w := by simp [hA, pois]; ring
    have a2 : (A q₂).eval (Real.cos w) = pois q₂ w := by simp [hA, pois]; ring
    simp only [mem_ofPred_eq, IsRoot.def, hP, eval_sub, eval_add, eval_mul, eval_C, eval_X, a1, a2]
    unfold dphase at e
    field_simp at e
    linear_combination e
  have hq10 := hq₁.1.ne'
  set c₁ := (1 + q₁ ^ 2) / (2 * q₁) with hc₁
  have A1 : (A q₁).eval c₁ = 0 := by
    simp only [hA, eval_sub, eval_C, eval_mul, eval_X, hc₁]
    field_simp
    ring
  have gap : ∀ q ∈ Ioo (0 : ℝ) 1, q * (c₁ - q) = 0 → q = q₁ → False := by
    intro q hq e heq
    subst heq
    have : q * (c₁ - q) = (1 - q ^ 2) / 2 := by rw [hc₁]; field_simp; ring
    rw [this] at e
    nlinarith [hq.1, hq.2]
  have hqq : q₁ = q₂ := by
    have e := congrArg (eval c₁) hP0
    simp only [hP, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero, A1, mul_zero,
      zero_mul, zero_add, sub_zero] at e
    rcases mul_eq_zero.1 e with e | e
    · exact (gap q₁ hq₁ e rfl).elim
    · simp only [hA, eval_sub, eval_C, eval_mul, eval_X, hc₁] at e
      field_simp at e
      have : (q₁ - q₂) * (1 - q₁ * q₂) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2]
  subst hqq
  refine ⟨rfl, ?_⟩
  have hAne : A q₁ ≠ 0 := by
    intro e
    have := congrArg (eval 0) e
    simp [hA] at this
    nlinarith [sq_nonneg q₁]
  have hQ : C (g₁ - r * g₂) * A q₁ + C (q₁ * (1 - r)) * (X - C q₁) = 0 := by
    refine (mul_eq_zero.1 (?_ : A q₁ * _ = 0)).resolve_left hAne
    rw [← hP0, hP]
    simp only [map_mul, map_sub, map_one]
    ring
  have hr1 : r = 1 := by
    have e := congrArg (eval c₁) hQ
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, A1, mul_zero, zero_add,
      eval_zero] at e
    have : q₁ * (c₁ - q₁) * (1 - r) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact (gap q₁ hq₁ h rfl).elim
    · linarith
  have e := congrArg (eval 0) hQ
  simp only [hr1, hA, eval_add, eval_mul, eval_C, eval_X, eval_sub, sub_self, mul_zero, zero_mul,
    add_zero, sub_zero, one_mul, eval_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · nlinarith [sq_nonneg q₁]

/-! ## Theorem 1: the classification -/

/-- `κ` releases a pair `(Y₁,Y₂)` with `Yᵢ ∼ u + μᵢ` for every query value `u`, and the pair is
jointly `ε`-DP. The coupling of `Y₁` and `Y₂` and its dependence on `u` are arbitrary. -/
structure IsRelease (κ : Kernel ℝ (ℝ × ℝ)) (μ₁ μ₂ : Measure ℝ) (ε : ℝ) : Prop where
  markov : IsMarkovKernel κ
  fst : ∀ u, (κ u).map Prod.fst = additive μ₁ u
  snd : ∀ u, (κ u).map Prod.snd = additive μ₂ u
  dp : IsDP ε κ

lemma map_avg_eq (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ] {T : ℝ} (hT : 0 < T)
    (π : ℝ × ℝ → ℝ) (hπ : Measurable π) (hrec : ∀ t y, π (recentre t y) = π y - t)
    (μ : Measure ℝ) (h : ∀ t, (κ t).map π = additive μ t) : (avg κ T).map π = μ := by
  have := isProbabilityMeasure_unif hT
  ext B hB
  rw [Measure.map_apply hπ hB, avg_apply κ hT (hπ hB)]
  have e : ∀ t, κ t (recentre t ⁻¹' (π ⁻¹' B)) = μ B := by
    intro t
    have hB' : MeasurableSet ((fun x => x - t) ⁻¹' B) := measurable_id.sub_const t hB
    have e1 : recentre t ⁻¹' (π ⁻¹' B) = π ⁻¹' ((fun x => x - t) ⁻¹' B) := by
      ext y; simp [hrec]
    rw [e1, ← Measure.map_apply hπ hB', h t, additive,
      Measure.map_apply (measurable_const_add t) hB']
    congr 1
    ext x
    simp
  simp only [e, lintegral_const, measure_univ, mul_one]

lemma staircase_shiftBound {q g : ℝ} (hq : 0 < q) (h1 : q < 1) :
    ShiftBound (ENNReal.ofReal q⁻¹) id (staircase q g) := by
  intro s hs A hA
  have hA' : MeasurableSet ((id s + ·) ⁻¹' A) := measurable_const_add s hA
  have le : ∀ y, weight q g (y - s) ≤ ENNReal.ofReal q⁻¹ * weight q g y := by
    intro y
    have hl : level g y - 1 ≤ level g (y - s) := by
      have h1 : |y| - g ≤ (|y - s| - g) + 1 := by
        have := abs_sub_abs_le_abs_sub y (y - s)
        rw [sub_sub_cancel] at this
        linarith
      have := Int.ceil_le_ceil h1
      rw [Int.ceil_add_one] at this
      unfold level
      omega
    unfold weight
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hq.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : q ^ level g (y - s) ≤ q ^ (level g y - 1) :=
      zpow_le_zpow_right_of_le_one₀ hq h1.le hl
    rwa [zpow_sub_one₀ hq.ne', mul_comm] at this
  have key : ∫⁻ x in (id s + ·) ⁻¹' A, weight q g x
      ≤ ENNReal.ofReal q⁻¹ * ∫⁻ x in A, weight q g x := by
    have hm : Measurable fun y => weight q g (y - s) :=
      (measurable_weight q g).comp (measurable_id.sub_const s)
    have hmp : MeasurePreserving (fun y : ℝ => s + y) volume volume :=
      measurePreserving_add_left volume s
    have e := hmp.setLIntegral_comp_preimage hA hm
    simp only [add_sub_cancel_left] at e
    rw [← lintegral_const_mul _ (measurable_weight q g)]
    exact e.le.trans (lintegral_mono le)
  simp only [staircase, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ hA', withDensity_apply _ hA, ← mul_assoc,
    mul_comm (ENNReal.ofReal q⁻¹), mul_assoc]
  exact mul_le_mul_right key _

/-- The mechanism which adds the query value to both coordinates of a noise pair. -/
def shiftKernel (lam : Measure (ℝ × ℝ)) [SFinite lam] : Kernel ℝ (ℝ × ℝ) where
  toFun u := lam.map fun v => (u + v.1, u + v.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hm : ∀ u : ℝ, Measurable fun v : ℝ × ℝ => (u + v.1, u + v.2) := fun u => by fun_prop
    simp_rw [Measure.map_apply (hm _) hS]
    have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => (p.1 + p.2.1, p.1 + p.2.2) := by fun_prop
    exact measurable_measure_prodMk_left (h2 hS)

lemma isRelease_shiftKernel (lam : Measure (ℝ × ℝ)) [IsProbabilityMeasure lam]
    {μ₁ μ₂ : Measure ℝ} {ε : ℝ} (h₁ : lam.map Prod.fst = μ₁) (h₂ : lam.map Prod.snd = μ₂)
    (hj : ShiftBound (ENNReal.ofReal (Real.exp ε)) diag lam) :
    IsRelease (shiftKernel lam) μ₁ μ₂ ε := by
  have hm : ∀ u : ℝ, Measurable fun v : ℝ × ℝ => (u + v.1, u + v.2) := fun u => by fun_prop
  refine ⟨⟨fun u => ?_⟩, fun u => ?_, fun u => ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (hm u).aemeasurable).2 inferInstance
  · change (lam.map _).map Prod.fst = _
    rw [additive, ← h₁, Measure.map_map measurable_fst (hm u),
      Measure.map_map (measurable_const_add u) measurable_fst]
    rfl
  · change (lam.map _).map Prod.snd = _
    rw [additive, ← h₂, Measure.map_map measurable_snd (hm u),
      Measure.map_map (measurable_const_add u) measurable_snd]
    rfl
  · exact (isDP_pair_iff ε lam).2 hj

/-- A release of two staircase noises at joint level `-log q₂`, with `g₂ ∈ (0,1)`, forces the zero
set inclusion. -/
theorem num_zeros_of_release {q₁ q₂ g₁ g₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (hg₁ : g₁ ∈ Icc (0 : ℝ) 1) (hg₂ : g₂ ∈ Ioo (0 : ℝ) 1)
    {κ : Kernel ℝ (ℝ × ℝ)}
    (h : IsRelease κ (staircase q₁ g₁) (staircase q₂ g₂) (-Real.log q₂)) (w : ℝ)
    (hw2 : num q₂ g₂ w = 0) : num q₁ g₁ w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [num]
  have := h.markov
  have hg₂' : g₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hg₂
  have P₁ := isProbabilityMeasure_staircase hq₁ hg₁
  have P₂ := isProbabilityMeasure_staircase hq₂ hg₂'
  have r1 : ∀ t y, Prod.fst (recentre t y) = Prod.fst y - t := fun _ _ => rfl
  have r2 : ∀ t y, Prod.snd (recentre t y) = Prod.snd y - t := fun _ _ => rfl
  have m1 : ∀ n, (avgP κ n : Measure (ℝ × ℝ)).map Prod.fst = staircase q₁ g₁ := fun n =>
    map_avg_eq κ (by positivity) _ measurable_fst r1 _ h.fst
  have m2 : ∀ n, (avgP κ n : Measure (ℝ × ℝ)).map Prod.snd = staircase q₂ g₂ := fun n =>
    map_avg_eq κ (by positivity) _ measurable_snd r2 _ h.snd
  have tight : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → Measure ℝ),
      (∀ n, F n = μ) → IsTightMeasureSet (range F) := by
    intro μ _ F hF
    refine (isTightMeasureSet_singleton (μ := μ)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact hF n
  have hdp := h.dp
  unfold IsDP at hdp
  rw [ofReal_exp_neg_log hq₂.1] at hdp
  obtain ⟨lam, φ, hφ, hlim, hsh⟩ := exists_average_limit κ (ENNReal.ofReal q₂⁻¹)
    ENNReal.ofReal_ne_top (tight _ _ m1) (tight _ _ m2) hdp
  have marg : ∀ (π : ℝ × ℝ → ℝ), Continuous π → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ n, (avgP κ n : Measure (ℝ × ℝ)).map π = μ) → (lam : Measure (ℝ × ℝ)).map π = μ := by
    intro π hπ μ _ hm
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hπ
    let ν : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
    have h'' : Tendsto (fun _ : ℕ => ν) atTop (𝓝 (lam.map π)) := by
      refine h'.congr fun n => ?_
      exact Subtype.ext (hm (φ n))
    have := tendsto_nhds_unique h'' tendsto_const_nhds
    exact congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) this
  have l1 := marg _ continuous_fst _ m1
  have l2 := marg _ continuous_snd _ m2
  have hind : IndepFun (fun v : ℝ × ℝ => v.1 - v.2) Prod.snd (lam : Measure (ℝ × ℝ)) := by
    refine saturation hq₂ hg₂ _ l2 ?_
    rw [isDP_pair_iff, ofReal_exp_neg_log hq₂.1]
    exact hsh
  have hD : Measurable fun v : ℝ × ℝ => v.1 - v.2 := by fun_prop
  have conv := hind.map_add_eq_map_conv_map hD measurable_snd
  have e : (fun v : ℝ × ℝ => v.1 - v.2) + Prod.snd = Prod.fst := by
    funext v; simp
  rw [e, l1, l2] at conv
  have c := congrArg (fun m => charFun m w) conv
  simp only [charFun_conv] at c
  rw [charFun_staircase hq₁ hg₁ hw, charFun_staircase hq₂ hg₂' hw, hw2] at c
  simp only [zero_div, mul_zero, Complex.ofReal_zero, Complex.ofReal_eq_zero] at c
  have h1q : (1 - q₁) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hq₁.2])
  have hD1 := (den_pos hq₁ hg₁).ne'
  have hP := (pois_pos hq₁ w).ne'
  rcases mul_eq_zero.1 c with c | c
  · exact absurd c (div_ne_zero h1q hD1)
  · exact (div_eq_zero_iff.1 c).resolve_right (mul_ne_zero hw hP)

/-- **Theorem 1.** For `g₂` irrational, two staircase noises admit a jointly `(-log q₂)`-DP
release, under any coupling and any dependence on the query, iff the parameters coincide. -/
theorem classification {q₁ q₂ g₁ g₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1)
    (hg₁ : g₁ ∈ Icc (0 : ℝ) 1) (hg₂ : g₂ ∈ Ioo (0 : ℝ) 1) (hirr : Irrational g₂) :
    (∃ κ : Kernel ℝ (ℝ × ℝ),
        IsRelease κ (staircase q₁ g₁) (staircase q₂ g₂) (-Real.log q₂))
      ↔ q₁ = q₂ ∧ g₁ = g₂ := by
  constructor
  · rintro ⟨κ, h⟩
    exact eq_of_num_zeros hq₁ hq₂ hg₂.1.le hirr (num_zeros_of_release hq₁ hq₂ hg₁ hg₂ h)
  · rintro ⟨rfl, rfl⟩
    have := isProbabilityMeasure_staircase hq₁ hg₁
    have hd : Measurable fun v : ℝ => (v, v) := by fun_prop
    set lam := (staircase q₁ g₁).map fun v => (v, v) with hlam
    have : IsProbabilityMeasure lam :=
      (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
    have m1 : lam.map Prod.fst = staircase q₁ g₁ := by
      rw [hlam, Measure.map_map measurable_fst hd]; exact Measure.map_id
    have m2 : lam.map Prod.snd = staircase q₁ g₁ := by
      rw [hlam, Measure.map_map measurable_snd hd]; exact Measure.map_id
    refine ⟨shiftKernel lam, isRelease_shiftKernel lam m1 m2 ?_⟩
    rw [ofReal_exp_neg_log hq₁.1]
    intro s hs A hA
    have hA' : MeasurableSet ((diag s + ·) ⁻¹' A) := measurable_const_add _ hA
    rw [hlam, Measure.map_apply hd hA', Measure.map_apply hd hA]
    have e : (fun v : ℝ => (v, v)) ⁻¹' ((diag s + ·) ⁻¹' A)
        = (id s + ·) ⁻¹' ((fun v : ℝ => (v, v)) ⁻¹' A) := rfl
    rw [e]
    exact staircase_shiftBound hq₁.1 hq₁.2 s hs _ (hd hA)

/-- The special case of post-processing which does not look at the query: `u + V(q₁,g₁)` is not a
garbling of `u + V(q₂,g₂)`, `g₂` irrational, unless the parameters coincide. -/
theorem eq_of_postprocessing {q₁ q₂ g₁ g₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (hg₁ : g₁ ∈ Icc (0 : ℝ) 1) (hg₂ : g₂ ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational g₂) (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (hK : ∀ u, (additive (staircase q₂ g₂) u).bind K = additive (staircase q₁ g₁) u) :
    q₁ = q₂ ∧ g₁ = g₂ := by
  have hg₂' : g₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hg₂
  have P₂ := isProbabilityMeasure_staircase hq₂ hg₂'
  have hmeas : Measurable fun u => additive (staircase q₂ g₂) u := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp_rw [additive, Measure.map_apply (measurable_const_add _) hS]
    exact measurable_measure_prodMk_left (measurable_add hS)
  let A : Kernel ℝ ℝ := ⟨fun u => additive (staircase q₂ g₂) u, hmeas⟩
  have hA : IsMarkovKernel A := ⟨fun u =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const_add u).aemeasurable).2 inferInstance⟩
  set κ : Kernel ℝ (ℝ × ℝ) := (A ⊗ₖ Kernel.prodMkLeft ℝ K).map Prod.swap with hκ
  have app : ∀ u (B : Set (ℝ × ℝ)), MeasurableSet B →
      κ u B = ∫⁻ y, K y ((fun z => (z, y)) ⁻¹' B) ∂additive (staircase q₂ g₂) u := by
    intro u B hB
    rw [hκ, Kernel.map_apply' _ measurable_swap _ hB,
      Kernel.compProd_apply (measurable_swap hB)]
    rfl
  have mk : IsMarkovKernel κ := by
    rw [hκ]; exact Kernel.IsMarkovKernel.map _ measurable_swap
  have hrel : IsRelease κ (staircase q₁ g₁) (staircase q₂ g₂) (-Real.log q₂) := by
    refine ⟨mk, fun u => ?_, fun u => ?_, fun u u' hu B hB => ?_⟩
    · rw [← hK u]
      ext S hS
      rw [Measure.map_apply measurable_fst hS, app u _ (measurable_fst hS),
        Measure.bind_apply hS K.measurable.aemeasurable]
      rfl
    · ext S hS
      rw [Measure.map_apply measurable_snd hS, app u _ (measurable_snd hS),
        ← lintegral_indicator_one hS]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ S
      · have : (fun z : ℝ => (z, y)) ⁻¹' (Prod.snd ⁻¹' S) = univ := by ext z; simp [hy]
        rw [this, measure_univ, indicator_of_mem hy, Pi.one_apply]
      · have : (fun z : ℝ => (z, y)) ⁻¹' (Prod.snd ⁻¹' S) = ∅ := by ext z; simp [hy]
        rw [this, measure_empty, indicator_of_notMem hy]
    · rw [app u B hB, app u' B hB, ofReal_exp_neg_log hq₂.1,
        ← smul_eq_mul, ← lintegral_smul_measure]
      refine lintegral_mono' ?_ le_rfl
      have dp : IsDP (-Real.log q₂) (additive (staircase q₂ g₂)) := by
        rw [isDP_additive_iff, ofReal_exp_neg_log hq₂.1]
        exact staircase_shiftBound hq₂.1 hq₂.2
      refine Measure.le_iff.2 fun S hS => ?_
      have := dp u u' hu S hS
      rwa [ofReal_exp_neg_log hq₂.1] at this
  exact (classification hq₁ hq₂ hg₁ hg₂ hirr).1 ⟨κ, hrel⟩

/-! ## Post-processing and the exponential mechanism -/

/-- If the coarser noise is the finer one plus independent noise and the finer one is `ε`-DP,
a release at level `ε` exists. -/
lemma isRelease_of_conv {μ₁ μ₂ ν : Measure ℝ} [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    {ε : ℝ} (h : μ₂ ∗ ν = μ₁) (hs : ShiftBound (ENNReal.ofReal (Real.exp ε)) id μ₂) :
    ∃ κ, IsRelease κ μ₁ μ₂ ε := by
  have hm : Measurable fun p : ℝ × ℝ => (p.1 + p.2, p.1) := by fun_prop
  set lam := (μ₂.prod ν).map fun p => (p.1 + p.2, p.1) with hlam
  have : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have m1 : lam.map Prod.fst = μ₁ := by
    rw [hlam, Measure.map_map measurable_fst hm, ← h]; rfl
  have m2 : lam.map Prod.snd = μ₂ := by
    rw [hlam, Measure.map_map measurable_snd hm]
    change (μ₂.prod ν).map Prod.fst = μ₂
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨shiftKernel lam, isRelease_shiftKernel lam m1 m2 ?_⟩
  intro s hs' A hA
  have hA' : MeasurableSet ((diag s + ·) ⁻¹' A) := measurable_const_add _ hA
  rw [hlam, Measure.map_apply hm hA', Measure.map_apply hm hA,
    Measure.prod_apply_symm (hm hA'), Measure.prod_apply_symm (hm hA),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right (hm hA))]
  refine lintegral_mono fun z => ?_
  have hsec : MeasurableSet ((fun v : ℝ => (v + z, v)) ⁻¹' A) :=
    (measurable_add_const z |>.prodMk measurable_id) hA
  have e : (fun v : ℝ => (v, z)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 + p.2, p.1)) ⁻¹' ((diag s + ·) ⁻¹' A))
      = (id s + ·) ⁻¹' ((fun v : ℝ => (v + z, v)) ⁻¹' A) := by
    ext v
    simp [diag, add_assoc]
  rw [e]
  exact hs s hs' _ hsec

/-- Atoms of mass `c k` at the points `x k`. -/
def atoms (c : ℤ → ℝ≥0∞) (x : ℤ → ℝ) : Measure ℝ := Measure.sum fun k => c k • Measure.dirac (x k)

lemma atoms_univ (c : ℤ → ℝ≥0∞) (x : ℤ → ℝ) : atoms c x univ = ∑' k, c k := by
  rw [atoms, Measure.sum_apply _ MeasurableSet.univ]
  simp

lemma charFun_atoms (c : ℤ → ℝ≥0∞) (x : ℤ → ℝ) (hc : ∑' k, c k ≠ ⊤) (w : ℝ) :
    charFun (atoms c x) w = ∑' k, ((c k).toReal : ℂ) * Complex.exp (w * x k * Complex.I) := by
  have : IsFiniteMeasure (atoms c x) := ⟨by rw [atoms_univ]; exact hc.lt_top⟩
  have hi : Integrable (fun y : ℝ => Complex.exp (w * y * Complex.I)) (atoms c x) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => ?_)
    · exact (by fun_prop : Measurable fun y : ℝ =>
        Complex.exp (w * y * Complex.I)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, atoms, integral_sum_measure (by simpa [atoms] using hi)]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, integral_dirac, Complex.real_smul]

/-- The Poisson kernel on the integers. -/
lemma hasSum_poisson {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    HasSum (fun k : ℤ => (q : ℂ) ^ k.natAbs * Complex.exp (k * w * Complex.I))
      (((1 - q ^ 2) / pois q w : ℝ) : ℂ) := by
  set z : ℂ := q * Complex.exp (w * Complex.I) with hz
  set z' : ℂ := q * Complex.exp (-(w * Complex.I)) with hz'
  have nz : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq.1.le]
    exact hq.2
  have nz' : ‖z'‖ < 1 := by
    rw [hz', norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2
  have h1 : HasSum (fun n : ℕ => (q : ℂ) ^ (n : ℤ).natAbs
      * Complex.exp ((n : ℤ) * w * Complex.I)) (1 - z)⁻¹ := by
    refine (hasSum_geometric_of_norm_lt_one nz).congr_fun fun n => ?_
    rw [hz, mul_pow, ← Complex.exp_nat_mul]
    simp [mul_assoc]
  have h2 : HasSum (fun n : ℕ => (q : ℂ) ^ (-((n : ℤ) + 1)).natAbs
      * Complex.exp ((-((n : ℤ) + 1) : ℤ) * w * Complex.I)) (z' * (1 - z')⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one nz').mul_left z').congr_fun fun n => ?_
    have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [e, ← pow_succ', hz', mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have key : (1 - z)⁻¹ + z' * (1 - z')⁻¹ = (((1 - q ^ 2) / pois q w : ℝ) : ℂ) := by
    have d1 : 1 - z ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at nz
      exact lt_irrefl _ nz
    have d2 : 1 - z' ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at nz'
      exact lt_irrefl _ nz'
    have prod : z * z' = (q : ℂ) ^ 2 := by
      have : Complex.exp (w * Complex.I) * Complex.exp (-(w * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hz, hz']; linear_combination (q : ℂ) ^ 2 * this
    have sum : z + z' = 2 * q * Real.cos w := by
      rw [hz, hz', Complex.ofReal_cos, Complex.cos, neg_mul]
      ring
    have den : (1 - z) * (1 - z') = (pois q w : ℂ) := by
      unfold pois
      push_cast
      rw [Complex.ofReal_cos] at sum
      linear_combination prod - sum
    have hP : (pois q w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pois_pos hq w).ne'
    push_cast
    rw [eq_div_iff hP, ← den]
    field_simp
    linear_combination (-1 : ℂ) * prod
  rw [← key]
  exact HasSum.of_nat_of_neg_add_one (f := fun k : ℤ =>
    (q : ℂ) ^ k.natAbs * Complex.exp (k * w * Complex.I)) h1 h2

/-- Masses of the residual noise (unnormalised) turning `pois q₁` into `pois q₂`. -/
def resid (q₁ q₂ : ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then q₂ / q₁ else 0)
    + (1 - q₂ / q₁) * (1 - q₁ * q₂) / (1 - q₁ ^ 2) * q₁ ^ k.natAbs

lemma resid_nonneg {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq₂ : 0 ≤ q₂) (h : q₂ ≤ q₁) (k : ℤ) :
    0 ≤ resid q₁ q₂ k := by
  have h1 : q₂ / q₁ ≤ 1 := (div_le_one hq₁.1).2 h
  have h2 : q₁ * q₂ ≤ 1 := by
    have := mul_le_mul hq₁.2.le (h.trans hq₁.2.le) hq₂ zero_le_one
    simpa using this
  have h3 : 0 < 1 - q₁ ^ 2 := by nlinarith [hq₁.1, hq₁.2]
  refine add_nonneg ?_ (mul_nonneg (div_nonneg (mul_nonneg ?_ ?_) h3.le) (pow_nonneg hq₁.1.le _))
  · split
    · exact div_nonneg hq₂ hq₁.1.le
    · exact le_rfl
  · linarith
  · linarith

lemma hasSum_resid_exp {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    HasSum (fun k : ℤ => (resid q₁ q₂ k : ℂ) * Complex.exp (k * w * Complex.I))
      ((pois q₂ w / pois q₁ w : ℝ) : ℂ) := by
  have h0 : HasSum (fun k : ℤ => if k = 0 then ((q₂ / q₁ : ℝ) : ℂ) else 0)
      ((q₂ / q₁ : ℝ) : ℂ) := hasSum_ite_eq _ _
  have h1 := (hasSum_poisson hq₁ w).mul_left
    (((1 - q₂ / q₁) * (1 - q₁ * q₂) / (1 - q₁ ^ 2) : ℝ) : ℂ)
  have hval : q₂ / q₁ + (1 - q₂ / q₁) * (1 - q₁ * q₂) / (1 - q₁ ^ 2)
      * ((1 - q₁ ^ 2) / pois q₁ w) = pois q₂ w / pois q₁ w := by
    have hP := (pois_pos hq₁ w).ne'
    have h3 : (1 - q₁ ^ 2) ≠ 0 := by nlinarith [hq₁.1, hq₁.2]
    have hq := hq₁.1.ne'
    field_simp
    unfold pois
    ring
  rw [← hval, Complex.ofReal_add, Complex.ofReal_mul]
  refine (h0.add h1).congr_fun fun k => ?_
  unfold resid
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, mul_assoc]

lemma hasSum_resid {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) :
    HasSum (resid q₁ q₂) (pois q₂ 0 / pois q₁ 0) := by
  have := hasSum_resid_exp (q₂ := q₂) hq₁ 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at this
  exact Complex.hasSum_ofReal.1 this

lemma num_ratio {q₁ q₂ g : ℝ} (hg : g = 0 ∨ g = 1 / 2 ∨ g = 1) (w : ℝ) :
    num q₁ g w * (g + q₂ * (1 - g)) = num q₂ g w * (g + q₁ * (1 - g)) := by
  unfold num
  rcases hg with rfl | rfl | rfl
  · simp only [zero_mul, Real.sin_zero, zero_add, sub_zero, one_mul, mul_one]
    ring
  · have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [e]
    ring
  · simp

/-- For `g ∈ {0, 1/2, 1}` the coarser staircase noise is the finer one plus independent noise. -/
theorem staircase_eq_conv {q₁ q₂ g : ℝ} (hq₂ : 0 < q₂) (h : q₂ < q₁) (h1 : q₁ < 1)
    (hg : g = 0 ∨ g = 1 / 2 ∨ g = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ staircase q₂ g ∗ ν = staircase q₁ g := by
  have hq₁ : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨hq₂.trans h, h1⟩
  have hq₂' : q₂ ∈ Ioo (0 : ℝ) 1 := ⟨hq₂, h.trans h1⟩
  have hg' : g ∈ Icc (0 : ℝ) 1 := by
    rcases hg with rfl | rfl | rfl <;> constructor <;> norm_num
  have n1 : 1 - q₁ ≠ 0 := by linarith
  have n2 : 1 - q₂ ≠ 0 := by linarith [hq₂'.2]
  set a : ℝ := (1 - q₁) ^ 2 / (1 - q₂) ^ 2 with ha
  have a0 : 0 ≤ a := by positivity
  set c : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (a * resid q₁ q₂ k) with hc
  have r0 : ∀ k, 0 ≤ a * resid q₁ q₂ k := fun k =>
    mul_nonneg a0 (resid_nonneg hq₁ hq₂.le h.le k)
  have pz : ∀ q : ℝ, pois q 0 = (1 - q) ^ 2 := fun q => by
    unfold pois; rw [Real.cos_zero]; ring
  have total : HasSum (fun k => a * resid q₁ q₂ k) 1 := by
    have := (hasSum_resid (q₂ := q₂) hq₁).mul_left a
    rwa [pz, pz, ha, div_mul_div_cancel₀ (pow_ne_zero 2 n2), div_self (pow_ne_zero 2 n1),
      ← ha] at this
  have tsum1 : ∑' k, c k = 1 := by
    rw [hc, ← ENNReal.ofReal_tsum_of_nonneg r0 total.summable, total.tsum_eq, ENNReal.ofReal_one]
  set ν := atoms c (fun k => (k : ℝ)) with hν
  have Pν : IsProbabilityMeasure ν := ⟨by rw [hν, atoms_univ, tsum1]⟩
  have P₁ := isProbabilityMeasure_staircase hq₁ hg'
  have P₂ := isProbabilityMeasure_staircase hq₂' hg'
  refine ⟨ν, Pν, Measure.ext_of_charFun ?_⟩
  funext w
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have cν : charFun ν w = ((a * (pois q₂ w / pois q₁ w) : ℝ) : ℂ) := by
    rw [hν, charFun_atoms _ _ (by rw [tsum1]; exact ENNReal.one_ne_top)]
    have := ((hasSum_resid_exp (q₂ := q₂) hq₁ w).mul_left (a : ℂ)).tsum_eq
    rw [Complex.ofReal_mul, ← this]
    refine tsum_congr fun k => ?_
    simp only [hc, ENNReal.toReal_ofReal (r0 k), Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [mul_assoc, mul_comm (w : ℂ)]
  rw [charFun_conv, charFun_staircase hq₂' hg' hw, charFun_staircase hq₁ hg' hw, cν,
    ← Complex.ofReal_mul]
  congr 1
  have d1 := (den_pos hq₁ hg').ne'
  have d2 := (den_pos hq₂' hg').ne'
  have p1 := (pois_pos hq₁ w).ne'
  have p2 := (pois_pos hq₂' w).ne'
  have key : num q₁ g w = num q₂ g w * (g + q₁ * (1 - g)) / (g + q₂ * (1 - g)) := by
    rw [eq_div_iff d2]
    exact num_ratio hg w
  rw [ha, key]
  generalize g + q₁ * (1 - g) = D1 at d1 ⊢
  generalize g + q₂ * (1 - g) = D2 at d2 ⊢
  field_simp

/-- The exponential mechanism with score `-⌈|y - u| - g⌉` and exponent `t`. -/
def expWeight (t g u y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * -((⌈|y - u| - g⌉ : ℤ) : ℝ)))

def expMech (t g u : ℝ) : Measure ℝ :=
  (∫⁻ y, expWeight t g u y)⁻¹ • volume.withDensity (expWeight t g u)

lemma expMech_eq (t g u : ℝ) : expMech t g u = additive (staircase (Real.exp (-t)) g) u := by
  have e : expWeight t g u = fun y => weight (Real.exp (-t)) g (y - u) := by
    funext y
    unfold expWeight weight level
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    congr 2
    ring
  have hm : Measurable fun y => weight (Real.exp (-t)) g (y - u) :=
    (measurable_weight _ g).comp (measurable_id.sub_const u)
  unfold expMech additive staircase
  rw [Measure.map_smul _ (measurable_const_add u).aemeasurable, e,
    lintegral_sub_right_eq_self (fun y => weight (Real.exp (-t)) g y)]
  congr 1
  ext B hB
  rw [Measure.map_apply (measurable_const_add u) hB, withDensity_apply _ hB,
    withDensity_apply _ (measurable_const_add u hB)]
  have hmp : MeasurePreserving (fun y : ℝ => u + y) volume volume :=
    measurePreserving_add_left volume u
  have := hmp.setLIntegral_comp_preimage hB hm
  simp only [add_sub_cancel_left] at this
  exact this.symm

lemma staircase_add_int {q : ℝ} (hq : 0 < q) (g : ℝ) (n : ℤ) :
    staircase q (g + n) = staircase q g := by
  have e : weight q (g + n) = ENNReal.ofReal (q ^ (-n)) • weight q g := by
    funext v
    have l : level (g + n) v = -n + level g v := by
      unfold level
      rw [← sub_sub, Int.ceil_sub_intCast]
      ring
    rw [Pi.smul_apply, smul_eq_mul]
    unfold weight
    rw [l, zpow_add₀ hq.ne', ENNReal.ofReal_mul (zpow_nonneg hq.le _)]
  have c0 : ENNReal.ofReal (q ^ (-n)) ≠ 0 := (ENNReal.ofReal_pos.2 (zpow_pos hq _)).ne'
  have ct : ENNReal.ofReal (q ^ (-n)) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold staircase
  rw [e, withDensity_smul _ (measurable_weight q g)]
  have : ∫⁻ v, (ENNReal.ofReal (q ^ (-n)) • weight q g) v
      = ENNReal.ofReal (q ^ (-n)) * ∫⁻ v, weight q g v := by
    rw [← lintegral_const_mul _ (measurable_weight q g)]; rfl
  rw [this, smul_smul, ENNReal.mul_inv (Or.inl c0) (Or.inl ct), mul_right_comm,
    ENNReal.inv_mul_cancel c0 ct, one_mul]

/-- For irrational `g` and `0 < t₁ < t₂` no jointly `t₂`-DP release of the exponential mechanism
at the levels `t₁` and `t₂` exists. -/
theorem expMech_no_release {t₁ t₂ g : ℝ} (hg : Irrational g) (ht₁ : 0 < t₁) (h : t₁ < t₂) :
    ¬ ∃ κ : Kernel ℝ (ℝ × ℝ), IsMarkovKernel κ
      ∧ (∀ u, (κ u).map Prod.fst = expMech t₁ g u)
      ∧ (∀ u, (κ u).map Prod.snd = expMech t₂ g u)
      ∧ IsDP t₂ κ := by
  rintro ⟨κ, mk, h₁, h₂, hdp⟩
  have hq₁ : Real.exp (-t₁) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hq₂ : Real.exp (-t₂) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have fi : Irrational (Int.fract g) := by
    rw [Int.fract]; exact hg.sub_intCast _
  have fm : Int.fract g ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg g) fun e => fi ⟨0, by rw [Rat.cast_zero]; exact e⟩,
      Int.fract_lt_one g⟩
  have inv : ∀ q : ℝ, 0 < q → staircase q g = staircase q (Int.fract g) := by
    intro q hq
    conv_lhs => rw [← Int.fract_add_floor g]
    exact staircase_add_int hq _ _
  have rel : IsRelease κ (staircase (Real.exp (-t₁)) (Int.fract g))
      (staircase (Real.exp (-t₂)) (Int.fract g)) (-Real.log (Real.exp (-t₂))) := by
    refine ⟨mk, fun u => ?_, fun u => ?_, ?_⟩
    · rw [h₁ u, expMech_eq, inv _ hq₁.1]
    · rw [h₂ u, expMech_eq, inv _ hq₂.1]
    · rwa [Real.log_exp, neg_neg]
  have := (classification hq₁ hq₂ (Ioo_subset_Icc_self fm) fm fi).1 ⟨κ, rel⟩
  have := Real.exp_injective this.1
  linarith

/-- For `g ∈ {0, 1/2, 1}` post-processing exists. -/
theorem expMech_postprocessing {t₁ t₂ g : ℝ} (hg : g = 0 ∨ g = 1 / 2 ∨ g = 1) (ht₁ : 0 < t₁)
    (h : t₁ < t₂) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ u, expMech t₂ g u ∗ ν = expMech t₁ g u := by
  obtain ⟨ν, Pν, hν⟩ := staircase_eq_conv (q₁ := Real.exp (-t₁)) (q₂ := Real.exp (-t₂))
    (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith)) (Real.exp_lt_one_iff.2 (by linarith)) hg
  have hq₂ : Real.exp (-t₂) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hg' : g ∈ Icc (0 : ℝ) 1 := by
    rcases hg with rfl | rfl | rfl <;> constructor <;> norm_num
  have P₂ := isProbabilityMeasure_staircase hq₂ hg'
  refine ⟨ν, Pν, fun u => ?_⟩
  have m : ∀ (μ : Measure ℝ) [SFinite μ], additive μ u = Measure.dirac u ∗ μ := fun μ _ =>
    (Measure.dirac_conv u μ).symm
  have P₁ := isProbabilityMeasure_staircase (q := Real.exp (-t₁)) (g := g)
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩ hg'
  rw [expMech_eq, expMech_eq, m, m, Measure.conv_assoc, hν]

/-! ## Rational parameters for the absolute loss -/

/-- The staircase parameter which is optimal for the absolute loss at privacy level `e`. -/
def gammaAbs (e : ℝ) : ℝ := (1 + Real.exp (e / 2))⁻¹

lemma gammaAbs_pos (e : ℝ) : 0 < gammaAbs e := by
  have := Real.exp_pos (e / 2)
  unfold gammaAbs; positivity

lemma gammaAbs_lt_half {e : ℝ} (he : 0 < e) : gammaAbs e < 1 / 2 := by
  have : 1 < Real.exp (e / 2) := Real.one_lt_exp_iff.2 (by linarith)
  unfold gammaAbs
  rw [one_div]
  exact inv_strictAnti₀ two_pos (by linarith)

lemma gammaAbs_strictAnti : StrictAnti gammaAbs := by
  intro a b hab
  have : Real.exp (a / 2) < Real.exp (b / 2) := Real.exp_lt_exp.2 (by linarith)
  have := Real.exp_pos (a / 2)
  exact inv_strictAnti₀ (by linarith) (by linarith)

lemma gammaAbs_mem {e : ℝ} (he : 0 < e) : gammaAbs e ∈ Ioo (0 : ℝ) 1 :=
  ⟨gammaAbs_pos e, (gammaAbs_lt_half he).trans (by norm_num)⟩

lemma expneg_mem {e : ℝ} (he : 0 < e) : Real.exp (-e) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩

/-- A release of the two noises which are optimal for the absolute loss. -/
def AbsRelease (e₁ e₂ : ℝ) : Prop :=
  ∃ κ : Kernel ℝ (ℝ × ℝ), IsRelease κ (staircase (Real.exp (-e₁)) (gammaAbs e₁))
    (staircase (Real.exp (-e₂)) (gammaAbs e₂)) e₂

/-- **Necessary condition.** If `0 < e₁ < e₂`, `gammaAbs e₂ = p / m` and a release exists, then
`gammaAbs e₁ = a / m` with `p < a < m / 2`. -/
theorem absRelease_necessary {e₁ e₂ : ℝ} (he₁ : 0 < e₁) (h : e₁ < e₂) {p m : ℕ} (hm : 0 < m)
    (hp : gammaAbs e₂ = p / m) (hrel : AbsRelease e₁ e₂) :
    ∃ a : ℕ, gammaAbs e₁ = a / m ∧ p < a ∧ 2 * a < m := by
  have he₂ : 0 < e₂ := he₁.trans h
  obtain ⟨κ, hκ⟩ := hrel
  have hκ' : IsRelease κ (staircase (Real.exp (-e₁)) (gammaAbs e₁))
      (staircase (Real.exp (-e₂)) (gammaAbs e₂)) (-Real.log (Real.exp (-e₂))) := by
    rwa [Real.log_exp, neg_neg]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e2 : gammaAbs e₂ * (Real.pi * m) = p * Real.pi := by
    rw [hp]; field_simp
  have z2 : num (Real.exp (-e₂)) (gammaAbs e₂) (Real.pi * m) = 0 := by
    have e3 : (1 - gammaAbs e₂) * (Real.pi * m) = m * Real.pi - p * Real.pi := by
      rw [sub_mul, one_mul, e2, mul_comm Real.pi]
    unfold num
    rw [e2, e3, Real.sin_sub]
    simp [Real.sin_nat_mul_pi]
  have z1 := num_zeros_of_release (expneg_mem he₁) (expneg_mem he₂)
    (Ioo_subset_Icc_self (gammaAbs_mem he₁)) (gammaAbs_mem he₂) hκ' (Real.pi * m) z2
  have s1 : Real.sin (gammaAbs e₁ * (Real.pi * m)) = 0 := by
    have e3 : (1 - gammaAbs e₁) * (Real.pi * m) = m * Real.pi - gammaAbs e₁ * (Real.pi * m) := by ring
    unfold num at z1
    rw [e3, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub] at z1
    have fac : Real.sin (gammaAbs e₁ * (Real.pi * m))
        * (1 - Real.exp (-e₁) * Real.cos (m * Real.pi)) = 0 := by
      linear_combination z1
    refine (mul_eq_zero.1 fac).resolve_right ?_
    have c : Real.exp (-e₁) * Real.cos (m * Real.pi) ≤ Real.exp (-e₁) * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
    have := (expneg_mem he₁).2
    exact (by linarith : (0 : ℝ) < 1 - Real.exp (-e₁) * Real.cos (m * Real.pi)).ne'
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 s1
  have gj : gammaAbs e₁ = j / m := by
    rw [eq_div_iff hm']
    have : (j : ℝ) * Real.pi = (gammaAbs e₁ * m) * Real.pi := by rw [hj]; ring
    exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
  have mpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have jpos : 0 < j := by
    have := gammaAbs_pos e₁
    rw [gj] at this
    exact_mod_cast (div_pos_iff_of_pos_right mpos).1 this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le jpos.le
  have ga : gammaAbs e₁ = a / m := by
    rw [gj, ha]; norm_cast
  refine ⟨a, ga, ?_, ?_⟩
  · have := gammaAbs_strictAnti h
    rw [hp, ga, div_lt_div_iff_of_pos_right mpos] at this
    exact_mod_cast this
  · have := gammaAbs_lt_half he₁
    rw [ga, div_lt_iff₀ mpos] at this
    have : (2 : ℝ) * a < m := by linarith
    exact_mod_cast this

/-- **Countability.** The pairs of levels `0 < e₁ < e₂` which allow a release form a countable
set. -/
theorem countable_absRelease :
    {e : ℝ × ℝ | 0 < e.1 ∧ e.1 < e.2 ∧ AbsRelease e.1 e.2}.Countable := by
  have inj : Function.Injective (Prod.map gammaAbs gammaAbs) :=
    gammaAbs_strictAnti.injective.prodMap gammaAbs_strictAnti.injective
  refine ((countable_range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))).preimage inj).mono ?_
  rintro ⟨e₁, e₂⟩ ⟨he₁, h, hrel⟩
  simp only at he₁ h hrel
  have he₂ : 0 < e₂ := he₁.trans h
  have rat : ¬ Irrational (gammaAbs e₂) := by
    intro irr
    obtain ⟨κ, hκ⟩ := hrel
    have hκ' : IsRelease κ (staircase (Real.exp (-e₁)) (gammaAbs e₁))
        (staircase (Real.exp (-e₂)) (gammaAbs e₂)) (-Real.log (Real.exp (-e₂))) := by
      rwa [Real.log_exp, neg_neg]
    have := (classification (expneg_mem he₁) (expneg_mem he₂)
      (Ioo_subset_Icc_self (gammaAbs_mem he₁)) (gammaAbs_mem he₂) irr).1 ⟨κ, hκ'⟩
    have := Real.exp_injective this.1
    linarith
  obtain ⟨r, hr⟩ := not_not.1 rat
  have rm : (0 : ℚ) < r := by
    have := gammaAbs_pos e₂
    rw [← hr] at this
    exact_mod_cast this
  have num0 : 0 ≤ r.num := (Rat.num_pos.2 rm).le
  have hp : gammaAbs e₂ = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    have c : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg num0
    rw [c, ← hr, Rat.cast_def]
  obtain ⟨a, ha, -⟩ := absRelease_necessary he₁ h r.den_pos hp hrel
  refine ⟨((a : ℚ) / r.den, r), ?_⟩
  simp [Prod.map, ha, hr]

/-! ## A rational example: `e₁ = log (9/4)`, `e₂ = log 16` -/

/-- Convolution with `(1/16) (δ₋₃ + δ₋₁ + δ₁ + δ₃)`. -/
def stepOp (f : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 16) * (f (n - 3) + f (n - 1) + f (n + 1) + f (n + 3))

lemma stepOp_add (f g : ℤ → ℝ≥0∞) : stepOp (f + g) = stepOp f + stepOp g := by
  funext n
  simp only [stepOp, Pi.add_apply]
  ring

lemma stepOp_iterate_add (N : ℕ) (f g : ℤ → ℝ≥0∞) :
    stepOp^[N] (f + g) = stepOp^[N] f + stepOp^[N] g := by
  induction N generalizing f g with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply, stepOp_add, ih]

lemma stepOp_tsum (F : ℕ → ℤ → ℝ≥0∞) (n : ℤ) :
    stepOp (fun m => ∑' j, F j m) n = ∑' j, stepOp (F j) n := by
  simp only [stepOp, ENNReal.tsum_mul_left, ENNReal.tsum_add]

lemma tsum_stepOp (f : ℤ → ℝ≥0∞) :
    ∑' n, stepOp f n = ENNReal.ofReal (1 / 4) * ∑' n, f n := by
  have s : ∀ a : ℤ, ∑' n, f (n + a) = ∑' n, f n := fun a => (Equiv.addRight a).tsum_eq f
  simp only [stepOp, ENNReal.tsum_mul_left, ENNReal.tsum_add, sub_eq_add_neg, s]
  have e : ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 16) * 4 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [e]
  ring

/-- If `T h ≤ h` and `h` is summable then `ψ + T ψ = h` has a nonnegative solution. -/
lemma exists_stepOp_solution (h : ℤ → ℝ≥0∞) (hfin : ∑' n, h n ≠ ⊤) (hle : stepOp h ≤ h) :
    ∃ ψ : ℤ → ℝ≥0∞, ψ + stepOp ψ = h := by
  set d := h - stepOp h with hd
  have dh : d + stepOp h = h := tsub_add_cancel_of_le hle
  have part : ∀ N : ℕ, (∑ j ∈ Finset.range N, stepOp^[j] d) + stepOp^[N] h = h := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, Function.iterate_succ_apply, ← stepOp_iterate_add,
        dh, ih]
  have mass : ∀ N : ℕ, ∑' n, stepOp^[N] h n = ENNReal.ofReal (1 / 4) ^ N * ∑' n, h n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Function.iterate_succ_apply']
      rw [tsum_stepOp, ih, pow_succ', mul_assoc]
  have full : ∀ n, ∑' j, stepOp^[j] d n = h n := by
    intro n
    have hn : h n ≠ ⊤ := ne_top_of_le_ne_top hfin (ENNReal.le_tsum n)
    have t0 : Tendsto (fun N => stepOp^[N] h n) atTop (𝓝 0) := by
      have hp : Tendsto (fun N : ℕ => ENNReal.ofReal (1 / 4) ^ N * ∑' n, h n) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (b := ∑' n, h n)
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
            (show ENNReal.ofReal (1 / 4) < 1 from ENNReal.ofReal_lt_one.2 (by norm_num)))
          (Or.inr hfin)
        rwa [zero_mul] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
        (fun _ => zero_le) fun N => ?_
      rw [← mass N]
      exact ENNReal.le_tsum n
    have e : ∀ N, ∑ j ∈ Finset.range N, stepOp^[j] d n = h n - stepOp^[N] h n := by
      intro N
      have := congrFun (part N) n
      rw [Pi.add_apply, Finset.sum_apply] at this
      have fin : stepOp^[N] h n ≠ ⊤ := ne_top_of_le_ne_top hn (this ▸ le_add_self)
      exact ENNReal.eq_sub_of_add_eq fin this
    have t1 : Tendsto (fun N => ∑ j ∈ Finset.range N, stepOp^[j] d n) atTop (𝓝 (h n)) := by
      simp only [e]
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := h n)) t0 (Or.inl hn)
      rwa [tsub_zero] at this
    exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) t1
  refine ⟨fun n => ∑' j, stepOp^[2 * j] d n, funext fun n => ?_⟩
  have odd : stepOp (fun m => ∑' j, stepOp^[2 * j] d m) n = ∑' j, stepOp^[2 * j + 1] d n := by
    rw [stepOp_tsum (fun j => stepOp^[2 * j] d)]
    refine tsum_congr fun j => ?_
    rw [Function.iterate_succ_apply']
  rw [Pi.add_apply, odd, ← full n]
  exact tsum_even_add_odd (f := fun j => stepOp^[j] d n) ENNReal.summable ENNReal.summable

/-- Weights of the five residue classes. -/
def fiveWeight (r : ℤ) : ℝ := if r = 1 ∨ r = 3 then 1 else 4 / 9

/-- The right hand side of the equation: residual masses spread over five residue classes. -/
def rhsMass (n : ℤ) : ℝ := fiveWeight ((n + 2) % 5) * resid (4 / 9) (1 / 16) ((n + 2) / 5)

lemma resid_ex (k : ℤ) : resid (4 / 9) (1 / 16) k
    = (if k = 0 then 9 / 64 else 0) + 3465 / 3328 * (4 / 9) ^ k.natAbs := by
  unfold resid
  norm_num

lemma resid_ex_nonneg (k : ℤ) : 0 ≤ resid (4 / 9) (1 / 16) k :=
  resid_nonneg ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) k

lemma resid_ex_step (k j : ℤ) (hj : j = k + 1 ∨ j = k - 1) :
    resid (4 / 9) (1 / 16) j ≤ 4 * resid (4 / 9) (1 / 16) k := by
  have pos : ∀ m : ℕ, (0 : ℝ) < (4 / 9) ^ m := fun m => by positivity
  have mono : ∀ a b : ℕ, a ≤ b + 1 → (4 / 9 : ℝ) ^ b ≤ 9 / 4 * (4 / 9) ^ a := by
    intro a b hab
    have : (4 / 9 : ℝ) ^ (b + 1) ≤ (4 / 9) ^ a :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    rw [pow_succ] at this
    linarith
  have m := mono k.natAbs j.natAbs (by omega)
  rw [resid_ex, resid_ex]
  by_cases j0 : j = 0
  · have : k.natAbs = 1 := by omega
    have k0 : k ≠ 0 := by omega
    rw [ite_eq_left j0, ite_eq_right k0, this, j0]
    norm_num
  · rw [ite_eq_right j0]
    have : (0 : ℝ) ≤ if k = 0 then 9 / 64 else 0 := by split <;> norm_num
    have := pos k.natAbs
    linarith

lemma rhsMass_at (k : ℤ) :
    rhsMass (5 * k - 2) = 4 / 9 * resid (4 / 9) (1 / 16) k
    ∧ rhsMass (5 * k - 1) = resid (4 / 9) (1 / 16) k
    ∧ rhsMass (5 * k) = 4 / 9 * resid (4 / 9) (1 / 16) k
    ∧ rhsMass (5 * k + 1) = resid (4 / 9) (1 / 16) k
    ∧ rhsMass (5 * k + 2) = 4 / 9 * resid (4 / 9) (1 / 16) k := by
  have key : ∀ (n r : ℤ), (n + 2) % 5 = r → (n + 2) / 5 = k →
      rhsMass n = fiveWeight r * resid (4 / 9) (1 / 16) k := by
    intro n r h1 h2
    unfold rhsMass
    rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key _ 0 (by omega) (by omega)]; norm_num [fiveWeight]
  · rw [key _ 1 (by omega) (by omega)]; norm_num [fiveWeight]
  · rw [key _ 2 (by omega) (by omega)]; norm_num [fiveWeight]
  · rw [key _ 3 (by omega) (by omega)]; norm_num [fiveWeight]
  · rw [key _ 4 (by omega) (by omega)]; norm_num [fiveWeight]

lemma rhsMass_nonneg (n : ℤ) : 0 ≤ rhsMass n := by
  refine mul_nonneg ?_ (resid_ex_nonneg _)
  unfold fiveWeight
  split <;> norm_num

lemma stepOp_rhs_le :
    stepOp (fun n => ENNReal.ofReal (rhsMass n)) ≤ fun n => ENNReal.ofReal (rhsMass n) := by
  intro n
  have h0 := rhsMass_nonneg
  have real : 1 / 16 * (rhsMass (n - 3) + rhsMass (n - 1) + rhsMass (n + 1) + rhsMass (n + 3))
      ≤ rhsMass n := by
    obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, n = 5 * k - 2 ∨ n = 5 * k - 1 ∨ n = 5 * k
        ∨ n = 5 * k + 1 ∨ n = 5 * k + 2 := ⟨(n + 2) / 5, by omega⟩
    all_goals
      have a := rhsMass_at k
      have b := rhsMass_at (k - 1)
      have c := rhsMass_at (k + 1)
      have d1 := resid_ex_step k (k - 1) (Or.inr rfl)
      have d2 := resid_ex_step k (k + 1) (Or.inl rfl)
      have d3 := resid_ex_nonneg k
    · have e1 : 5 * k - 2 - 3 = 5 * (k - 1) := by ring
      have e2 : 5 * k - 2 - 1 = 5 * (k - 1) + 2 := by ring
      have e3 : 5 * k - 2 + 1 = 5 * k - 1 := by ring
      have e4 : 5 * k - 2 + 3 = 5 * k + 1 := by ring
      rw [e1, e2, e3, e4, b.2.2.1, b.2.2.2.2, a.2.1, a.2.2.2.1, a.1]
      linarith
    · have e1 : 5 * k - 1 - 3 = 5 * (k - 1) + 1 := by ring
      have e2 : 5 * k - 1 - 1 = 5 * k - 2 := by ring
      have e3 : 5 * k - 1 + 1 = 5 * k := by ring
      have e4 : 5 * k - 1 + 3 = 5 * k + 2 := by ring
      rw [e1, e2, e3, e4, b.2.2.2.1, a.1, a.2.2.1, a.2.2.2.2, a.2.1]
      linarith
    · have e1 : 5 * k - 3 = 5 * (k - 1) + 2 := by ring
      have e4 : 5 * k + 3 = 5 * (k + 1) - 2 := by ring
      rw [e1, e4, b.2.2.2.2, a.2.1, a.2.2.2.1, c.1, a.2.2.1]
      linarith
    · have e1 : 5 * k + 1 - 3 = 5 * k - 2 := by ring
      have e2 : 5 * k + 1 - 1 = 5 * k := by ring
      have e3 : 5 * k + 1 + 1 = 5 * k + 2 := by ring
      have e4 : 5 * k + 1 + 3 = 5 * (k + 1) - 1 := by ring
      rw [e1, e2, e3, e4, a.1, a.2.2.1, a.2.2.2.2, c.2.1, a.2.2.2.1]
      linarith
    · have e1 : 5 * k + 2 - 3 = 5 * k - 1 := by ring
      have e2 : 5 * k + 2 - 1 = 5 * k + 1 := by ring
      have e3 : 5 * k + 2 + 1 = 5 * (k + 1) - 2 := by ring
      have e4 : 5 * k + 2 + 3 = 5 * (k + 1) := by ring
      rw [e1, e2, e3, e4, a.2.1, a.2.2.2.1, c.1, c.2.2.1, a.2.2.2.2]
      linarith
  unfold stepOp
  rw [← ENNReal.ofReal_add (h0 _) (h0 _), ← ENNReal.ofReal_add (add_nonneg (h0 _) (h0 _)) (h0 _),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _)) (h0 _),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal real

lemma hasSum_rhsMass (θ : ℝ) :
    HasSum (fun n : ℤ => (rhsMass n : ℂ) * Complex.exp (n * θ * Complex.I))
      (((4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ))
        * (pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ)) : ℝ) : ℂ) := by
  set R : ℂ := ((pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ) : ℝ) : ℂ) with hR
  set g : ℤ × Fin 5 → ℂ := fun p =>
    ((fiveWeight (p.2.val : ℤ) : ℂ) * Complex.exp (((p.2.val : ℤ) - 2 : ℤ) * θ * Complex.I))
      * ((resid (4 / 9) (1 / 16) p.1 : ℂ)
        * Complex.exp (p.1 * ((5 * θ : ℝ) : ℂ) * Complex.I)) with hg
  have fib : ∀ r : Fin 5, HasSum (fun p : ℤ × Fin 5 => if p.2 = r then g p else 0)
      (((fiveWeight (r.val : ℤ) : ℂ)
        * Complex.exp (((r.val : ℤ) - 2 : ℤ) * θ * Complex.I)) * R) := by
    intro r
    have inj : Function.Injective fun k : ℤ => (k, r) := fun a b h => (Prod.mk.inj h).1
    refine (inj.hasSum_iff fun p hp => ?_).1 ?_
    · refine ite_eq_right fun h => hp ⟨p.1, ?_⟩
      rw [← h]
    · have := (hasSum_resid_exp (q₁ := 4 / 9) (q₂ := 1 / 16) ⟨by norm_num, by norm_num⟩
        (5 * θ)).mul_left
        ((fiveWeight (r.val : ℤ) : ℂ) * Complex.exp (((r.val : ℤ) - 2 : ℤ) * θ * Complex.I))
      refine this.congr_fun fun k => ?_
      simp [hg]
  have all : HasSum g (∑ r : Fin 5, ((fiveWeight (r.val : ℤ) : ℂ)
      * Complex.exp (((r.val : ℤ) - 2 : ℤ) * θ * Complex.I)) * R) := by
    refine (hasSum_sum (s := Finset.univ) fun r _ => fib r).congr_fun fun p => ?_
    rw [Finset.sum_ite_eq]
    simp
  have val : ∑ r : Fin 5, ((fiveWeight (r.val : ℤ) : ℂ)
      * Complex.exp (((r.val : ℤ) - 2 : ℤ) * θ * Complex.I)) * R
      = (((4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ))
        * (pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ)) : ℝ) : ℂ) := by
    rw [← Finset.sum_mul, Complex.ofReal_mul, ← hR]
    congr 1
    have c : ∀ x : ℝ, (2 : ℂ) * (Real.cos x : ℂ)
        = Complex.exp (x * Complex.I) + Complex.exp (-(x * Complex.I)) := by
      intro x
      rw [Complex.ofReal_cos, Complex.two_cos, neg_mul]
    rw [Fin.sum_univ_five]
    have w0 : fiveWeight 0 = 4 / 9 := by norm_num [fiveWeight]
    have w1 : fiveWeight 1 = 1 := by norm_num [fiveWeight]
    have w2 : fiveWeight 2 = 4 / 9 := by norm_num [fiveWeight]
    have w3 : fiveWeight 3 = 1 := by norm_num [fiveWeight]
    have w4 : fiveWeight 4 = 4 / 9 := by norm_num [fiveWeight]
    have v : ((0 : Fin 5).val : ℤ) = 0 ∧ ((1 : Fin 5).val : ℤ) = 1 ∧ ((2 : Fin 5).val : ℤ) = 2
        ∧ ((3 : Fin 5).val : ℤ) = 3 ∧ ((4 : Fin 5).val : ℤ) = 4 := by decide
    rw [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, w0, w1, w2, w3, w4]
    have c1 := c θ
    have c2 := c (2 * θ)
    have m2 : (((0 : ℤ) - 2 : ℤ) : ℂ) * θ * Complex.I = -(((2 * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have m1 : (((1 : ℤ) - 2 : ℤ) : ℂ) * θ * Complex.I = -((θ : ℂ) * Complex.I) := by
      push_cast; ring
    have z : (((2 : ℤ) - 2 : ℤ) : ℂ) * θ * Complex.I = 0 := by push_cast; ring
    have p1 : (((3 : ℤ) - 2 : ℤ) : ℂ) * θ * Complex.I = (θ : ℂ) * Complex.I := by
      push_cast; ring
    have p2 : (((4 : ℤ) - 2 : ℤ) : ℂ) * θ * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [m2, m1, z, p1, p2, Complex.exp_zero]
    generalize Real.cos (2 * θ) = C2 at c2 ⊢
    generalize Real.cos θ = C1 at c1 ⊢
    push_cast at c1 c2 ⊢
    linear_combination (-1 : ℂ) * c1 - (4 / 9 : ℂ) * c2
  rw [val] at all
  set e : ℤ × Fin 5 ≃ ℤ := (Int.divModEquiv 5).symm.trans (Equiv.addRight (-2)) with he
  have ev : ∀ p : ℤ × Fin 5, e p = p.1 * 5 + (p.2.val : ℤ) - 2 := by
    intro p
    simp [he, Int.divModEquiv_symm_apply]
    ring
  refine e.hasSum_iff.1 (all.congr_fun fun p => ?_)
  have hlt := p.2.isLt
  have r1 : (e p + 2) % 5 = (p.2.val : ℤ) := by rw [ev]; omega
  have r2 : (e p + 2) / 5 = p.1 := by rw [ev]; omega
  simp only [Function.comp_apply, rhsMass, r1, r2, hg]
  rw [Complex.ofReal_mul, mul_mul_mul_comm]
  congr 1
  rw [← Complex.exp_add, ev]
  congr 1
  push_cast
  ring

/-- Here even post-processing exists. -/
theorem staircase_example_conv :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν
      ∧ staircase (1 / 16) (1 / 5) ∗ ν = staircase (4 / 9) (2 / 5) := by
  have hq₁ : (4 / 9 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq₂ : (1 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg₁ : (2 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg₂ : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set H : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (rhsMass n) with hH
  have HtoReal : ∀ n, (H n).toReal = rhsMass n := fun n =>
    ENNReal.toReal_ofReal (rhsMass_nonneg n)
  have sumR : Summable rhsMass := by
    refine Complex.summable_ofReal.1 ((hasSum_rhsMass 0).summable.congr fun n => ?_)
    simp
  have Hfin : ∑' n, H n ≠ ⊤ := by
    rw [hH, ← ENNReal.ofReal_tsum_of_nonneg rhsMass_nonneg sumR]
    exact ENNReal.ofReal_ne_top
  obtain ⟨ψ, hψ⟩ := exists_stepOp_solution H Hfin stepOp_rhs_le
  have ψle : ∀ n, ψ n ≤ H n := fun n => by
    rw [← hψ, Pi.add_apply]; exact le_self_add
  have ψtop : ∀ n, ψ n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ψle n)
  have Ttop : ∀ n, stepOp ψ n ≠ ⊤ := fun n => by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := rhsMass n)) ?_
    change stepOp ψ n ≤ H n
    rw [← hψ, Pi.add_apply]; exact le_add_self
  set y : ℤ → ℝ := fun n => (ψ n).toReal with hy
  have ysum : Summable y := by
    refine Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) (fun n => ?_) sumR
    rw [← HtoReal]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (ψle n)
  have eqR : ∀ n, rhsMass n
      = y n + 1 / 16 * (y (n - 3) + y (n - 1) + y (n + 1) + y (n + 3)) := by
    intro n
    rw [← HtoReal, ← hψ, Pi.add_apply, ENNReal.toReal_add (ψtop n) (Ttop n)]
    congr 1
    rw [stepOp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (by simp [ψtop]) (ψtop _),
      ENNReal.toReal_add (by simp [ψtop]) (ψtop _), ENNReal.toReal_add (ψtop _) (ψtop _)]
  have key : ∀ θ : ℝ, HasSum (fun n : ℤ => (y n : ℂ) * Complex.exp (n * θ * Complex.I))
      (((4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ))
        * (pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ))
        / (1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ)) : ℝ) : ℂ) := by
    intro θ
    set f : ℤ → ℂ := fun n => (y n : ℂ) * Complex.exp (n * θ * Complex.I) with hf
    have fs : Summable f := by
      refine Summable.of_norm (ysum.congr fun n => ?_)
      have : ((n : ℂ) * θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hf]
      simp only
      rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg]
      exact ENNReal.toReal_nonneg
    set P := ∑' n, f n with hP
    have sh : ∀ a : ℤ, HasSum (fun n : ℤ => (y (n + a) : ℂ) * Complex.exp (n * θ * Complex.I))
        (Complex.exp (-(a * θ * Complex.I)) * P) := by
      intro a
      have := (((Equiv.addRight a).hasSum_iff).2 fs.hasSum).mul_left
        (Complex.exp (-(a * θ * Complex.I)))
      refine this.congr_fun fun n => ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, hf]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have big := (sh 0).add
      (((((sh (-3)).add (sh (-1))).add (sh 1)).add (sh 3)).mul_left (1 / 16 : ℂ))
    have big' := (hasSum_rhsMass θ).unique (big.congr_fun fun n => by
      rw [eqR n, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]
      push_cast
      ring)
    have c : ∀ x : ℝ, (2 : ℂ) * (Real.cos x : ℂ)
        = Complex.exp (x * Complex.I) + Complex.exp (-(x * Complex.I)) := by
      intro x
      rw [Complex.ofReal_cos, Complex.two_cos, neg_mul]
    have tau : Complex.exp (-(((0 : ℤ) : ℂ) * θ * Complex.I)) * P + 1 / 16 *
        (Complex.exp (-(((-3 : ℤ) : ℂ) * θ * Complex.I)) * P
          + Complex.exp (-(((-1 : ℤ) : ℂ) * θ * Complex.I)) * P
          + Complex.exp (-(((1 : ℤ) : ℂ) * θ * Complex.I)) * P
          + Complex.exp (-(((3 : ℤ) : ℂ) * θ * Complex.I)) * P)
        = ((1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ) : ℝ) : ℂ) * P := by
      have z : -(((0 : ℤ) : ℂ) * θ * Complex.I) = 0 := by simp
      have a : -(((-3 : ℤ) : ℂ) * θ * Complex.I) = ((3 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have b : -(((-1 : ℤ) : ℂ) * θ * Complex.I) = (θ : ℂ) * Complex.I := by push_cast; ring
      have d : -(((1 : ℤ) : ℂ) * θ * Complex.I) = -((θ : ℂ) * Complex.I) := by push_cast; ring
      have e : -(((3 : ℤ) : ℂ) * θ * Complex.I) = -(((3 * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [z, a, b, d, e, Complex.exp_zero]
      have c1 := c θ
      have c3 := c (3 * θ)
      generalize Real.cos (3 * θ) = C3 at c3 ⊢
      generalize Real.cos θ = C1 at c1 ⊢
      push_cast at c1 c3 ⊢
      linear_combination (-(1 / 16) * P) * c1 - (1 / 16 * P) * c3
    rw [tau] at big'
    have pos : (0 : ℝ) < 1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ) := by
      have := Real.neg_one_le_cos (3 * θ)
      have := Real.neg_one_le_cos θ
      linarith
    have nz : ((1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 pos.ne'
    have : P = (((4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ))
        * (pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ))
        / (1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, eq_div_iff nz, mul_comm, ← big']
    rw [← this]
    exact fs.hasSum
  have ytot : HasSum y (243 / 32) := by
    have h0 := key 0
    have v : (4 / 9 + 2 * Real.cos 0 + 2 * (4 / 9) * Real.cos (2 * 0))
        * (pois (1 / 16) (5 * 0) / pois (4 / 9) (5 * 0))
        / (1 + 1 / 8 * (Real.cos (3 * 0) + Real.cos 0)) = 243 / 32 := by
      simp only [mul_zero, Real.cos_zero, pois]
      norm_num
    rw [v] at h0
    refine Complex.hasSum_ofReal.1 (h0.congr_fun fun n => ?_)
    simp
  set c : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (32 / 243 * y n) with hc
  have c0 : ∀ n, 0 ≤ 32 / 243 * y n := fun n =>
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have ctot : ∑' n, c n = 1 := by
    have h1 : HasSum (fun n => 32 / 243 * y n) 1 := by
      have := ytot.mul_left (32 / 243)
      norm_num at this ⊢
      exact this
    rw [hc, ← ENNReal.ofReal_tsum_of_nonneg c0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
  set ν := atoms c (fun n => (n : ℝ) / 5) with hν
  have Pν : IsProbabilityMeasure ν := ⟨by rw [hν, atoms_univ, ctot]⟩
  have P₁ := isProbabilityMeasure_staircase hq₁ hg₁
  have P₂ := isProbabilityMeasure_staircase hq₂ hg₂
  refine ⟨ν, Pν, Measure.ext_of_charFun ?_⟩
  funext w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [charFun_zero, charFun_zero]
    simp only [probReal_univ]
  set θ := w / 5 with hθ
  have w5 : w = 5 * θ := by rw [hθ]; ring
  have cν : charFun ν w = ((32 / 243 *
      ((4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ))
        * (pois (1 / 16) (5 * θ) / pois (4 / 9) (5 * θ))
        / (1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ))) : ℝ) : ℂ) := by
    rw [hν, charFun_atoms _ _ (by rw [ctot]; exact ENNReal.one_ne_top), Complex.ofReal_mul,
      ← ((key θ).mul_left ((32 / 243 : ℝ) : ℂ)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : (w : ℂ) * (((n : ℝ) / 5 : ℝ) : ℂ) * Complex.I = n * θ * Complex.I := by
      rw [w5]; push_cast; ring
    rw [e]
    simp only [hc, ENNReal.toReal_ofReal (c0 n), Complex.ofReal_mul]
    ring
  rw [charFun_conv, charFun_staircase hq₂ hg₂ hw, charFun_staircase hq₁ hg₁ hw, cν,
    ← Complex.ofReal_mul]
  congr 1
  have n1 : num (4 / 9) (2 / 5) w = Real.sin θ
      * (4 / 9 + 2 * Real.cos θ + 2 * (4 / 9) * Real.cos (2 * θ)) := by
    have a : (2 / 5 : ℝ) * w = 2 * θ := by rw [w5]; ring
    have b : (1 - 2 / 5 : ℝ) * w = 3 * θ := by rw [w5]; ring
    have s3 : Real.sin (3 * θ) = Real.sin θ * (2 * Real.cos (2 * θ) + 1) := by
      rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      ring
    unfold num
    rw [a, b, s3, Real.sin_two_mul]
    ring
  have n2 : num (1 / 16) (1 / 5) w = Real.sin θ
      * (1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ)) := by
    have a : (1 / 5 : ℝ) * w = θ := by rw [w5]; ring
    have b : (1 - 1 / 5 : ℝ) * w = 4 * θ := by rw [w5]; ring
    have s4 : Real.sin (4 * θ) = 2 * Real.sin θ * (Real.cos (3 * θ) + Real.cos θ) := by
      rw [show 4 * θ = 3 * θ + θ by ring, Real.sin_add,
        show Real.sin (3 * θ) = Real.sin (2 * θ + θ) by ring_nf,
        show Real.cos (3 * θ) = Real.cos (2 * θ + θ) by ring_nf,
        Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (2 * Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq θ
    unfold num
    rw [a, b, s4]
    ring
  have pos : (0 : ℝ) < 1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ) := by
    have := Real.neg_one_le_cos (3 * θ)
    have := Real.neg_one_le_cos θ
    linarith
  have p1 := (pois_pos hq₁ w).ne'
  have p2 := (pois_pos hq₂ w).ne'
  rw [n1, n2, ← w5]
  have := pos.ne'
  generalize 1 + 1 / 8 * (Real.cos (3 * θ) + Real.cos θ) = D at this ⊢
  field_simp
  ring

/-- **Non-emptiness.** The pair `(log (9/4), log 16)` allows a release. -/
theorem absRelease_example : AbsRelease (Real.log (9 / 4)) (Real.log 16) := by
  have g1 : gammaAbs (Real.log (9 / 4)) = 2 / 5 := by
    have : Real.log (9 / 4) / 2 = Real.log (3 / 2) := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [gammaAbs, this, Real.exp_log (by norm_num)]
    norm_num
  have g2 : gammaAbs (Real.log 16) = 1 / 5 := by
    have : Real.log 16 / 2 = Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [gammaAbs, this, Real.exp_log (by norm_num)]
    norm_num
  have q1 : Real.exp (-Real.log (9 / 4)) = 4 / 9 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have q2 : Real.exp (-Real.log 16) = 1 / 16 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  unfold AbsRelease
  rw [g1, g2, q1, q2]
  obtain ⟨ν, Pν, hν⟩ := staircase_example_conv
  have P₂ := isProbabilityMeasure_staircase (q := 1 / 16) (g := 1 / 5)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine isRelease_of_conv hν ?_
  have : Real.exp (Real.log 16) = (1 / 16 : ℝ)⁻¹ := by
    rw [Real.exp_log (by norm_num)]; norm_num
  rw [this]
  exact staircase_shiftBound (by norm_num) (by norm_num)

lemma log_example_order : 0 < Real.log (9 / 4) ∧ Real.log (9 / 4) < Real.log 16 :=
  ⟨Real.log_pos (by norm_num), Real.log_lt_log (by norm_num) (by norm_num)⟩

/-! ## Corollary B: the optimal additive noise -/

/-- A loss function: continuous, strictly increasing and unbounded on `[0,∞)`, nonnegative, and
`∑ qᵏ L (k+1)` converges for every `q ∈ (0,1)`. -/
structure IsLoss (L : ℝ → ℝ) : Prop where
  cont : ContinuousOn L (Ici 0)
  mono : StrictMonoOn L (Ici 0)
  nonneg : ∀ x, 0 ≤ x → 0 ≤ L x
  unbounded : Tendsto L atTop atTop
  summable : ∀ q ∈ Ioo (0 : ℝ) 1, Summable fun k : ℕ => q ^ k * L (k + 1)

/-- The expected loss `E L(|V|)` of a noise `V ∼ μ`. -/
def cost (L : ℝ → ℝ) (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (L |x|) ∂μ

/-- The worst case expected loss `sup_u E L(|Y - u|)` of a mechanism. -/
def worstCost (L : ℝ → ℝ) (P : ℝ → Measure ℝ) : ℝ≥0∞ :=
  ⨆ u, ∫⁻ y, ENNReal.ofReal (L |y - u|) ∂P u

lemma worstCost_additive {L : ℝ → ℝ} (hL : IsLoss L) (μ : Measure ℝ) :
    worstCost L (additive μ) = cost L μ := by
  have e : ∀ u, ∫⁻ y, ENNReal.ofReal (L |y - u|) ∂additive μ u = cost L μ := by
    intro u
    have cont : Continuous fun y : ℝ => L |y - u| :=
      hL.cont.comp_continuous (by fun_prop) fun y => mem_Ici.2 (abs_nonneg _)
    rw [additive, lintegral_map (cont.measurable.ennreal_ofReal) (measurable_const_add u)]
    simp [cost]
  unfold worstCost
  simp only [e, ciSup_const]

/-- `∑ (1-q) qᵏ L(x+k)`, with `x` clamped to `[0,1]`. -/
def lossW (L : ℝ → ℝ) (q x : ℝ) : ℝ := (1 - q) * ∑' k : ℕ, q ^ k * L (max 0 (min x 1) + k)

lemma clamp_mem (x : ℝ) : max 0 (min x 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min x 1) = x := by
  rw [min_eq_left hx.2, max_eq_right hx.1]

lemma loss_le {L : ℝ → ℝ} (hL : IsLoss L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    L (x + k) ≤ L (k + 1) := by
  have h0 : (0 : ℝ) ≤ x + k := add_nonneg hx.1 (Nat.cast_nonneg _)
  refine hL.mono.monotoneOn h0 (h0.trans ?_) ?_ <;> linarith [hx.2]

lemma summable_loss {L : ℝ → ℝ} (hL : IsLoss L) {q x : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : Summable fun k : ℕ => q ^ k * L (x + k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hL.summable q hq)
  · exact mul_nonneg (pow_nonneg hq.1.le _)
      (hL.nonneg _ (add_nonneg hx.1 (Nat.cast_nonneg _)))
  · exact mul_le_mul_of_nonneg_left (loss_le hL hx k) (pow_nonneg hq.1.le _)

lemma continuous_lossW {L : ℝ → ℝ} (hL : IsLoss L) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Continuous (lossW L q) := by
  refine continuous_const.mul
    (continuous_tsum (u := fun k : ℕ => q ^ k * L (k + 1)) (fun k => ?_)
      (hL.summable q hq) fun k x => ?_)
  · refine continuous_const.mul (hL.cont.comp_continuous (by fun_prop) fun x => ?_)
    exact add_nonneg (clamp_mem x).1 (Nat.cast_nonneg _)
  · have h0 : 0 ≤ L (max 0 (min x 1) + k) :=
      hL.nonneg _ (add_nonneg (clamp_mem x).1 (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq.1.le _) h0)]
    exact mul_le_mul_of_nonneg_left (loss_le hL (clamp_mem x) k) (pow_nonneg hq.1.le _)

lemma strictMonoOn_lossW {L : ℝ → ℝ} (hL : IsLoss L) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (lossW L q) (Icc 0 1) := by
  intro a ha b hb hab
  have lt : ∀ k : ℕ, L (a + k) < L (b + k) := fun k =>
    hL.mono (add_nonneg ha.1 (Nat.cast_nonneg _)) (add_nonneg hb.1 (Nat.cast_nonneg _))
      (by linarith)
  unfold lossW
  rw [clamp_eq ha, clamp_eq hb]
  refine mul_lt_mul_of_pos_left ?_ (by linarith [hq.2])
  refine Summable.tsum_lt_tsum (i := 0)
    (fun k => mul_le_mul_of_nonneg_left (lt k).le (pow_nonneg hq.1.le _)) ?_
    (summable_loss hL hq ha) (summable_loss hL hq hb)
  exact mul_lt_mul_of_pos_left (lt 0) (pow_pos hq.1 _)

lemma lossW_nonneg {L : ℝ → ℝ} (hL : IsLoss L) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    0 ≤ lossW L q x :=
  mul_nonneg (by linarith [hq.2]) (tsum_nonneg fun k => mul_nonneg (pow_nonneg hq.1.le _)
    (hL.nonneg _ (add_nonneg (clamp_mem x).1 (Nat.cast_nonneg _))))

/-- The threshold equation `N c = W c * D c`. -/
def IsThreshold (L : ℝ → ℝ) (q c : ℝ) : Prop :=
  c ∈ Ioo (0 : ℝ) 1 ∧ (∫ x in (0 : ℝ)..c, lossW L q x) + q * (∫ x in c..(1 : ℝ), lossW L q x)
    = lossW L q c * (c + q * (1 - c))

lemma exists_threshold {L : ℝ → ℝ} (hL : IsLoss L) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ c, IsThreshold L q c := by
  set W := lossW L q with hW
  have Wc : Continuous W := continuous_lossW hL hq
  have Wm : StrictMonoOn W (Icc 0 1) := strictMonoOn_lossW hL hq
  have ii : ∀ a b : ℝ, IntervalIntegrable W volume a b := fun a b => Wc.intervalIntegrable a b
  set N : ℝ → ℝ := fun g => (∫ x in (0 : ℝ)..g, W x) + q * (∫ x in g..(1 : ℝ), W x) with hN
  set D : ℝ → ℝ := fun g => g + q * (1 - g) with hD
  have Dpos : ∀ g ∈ Icc (0 : ℝ) 1, 0 < D g := fun g hg => den_pos hq hg
  have Ncont : Continuous N := by
    refine (intervalIntegral.continuous_primitive ii 0).add (continuous_const.mul ?_)
    have e : (fun g => ∫ x in g..(1 : ℝ), W x) = fun g => -∫ x in (1 : ℝ)..g, W x := by
      funext g; rw [intervalIntegral.integral_symm]
    rw [e]
    exact (intervalIntegral.continuous_primitive ii 1).neg
  have Phic : ContinuousOn (fun g => N g / D g) (Icc 0 1) :=
    Ncont.continuousOn.div (by fun_prop) fun g hg => (Dpos g hg).ne'
  obtain ⟨g0, hg0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) Phic
  set m := N g0 / D g0 with hm
  have N0 : N g0 = m * D g0 := by rw [hm, div_mul_cancel₀ _ (Dpos g0 hg0).ne']
  have low : ∀ g ∈ Icc (0 : ℝ) 1, m * D g ≤ N g := by
    intro g hg
    exact (le_div_iff₀ (Dpos g hg)).1 (isMinOn_iff.1 hmin g hg)
  -- `N` as an integral against the weight
  have split : ∀ k g : ℝ, N g - k * D g
      = (∫ x in (0 : ℝ)..g, (W x - k)) + q * (∫ x in g..(1 : ℝ), (W x - k)) := by
    intro k g
    rw [intervalIntegral.integral_sub (ii _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (ii _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, hN, hD]
    ring
  have pos : ∀ (f : ℝ → ℝ), Continuous f → ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, 0 ≤ f x) →
      0 ≤ ∫ x in a..b, f x := by
    intro f hf a b hab h
    rcases hab.eq_or_lt with rfl | hab'
    · simp
    refine intervalIntegral.integral_nonneg hab fun x hx => ?_
    have hc : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
    have : Icc a b ⊆ {x | 0 ≤ f x} := by
      rw [← closure_Ioo hab'.ne]
      exact hc.closure_subset_iff.2 h
    exact this hx
  have gt0 : W 0 < m := by
    have s := split (W 0) g0
    have i1 : 0 ≤ ∫ x in (0 : ℝ)..g0, (W x - W 0) := by
      refine pos _ (Wc.sub continuous_const) _ _ hg0.1 fun x hx => sub_nonneg.2 ?_
      exact (Wm (left_mem_Icc.2 zero_le_one) ⟨hx.1.le, hx.2.le.trans hg0.2⟩ hx.1).le
    have i2 : 0 ≤ ∫ x in g0..(1 : ℝ), (W x - W 0) := by
      refine pos _ (Wc.sub continuous_const) _ _ hg0.2 fun x hx => sub_nonneg.2 ?_
      have x0 : 0 < x := lt_of_le_of_lt hg0.1 hx.1
      exact (Wm (left_mem_Icc.2 zero_le_one) ⟨x0.le, hx.2.le⟩ x0).le
    have strict : 0 < N g0 - W 0 * D g0 := by
      rw [s]
      have p : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ x in a..b, (W x - W 0) := by
        intro a b ha hab hb
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Wc.sub continuous_const).intervalIntegrable _ _) (fun x hx => sub_pos.2 ?_) hab
        have x0 : 0 < x := lt_of_le_of_lt ha hx.1
        exact Wm (left_mem_Icc.2 zero_le_one) ⟨x0.le, hx.2.le.trans hb⟩ x0
      rcases hg0.1.eq_or_lt with h | h
      · exact add_pos_of_nonneg_of_pos i1
          (mul_pos hq.1 (p g0 1 hg0.1 (by rw [← h]; exact one_pos) le_rfl))
      · exact add_pos_of_pos_of_nonneg (p 0 g0 le_rfl h hg0.2) (mul_nonneg hq.1.le i2)
    rw [N0, ← sub_mul] at strict
    exact sub_pos.1 (pos_of_mul_pos_left strict (Dpos g0 hg0).le)
  have lt1 : m < W 1 := by
    have s := split (W 1) g0
    have flip : ∀ a b : ℝ, (∫ x in a..b, (W 1 - W x)) = -∫ x in a..b, (W x - W 1) := by
      intro a b
      rw [← intervalIntegral.integral_neg]
      simp
    have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have i1 : 0 ≤ ∫ x in (0 : ℝ)..g0, (W 1 - W x) := by
      refine pos _ (continuous_const.sub Wc) _ _ hg0.1 fun x hx => sub_nonneg.2 ?_
      have x1 : x < 1 := lt_of_lt_of_le hx.2 hg0.2
      exact (Wm ⟨hx.1.le, x1.le⟩ h1m x1).le
    have i2 : 0 ≤ ∫ x in g0..(1 : ℝ), (W 1 - W x) := by
      refine pos _ (continuous_const.sub Wc) _ _ hg0.2 fun x hx => sub_nonneg.2 ?_
      exact (Wm ⟨hg0.1.trans hx.1.le, hx.2.le⟩ h1m hx.2).le
    have strict : 0 < W 1 * D g0 - N g0 := by
      have e : W 1 * D g0 - N g0
          = (∫ x in (0 : ℝ)..g0, (W 1 - W x)) + q * (∫ x in g0..(1 : ℝ), (W 1 - W x)) := by
        rw [flip, flip]; linear_combination -s
      rw [e]
      have p : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ x in a..b, (W 1 - W x) := by
        intro a b ha hab hb
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          ((continuous_const.sub Wc).intervalIntegrable _ _) (fun x hx => sub_pos.2 ?_) hab
        have x1 : x < 1 := lt_of_lt_of_le hx.2 hb
        exact Wm ⟨ha.trans hx.1.le, x1.le⟩ h1m x1
      rcases hg0.2.eq_or_lt with h | h
      · exact add_pos_of_pos_of_nonneg
          (p 0 g0 le_rfl (by rw [h]; exact one_pos) hg0.2) (mul_nonneg hq.1.le i2)
      · exact add_pos_of_nonneg_of_pos i1 (mul_pos hq.1 (p g0 1 hg0.1 h le_rfl))
    rw [N0, ← sub_mul] at strict
    exact sub_pos.1 (pos_of_mul_pos_left strict (Dpos g0 hg0).le)
  obtain ⟨c, hc, hWc⟩ := intermediate_value_Ioo zero_le_one Wc.continuousOn ⟨gt0, lt1⟩
  have cI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have diff : N c - m * D c = (1 - q) * ∫ x in g0..c, (W x - m) := by
    have e0 : N g0 - m * D g0 = 0 := by rw [N0, sub_self]
    have a1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := g0) (c := c)
      (f := fun x => W x - m) (μ := volume)
      ((Wc.sub continuous_const).intervalIntegrable _ _)
      ((Wc.sub continuous_const).intervalIntegrable _ _)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (a := g0) (b := c) (c := 1)
      (f := fun x => W x - m) (μ := volume)
      ((Wc.sub continuous_const).intervalIntegrable _ _)
      ((Wc.sub continuous_const).intervalIntegrable _ _)
    have s0 := split m g0
    have sc := split m c
    rw [e0] at s0
    rw [sc]
    linear_combination -s0 - a1 + q * a2
  have le0 : ∫ x in g0..c, (W x - m) ≤ 0 := by
    rcases le_total g0 c with h | h
    · have : 0 ≤ ∫ x in g0..c, (m - W x) := by
        refine pos _ (continuous_const.sub Wc) _ _ h fun x hx => sub_nonneg.2 ?_
        change W x ≤ m
        rw [← hWc]
        exact (Wm ⟨hg0.1.trans hx.1.le, hx.2.le.trans cI.2⟩ cI hx.2).le
      have e : (∫ x in g0..c, (m - W x)) = -∫ x in g0..c, (W x - m) := by
        rw [← intervalIntegral.integral_neg]; simp
      linarith
    · have : 0 ≤ ∫ x in c..g0, (W x - m) := by
        refine pos _ (Wc.sub continuous_const) _ _ h fun x hx => sub_nonneg.2 ?_
        change m ≤ W x
        rw [← hWc]
        exact (Wm cI ⟨cI.1.trans hx.1.le, hx.2.le.trans hg0.2⟩ hx.1).le
      rw [intervalIntegral.integral_symm]
      linarith
  refine ⟨c, hc, ?_⟩
  have : N c - m * D c ≤ 0 := by
    rw [diff]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hq.2]) le0
  have := low c cI
  change N c = W c * D c
  rw [hWc]
  linarith

/-- The likelihood ratio step: among sequences with `q aₖ ≤ aₖ₊₁` and a given sum, the geometric
one has the smallest expected loss, and it is the only one. -/
lemma geometric_optimal {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {l a : ℕ → ℝ} (hl : StrictMono l)
    (hlt : Tendsto l atTop atTop) (hlq : Summable fun k => q ^ k * l k)
    (ha : Summable a) (hla : Summable fun k => l k * a k)
    (hr : ∀ k, q * a k ≤ a (k + 1)) :
    ((1 - q) * ∑' k, q ^ k * l k) * ∑' k, a k ≤ ∑' k, l k * a k
      ∧ (∑' k, l k * a k ≤ ((1 - q) * ∑' k, q ^ k * l k) * ∑' k, a k →
        ∀ k, a k = (1 - q) * q ^ k * ∑' j, a j) := by
  set W := (1 - q) * ∑' k, q ^ k * l k with hW
  set S := ∑' k, a k with hS
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set r : ℕ → ℝ := fun k => a k / q ^ k with hrd
  have qk : ∀ k : ℕ, 0 < q ^ k := fun k => pow_pos hq.1 k
  have rm : Monotone r := by
    refine monotone_nat_of_le_succ fun k => ?_
    simp only [hrd]
    rw [div_le_div_iff₀ (qk k) (qk (k + 1)), pow_succ]
    have := mul_le_mul_of_nonneg_left (hr k) (qk k).le
    linarith
  have ar : ∀ k, a k = r k * q ^ k := fun k => by
    simp only [hrd]; rw [div_mul_cancel₀ _ (qk k).ne']
  have ex : ∃ k, W ≤ l k := (hlt.eventually_ge_atTop W).exists
  set k0 := Nat.find ex with hk0
  have big : ∀ k, k0 ≤ k → W ≤ l k := fun k h => (Nat.find_spec ex).trans (hl.monotone h)
  have small : ∀ k, k < k0 → l k < W := fun k h => not_le.1 (Nat.find_min ex h)
  set t : ℕ → ℝ := fun k => (l k - W) * (a k - q ^ k * r k0) with ht
  have t0 : ∀ k, 0 ≤ t k := by
    intro k
    have e : t k = q ^ k * ((l k - W) * (r k - r k0)) := by
      simp only [ht]; rw [ar k]; ring
    rw [e]
    refine mul_nonneg (qk k).le ?_
    rcases lt_or_ge k k0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [small k h]) (sub_nonpos.2 (rm h.le))
    · exact mul_nonneg (sub_nonneg.2 (big k h)) (sub_nonneg.2 (rm h))
  have hg : Summable fun k => q ^ k := summable_geometric_of_lt_one hq.1.le hq.2
  have gs : ∑' k, q ^ k = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq.1.le hq.2
  have tsum_t : HasSum t ((∑' k, l k * a k) - W * S) := by
    have h1 := hla.hasSum
    have h2 := ha.hasSum.mul_left W
    have h3 := hlq.hasSum.mul_left (r k0)
    have h4 := hg.hasSum.mul_left (W * r k0)
    have := (h1.sub h2).sub (h3.sub h4)
    have z : r k0 * ∑' k, q ^ k * l k - W * r k0 * ∑' k, q ^ k = 0 := by
      rw [gs, hW]; field_simp; ring
    rw [z, sub_zero] at this
    refine this.congr_fun fun k => ?_
    simp only [ht]; ring
  have nonneg : 0 ≤ (∑' k, l k * a k) - W * S := tsum_t.tsum_eq ▸ tsum_nonneg t0
  refine ⟨by linarith, fun h k => ?_⟩
  have zero : ∀ k, t k = 0 := by
    have : (∑' k, l k * a k) - W * S = 0 := by linarith
    rw [this] at tsum_t
    have := (hasSum_zero_iff_of_nonneg t0).1 tsum_t
    exact fun k => congrFun this k
  have req : ∀ k, r k = r k0 := by
    intro k
    rcases eq_or_ne k k0 with h' | h'
    · rw [h']
    have ne : l k ≠ W ∨ l k0 ≠ W := by
      by_contra c
      push Not at c
      exact h' (hl.injective (c.1.trans c.2.symm))
    rcases eq_or_ne (l k) W with hk | hk
    · -- then `k0 = k`, contradiction
      have h1 : k0 ≤ k := Nat.find_min' ex hk.ge
      have h2 : l k0 ≤ l k := hl.monotone h1
      have h3 : W ≤ l k0 := big k0 le_rfl
      have : l k0 = W := le_antisymm (hk ▸ h2) h3
      exact absurd this (ne.resolve_left fun c => c hk)
    · have := zero k
      simp only [ht] at this
      rcases mul_eq_zero.1 this with c | c
      · exact absurd (sub_eq_zero.1 c) hk
      · simp only [hrd]
        rw [sub_eq_zero.1 c, mul_comm, mul_div_assoc, div_self (qk k).ne', mul_one]
  have ak : ∀ k, a k = r k0 * q ^ k := fun k => by rw [ar k, req k]
  have Se : S = r k0 * (1 - q)⁻¹ := by
    rw [hS, tsum_congr ak, tsum_mul_left, gs]
  rw [ak k, Se]
  field_simp

/-! ### Folding at the origin -/

lemma lintegral_radial (v : ℝ → ℝ≥0∞) (hv : Measurable v) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G |x| * v x = ∫⁻ r in Ioi 0, G r * (v r + v (-r)) := by
  have hm : Measurable fun x => G |x| * v x := (hG.comp continuous_abs.measurable).mul hv
  have neg : ∫⁻ x in Iic (0 : ℝ), G |x| * v x = ∫⁻ r in Ioi 0, G r * v (-r) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have := hmp.setLIntegral_comp_preimage (s := Iic 0) measurableSet_Iic hm
    have e : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [e] at this
    rw [← this, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [abs_neg, abs_of_pos (mem_Ioi.1 hr)]
  have pos : ∫⁻ x in Ioi (0 : ℝ), G |x| * v x = ∫⁻ r in Ioi 0, G r * v r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [abs_of_pos (mem_Ioi.1 hr)]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, neg, pos,
    ← lintegral_add_left (f := fun r => G r * v r) (hG.mul hv)]
  exact lintegral_congr fun r => (mul_add _ _ _).symm

lemma lintegral_Ioi_eq_tsum (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ r in Ioi 0, F r = ∫⁻ x in Ioc 0 1, ∑' k : ℕ, F (x + k) := by
  have U : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (k : ℝ) (k + 1) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hr
      have h1 : 0 < ⌈r⌉₊ := Nat.ceil_pos.2 hr
      have c : ((⌈r⌉₊ - 1 : ℕ) : ℝ) = (⌈r⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      refine ⟨⌈r⌉₊ - 1, ?_, ?_⟩
      · rw [c]; linarith [Nat.ceil_lt_add_one hr.le]
      · rw [c]; linarith [Nat.le_ceil r]
    · rintro ⟨k, h, -⟩
      exact lt_of_le_of_lt (Nat.cast_nonneg k) h
  have dis : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc (k : ℝ) (k + 1)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hj.2, hi.1]
  have piece : ∀ k : ℕ, ∫⁻ r in Ioc (k : ℝ) (k + 1), F r = ∫⁻ x in Ioc 0 1, F (x + k) := by
    intro k
    have hmp : MeasurePreserving (fun x : ℝ => x + k) volume volume :=
      measurePreserving_add_right volume _
    have := hmp.setLIntegral_comp_preimage (s := Ioc (k : ℝ) (k + 1)) measurableSet_Ioc hF
    have e : (fun x : ℝ => x + k) ⁻¹' Ioc (k : ℝ) (k + 1) = Ioc 0 1 := by
      ext x
      simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e] at this
    exact this.symm
  rw [U, lintegral_iUnion (fun k => measurableSet_Ioc) dis, tsum_congr piece]
  exact (lintegral_tsum fun k => (hF.comp (measurable_add_const _)).aemeasurable).symm

/-- The density folded at the origin and cut into unit pieces. -/
def piece (v : ℝ → ℝ≥0∞) (k : ℕ) (x : ℝ) : ℝ≥0∞ := v (x + k) + v (-(x + k))

lemma measurable_piece {v : ℝ → ℝ≥0∞} (hv : Measurable v) (k : ℕ) : Measurable (piece v k) := by
  unfold piece; fun_prop

lemma lintegral_fold (v : ℝ → ℝ≥0∞) (hv : Measurable v) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G |x| ∂(volume.withDensity v)
      = ∫⁻ x in Ioc 0 1, ∑' k : ℕ, G (x + k) * piece v k x := by
  have hF : Measurable fun r => G r * (v r + v (-r)) := by fun_prop
  have hGa : Measurable fun x : ℝ => G |x| := hG.comp continuous_abs.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hv hGa]
  have e : ∫⁻ x, (v * fun x => G |x|) x = ∫⁻ x, G |x| * v x :=
    lintegral_congr fun x => mul_comm _ _
  rw [e, lintegral_radial v hv G hG, lintegral_Ioi_eq_tsum _ hF]
  rfl

/-! ### Consequences of privacy -/

lemma absolutelyContinuous_of_shiftBound {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : ShiftBound C id μ) : μ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have b : ∀ s ∈ Icc (0 : ℝ) 1, μ A ≤ C * ∫⁻ x, A.indicator 1 (s + x) ∂μ := by
    intro s hs
    have hA' : MeasurableSet ((s + ·) ⁻¹' A) := measurable_const_add s hA
    have := h (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2) _ hA'
    have e : (id (-s) + ·) ⁻¹' ((s + ·) ⁻¹' A) = A := by
      ext x; simp
    rw [e] at this
    have e2 : ∫⁻ x, A.indicator 1 (s + x) ∂μ = μ ((s + ·) ⁻¹' A) := by
      rw [← lintegral_indicator_one hA']; rfl
    rwa [e2]
  have hm : Measurable fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) :=
    (measurable_one.indicator hA).comp (measurable_fst.add measurable_snd)
  have le0 : μ A ≤ 0 := by
    have vol : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
    calc μ A = ∫⁻ _ in Icc (0 : ℝ) 1, μ A := by rw [setLIntegral_const, vol, mul_one]
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, C * ∫⁻ x, A.indicator 1 (s + x) ∂μ :=
          setLIntegral_mono' measurableSet_Icc b
      _ = C * ∫⁻ x, ∫⁻ s in Icc (0 : ℝ) 1, A.indicator 1 (s + x) ∂volume ∂μ := by
          rw [lintegral_const_mul' C _ hC, lintegral_lintegral_swap hm.aemeasurable]
      _ ≤ C * ∫⁻ _, (0 : ℝ≥0∞) ∂μ := by
          refine mul_le_mul_right (lintegral_mono fun x => ?_) C
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_add_right_eq_self (fun s => A.indicator (1 : ℝ → ℝ≥0∞) s),
            lintegral_indicator_one hA, h0]
      _ = 0 := by simp
  exact le_antisymm le0 zero_le

lemma density_shift {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ShiftBound C id (volume.withDensity v)) {s : ℝ} (hs : |s| ≤ 1) :
    ∀ᵐ x, v (x - s) ≤ C * v x := by
  have hv' : Measurable fun x => v (x - s) := hv.comp (measurable_id.sub_const s)
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun x => C * v x) hv'
    fun A hA _ => ?_
  have hA' : MeasurableSet ((s + ·) ⁻¹' A) := measurable_const_add s hA
  have := h s hs A hA
  change volume.withDensity v ((s + ·) ⁻¹' A) ≤ _ at this
  rw [withDensity_apply _ hA', withDensity_apply _ hA] at this
  have hmp : MeasurePreserving (fun x : ℝ => s + x) volume volume :=
    measurePreserving_add_left volume s
  have e := hmp.setLIntegral_comp_preimage hA hv'
  simp only [add_sub_cancel_left] at e
  rw [lintegral_const_mul' C _ hC, ← e]
  exact this

lemma density_pairs {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ShiftBound C id (volume.withDensity v)) :
    ∀ᵐ x, ∀ᵐ x', |x - x'| ≤ 1 → v x' ≤ C * v x := by
  have meas : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ 1 → v (p.2 - p.1) ≤ C * v p.2} := by
    have e : {p : ℝ × ℝ | |p.1| ≤ 1 → v (p.2 - p.1) ≤ C * v p.2}
        = {p | |p.1| ≤ 1}ᶜ ∪ {p | v (p.2 - p.1) ≤ C * v p.2} := by
      ext p; simp [imp_iff_not_or]
    rw [e]
    refine (measurableSet_le (by fun_prop) measurable_const).compl.union
      (measurableSet_le ?_ ?_)
    · exact hv.comp (measurable_snd.sub measurable_fst)
    · exact (hv.comp measurable_snd).const_mul C
  have a : ∀ᵐ s : ℝ, ∀ᵐ x : ℝ, |s| ≤ 1 → v (x - s) ≤ C * v x := by
    refine ae_of_all _ fun s => ?_
    by_cases hs : |s| ≤ 1
    · filter_upwards [density_shift hv hC h hs] with x hx _ using hx
    · exact ae_of_all _ fun x hx => absurd hx hs
  have b := (Measure.ae_ae_comm (p := fun s x => |s| ≤ 1 → v (x - s) ≤ C * v x) meas).1 a
  filter_upwards [b] with x hx
  have hmp : MeasurePreserving (fun x' : ℝ => x - x') volume volume :=
    Measure.measurePreserving_sub_left volume x
  filter_upwards [hmp.quasiMeasurePreserving.ae hx] with x' hx' hd
  have := hx' hd
  rwa [sub_sub_cancel] at this

lemma qmp_add (k : ℝ) : Measure.QuasiMeasurePreserving (fun x : ℝ => x + k) volume volume :=
  (measurePreserving_add_right volume k).quasiMeasurePreserving

lemma qmp_neg_add (k : ℝ) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => -(x + k)) volume volume :=
  ((Measure.measurePreserving_neg volume).comp
    (measurePreserving_add_right volume k)).quasiMeasurePreserving

lemma piece_step {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ShiftBound C id (volume.withDensity v)) :
    ∀ᵐ x, ∀ k : ℕ, piece v k x ≤ C * piece v (k + 1) x := by
  refine ae_all_iff.2 fun k => ?_
  have h1 := (qmp_add ((k : ℝ) + 1)).ae
    (density_shift hv hC h (s := 1) (by rw [abs_one]))
  have h2 := (qmp_neg_add ((k : ℝ) + 1)).ae
    (density_shift hv hC h (s := -1) (by rw [abs_neg, abs_one]))
  filter_upwards [h1, h2] with x a b
  have e1 : x + ((k : ℝ) + 1) - 1 = x + k := by ring
  have e2 : -(x + ((k : ℝ) + 1)) - -1 = -(x + k) := by ring
  rw [e1] at a
  rw [e2] at b
  unfold piece
  push_cast
  rw [mul_add]
  exact add_le_add a b

lemma piece_pairs {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ShiftBound C id (volume.withDensity v)) :
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ᵐ x' ∂volume.restrict (Ioc (0 : ℝ) 1),
      (∑' k, piece v k x') ≤ C * ∑' k, piece v k x := by
  have base := density_pairs hv hC h
  have pull : ∀ φ : ℝ → ℝ, Measure.QuasiMeasurePreserving φ volume volume →
      (∀ x x', |φ x - φ x'| = |x - x'|) →
      ∀ᵐ x, ∀ᵐ x', |x - x'| ≤ 1 → v (φ x') ≤ C * v (φ x) := by
    intro φ hφ hd
    filter_upwards [hφ.ae base] with x hx
    filter_upwards [hφ.ae hx] with x' hx' hxx
    exact hx' (by rwa [hd])
  have p : ∀ k : ℕ, ∀ᵐ x, ∀ᵐ x', |x - x'| ≤ 1 → piece v k x' ≤ C * piece v k x := by
    intro k
    have a := pull _ (qmp_add k) fun x x' => by rw [add_sub_add_right_eq_sub]
    have b := pull _ (qmp_neg_add k) fun x x' => by
      rw [neg_sub_neg, add_sub_add_right_eq_sub, abs_sub_comm]
    filter_upwards [a, b] with x ha hb
    filter_upwards [ha, hb] with x' ha' hb' hd
    unfold piece
    rw [mul_add]
    exact add_le_add (ha' hd) (hb' hd)
  have all := ae_all_iff.2 p
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [all] with x hx hxm
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [ae_all_iff.2 hx] with x' hx' hxm'
  have hd : |x - x'| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hxm.1, hxm.2, hxm'.1, hxm'.2]
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => hx' k hd

/-! ### The optimality argument -/

/-- The folded density of the staircase noise. -/
def stairPiece (q c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 - q) * q ^ k / (c + q * (1 - c)) * (if x ≤ c then 1 else q)

lemma stairPiece_nonneg {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (k : ℕ) (x : ℝ) :
    0 ≤ stairPiece q c k x := by
  have h1 := (den_pos hq hc).le
  have h2 : 0 ≤ 1 - q := by linarith [hq.2]
  have h3 : 0 ≤ (if x ≤ c then 1 else q) := by split <;> [exact zero_le_one; exact hq.1.le]
  exact mul_nonneg (div_nonneg (mul_nonneg h2 (pow_nonneg hq.1.le k)) h1) h3

def stairDensity (q c : ℝ) : ℝ → ℝ≥0∞ := (∫⁻ v, weight q c v)⁻¹ • weight q c

lemma measurable_stairDensity (q c : ℝ) : Measurable (stairDensity q c) :=
  (measurable_weight q c).const_smul _

lemma staircase_eq_withDensity (q c : ℝ) : staircase q c = volume.withDensity (stairDensity q c) := by
  rw [staircase, stairDensity, withDensity_smul _ (measurable_weight q c)]

lemma piece_stair {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    piece (stairDensity q c) k x = ENNReal.ofReal (stairPiece q c k x) := by
  have cI := Ioo_subset_Icc_self hc
  have x0 : 0 < x + k := add_pos_of_pos_of_nonneg hx.1 (Nat.cast_nonneg _)
  have l : level c (x + k) = if x ≤ c then (k : ℤ) else (k : ℤ) + 1 := by
    unfold level
    rw [abs_of_pos x0]
    split_ifs with h
    · rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith [hx.1, hc.2]
    · rw [Int.ceil_eq_iff]
      push_cast
      push Not at h
      constructor <;> linarith [hx.2, hc.1]
  have ln : level c (-(x + k)) = level c (x + k) := by unfold level; rw [abs_neg]
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have D := den_pos hq cI
  have Z := mass_pos hq cI
  have w : weight q c (x + k) = ENNReal.ofReal (q ^ k * (if x ≤ c then 1 else q)) := by
    unfold weight
    rw [l]
    split_ifs
    · rw [zpow_natCast, mul_one]
    · rw [← Nat.cast_add_one, zpow_natCast, pow_succ]
  have w' : weight q c (-(x + k)) = weight q c (x + k) := by unfold weight; rw [ln]
  have w0 : 0 ≤ q ^ k * (if x ≤ c then 1 else q) := by
    refine mul_nonneg (pow_nonneg hq.1.le _) ?_
    split <;> [exact zero_le_one; exact hq.1.le]
  unfold piece stairDensity
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, w', w, lintegral_weight hq cI,
    ← ENNReal.ofReal_inv_of_pos Z, ← ENNReal.ofReal_mul (inv_nonneg.2 Z.le),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 Z.le) w0) (mul_nonneg (inv_nonneg.2 Z.le) w0)]
  congr 1
  unfold stairPiece
  have e : c + q / (1 - q) = (c + q * (1 - c)) / (1 - q) := by
    field_simp; ring
  rw [e]
  have := D.ne'
  have := h1q.ne'
  field_simp
  ring

/-- Integrals over `(0,1]` against the two levels of the staircase. -/
lemma setIntegral_two_levels {F : ℝ → ℝ} (hF : Continuous F) {q c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ x in Ioc (0 : ℝ) 1, F x * (if x ≤ c then 1 else q)
      = (∫ x in (0 : ℝ)..c, F x) + q * ∫ x in c..(1 : ℝ), F x := by
  rw [← Ioc_union_Ioc_eq_Ioc hc.1 hc.2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc, intervalIntegral.integral_of_le hc.1, intervalIntegral.integral_of_le hc.2,
    ← integral_const_mul]
  · congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp only [ite_eq_left hx.2, mul_one]
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp only [ite_eq_right (not_le.2 hx.1), mul_comm]
  · refine (hF.integrableOn_Ioc (a := 0) (b := c)).congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only [ite_eq_left hx.2, mul_one]
  · refine ((hF.mul (continuous_const (y := q))).integrableOn_Ioc (a := c) (b := 1)).congr_fun
      (fun x hx => ?_) measurableSet_Ioc
    simp only [ite_eq_right (not_le.2 hx.1)]
    rfl

lemma integrable_two_levels {F : ℝ → ℝ} (hF : Continuous F) (q c : ℝ) :
    Integrable (fun x => F x * (if x ≤ c then 1 else q)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have e : (fun x => F x * (if x ≤ c then 1 else q))
      = fun x => (Iic c).indicator F x + (Iic c)ᶜ.indicator (fun y => F y * q) x := by
    funext x
    by_cases h : x ≤ c
    · rw [ite_eq_left h, indicator_of_mem (show x ∈ Iic c from h),
        indicator_of_notMem (by simpa using h), mul_one, add_zero]
    · rw [ite_eq_right h, indicator_of_notMem (show x ∉ Iic c from h),
        indicator_of_mem (by simpa using h), zero_add]
  rw [e]
  exact (hF.integrableOn_Ioc.indicator measurableSet_Iic).add
    ((hF.mul (continuous_const (y := q))).integrableOn_Ioc.indicator measurableSet_Iic.compl)

/-- The loss of the folded density, piece by piece. -/
def lossSum (L : ℝ → ℝ) (f : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (L |x + k|) * f k x

lemma measurable_lossAbs {L : ℝ → ℝ} (hL : IsLoss L) :
    Measurable fun r : ℝ => ENNReal.ofReal (L |r|) :=
  (hL.cont.comp_continuous continuous_abs fun _ => mem_Ici.2 (abs_nonneg _)).measurable.ennreal_ofReal

lemma cost_fold {L : ℝ → ℝ} (hL : IsLoss L) {v : ℝ → ℝ≥0∞} (hv : Measurable v) :
    cost L (volume.withDensity v) = ∫⁻ x in Ioc 0 1, lossSum L (piece v) x := by
  have := lintegral_fold v hv _ (measurable_lossAbs hL)
  simp only [abs_abs] at this
  exact this

lemma mass_fold {v : ℝ → ℝ≥0∞} (hv : Measurable v) :
    (volume.withDensity v) univ = ∫⁻ x in Ioc 0 1, ∑' k, piece v k x := by
  have := lintegral_fold v hv (fun _ => 1) measurable_const
  simpa using this

lemma lossSum_stair {L : ℝ → ℝ} (hL : IsLoss L) {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    lossSum L (fun k x => ENNReal.ofReal (stairPiece q c k x)) x
      = ENNReal.ofReal (lossW L q x * (if x ≤ c then 1 else q) / (c + q * (1 - c))) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have s := summable_loss hL hq hx'
  set t : ℝ := (1 - q) * (if x ≤ c then 1 else q) / (c + q * (1 - c)) with ht
  have t0 : 0 ≤ t := by
    refine div_nonneg (mul_nonneg (by linarith [hq.2]) ?_) (den_pos hq hc).le
    split <;> [exact zero_le_one; exact hq.1.le]
  have term : ∀ k : ℕ, ENNReal.ofReal (L |x + k|) * ENNReal.ofReal (stairPiece q c k x)
      = ENNReal.ofReal (t * (q ^ k * L (x + k))) := by
    intro k
    have x0 : 0 ≤ x + k := add_nonneg hx'.1 (Nat.cast_nonneg _)
    rw [abs_of_nonneg x0, ← ENNReal.ofReal_mul (hL.nonneg _ x0)]
    congr 1
    unfold stairPiece
    rw [ht]; ring
  have nn : ∀ k : ℕ, 0 ≤ t * (q ^ k * L (x + k)) := fun k =>
    mul_nonneg t0 (mul_nonneg (pow_nonneg hq.1.le _)
      (hL.nonneg _ (add_nonneg hx'.1 (Nat.cast_nonneg _))))
  unfold lossSum
  rw [tsum_congr term, ← ENNReal.ofReal_tsum_of_nonneg nn (s.mul_left t), tsum_mul_left]
  congr 1
  unfold lossW
  rw [clamp_eq hx', ht]; ring

lemma cost_staircase {L : ℝ → ℝ} (hL : IsLoss L) {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : IsThreshold L q c) : cost L (staircase q c) = ENNReal.ofReal (lossW L q c) := by
  have cI := Ioo_subset_Icc_self hc.1
  have D := den_pos hq cI
  have Wc := continuous_lossW hL hq
  rw [staircase_eq_withDensity, cost_fold hL (measurable_stairDensity q c)]
  have e : ∀ x ∈ Ioc (0 : ℝ) 1, lossSum L (piece (stairDensity q c)) x
      = ENNReal.ofReal (lossW L q x * (if x ≤ c then 1 else q) / (c + q * (1 - c))) := by
    intro x hx
    rw [← lossSum_stair hL hq cI hx]
    refine tsum_congr fun k => ?_
    rw [piece_stair hq hc.1 k hx]
  rw [setLIntegral_congr_fun measurableSet_Ioc e, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_two_levels Wc q c).div_const _) (ae_of_all _ fun x => ?_)]
  · rw [integral_div, setIntegral_two_levels Wc cI, hc.2, mul_div_assoc, div_self D.ne', mul_one]
  · refine div_nonneg (mul_nonneg (lossW_nonneg hL hq x) ?_) D.le
    split <;> [exact zero_le_one; exact hq.1.le]

/-- No private noise has a smaller loss than the threshold staircase, and a noise with this loss
has the same folded density. -/
lemma cost_bound {L : ℝ → ℝ} (hL : IsLoss L) {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : IsThreshold L q c) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    [IsProbabilityMeasure (volume.withDensity v)]
    (h : ShiftBound (ENNReal.ofReal q⁻¹) id (volume.withDensity v)) :
    ENNReal.ofReal (lossW L q c) ≤ cost L (volume.withDensity v) ∧
      (cost L (volume.withDensity v) ≤ ENNReal.ofReal (lossW L q c) →
        ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ k,
          piece v k x = ENNReal.ofReal (stairPiece q c k x)) := by
  set lam := volume.restrict (Ioc (0 : ℝ) 1) with hlam
  have : IsProbabilityMeasure lam := ⟨by
    rw [hlam, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  set W := lossW L q with hW
  set m := W c with hm
  set D := c + q * (1 - c) with hD
  have cI := Ioo_subset_Icc_self hc.1
  have Dpos : 0 < D := den_pos hq cI
  have Wc : Continuous W := continuous_lossW hL hq
  have Wm : StrictMonoOn W (Icc 0 1) := strictMonoOn_lossW hL hq
  have W0 : ∀ x, 0 ≤ W x := lossW_nonneg hL hq
  have Cne : ENNReal.ofReal q⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  set S : ℝ → ℝ≥0∞ := fun x => ∑' k, piece v k x with hS
  have Sm : Measurable S := Measurable.tsum fun k => measurable_piece hv k
  have S1 : ∫⁻ x, S x ∂lam = 1 := by
    rw [hS, ← mass_fold hv, measure_univ]
  have Sfin : ∀ᵐ x ∂lam, S x < ⊤ := ae_lt_top Sm (by rw [S1]; exact ENNReal.one_ne_top)
  have pairs := piece_pairs hv Cne h
  set M := essSup S lam with hM
  have upper : ∀ᵐ x ∂lam, M ≤ ENNReal.ofReal q⁻¹ * S x := by
    filter_upwards [pairs] with x hx
    exact essSup_le_of_ae_le _ hx
  have Mtop : M ≠ ⊤ := by
    have : NeZero lam := ⟨IsProbabilityMeasure.ne_zero lam⟩
    obtain ⟨x, hx1, hx2⟩ := (upper.and Sfin).exists
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top Cne hx2.ne) hx1
  set s : ℝ → ℝ := fun x => (S x).toReal with hs
  set Mr := M.toReal with hMr
  have bounds : ∀ᵐ x ∂lam, q * Mr ≤ s x ∧ s x ≤ Mr := by
    filter_upwards [upper, Sfin, ENNReal.ae_le_essSup S] with x h1 h2 h3
    refine ⟨?_, ENNReal.toReal_mono Mtop h3⟩
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top Cne h2.ne) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hq.1.le), ← hMr] at this
    have := mul_le_mul_of_nonneg_left this hq.1.le
    rwa [mul_inv_cancel_left₀ hq.1.ne'] at this
  have s0 : ∀ x, 0 ≤ s x := fun x => ENNReal.toReal_nonneg
  have sint : Integrable s lam := integrable_toReal_of_lintegral_ne_top Sm.aemeasurable
    (by rw [S1]; exact ENNReal.one_ne_top)
  have s1 : ∫ x, s x ∂lam = 1 := by
    rw [hs, integral_toReal Sm.aemeasurable Sfin, S1, ENNReal.toReal_one]
  have inI : ∀ᵐ x ∂lam, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have Wsint : Integrable (fun x => W x * s x) lam := by
    refine Integrable.mono' (sint.const_mul (W 1)) ?_ ?_
    · exact (Wc.measurable.mul Sm.ennreal_toReal).aestronglyMeasurable
    · filter_upwards [inI] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (W0 x) (s0 x))]
      exact mul_le_mul_of_nonneg_right
        (Wm.monotoneOn (Ioc_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2) (s0 x)
  -- the bathtub step
  set P : ℝ → ℝ := fun x => (W x - m) * (s x - Mr * (if x ≤ c then 1 else q)) with hP
  have P0 : ∀ᵐ x ∂lam, 0 ≤ P x := by
    filter_upwards [bounds, inI] with x hb hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    by_cases hxc : x ≤ c
    · simp only [hP, ite_eq_left hxc, mul_one]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (Wm.monotoneOn hx' cI hxc)) (sub_nonpos.2 hb.2)
    · simp only [hP, ite_eq_right hxc, mul_comm Mr]
      exact mul_nonneg
        (sub_nonneg.2 (Wm.monotoneOn cI hx' (le_of_not_ge hxc))) (sub_nonneg.2 hb.1)
  have T2 : Integrable (fun x => Mr * ((W x - m) * (if x ≤ c then 1 else q))) lam :=
    (integrable_two_levels (Wc.sub continuous_const) q c).const_mul Mr
  have Pe : P = fun x => (W x * s x - m * s x) - Mr * ((W x - m) * (if x ≤ c then 1 else q)) := by
    funext x; simp only [hP]; ring
  have Pint : Integrable P lam := by
    rw [Pe]; exact (Wsint.sub (sint.const_mul m)).sub T2
  have zeroT : ∫ x, (W x - m) * (if x ≤ c then 1 else q) ∂lam = 0 := by
    rw [hlam, setIntegral_two_levels (F := fun x => W x - m) (Wc.sub continuous_const) cI,
      intervalIntegral.integral_sub (Wc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (Wc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have := hc.2
    linear_combination this
  have Pval : ∫ x, P x ∂lam = (∫ x, W x * s x ∂lam) - m := by
    have e1 : ∫ x, P x ∂lam = ∫ x, ((W x * s x - m * s x)
        - Mr * ((W x - m) * (if x ≤ c then 1 else q))) ∂lam := by rw [Pe]
    have e2 : ∫ x, (W x * s x - m * s x) ∂lam = (∫ x, W x * s x ∂lam) - m := by
      rw [integral_sub Wsint (sint.const_mul m), integral_const_mul, s1, mul_one]
    have e3 : ∫ x, Mr * ((W x - m) * (if x ≤ c then 1 else q)) ∂lam = 0 := by
      rw [integral_const_mul, zeroT, mul_zero]
    rw [e1]
    have := integral_sub (Wsint.sub (sint.const_mul m)) T2
    simp only [Pi.sub_apply] at this
    rw [this, e2, e3, sub_zero]
  have mle : m ≤ ∫ x, W x * s x ∂lam := by
    have := integral_nonneg_of_ae P0
    rw [Pval] at this
    linarith
  have Ws : ∫⁻ x, ENNReal.ofReal (W x * s x) ∂lam = ENNReal.ofReal (∫ x, W x * s x ∂lam) :=
    (ofReal_integral_eq_lintegral_ofReal Wsint
      (ae_of_all _ fun x => mul_nonneg (W0 x) (s0 x))).symm
  -- the likelihood ratio step
  have steps := piece_step hv Cne h
  have LR : ∀ᵐ x ∂lam, ENNReal.ofReal (W x * s x) ≤ lossSum L (piece v) x ∧
      (lossSum L (piece v) x ≤ ENNReal.ofReal (W x * s x) →
        ∀ k, piece v k x = ENNReal.ofReal ((1 - q) * q ^ k * s x)) := by
    filter_upwards [ae_restrict_of_ae steps, Sfin, inI] with x hstep hfin hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have x0 : ∀ k : ℕ, 0 ≤ x + k := fun k => add_nonneg hx'.1 (Nat.cast_nonneg _)
    set a : ℕ → ℝ := fun k => (piece v k x).toReal with ha
    set l : ℕ → ℝ := fun k => L (x + k) with hl
    have ft : ∀ k, piece v k x ≠ ⊤ := fun k =>
      ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum (f := fun k => piece v k x) k)
    have asum : Summable a := ENNReal.summable_toReal hfin.ne
    have as : ∑' k, a k = s x := (ENNReal.tsum_toReal_eq ft).symm
    have lm : StrictMono l := fun i j hij =>
      hL.mono (x0 i) (x0 j) (by have : (i : ℝ) < j := Nat.cast_lt.2 hij; linarith)
    have lt : Tendsto l atTop atTop :=
      hL.unbounded.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    have lq : Summable fun k => q ^ k * l k := summable_loss hL hq hx'
    have step : ∀ k, q * a k ≤ a (k + 1) := by
      intro k
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top Cne (ft (k + 1))) (hstep k)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hq.1.le)] at this
      have := mul_le_mul_of_nonneg_left this hq.1.le
      rwa [mul_inv_cancel_left₀ hq.1.ne'] at this
    have la0 : ∀ k, 0 ≤ l k * a k := fun k =>
      mul_nonneg (hL.nonneg _ (x0 k)) ENNReal.toReal_nonneg
    have term : ∀ k : ℕ, ENNReal.ofReal (L |x + k|) * piece v k x = ENNReal.ofReal (l k * a k) := by
      intro k
      rw [abs_of_nonneg (x0 k), ENNReal.ofReal_mul (hL.nonneg _ (x0 k)), ENNReal.ofReal_toReal (ft k)]
    have Te : lossSum L (piece v) x = ∑' k, ENNReal.ofReal (l k * a k) := tsum_congr term
    have We : (1 - q) * ∑' k, q ^ k * l k = W x := by
      rw [hW]; unfold lossW; rw [clamp_eq hx']
    have fin_case : lossSum L (piece v) x ≠ ⊤ → Summable (fun k => l k * a k) ∧
        lossSum L (piece v) x = ENNReal.ofReal (∑' k, l k * a k) := by
      intro ht
      rw [Te] at ht ⊢
      have sm : Summable fun k => l k * a k :=
        (ENNReal.summable_toReal ht).congr fun k => ENNReal.toReal_ofReal (la0 k)
      exact ⟨sm, (ENNReal.ofReal_tsum_of_nonneg la0 sm).symm⟩
    refine ⟨?_, fun hle k => ?_⟩
    · rcases eq_or_ne (lossSum L (piece v) x) ⊤ with ht | ht
      · rw [ht]; exact le_top
      obtain ⟨sm, e⟩ := fin_case ht
      have g := (geometric_optimal hq lm lt lq asum sm step).1
      rw [We, as] at g
      rw [e]
      exact ENNReal.ofReal_le_ofReal g
    · obtain ⟨sm, e⟩ := fin_case (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      have g := (geometric_optimal hq lm lt lq asum sm step).2
      rw [We, as] at g
      rw [e, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (W0 x) (s0 x))] at hle
      rw [← g hle k, ENNReal.ofReal_toReal (ft k)]
  have Tc : cost L (volume.withDensity v) = ∫⁻ x, lossSum L (piece v) x ∂lam := cost_fold hL hv
  have low : ∫⁻ x, ENNReal.ofReal (W x * s x) ∂lam ≤ cost L (volume.withDensity v) := by
    rw [Tc]
    exact lintegral_mono_ae (LR.mono fun x hx => hx.1)
  refine ⟨(ENNReal.ofReal_le_ofReal mle).trans (Ws ▸ low), fun hopt => ?_⟩
  have Wsm : ∫ x, W x * s x ∂lam = m := by
    refine le_antisymm ?_ mle
    have := (Ws ▸ low).trans hopt
    exact (ENNReal.ofReal_le_ofReal_iff (W0 c)).1 this
  have Pz : P =ᵐ[lam] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae P0 Pint).1 (by rw [Pval, Wsm, sub_self])
  have nec : ∀ᵐ x ∂lam, x ≠ c :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := c)))
  have sb : ∀ᵐ x ∂lam, s x = Mr * (if x ≤ c then 1 else q) := by
    filter_upwards [Pz, nec, inI] with x h0 hne hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have : W x - m ≠ 0 := sub_ne_zero.2 fun e => hne (Wm.injOn hx' cI e)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left this)
  have MD : Mr * D = 1 := by
    have e : ∫ x, s x ∂lam = Mr * D := by
      rw [integral_congr_ae sb, integral_const_mul]
      have := setIntegral_two_levels (F := fun _ => 1) (q := q) continuous_const cI
      simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
      rw [hlam, this]
    rw [← e, s1]
  have Teq : (fun x => ENNReal.ofReal (W x * s x)) =ᵐ[lam] lossSum L (piece v) := by
    refine ae_eq_of_ae_le_of_lintegral_le (LR.mono fun x hx => hx.1) ?_ ?_ ?_
    · rw [Ws]; exact ENNReal.ofReal_ne_top
    · refine Measurable.aemeasurable (Measurable.tsum fun k => Measurable.mul ?_
        (measurable_piece hv k))
      exact (measurable_lossAbs hL).comp (measurable_id.add_const _)
    · rw [← Tc, Ws, Wsm]; exact hopt
  filter_upwards [Teq, LR, sb] with x h1 h2 h3 k
  rw [h2.2 h1.ge k, h3]
  congr 1
  unfold stairPiece
  have : Mr = D⁻¹ := eq_inv_of_mul_eq_one_left MD
  rw [this, hD]; ring

/-! ### Existence and uniqueness of the optimal noise -/

lemma staircase_map_neg (q c : ℝ) : (staircase q c).map Neg.neg = staircase q c := by
  have even : ∀ y, weight q c (-y) = weight q c y := fun y => by
    unfold weight level; rw [abs_neg]
  have wd : (volume.withDensity (weight q c)).map Neg.neg = volume.withDensity (weight q c) := by
    ext B hB
    have hB' : MeasurableSet (Neg.neg ⁻¹' B : Set ℝ) := measurable_neg hB
    rw [Measure.map_apply measurable_neg hB, withDensity_apply _ hB', withDensity_apply _ hB]
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have := hmp.setLIntegral_comp_preimage hB (measurable_weight q c)
    simp only [even] at this
    exact this
  unfold staircase
  rw [Measure.map_smul _ measurable_neg.aemeasurable, wd]

lemma add_map_neg_apply (μ : Measure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (μ + μ.map Neg.neg) A = ∫⁻ x, (A.indicator 1 |x| + A.indicator 1 (-|x|)) ∂μ := by
  have hA' : MeasurableSet (Neg.neg ⁻¹' A : Set ℝ) := measurable_neg hA
  rw [Measure.add_apply, Measure.map_apply measurable_neg hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one hA', ← lintegral_add_left (measurable_one.indicator hA)]
  refine lintegral_congr fun x => ?_
  have e : (Neg.neg ⁻¹' A : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) x = A.indicator 1 (-x) := rfl
  rw [e]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_neg, add_comm]

lemma add_map_neg_fold {v : ℝ → ℝ≥0∞} (hv : Measurable v) {A : Set ℝ} (hA : MeasurableSet A) :
    (volume.withDensity v + (volume.withDensity v).map Neg.neg) A
      = ∫⁻ x in Ioc 0 1, ∑' k : ℕ,
          (A.indicator 1 (x + k) + A.indicator 1 (-(x + k))) * piece v k x := by
  rw [add_map_neg_apply _ hA]
  exact lintegral_fold v hv (fun r => A.indicator 1 r + A.indicator 1 (-r))
    ((measurable_one.indicator hA).add ((measurable_one.indicator hA).comp measurable_neg))

lemma eq_staircase_of_cost_le {L : ℝ → ℝ} (hL : IsLoss L) {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : IsThreshold L q c) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ShiftBound (ENNReal.ofReal q⁻¹) id μ)
    (hcost : cost L μ ≤ ENNReal.ofReal (lossW L q c)) : μ = staircase q c := by
  have Cne : ENNReal.ofReal q⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have ac := absolutelyContinuous_of_shiftBound Cne h
  set v := μ.rnDeriv volume with hv
  have vm : Measurable v := Measure.measurable_rnDeriv _ _
  have mv : volume.withDensity v = μ := Measure.withDensity_rnDeriv_eq _ _ ac
  have : IsProbabilityMeasure (volume.withDensity v) := by rw [mv]; infer_instance
  have eqp := (cost_bound hL hq hc vm (by rwa [mv])).2 (by rwa [mv])
  have sum2 : μ + μ.map Neg.neg = staircase q c + (staircase q c).map Neg.neg := by
    ext A hA
    rw [← mv, add_map_neg_fold vm hA, staircase_eq_withDensity,
      add_map_neg_fold (measurable_stairDensity q c) hA]
    refine lintegral_congr_ae ?_
    filter_upwards [eqp, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    refine tsum_congr fun k => ?_
    rw [hx k, piece_stair hq hc.1 k hxm]
  rw [staircase_map_neg] at sum2
  set μ₁ := (2 : ℝ≥0∞)⁻¹ • μ with h1
  set μ₂ := (2 : ℝ≥0∞)⁻¹ • μ.map Neg.neg with h2
  have hsum : μ₁ + μ₂ = staircase q c := by
    rw [h1, h2, ← smul_add, sum2, ← two_smul ℝ≥0∞ (staircase q c), smul_smul,
      ENNReal.inv_mul_cancel two_ne_zero (by simp), one_smul]
  have b₁ : ShiftBound (ENNReal.ofReal q⁻¹) id μ₁ := by
    intro s hs A hA
    rw [h1, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_right (h s hs A hA) _
  have b₂ : ShiftBound (ENNReal.ofReal q⁻¹) id μ₂ := by
    intro s hs A hA
    have hA' : MeasurableSet ((id s + ·) ⁻¹' A) := measurable_const_add s hA
    rw [h2, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
      Measure.map_apply measurable_neg hA', Measure.map_apply measurable_neg hA]
    have e : (Neg.neg ⁻¹' ((id s + ·) ⁻¹' A) : Set ℝ)
        = (id (-s) + ·) ⁻¹' (Neg.neg ⁻¹' A) := by
      ext x
      simp [add_comm]
    rw [e]
    exact mul_le_mul_right (h (-s) (by rwa [abs_neg]) _ (measurable_neg hA)) _
  have sat := saturation_measure hq hc.1 hsum b₁ b₂
  have half : μ₁ univ = (2 : ℝ≥0∞)⁻¹ := by
    rw [h1, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [half, h1] at sat
  ext A _
  have := congrArg (fun m : Measure ℝ => m A) sat
  simp only [Measure.smul_apply, smul_eq_mul] at this
  exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 (by simp))
    (ENNReal.inv_ne_top.2 two_ne_zero)).1 this

/-- The parameter `g_L(q)` of the optimal staircase noise. -/
def gOpt (L : ℝ → ℝ) (q : ℝ) : ℝ :=
  open Classical in
  if h : ∃ c, IsThreshold L q c then h.choose else 0

lemma isThreshold_gOpt {L : ℝ → ℝ} (hL : IsLoss L) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    IsThreshold L q (gOpt L q) := by
  have h := exists_threshold hL hq
  rw [gOpt, dite_eq_left h]
  exact h.choose_spec

/-- The optimal value `V*(e)`. -/
def optValue (L : ℝ → ℝ) (e : ℝ) : ℝ≥0∞ :=
  cost L (staircase (Real.exp (-e)) (gOpt L (Real.exp (-e))))

lemma ofReal_exp_eq (e : ℝ) :
    ENNReal.ofReal (Real.exp e) = ENNReal.ofReal (Real.exp (-e))⁻¹ := by
  rw [Real.exp_neg, inv_inv]

lemma optValue_ne_top {L : ℝ → ℝ} (hL : IsLoss L) {e : ℝ} (he : 0 < e) : optValue L e ≠ ⊤ := by
  unfold optValue
  rw [cost_staircase hL (expneg_mem he) (isThreshold_gOpt hL (expneg_mem he))]
  exact ENNReal.ofReal_ne_top

/-- **Optimal additive noise.** `V(e^-e, g_L(e^-e))` is `e`-DP, has the smallest loss among all
additive `e`-DP noises, and is the only noise attaining it. -/
theorem optimal_additive {L : ℝ → ℝ} (hL : IsLoss L) {e : ℝ} (he : 0 < e) :
    gOpt L (Real.exp (-e)) ∈ Ioo (0 : ℝ) 1
    ∧ IsDP e (additive (staircase (Real.exp (-e)) (gOpt L (Real.exp (-e)))))
    ∧ optValue L e ≠ ⊤
    ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsDP e (additive μ) →
        optValue L e ≤ cost L μ
        ∧ (cost L μ ≤ optValue L e → μ = staircase (Real.exp (-e)) (gOpt L (Real.exp (-e)))) := by
  have hq := expneg_mem he
  have th := isThreshold_gOpt hL hq
  have val : optValue L e
      = ENNReal.ofReal (lossW L (Real.exp (-e)) (gOpt L (Real.exp (-e)))) :=
    cost_staircase hL hq th
  refine ⟨th.1, ?_, optValue_ne_top hL he, fun μ _ hμ => ?_⟩
  · rw [isDP_additive_iff, ofReal_exp_eq]
    exact staircase_shiftBound hq.1 hq.2
  rw [isDP_additive_iff, ofReal_exp_eq] at hμ
  have ac := absolutelyContinuous_of_shiftBound ENNReal.ofReal_ne_top hμ
  have mv : volume.withDensity (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq _ _ ac
  have : IsProbabilityMeasure (volume.withDensity (μ.rnDeriv volume)) := by rw [mv]; infer_instance
  have low := (cost_bound hL hq th (Measure.measurable_rnDeriv μ volume) (by rwa [mv])).1
  rw [mv] at low
  rw [val]
  exact ⟨low, eq_staircase_of_cost_le hL hq th μ hμ⟩

/-- The staircase parameter in `(0,1)` is determined by the noise, so `g_L` is well defined by
the optimal noise. -/
lemma staircase_injOn {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    InjOn (staircase q) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb h
  set t := min a b with ht
  have t0 : 0 < t := lt_min ha.1 hb.1
  have val : ∀ c ∈ Ioo (0 : ℝ) 1, t ≤ c →
      staircase q c (Ioo 0 t) = ENNReal.ofReal ((2 * (c + q / (1 - q)))⁻¹ * t) := by
    intro c hc htc
    have cI := Ioo_subset_Icc_self hc
    have w : ∀ x ∈ Ioo (0 : ℝ) t, weight q c x = 1 := by
      intro x hx
      have : level c x = 0 := by
        unfold level
        rw [abs_of_pos hx.1, Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [hx.1, hx.2, hc.2]
      unfold weight
      rw [this, zpow_zero, ENNReal.ofReal_one]
    rw [staircase, Measure.smul_apply, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo w, setLIntegral_one, Real.volume_Ioo, sub_zero,
      lintegral_weight hq cI, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (mass_pos hq cI),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (mass_pos hq cI).le)]
  have e : staircase q a (Ioo 0 t) = staircase q b (Ioo 0 t) := by rw [h]
  rw [val a ha (min_le_left _ _), val b hb (min_le_right _ _)] at e
  have pa := mass_pos hq (Ioo_subset_Icc_self ha)
  have pb := mass_pos hq (Ioo_subset_Icc_self hb)
  rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (inv_nonneg.2 pa.le) t0.le)
    (mul_nonneg (inv_nonneg.2 pb.le) t0.le)] at e
  have := inv_injective (mul_right_cancel₀ t0.ne' e)
  linarith

/-- The threshold equation has only one solution in `(0,1)`, so the choice made in `gOpt` does
not matter. -/
lemma isThreshold_unique {L : ℝ → ℝ} (hL : IsLoss L) {q c c' : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : IsThreshold L q c) (hc' : IsThreshold L q c') : c = c' := by
  wlog h : lossW L q c' ≤ lossW L q c with H
  · exact (H hL hq hc' hc (le_of_not_ge h)).symm
  have := isProbabilityMeasure_staircase hq (Ioo_subset_Icc_self hc'.1)
  have e := eq_staircase_of_cost_le hL hq hc (staircase q c') (staircase_shiftBound hq.1 hq.2)
    (by rw [cost_staircase hL hq hc']; exact ENNReal.ofReal_le_ofReal h)
  exact staircase_injOn hq hc.1 hc'.1 e.symm

/-! ### No release of two optimal answers -/

lemma exists_limit_of_tight_marginals (P : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (ht1 : IsTightMeasureSet (range fun n => (P n : Measure (ℝ × ℝ)).map Prod.fst))
    (ht2 : IsTightMeasureSet (range fun n => (P n : Measure (ℝ × ℝ)).map Prod.snd)) :
    ∃ (lam : ProbabilityMeasure (ℝ × ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => P (φ n)) atTop (𝓝 lam) := by
  have ht : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ range P} := by
    have e : {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ range P}
        = range fun n => (P n : Measure (ℝ × ℝ)) := by
      ext m; simp
    rw [e]
    refine IsTightMeasureSet.prodMk ?_ ?_
    · rw [← range_comp]; exact ht1
    · rw [← range_comp]; exact ht2
  obtain ⟨lam, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := P) fun n => subset_closure (mem_range_self n)
  exact ⟨lam, φ, hφ, hlim⟩

/-- A uniform bound on an unbounded loss gives tightness. -/
lemma tight_of_cost_le {L : ℝ → ℝ} (hL : IsLoss L) (μ : ℕ → Measure ℝ) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ n, cost L (μ n) ≤ B) : IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have lim : Tendsto (fun R => ENNReal.ofReal (L R)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp hL.unbounded
  have big : B / ε < ⊤ ∨ ε = 0 := Or.inl (ENNReal.div_lt_top hB hε.ne')
  have big' : B / ε < ⊤ := big.resolve_right hε.ne'
  obtain ⟨R, hR1, hR0⟩ :=
    ((lim.eventually (lt_mem_nhds big')).and (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have sub : (Icc (-R) R)ᶜ ⊆ {x | ENNReal.ofReal (L R) ≤ ENNReal.ofReal (L |x|)} := by
    intro x hx
    have : R < |x| := by
      by_contra c
      exact hx (abs_le.1 (not_lt.1 c))
    exact ENNReal.ofReal_le_ofReal
      (hL.mono.monotoneOn (mem_Ici.2 hR0) (mem_Ici.2 (abs_nonneg x)) this.le)
  have pos : ENNReal.ofReal (L R) ≠ 0 := (lt_of_le_of_lt zero_le hR1).ne'
  refine (measure_mono sub).trans ((meas_ge_le_lintegral_div
    (measurable_lossAbs hL).aemeasurable pos ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (h n) _).trans ?_
  refine ENNReal.div_le_of_le_mul ?_
  have := (ENNReal.div_lt_iff (Or.inl hε.ne') (Or.inr hB)).1 hR1
  rw [mul_comm]
  exact this.le

/-- Averaging mechanisms with bounded worst case loss gives a limit noise pair which is private
and has no larger loss. -/
lemma limit_of_averages {L : ℝ → ℝ} (hL : IsLoss L) (κ : ℕ → Kernel ℝ (ℝ × ℝ))
    [∀ n, IsMarkovKernel (κ n)] {C C₁ : ℝ≥0∞} (hC : C ≠ ⊤) (hC₁ : C₁ ≠ ⊤)
    (hj : ∀ n t t', |t - t'| ≤ 1 → ∀ E, MeasurableSet E → κ n t E ≤ C * κ n t' E)
    (h₁ : ∀ n t t', |t - t'| ≤ 1 → ∀ B, MeasurableSet B →
      (κ n t).map Prod.fst B ≤ C₁ * (κ n t').map Prod.fst B)
    {b₁ b₂ : ℕ → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞} (hb₁ : Tendsto b₁ atTop (𝓝 c₁))
    (hb₂ : Tendsto b₂ atTop (𝓝 c₂)) {B : ℝ≥0∞} (hB : B ≠ ⊤) (B₁ : ∀ n, b₁ n ≤ B)
    (B₂ : ∀ n, b₂ n ≤ B)
    (w₁ : ∀ n t, ∫⁻ y, ENNReal.ofReal (L |y.1 - t|) ∂κ n t ≤ b₁ n)
    (w₂ : ∀ n t, ∫⁻ y, ENNReal.ofReal (L |y.2 - t|) ∂κ n t ≤ b₂ n) :
    ∃ lam : ProbabilityMeasure (ℝ × ℝ), ShiftBound C diag (lam : Measure (ℝ × ℝ))
      ∧ ShiftBound C₁ id ((lam : Measure (ℝ × ℝ)).map Prod.fst)
      ∧ cost L ((lam : Measure (ℝ × ℝ)).map Prod.fst) ≤ c₁
      ∧ cost L ((lam : Measure (ℝ × ℝ)).map Prod.snd) ≤ c₂ := by
  set P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => avgP (κ n) n with hP
  have T : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have mcost : ∀ (π : ℝ × ℝ → ℝ), Measurable π → ∀ (b : ℕ → ℝ≥0∞),
      (∀ n t, ∫⁻ y, ENNReal.ofReal (L |π y - t|) ∂κ n t ≤ b n) →
      (∀ t y, π (recentre t y) = π y - t) →
      ∀ n, cost L ((P n : Measure (ℝ × ℝ)).map π) ≤ b n := by
    intro π hπ b hb hrec n
    have := isProbabilityMeasure_unif (T n)
    have hm : Measurable fun z => ENNReal.ofReal (L |π z|) := (measurable_lossAbs hL).comp hπ
    unfold cost
    rw [lintegral_map (measurable_lossAbs hL) hπ]
    change ∫⁻ z, ENNReal.ofReal (L |π z|) ∂avg (κ n) (n + 1) ≤ b n
    rw [lintegral_avg (κ n) (T n) hm]
    refine (lintegral_mono fun t => ?_).trans_eq (show ∫⁻ _, b n ∂unif (n + 1) = b n by
      rw [lintegral_const, measure_univ, mul_one])
    simp only [hrec]
    exact hb n t
  have r1 : ∀ t y, Prod.fst (recentre t y) = Prod.fst y - t := fun _ _ => rfl
  have r2 : ∀ t y, Prod.snd (recentre t y) = Prod.snd y - t := fun _ _ => rfl
  have m1 := mcost Prod.fst measurable_fst b₁ w₁ r1
  have m2 := mcost Prod.snd measurable_snd b₂ w₂ r2
  obtain ⟨lam, φ, hφ, hlim⟩ := exists_limit_of_tight_marginals P
    (tight_of_cost_le hL _ hB fun n => (m1 n).trans (B₁ n))
    (tight_of_cost_le hL _ hB fun n => (m2 n).trans (B₂ n))
  have win := tendsto_window.comp hφ.tendsto_atTop
  have lc : ∀ (π : ℝ × ℝ → ℝ), Continuous π → ∀ (b : ℕ → ℝ≥0∞) (c : ℝ≥0∞),
      Tendsto b atTop (𝓝 c) → (∀ n, cost L ((P n : Measure (ℝ × ℝ)).map π) ≤ b n) →
      cost L ((lam : Measure (ℝ × ℝ)).map π) ≤ c := by
    intro π hπ b c hbc hb
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hπ
    exact lintegral_limit _ _ h' (fun x => L |x|)
      (hL.cont.comp_continuous continuous_abs fun _ => mem_Ici.2 (abs_nonneg _))
      (fun x => hL.nonneg _ (abs_nonneg x)) (fun n => b (φ n)) c (hbc.comp hφ.tendsto_atTop)
      fun n => hb (φ n)
  refine ⟨lam, fun s hs A hA => ?_, ?_, lc _ continuous_fst b₁ c₁ hb₁ m1,
    lc _ continuous_snd b₂ c₂ hb₂ m2⟩
  · refine shiftBound_limit (fun n => P (φ n)) lam hlim (fun z => diag s + z)
      (continuous_const.add continuous_id) C hC _ win (fun n E hE => ?_) A hA
    exact avg_shift (κ (φ n)) (T (φ n)) C hE
      (fun t t' h => hj (φ n) t t' h _ (measurable_recentre' t' hE)) hs
  · intro s hs A hA
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    refine shiftBound_limit _ _ h' (fun x => s + x) (continuous_const.add continuous_id) C₁ hC₁
      _ win (fun n E hE => ?_) A hA
    have hE' : MeasurableSet ((fun x => s + x) ⁻¹' E) := measurable_const_add s hE
    change (avg (κ (φ n)) _).map Prod.fst _ ≤ C₁ * ((avg (κ (φ n)) _).map Prod.fst E + _)
    rw [Measure.map_apply measurable_fst hE', Measure.map_apply measurable_fst hE]
    have e : Prod.fst ⁻¹' ((fun x => s + x) ⁻¹' E)
        = (diag s + ·) ⁻¹' (Prod.fst ⁻¹' E : Set (ℝ × ℝ)) := rfl
    rw [e]
    refine avg_shift (κ (φ n)) (T (φ n)) C₁ (measurable_fst hE) (fun t t' h => ?_) hs
    have hE'' : MeasurableSet ((fun x => x - t') ⁻¹' E) := measurable_id.sub_const t' hE
    have := h₁ (φ n) t t' h _ hE''
    rw [Measure.map_apply measurable_fst hE'', Measure.map_apply measurable_fst hE''] at this
    exact this

/-- No mechanism, additive or not, beats the optimal additive noise. -/
theorem optValue_le_worstCost {L : ℝ → ℝ} (hL : IsLoss L) {e : ℝ} (he : 0 < e)
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (hdp : IsDP e κ) : optValue L e ≤ worstCost L κ := by
  rcases eq_or_ne (worstCost L κ) ⊤ with h | h
  · rw [h]; exact le_top
  have hd : Measurable fun y : ℝ => (y, y) := by fun_prop
  set κ₂ : Kernel ℝ (ℝ × ℝ) := κ.map fun y => (y, y) with hκ₂
  have mk : IsMarkovKernel κ₂ := by rw [hκ₂]; exact Kernel.IsMarkovKernel.map _ hd
  have app : ∀ u, κ₂ u = (κ u).map fun y => (y, y) := fun u => by rw [hκ₂, Kernel.map_apply _ hd]
  have m1 : ∀ u, (κ₂ u).map Prod.fst = κ u := fun u => by
    rw [app, Measure.map_map measurable_fst hd]; exact Measure.map_id
  have hj : ∀ t t', |t - t'| ≤ 1 → ∀ E, MeasurableSet E →
      κ₂ t E ≤ ENNReal.ofReal (Real.exp e) * κ₂ t' E := by
    intro t t' htt E hE
    rw [app, app, Measure.map_apply hd hE, Measure.map_apply hd hE]
    exact hdp t t' htt _ (hd hE)
  have w : ∀ (π : ℝ × ℝ → ℝ), Measurable π → (∀ y : ℝ, π (y, y) = y) → ∀ t,
      ∫⁻ y, ENNReal.ofReal (L |π y - t|) ∂κ₂ t ≤ worstCost L κ := by
    intro π hπ hdiag t
    have hm : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (L |π y - t|) :=
      (measurable_lossAbs hL).comp (hπ.sub_const t)
    rw [app, lintegral_map hm hd]
    simp only [hdiag]
    exact le_iSup (fun u => ∫⁻ y, ENNReal.ofReal (L |y - u|) ∂κ u) t
  obtain ⟨lam, hsj, hs1, hc1, -⟩ := limit_of_averages hL (fun _ => κ₂)
    (C := ENNReal.ofReal (Real.exp e)) (C₁ := ENNReal.ofReal (Real.exp e))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (fun _ => hj)
    (fun _ t t' htt B hB => by rw [m1, m1]; exact hdp t t' htt B hB)
    (b₁ := fun _ => worstCost L κ) (b₂ := fun _ => worstCost L κ)
    tendsto_const_nhds tendsto_const_nhds h (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ t => w _ measurable_fst (fun _ => rfl) t)
    (fun _ t => w _ measurable_snd (fun _ => rfl) t)
  have P : IsProbabilityMeasure ((lam : Measure (ℝ × ℝ)).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have opt := (optimal_additive hL he).2.2.2 _ P ((isDP_additive_iff _ _).2 hs1)
  exact opt.1.trans hc1

/-- **Corollary B, quantitative form.** If `0 < e₁ < e₂` and `g_L(e^-e₂)` is irrational then there
is
`c > 0` such
that every release with `(Y₁,Y₂)` jointly `e₂`-DP and `Y₁` `e₁`-DP loses at least `c` against the
optimum in one of the two answers. -/
theorem excess_cost {L : ℝ → ℝ} (hL : IsLoss L) {e₁ e₂ : ℝ} (he₁ : 0 < e₁) (h : e₁ < e₂)
    (hirr : Irrational (gOpt L (Real.exp (-e₂)))) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ κ : Kernel ℝ (ℝ × ℝ), IsMarkovKernel κ → IsDP e₂ κ →
      IsDP e₁ (fun u => (κ u).map Prod.fst) →
      optValue L e₁ + c ≤ worstCost L (fun u => (κ u).map Prod.fst)
      ∨ optValue L e₂ + c ≤ worstCost L (fun u => (κ u).map Prod.snd) := by
  have he₂ : 0 < e₂ := he₁.trans h
  by_contra hcon
  push Not at hcon
  set V₁ := optValue L e₁ with hV1
  set V₂ := optValue L e₂ with hV2
  have V1t : V₁ ≠ ⊤ := optValue_ne_top hL he₁
  have V2t : V₂ ≠ ⊤ := optValue_ne_top hL he₂
  set d : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹ with hd
  have dpos : ∀ n, 0 < d n := fun n => ENNReal.inv_pos.2 (by simp)
  have d1 : ∀ n, d n ≤ 1 := fun n => ENNReal.inv_le_one.2 le_add_self
  have d0 : Tendsto d atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [hd]
  choose κ mk hdp hdp1 w1 w2 using fun n => hcon (d n) (dpos n)
  have lim : ∀ V : ℝ≥0∞, Tendsto (fun n => V + d n) atTop (𝓝 V) := by
    intro V
    have := (tendsto_const_nhds (x := V)).add d0
    rwa [add_zero] at this
  have cost1 : ∀ n t, ∫⁻ y, ENNReal.ofReal (L |y.1 - t|) ∂κ n t ≤ V₁ + d n := by
    intro n t
    have hm : Measurable fun y : ℝ => ENNReal.ofReal (L |y - t|) :=
      (measurable_lossAbs hL).comp (measurable_id.sub_const t)
    have := le_iSup (fun u => ∫⁻ y, ENNReal.ofReal (L |y - u|) ∂(κ n u).map Prod.fst) t
    rw [lintegral_map hm measurable_fst] at this
    exact this.trans (w1 n).le
  have cost2 : ∀ n t, ∫⁻ y, ENNReal.ofReal (L |y.2 - t|) ∂κ n t ≤ V₂ + d n := by
    intro n t
    have hm : Measurable fun y : ℝ => ENNReal.ofReal (L |y - t|) :=
      (measurable_lossAbs hL).comp (measurable_id.sub_const t)
    have := le_iSup (fun u => ∫⁻ y, ENNReal.ofReal (L |y - u|) ∂(κ n u).map Prod.snd) t
    rw [lintegral_map hm measurable_snd] at this
    exact this.trans (w2 n).le
  obtain ⟨lam, hsj, hs1, hc1, hc2⟩ := limit_of_averages hL κ
    (C := ENNReal.ofReal (Real.exp e₂)) (C₁ := ENNReal.ofReal (Real.exp e₁))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hdp hdp1
    (b₁ := fun n => V₁ + d n) (b₂ := fun n => V₂ + d n) (lim V₁) (lim V₂)
    (B := V₁ + V₂ + 1) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨V1t, V2t⟩, ENNReal.one_ne_top⟩)
    (fun n => add_le_add le_self_add (d1 n)) (fun n => add_le_add le_add_self (d1 n))
    cost1 cost2
  have P1 : IsProbabilityMeasure ((lam : Measure (ℝ × ℝ)).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have P2 : IsProbabilityMeasure ((lam : Measure (ℝ × ℝ)).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hs2 : ShiftBound (ENNReal.ofReal (Real.exp e₂)) id
      ((lam : Measure (ℝ × ℝ)).map Prod.snd) := by
    intro s hs A hA
    have hA' : MeasurableSet ((id s + ·) ⁻¹' A) := measurable_const_add s hA
    rw [Measure.map_apply measurable_snd hA', Measure.map_apply measurable_snd hA]
    exact hsj s hs _ (measurable_snd hA)
  have E1 := ((optimal_additive hL he₁).2.2.2 _ P1 ((isDP_additive_iff _ _).2 hs1)).2 hc1
  have E2 := ((optimal_additive hL he₂).2.2.2 _ P2 ((isDP_additive_iff _ _).2 hs2)).2 hc2
  have rel := isRelease_shiftKernel (lam : Measure (ℝ × ℝ)) E1 E2 hsj
  have rel' : IsRelease (shiftKernel (lam : Measure (ℝ × ℝ)))
      (staircase (Real.exp (-e₁)) (gOpt L (Real.exp (-e₁))))
      (staircase (Real.exp (-e₂)) (gOpt L (Real.exp (-e₂))))
      (-Real.log (Real.exp (-e₂))) := by
    rwa [Real.log_exp, neg_neg]
  have := (classification (expneg_mem he₁) (expneg_mem he₂)
    (Ioo_subset_Icc_self (isThreshold_gOpt hL (expneg_mem he₁)).1)
    (isThreshold_gOpt hL (expneg_mem he₂)).1 hirr).1 ⟨_, rel'⟩
  have := Real.exp_injective this.1
  linarith

/-- **Corollary B.** If `0 < e₁ < e₂` and `g_L(e^-e₂)` is irrational, no release has `(Y₁,Y₂)`
jointly `e₂`-DP,
`Y₁` `e₁`-DP and both answers worst case optimal. -/
theorem no_optimal_release {L : ℝ → ℝ} (hL : IsLoss L) {e₁ e₂ : ℝ} (he₁ : 0 < e₁) (h : e₁ < e₂)
    (hirr : Irrational (gOpt L (Real.exp (-e₂)))) :
    ¬ ∃ κ : Kernel ℝ (ℝ × ℝ), IsMarkovKernel κ ∧ IsDP e₂ κ
      ∧ IsDP e₁ (fun u => (κ u).map Prod.fst)
      ∧ worstCost L (fun u => (κ u).map Prod.fst) ≤ optValue L e₁
      ∧ worstCost L (fun u => (κ u).map Prod.snd) ≤ optValue L e₂ := by
  rintro ⟨κ, mk, hdp, hdp1, w1, w2⟩
  obtain ⟨c, c0, hc⟩ := excess_cost hL he₁ h hirr
  have key : ∀ {V W : ℝ≥0∞}, V ≠ ⊤ → W ≤ V → ¬ V + c ≤ W := by
    intro V W hV hW hle
    exact not_lt.2 (hle.trans hW) (ENNReal.lt_add_right hV c0.ne')
  rcases hc κ mk hdp hdp1 with h1 | h2
  · exact key (optValue_ne_top hL he₁) w1 h1
  · exact key (optValue_ne_top hL (he₁.trans h)) w2 h2

/-! ### The absolute loss -/

lemma isLoss_id : IsLoss id := by
  refine ⟨continuousOn_id, strictMono_id.strictMonoOn _, fun x hx => hx, tendsto_id,
    fun q hq => ?_⟩
  have h : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have b := summable_geometric_of_norm_lt_one h
  refine (a.add b).congr fun k => ?_
  simp only [pow_one, id]
  ring

lemma lossW_id {q x : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    lossW id q x = x + q / (1 - q) := by
  have h : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one h)
  have b := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left x
  have : HasSum (fun k : ℕ => q ^ k * (x + k)) (x * (1 - q)⁻¹ + q / (1 - q) ^ 2) := by
    refine (b.add a).congr_fun fun k => ?_
    ring
  unfold lossW
  simp only [clamp_eq hx, id]
  rw [this.tsum_eq]
  have : 1 - q ≠ 0 := by linarith [hq.2]
  field_simp

/-- For the absolute loss the optimal noise at level `e` is `V(e^-e, 1/(1+e^{e/2}))`. -/
lemma isThreshold_gammaAbs {e : ℝ} (he : 0 < e) :
    IsThreshold id (Real.exp (-e)) (gammaAbs e) := by
  have hq := expneg_mem he
  set q := Real.exp (-e) with hqd
  set c := gammaAbs e with hc
  have cI := gammaAbs_mem he
  rw [← hc] at cI
  refine ⟨cI, ?_⟩
  have quad : (1 - q) * c ^ 2 + 2 * q * c - q = 0 := by
    have u : q = (Real.exp (e / 2))⁻¹ ^ 2 := by
      rw [hqd, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have w0 := Real.exp_pos (e / 2)
    rw [hc, gammaAbs, u]
    generalize Real.exp (e / 2) = w at w0 ⊢
    have : 1 + w ≠ 0 := by positivity
    have := w0.ne'
    field_simp
    ring
  have int : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      ∫ x in a..b, lossW id q x = (b ^ 2 - a ^ 2) / 2 + q / (1 - q) * (b - a) := by
    intro a b ha hb hab
    have : ∫ x in a..b, lossW id q x = ∫ x in a..b, (x + q / (1 - q)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      exact lossW_id hq ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    rw [this, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have c' := Ioo_subset_Icc_self cI
  rw [int 0 c (left_mem_Icc.2 zero_le_one) c' c'.1, int c 1 c' (right_mem_Icc.2 zero_le_one) c'.2,
    lossW_id hq c']
  have : 1 - q ≠ 0 := by linarith [hq.2]
  field_simp
  linear_combination (-(1 - q)) * quad

lemma gOpt_id {e : ℝ} (he : 0 < e) : gOpt id (Real.exp (-e)) = gammaAbs e := by
  have hq := expneg_mem he
  have th := isThreshold_gOpt isLoss_id hq
  have ta := isThreshold_gammaAbs he
  have P := isProbabilityMeasure_staircase hq (Ioo_subset_Icc_self ta.1)
  have P' := isProbabilityMeasure_staircase hq (Ioo_subset_Icc_self th.1)
  have dp : IsDP e (additive (staircase (Real.exp (-e)) (gammaAbs e))) := by
    rw [isDP_additive_iff, ofReal_exp_eq]
    exact staircase_shiftBound hq.1 hq.2
  have opt := (optimal_additive isLoss_id he).2.2.2 _ P dp
  have le : cost id (staircase (Real.exp (-e)) (gammaAbs e)) ≤ optValue id e := by
    have low : ENNReal.ofReal (lossW id (Real.exp (-e)) (gammaAbs e))
        ≤ cost id (staircase (Real.exp (-e)) (gOpt id (Real.exp (-e)))) := by
      have mv := (staircase_eq_withDensity (Real.exp (-e)) (gOpt id (Real.exp (-e)))).symm
      have : IsProbabilityMeasure (volume.withDensity
          (stairDensity (Real.exp (-e)) (gOpt id (Real.exp (-e))))) := by rwa [mv]
      have := (cost_bound isLoss_id hq ta (measurable_stairDensity _ _)
        (by rw [mv]; exact staircase_shiftBound hq.1 hq.2)).1
      rwa [mv] at this
    rw [cost_staircase isLoss_id hq ta]
    exact low
  exact staircase_injOn hq th.1 ta.1 (opt.2 le).symm

/-- `AbsRelease` is exactly a release of the two optimal noises for the absolute loss. -/
lemma absRelease_iff_optimal {e₁ e₂ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    AbsRelease e₁ e₂ ↔ ∃ κ : Kernel ℝ (ℝ × ℝ),
      IsRelease κ (staircase (Real.exp (-e₁)) (gOpt id (Real.exp (-e₁))))
        (staircase (Real.exp (-e₂)) (gOpt id (Real.exp (-e₂)))) e₂ := by
  rw [gOpt_id he₁, gOpt_id he₂]
  rfl

/-- The irrationality hypothesis of Corollary B can be met: absolute loss at `e = log 2`. -/
lemma irrational_gOpt_example : Irrational (gOpt id (Real.exp (-Real.log 2))) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hs : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  rw [gOpt_id h2, gammaAbs, hs]
  have h := irrational_sqrt_two.ratCast_add 1
  rw [Rat.cast_one] at h
  exact h.inv


end

end AppliedTheorems.StaircaseLosslessRelease
