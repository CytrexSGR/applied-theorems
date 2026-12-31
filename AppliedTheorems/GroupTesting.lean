import Mathlib

/-!
# A bivariate Poisson inequality for threshold group testing (Conjecture 1.2)

Source: R. van der Hofstad, N. Müller, C. Riddlesden, An information-theoretic analysis of
threshold group testing, arXiv:2606.11353v3, Conjecture 1.2.

## Statement

`H(x) = -x log x - (1 - x) log (1 - x)` (natural logarithm). For `r > 0`
`c₁(r) = 1 / H(P(Po(r) ≤ t - 1))`,
`c₂(r, θ) = θ / (-(1 - θ) r log (1 - P(Po(r) = t - 1)))`,
`c_inf = inf_{r > 0} max (c₁ r) (c₂ r θ)`, and `r*` is a minimiser.
Let `E ~ Po(r*)`, `B ~ Po(α r*)`, `X₁, X₂ ~ Po((1 - α) r*)` be independent,
`q = P(E ≤ t - 1)` and `p = P(B + max X₁ X₂ ≤ t - 1)`.

Conjecture 1.2: for every integer `t ≥ 2` and all `c > c_inf`, the function
`α ↦ 1 - α + c (q log (p / q) + (1 - q) log ((1 - 2 q + p) / (1 - q)))`
is negative on `(0, 1)`.

## What is proved

The whole conjecture: `conjecture_1_2 : Conjecture12`, for every `t ≥ 2`, every `θ ∈ (0, 1)`
and every minimiser `r*`. The minimiser exists (`exists_optimal_rate`), so the statement is
not vacuous. Also the stronger inequality `p < q ^ (2 - α)` for all `r ∈ [t - 1, t]`,
condition (9) of the source (`pProb_lt_rpow_of_mem`).
Uniqueness of the minimiser (a lemma of the source) is not needed and not proved.
The parameter `θ` is restricted to `(0, 1)`, as in the source.

## Proof idea

Write `s = t - 1` and `q(r) = P(Po(r) ≤ s)`.

1. Location of `r*`. The central limit theorem gives `P(Po(n) ≤ n) → 1/2`; monotonicity in `n`
   then gives the median bounds `q(s) ≥ 1/2` and `q(s + δ) ≤ 1/2`, `4/5 ≤ δ ≤ 1` (for `s = 1`
   the shift `δ = 7/10` is computed directly). They imply `s ≤ r* ≤ s + 1` and `q(r*) ≤ 1/2`.
2. It suffices to show `p < q ^ (2 - α)` (the reduction of the source).
3. With `P(α) = α ^ s Λ(r (1 - α)² / α)`, `Λ(z) = Σ_j (s choose j) z ^ j / j!`, one has
   `∂α p = r Σ_b P(B = b) P(X = s - b)²`, and the sum is a constant times
   `exp (α r) P(α)`. So `f(α) = log p - (2 - α) log q` vanishes at `α = 0, 1`, and `f < 0`
   inside follows from `f'(0) < 0` and the fact that `r + P'/P + log q` changes sign at most
   once.
4. `f'(0) < 0` is the inequality `r (P(Po(r) = s) / q)² < -log q` on `[s, s + 1]`.
5. For `s ≥ 2` and `r` in `[s, s + 1]`, `P` is log-convex on `(0, 1)`: `v = z Λ'/Λ` satisfies a
   Riccati equation (from Laguerre's
   differential equation), and is compared with the positive root of an explicit quadratic.
   The sign conditions are polynomial inequalities with integer coefficients, certified by
   non-negativity of the coefficients after substitutions, checked by the kernel
   (`decide +kernel`). For `s = 1` the single sign change follows from convexity of a quadratic.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal Nat

namespace AppliedTheorems.GroupTesting

/-! ### The objects of the source -/

/-- The Poisson law with a real rate (negative rates are read as `0`, they never occur below). -/
noncomputable def poissonLaw (r : ℝ) : Measure ℕ := poissonMeasure r.toNNReal

instance (r : ℝ) : IsProbabilityMeasure (poissonLaw r) := by
  unfold poissonLaw; infer_instance

/-- `q(r) = P(Po(r) ≤ t - 1)`. -/
noncomputable def qProb (t : ℕ) (r : ℝ) : ℝ := (poissonLaw r).real {e | e ≤ t - 1}

/-- `p(r, α) = P(B + max X₁ X₂ ≤ t - 1)` for independent `B ~ Po(α r)` and
`X₁, X₂ ~ Po((1 - α) r)`. The sample point is `(B, X₁, X₂)`. -/
noncomputable def pProb (t : ℕ) (r α : ℝ) : ℝ :=
  ((poissonLaw (α * r)).prod
      ((poissonLaw ((1 - α) * r)).prod (poissonLaw ((1 - α) * r)))).real
    {ω : ℕ × ℕ × ℕ | ω.1 + max ω.2.1 ω.2.2 ≤ t - 1}

/-- `c₁(r) = 1 / H(P(Po(r) ≤ t - 1))`, with `H` the binary entropy to base `e`. -/
noncomputable def c1 (t : ℕ) (r : ℝ) : ℝ := 1 / Real.binEntropy (qProb t r)

/-- `c₂(r, θ) = θ / (-(1 - θ) r log(1 - P(Po(r) = t - 1)))`. -/
noncomputable def c2 (t : ℕ) (r θ : ℝ) : ℝ :=
  θ / (-(1 - θ) * r * Real.log (1 - (poissonLaw r).real {t - 1}))

/-- `r ↦ max (c₁ r) (c₂ r θ)`. -/
noncomputable def cost (t : ℕ) (θ r : ℝ) : ℝ := max (c1 t r) (c2 t r θ)

/-- `c_inf = inf_{r > 0} max (c₁ r) (c₂ r θ)`. -/
noncomputable def cInf (t : ℕ) (θ : ℝ) : ℝ := sInf (cost t θ '' Set.Ioi 0)

/-- `rs` is a minimiser `r*` of `r ↦ max (c₁ r) (c₂ r θ)` over `r > 0`. -/
def IsOptimalRate (t : ℕ) (θ rs : ℝ) : Prop :=
  0 < rs ∧ ∀ r, 0 < r → cost t θ rs ≤ cost t θ r

/-- The function of Conjecture 1.2, equation (3). -/
noncomputable def W (t : ℕ) (rs c α : ℝ) : ℝ :=
  1 - α + c * (qProb t rs * Real.log (pProb t rs α / qProb t rs)
    + (1 - qProb t rs) *
      Real.log ((1 - 2 * qProb t rs + pProb t rs α) / (1 - qProb t rs)))

/-- Conjecture 1.2 of van der Hofstad, Müller and Riddlesden. -/
def Conjecture12 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ rs : ℝ, IsOptimalRate t θ rs →
    ∀ c : ℝ, cInf t θ < c → ∀ α : ℝ, 0 < α → α < 1 → W t rs c α < 0

/-! ### Poisson weights -/

/-- `P(Po(x) = k)`. -/
noncomputable def pm (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / k !

/-- `P(Po(x) ≤ n)`. -/
noncomputable def cdf (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), pm x k

lemma pm_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pm x k := by
  unfold pm; positivity

lemma pm_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < pm x k := by
  unfold pm; positivity

lemma cdf_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < cdf x n :=
  sum_pos (fun k _ => pm_pos hx k) ⟨0, by simp⟩

lemma cdf_succ (x : ℝ) (n : ℕ) : cdf x (n + 1) = cdf x n + pm x (n + 1) := by
  unfold cdf; rw [sum_range_succ]

lemma pm_succ (x : ℝ) (k : ℕ) : pm x (k + 1) = pm x k * x / (k + 1) := by
  unfold pm
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma cdf_lt_one {x : ℝ} (hx : 0 < x) (n : ℕ) : cdf x n < 1 := by
  have h1 : cdf x (n + 1) ≤ 1 := by
    have h := hasSum_one_poissonMeasure x.toNNReal
    rw [Real.coe_toNNReal x hx.le] at h
    exact sum_le_hasSum (range (n + 1 + 1)) (fun k _ => pm_nonneg hx.le k) h
  rw [cdf_succ] at h1
  linarith [pm_pos hx (n + 1)]

lemma hasDerivAt_pm_zero (x : ℝ) : HasDerivAt (fun y => pm y 0) (-pm x 0) x := by
  have h := (hasDerivAt_neg x).exp
  simpa [pm] using h

lemma hasDerivAt_pm_succ (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => pm y (k + 1)) (pm x k - pm x (k + 1)) x := by
  have h := ((hasDerivAt_neg x).exp.mul (hasDerivAt_pow (k + 1) x)).div_const ((k + 1) ! : ℝ)
  refine h.congr_deriv ?_
  unfold pm
  rw [Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDerivAt_cdf (x : ℝ) (n : ℕ) : HasDerivAt (fun y => cdf y n) (-pm x n) x := by
  induction n with
  | zero => simpa [cdf] using hasDerivAt_pm_zero x
  | succ n ih =>
    have h := ih.add (hasDerivAt_pm_succ x n)
    have e : (fun y => cdf y (n + 1)) = fun y => cdf y n + pm y (n + 1) := by
      funext y; exact cdf_succ y n
    rw [e]
    exact h.congr_deriv (by ring)

lemma cdf_antitone (n : ℕ) : StrictAntiOn (fun x => cdf x n) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ => (hasDerivAt_cdf x n).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ici] at hx
  rw [(hasDerivAt_cdf x n).deriv]
  exact neg_neg_of_pos (pm_pos hx n)

/-- The mode in the rate: `x ↦ P(Po(x) = n)` decreases on `[n, ∞)`. -/
lemma pm_antitone_rate (n : ℕ) (hn : 1 ≤ n) : AntitoneOn (fun x => pm x n) (Set.Ici (n : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (hasDerivAt_pm_succ x k).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_pm_succ x k).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  rw [interior_Ici] at hx
  rw [(hasDerivAt_pm_succ x k).deriv]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hx' : ((k : ℝ) + 1) < x := by simpa using hx
  have h0 : 0 ≤ pm x k := pm_nonneg (by linarith) k
  rw [pm_succ, sub_nonpos, le_div_iff₀ hk]
  exact mul_le_mul_of_nonneg_left hx'.le h0

lemma poissonLaw_real_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (poissonLaw r).real {e | e ≤ n} = cdf r n := by
  have e : {e : ℕ | e ≤ n} = (range (n + 1) : Set ℕ) := by
    ext; simp
  rw [e, ← sum_measureReal_singleton]
  refine sum_congr rfl (fun k _ => ?_)
  rw [poissonLaw, poissonMeasure_real_singleton, Real.coe_toNNReal r hr]
  rfl

lemma poissonLaw_real_singleton {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (poissonLaw r).real {n} = pm r n := by
  rw [poissonLaw, poissonMeasure_real_singleton, Real.coe_toNNReal r hr]
  rfl

lemma qProb_eq {r : ℝ} (hr : 0 ≤ r) (t : ℕ) : qProb t r = cdf r (t - 1) :=
  poissonLaw_real_le hr _

lemma pProb_eq {r α : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ α) (h1 : α ≤ 1) (t : ℕ) :
    pProb t r α = ∑ b ∈ range (t - 1 + 1), pm (α * r) b * cdf ((1 - α) * r) (t - 1 - b) ^ 2 := by
  have hx : 0 ≤ α * r := mul_nonneg h0 hr
  have hy : 0 ≤ (1 - α) * r := mul_nonneg (by linarith) hr
  unfold pProb
  generalize t - 1 = s
  have e : {ω : ℕ × ℕ × ℕ | ω.1 + max ω.2.1 ω.2.2 ≤ s} =
      ⋃ b ∈ range (s + 1), ({b} : Set ℕ) ×ˢ ({e | e ≤ s - b} ×ˢ {e | e ≤ s - b}) := by
    ext ⟨b, x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_range, Set.mem_prod, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro h
      exact ⟨b, by omega, rfl, by omega, by omega⟩
    · rintro ⟨c, hc, rfl, hx, hy⟩
      omega
  rw [e, measureReal_biUnion_finset]
  · refine sum_congr rfl (fun b _ => ?_)
    rw [measureReal_prod_prod, measureReal_prod_prod, poissonLaw_real_singleton hx,
      poissonLaw_real_le hy, sq]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 (fun ω h1' h2' => hab ?_)
    rw [Set.mem_prod] at h1' h2'
    exact (Set.mem_singleton_iff.1 h1'.1).symm.trans (Set.mem_singleton_iff.1 h2'.1)
  · exact fun b _ => MeasurableSet.of_discrete

/-! ### The central limit theorem gives `P(Po(n) ≤ n) → 1/2` -/

lemma hasSum_poisson_one :
    HasSum (fun n : ℕ => Real.exp (-1) / n ! * ((n : ℝ) - 1)) 0 ∧
      HasSum (fun n : ℕ => Real.exp (-1) / n ! * ((n : ℝ) - 1) ^ 2) 1 := by
  set a : ℕ → ℝ := fun n => Real.exp (-1) / n ! with ha
  have h0 : HasSum a 1 := by
    have h := hasSum_one_poissonMeasure 1
    simpa [ha] using h
  have r1 : ∀ n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℝ) = a n := by
    intro n
    have : (n ! : ℝ) ≠ 0 := by positivity
    simp only [ha, Nat.factorial_succ]
    push_cast
    field_simp
  have h1 : HasSum (fun n => a n * (n : ℝ)) 1 := by
    have := (hasSum_nat_add_iff (f := fun n => a n * (n : ℝ)) (g := 1) 1).1
      (by simpa only [r1] using h0)
    simpa using this
  have r2 : ∀ n : ℕ, a (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) = a n := by
    intro n
    have e : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, ← mul_assoc, r1 (n + 1), r1 n]
  have h2 : HasSum (fun n => a n * ((n : ℝ) * ((n : ℝ) - 1))) 1 := by
    have := (hasSum_nat_add_iff (f := fun n => a n * ((n : ℝ) * ((n : ℝ) - 1))) (g := 1) 2).1
      (by simpa only [r2] using h0)
    simpa [sum_range_succ] using this
  constructor
  · have := h1.sub h0
    rw [sub_self] at this
    refine this.congr_fun (fun n => ?_)
    simp only [ha]; ring
  · have := (h2.sub h1).add h0
    rw [sub_self, zero_add] at this
    refine this.congr_fun (fun n => ?_)
    simp only [ha]; ring

lemma gaussian_Iic_zero : (gaussianReal 0 1) (Set.Iic (0 : ℝ)) = 2⁻¹ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsym : (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) = (gaussianReal 0 1) (Set.Iic (0 : ℝ)) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    have e : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext x; simp
    rw [e]
    exact measure_congr Ioi_ae_eq_Ici
  have h := measure_add_measure_compl (μ := gaussianReal 0 1) (s := Set.Iic (0 : ℝ))
    measurableSet_Iic
  rw [Set.compl_Iic, hsym, measure_univ, ← two_mul] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

lemma tendsto_cdf_diag : Tendsto (fun n : ℕ => cdf (n : ℝ) n) atTop (𝓝 (1 / 2)) := by
  obtain ⟨Ω, _, P, X, hXm, hXl, hind, hP⟩ := exists_iid ℕ (poissonMeasure 1)
  set Y : ℕ → Ω → ℝ := fun i ω => (X i ω : ℝ) - 1 with hY
  have hint : ∀ f : ℕ → ℝ, ∫ ω, f (X 0 ω) ∂P = ∑' n, Real.exp (-1) / n ! * f n := by
    intro f
    have h := (hXl 0).integral_comp (f := f) (by exact Measurable.of_discrete.aestronglyMeasurable)
    rw [show (fun ω => f (X 0 ω)) = f ∘ X 0 from rfl, h, integral_poissonMeasure]
    simp
  have m0 : P[Y 0] = 0 :=
    (hint (fun n : ℕ => (n : ℝ) - 1)).trans hasSum_poisson_one.1.tsum_eq
  have m1 : P[Y 0 ^ 2] = 1 :=
    (hint (fun n : ℕ => ((n : ℝ) - 1) ^ 2)).trans hasSum_poisson_one.2.tsum_eq
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ (n : ℕ) => (n : ℝ) - 1) (fun _ => Measurable.of_discrete)
  have hid : ∀ i, IdentDistrib (Y i) (Y 0) P P := by
    intro i
    have h : IdentDistrib (X i) (X 0) P P :=
      ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [(hXl i).map_eq, (hXl 0).map_eq]⟩
    exact h.comp (u := fun n : ℕ => (n : ℝ) - 1) Measurable.of_discrete
  have clt := tendstoInDistribution_inv_sqrt_mul_sum (Y := id) (P' := gaussianReal 0 1)
    HasLaw.id m0 m1 hindY hid
  have hsum : ∀ n : ℕ, 1 ≤ n → HasLaw (fun ω => ∑ k ∈ range n, X k ω) (poissonMeasure n) P := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using hXl 0
    | succ n _ ih =>
      have hi : IndepFun (fun ω => ∑ k ∈ range n, X k ω) (X n) P := by
        have h := hind.indepFun_finsetSum_of_notMem hXm (s := range n) (i := n) (by simp)
        have e : (∑ j ∈ range n, X j) = fun ω => ∑ k ∈ range n, X k ω := by
          funext ω; simp
        rwa [e] at h
      have h := hi.hasLaw_add_poissonMeasure ih (hXl n)
      have e : (fun ω => ∑ k ∈ range (n + 1), X k ω) = (fun ω => ∑ k ∈ range n, X k ω) + X n := by
        funext ω; simp [sum_range_succ]
      rw [e, Nat.cast_succ]
      exact h
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' clt.tendsto
    (E := Set.Iic (0 : ℝ)) (by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp [frontier_Iic])
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id, gaussian_Iic_zero] at key
  have key' := (ENNReal.tendsto_toReal (by simp)).comp key
  have half : (2⁻¹ : ENNReal).toReal = 1 / 2 := by simp
  rw [half] at key'
  refine key'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hm : AEMeasurable (fun ω => (√n)⁻¹ * ∑ k ∈ range n, Y k ω) P :=
    clt.forall_aemeasurable n
  have e : (fun ω => (√n)⁻¹ * ∑ k ∈ range n, Y k ω) ⁻¹' Set.Iic 0
      = (fun ω => ∑ k ∈ range n, X k ω) ⁻¹' {e | e ≤ n} := by
    ext ω
    have hs : ∑ k ∈ range n, Y k ω = ((∑ k ∈ range n, X k ω : ℕ) : ℝ) - n := by
      simp [hY, sum_sub_distrib]
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, hs]
    rw [← div_eq_inv_mul, div_le_iff₀ hn', zero_mul, sub_nonpos, Nat.cast_le]
  show ((P.map (fun ω => (√n)⁻¹ * ∑ k ∈ range n, Y k ω)) (Set.Iic 0)).toReal = cdf n n
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic, e,
    ← Measure.map_apply_of_aemeasurable (hsum n hn).aemeasurable MeasurableSet.of_discrete,
    (hsum n hn).map_eq]
  have h := poissonLaw_real_le (r := (n : ℝ)) (by positivity) n
  rw [poissonLaw, Real.toNNReal_natCast] at h
  exact h

/-! ### Median bounds -/

lemma log_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : Real.log (1 - y) ≤ -y - y ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  have h2 := sum_le_hasSum (range 2) (fun n _ => by positivity) h
  norm_num [sum_range_succ] at h2
  linarith

lemma exp_le_cubic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 16 / 25) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 5 := by
  have h := Real.exp_bound' h0 (by linarith) (n := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  have : y ^ 4 ≤ y ^ 3 * (16 / 25) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [pow_nonneg h0 3]

/-- `P(Po(n + 1) ≤ n + 1) ≤ P(Po(n) ≤ n)`. -/
lemma cdf_diag_succ_le (n : ℕ) (hn : 1 ≤ n) :
    cdf ((n : ℝ) + 1) (n + 1) ≤ cdf (n : ℝ) n := by
  set G : ℝ → ℝ := fun u => cdf ((n : ℝ) + u) n + u * pm ((n : ℝ) + 1) n with hG
  have hd : ∀ u, HasDerivAt G (-pm ((n : ℝ) + u) n + pm ((n : ℝ) + 1) n) u := by
    intro u
    have h1 := (hasDerivAt_cdf ((n : ℝ) + u) n).comp_const_add (n : ℝ) u
    have h2 := (hasDerivAt_id u).mul_const (pm ((n : ℝ) + 1) n)
    exact (h1.add h2).congr_deriv (by ring)
  have hmono : AntitoneOn G (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    have := pm_antitone_rate n hn (a := (n : ℝ) + u) (b := (n : ℝ) + 1)
      (Set.mem_Ici.2 (by linarith [hu.1])) (Set.mem_Ici.2 (by linarith))
      (by linarith [hu.2])
    simp only at this
    linarith
  have h := hmono (a := 0) (b := 1) (by simp) (by simp) zero_le_one
  simp only [hG, add_zero, zero_mul, one_mul] at h
  have e : pm ((n : ℝ) + 1) (n + 1) = pm ((n : ℝ) + 1) n := by
    rw [pm_succ, mul_div_cancel_right₀]
    positivity
  rw [cdf_succ, e]
  exact h

lemma half_le_cdf_diag (n : ℕ) (hn : 1 ≤ n) : 1 / 2 ≤ cdf (n : ℝ) n := by
  refine le_of_tendsto tendsto_cdf_diag ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Nat.cast_succ]
    exact (cdf_diag_succ_le k (le_trans hn hk)).trans ih

lemma cdf_shift_le_succ (s : ℕ) (hs : 1 ≤ s) {δ : ℝ} (h0 : 4 / 5 ≤ δ) (h1 : δ ≤ 1) :
    cdf ((s : ℝ) + δ) s ≤ cdf ((s : ℝ) + 1 + δ) (s + 1) := by
  set N : ℝ := (s : ℝ) + 1 + δ with hN
  set c : ℝ := (1 + δ) / N with hc
  set e : ℝ := (s : ℝ) / (2 * N ^ 2) with he
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hNpos : 0 < N := by rw [hN]; linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hNpos.le
  have he0 : 0 ≤ e := by positivity
  have hce : c - e ≤ 16 / 25 := by
    have : c - e = (2 * (1 + δ) * N - s) / (2 * N ^ 2) := by
      rw [hc, he]; field_simp
    rw [this, div_le_iff₀ (by positivity), hN]
    nlinarith [mul_nonneg (sub_nonneg.2 hs') (sub_nonneg.2 h1), sq_nonneg ((s : ℝ) - 1),
      mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]
  have hec : e ≤ c := by
    have : c - e = (2 * (1 + δ) * N - s) / (2 * N ^ 2) := by
      rw [hc, he]; field_simp
    have h2 : 0 ≤ c - e := by
      rw [this]
      refine div_nonneg ?_ (by positivity)
      rw [hN]; nlinarith
    linarith
  set Φ : ℝ → ℝ := fun v => v + c * v ^ 2 / 2 - e * v ^ 3 / 3 + c ^ 2 * v ^ 3 / 6
    - c * e * v ^ 4 / 4 + e ^ 2 * v ^ 5 / 10 + c ^ 3 * v ^ 4 / 20 with hΦ
  set ψ : ℝ → ℝ := fun v => 1 + c * v - e * v ^ 2 + c ^ 2 * v ^ 2 / 2 - c * e * v ^ 3
    + e ^ 2 * v ^ 4 / 2 + c ^ 3 * v ^ 3 / 5 with hψ
  have hΦd : ∀ v, HasDerivAt Φ (ψ v) v := by
    intro v
    have h := ((((((hasDerivAt_id v).add (((hasDerivAt_pow 2 v).const_mul c).div_const 2)).sub
      (((hasDerivAt_pow 3 v).const_mul e).div_const 3)).add
      (((hasDerivAt_pow 3 v).const_mul (c ^ 2)).div_const 6)).sub
      (((hasDerivAt_pow 4 v).const_mul (c * e)).div_const 4)).add
      (((hasDerivAt_pow 5 v).const_mul (e ^ 2)).div_const 10)).add
      (((hasDerivAt_pow 4 v).const_mul (c ^ 3)).div_const 20)
    refine h.congr_deriv ?_
    simp only [hψ]; push_cast; ring
  have bound : ∀ v ∈ Set.Icc (0 : ℝ) 1, pm (N - v) s ≤ pm N s * ψ v := by
    intro v hv
    obtain ⟨v0, v1⟩ := hv
    have hvN : v / N < 1 := by
      rw [div_lt_one hNpos, hN]; linarith
    have hfac : 0 < 1 - v / N := by linarith
    set y : ℝ := c * v - e * v ^ 2 with hy
    have hy0 : 0 ≤ y := by
      have : y = v * (c - e * v) := by rw [hy]; ring
      rw [this]
      refine mul_nonneg v0 (sub_nonneg.2 (le_trans ?_ hec))
      exact mul_le_of_le_one_right he0 v1
    have hy1 : y ≤ 16 / 25 := by
      have h2 : (c - e) - y = (1 - v) * (c - e * (1 + v)) := by rw [hy]; ring
      have h3 : 0 ≤ c - e * (1 + v) := by
        have h4 : e * (1 + v) ≤ e * 2 := mul_le_mul_of_nonneg_left (by linarith) he0
        have h5 : 0 ≤ c - e * 2 := by
          have : c - e * 2 = ((1 + δ) * N - s) / N ^ 2 := by
            rw [hc, he]; field_simp
          rw [this]
          refine div_nonneg ?_ (by positivity)
          rw [hN]; nlinarith
        linarith
      have := mul_nonneg (sub_nonneg.2 v1) h3
      linarith
    have hpow : (1 - v / N) ^ s * Real.exp v ≤ Real.exp y := by
      have h2 : (1 - v / N) ^ s = Real.exp (s * Real.log (1 - v / N)) := by
        rw [Real.exp_nat_mul, Real.exp_log hfac]
      rw [h2, ← Real.exp_add, Real.exp_le_exp]
      have h3 := log_one_sub_le (div_nonneg v0 hNpos.le) hvN
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ s by positivity)
      have h5 : (s : ℝ) * (-(v / N) - (v / N) ^ 2 / 2) + v = y := by
        have hsN : (s : ℝ) = N - 1 - δ := by rw [hN]; ring
        rw [hy, hc, he]
        field_simp
        rw [hsN]; ring
      linarith
    have hyψ : Real.exp y ≤ ψ v := by
      refine (exp_le_cubic hy0 hy1).trans ?_
      have h2 : y ≤ c * v := by
        have := mul_nonneg he0 (sq_nonneg v)
        linarith
      have h3 : y ^ 3 ≤ (c * v) ^ 3 := pow_le_pow_left₀ hy0 h2 3
      have h4 : ψ v = 1 + y + y ^ 2 / 2 + (c * v) ^ 3 / 5 := by
        simp only [hψ, hy]; ring
      rw [h4]; linarith
    have hpm : pm (N - v) s = pm N s * ((1 - v / N) ^ s * Real.exp v) := by
      have h2 : N - v = N * (1 - v / N) := by field_simp
      have h3 : Real.exp (-(N - v)) = Real.exp (-N) * Real.exp v := by
        rw [← Real.exp_add]; ring_nf
      unfold pm
      rw [h3, h2, mul_pow]
      ring
    rw [hpm]
    exact mul_le_mul_of_nonneg_left (hpow.trans hyψ) (pm_nonneg hNpos.le s)
  set G : ℝ → ℝ := fun u => cdf ((s : ℝ) + δ + u) s - pm N s * Φ (1 - u) with hG
  have hd : ∀ u, HasDerivAt G (-pm ((s : ℝ) + δ + u) s - pm N s * -ψ (1 - u)) u := by
    intro u
    have h2 := (hasDerivAt_cdf ((s : ℝ) + δ + u) s).comp_const_add ((s : ℝ) + δ) u
    have h3 := ((hΦd (1 - u)).comp_const_sub 1 u).const_mul (pm N s)
    exact h2.sub h3
  have hmono : MonotoneOn G (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    have h := bound (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have e1 : N - (1 - u) = (s : ℝ) + δ + u := by rw [hN]; ring
    rw [e1] at h
    linarith
  have h := hmono (a := 0) (b := 1) (by simp) (by simp) zero_le_one
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have eN : (s : ℝ) + δ + 1 = N := by rw [hN]; ring
  simp only [hG, add_zero, sub_zero, sub_self, hΦ0, mul_zero, eN] at h
  have hΦ1 : Φ 1 ≤ N / (s + 1) := by
    have h2 : N / (s + 1) - Φ 1 =
        (N / (s + 1) - (1 + c / 2 - e / 3 + c ^ 2 / 6 - c * e / 4 + e ^ 2 / 10 + c ^ 3 / 20)) := by
      simp only [hΦ]; ring
    rw [← sub_nonneg, h2]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, (s : ℝ) = 1 + k := ⟨s - 1, by ring⟩
    obtain ⟨d, hd'⟩ : ∃ d : ℝ, δ = 4 / 5 + d := ⟨δ - 4 / 5, by ring⟩
    have hk0 : 0 ≤ k := by linarith
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d ≤ 1 / 5 := by linarith
    have hNk : N = 1 + k + 1 + (4 / 5 + d) := by rw [hN, hk, hd']
    have key : N / (s + 1) - (1 + c / 2 - e / 3 + c ^ 2 / 6 - c * e / 4 + e ^ 2 / 10 + c ^ 3 / 20)
        = (120 * N ^ 5 * N - (s + 1) * (120 * N ^ 5 + 60 * (1 + δ) * N ^ 4 - 20 * s * N ^ 3
            + 20 * (1 + δ) ^ 2 * N ^ 3 - 15 * (1 + δ) * s * N ^ 2 + 3 * s ^ 2 * N
            + 6 * (1 + δ) ^ 3 * N ^ 2)) / (120 * N ^ 5 * (s + 1)) := by
      have : (s : ℝ) + 1 ≠ 0 := by positivity
      rw [hc, he]
      field_simp
      ring
    rw [key]
    refine div_nonneg ?_ (by positivity)
    rw [hNk, hk, hd']
    refine le_of_le_of_eq (b := 120*d^6 + 514*d^5*k + 1604*d^5 + 888*d^4*k^2 + 5490*d^4*k + 8580*d^4 + 774*d^3*k^3 + 35623*d^3*k^2/5 + 110247*d^3*k/5 + 115106*d^3/5 + 340*d^2*k^4 + 20848*d^2*k^3/5 + 480753*d^2*k^2/25 + 993691*d^2*k/25 + 780722*d^2/25 + 60*d*k^5 + 939*d*k^4 + 145482*d*k^3/25 + 2249448*d*k^2/125 + 3504153*d*k/125 + 11106426*d/625 + 8*k^5 + 528*k^4/5 + 68021*k^3/125 + 880163*k^2/625 + 5965956*k/3125 + 3551156/3125) (by positivity) ?_
    ring
  have hpmN : pm N (s + 1) = pm N s * (N / (s + 1)) := by
    rw [pm_succ, mul_div_assoc]
  rw [cdf_succ, hpmN]
  have := mul_le_mul_of_nonneg_left hΦ1 (pm_nonneg hNpos.le s)
  linarith

/-- `P(Po(s + δ) ≤ s) ≤ 1/2` for `4/5 ≤ δ ≤ 1`. -/
lemma cdf_shift_le_half (s : ℕ) (hs : 1 ≤ s) {δ : ℝ} (h0 : 4 / 5 ≤ δ) (h1 : δ ≤ 1) :
    cdf ((s : ℝ) + δ) s ≤ 1 / 2 := by
  refine ge_of_tendsto tendsto_cdf_diag ?_
  filter_upwards [eventually_ge_atTop s] with k hk
  have mono : cdf ((s : ℝ) + δ) s ≤ cdf ((k : ℝ) + δ) k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [Nat.cast_succ]
      exact ih.trans (cdf_shift_le_succ k (le_trans hs hk) h0 h1)
  refine mono.trans ((cdf_antitone k).antitoneOn ?_ ?_ (by linarith))
  · exact Set.mem_Ici.2 (by positivity)
  · exact Set.mem_Ici.2 (add_nonneg (by positivity) (by linarith))

/-! ### Location of the optimal rate: `r* ∈ [t - 1, t]` and `q(r*) ≤ 1/2` -/

/-- `r ↦ r log(1 - P(Po(r) = s))`. -/
noncomputable def hrate (s : ℕ) (r : ℝ) : ℝ := r * Real.log (1 - pm r s)

lemma pm_le_cdf {x : ℝ} (hx : 0 ≤ x) (s : ℕ) : pm x s ≤ cdf x s :=
  single_le_sum (fun k _ => pm_nonneg hx k) (by simp)

lemma pm_lt_one {x : ℝ} (hx : 0 < x) (s : ℕ) : pm x s < 1 :=
  (pm_le_cdf hx.le s).trans_lt (cdf_lt_one hx s)

lemma hasDerivAt_pm {x : ℝ} (hx : x ≠ 0) (s : ℕ) :
    HasDerivAt (fun y => pm y s) (pm x s * (s / x - 1)) x := by
  cases s with
  | zero => simpa using hasDerivAt_pm_zero x
  | succ k =>
    refine (hasDerivAt_pm_succ x k).congr_deriv ?_
    rw [pm_succ]
    push_cast
    field_simp

lemma hasDerivAt_hrate (s : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hrate s)
      (Real.log (1 - pm r s) + (r - s) * pm r s / (1 - pm r s)) r := by
  have h1 : 1 - pm r s ≠ 0 := (sub_pos.2 (pm_lt_one hr s)).ne'
  have h := (hasDerivAt_id r).mul (((hasDerivAt_pm hr.ne' s).const_sub 1).log h1)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma pm_diag_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : pm n n ≤ pm m m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have e : pm ((n : ℝ) + 1) (n + 1) = pm ((n : ℝ) + 1) n := by
      rw [pm_succ, mul_div_cancel_right₀]
      positivity
    rw [Nat.cast_succ, e]
    exact pm_antitone_rate n (le_trans hm hn) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 (by linarith)) (by linarith)

lemma hrate_deriv_neg_aux (s : ℕ) {r : ℝ} (hr : 0 < r)
    (h : (s : ℝ) < r → r - s + pm r s / 2 + pm r s ^ 2 / 2 < 1) :
    Real.log (1 - pm r s) + (r - s) * pm r s / (1 - pm r s) < 0 := by
  have hf0 := pm_pos hr s
  have hf1 := pm_lt_one hr s
  have h1 : 0 < 1 - pm r s := sub_pos.2 hf1
  have hlog := log_one_sub_le hf0.le hf1
  rcases le_or_gt r s with hrs | hrs
  · have h2 : (r - s) * pm r s / (1 - pm r s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf0.le) h1.le
    nlinarith
  · have h2 : (r - s) * pm r s / (1 - pm r s) < pm r s + pm r s ^ 2 / 2 := by
      rw [div_lt_iff₀ h1]
      have := mul_lt_mul_of_pos_right (h hrs) hf0
      nlinarith
    linarith

/-- There is a shift `δ` with `P(Po(s + δ) ≤ s) ≤ 1/2` such that `hrate` decreases up to
`s + δ`. -/
lemma exists_shift (s : ℕ) (hs : 1 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ cdf ((s : ℝ) + δ) s ≤ 1 / 2 ∧
      ∀ r : ℝ, 0 < r → r ≤ s + δ →
        Real.log (1 - pm r s) + (r - s) * pm r s / (1 - pm r s) < 0 := by
  have he := Real.exp_one_gt_d9
  rcases eq_or_lt_of_le hs with h1 | h2
  · subst h1
    refine ⟨7 / 10, by norm_num, by norm_num, ?_, fun r hr hrs => ?_⟩
    · have h7 : (2001 : ℝ) / 1000 ≤ Real.exp (7 / 10) := by
        have h := Real.sum_le_exp_of_nonneg (x := 7 / 10) (by norm_num) 4
        norm_num [sum_range_succ, Nat.factorial] at h
        linarith
      have h17 : (27 : ℝ) / 5 ≤ Real.exp (17 / 10) := by
        have e : Real.exp (17 / 10) = Real.exp 1 * Real.exp (7 / 10) := by
          rw [← Real.exp_add]; norm_num
        rw [e]
        nlinarith
      have e : cdf (((1 : ℕ) : ℝ) + 7 / 10) 1 = 27 / 10 / Real.exp (17 / 10) := by
        norm_num [cdf, pm, sum_range_succ, Real.exp_neg]
        ring
      rw [e, div_le_iff₀ (Real.exp_pos _)]
      linarith
    · refine hrate_deriv_neg_aux 1 hr (fun hlt => ?_)
      have hmono := pm_antitone_rate 1 le_rfl (a := ((1 : ℕ) : ℝ)) (b := r)
        (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hlt.le) hlt.le
      have h1' : pm ((1 : ℕ) : ℝ) 1 ≤ 37 / 100 := by
        have e : pm ((1 : ℕ) : ℝ) 1 = Real.exp (-1) := by simp [pm]
        rw [e]
        have := Real.exp_neg_one_lt_d9
        linarith
      have hf : pm r 1 ≤ 37 / 100 := le_trans hmono h1'
      have hf0 := (pm_pos hr 1).le
      have hrs' : r - ((1 : ℕ) : ℝ) ≤ 7 / 10 := by linarith
      nlinarith
  · refine ⟨4 / 5, by norm_num, by norm_num, cdf_shift_le_half s hs le_rfl (by norm_num),
      fun r hr hrs => ?_⟩
    refine hrate_deriv_neg_aux s hr (fun hlt => ?_)
    have hmono := pm_antitone_rate s hs (a := (s : ℝ)) (b := r)
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hlt.le) hlt.le
    have h2' : pm ((2 : ℕ) : ℝ) 2 ≤ 28 / 100 := by
      have e : pm ((2 : ℕ) : ℝ) 2 = 2 / Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num [pm, Real.exp_neg]
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    have hf : pm r s ≤ 28 / 100 :=
      le_trans hmono (le_trans (pm_diag_antitone (by norm_num) h2) h2')
    have hf0 := (pm_pos hr s).le
    have hrs' : r - (s : ℝ) ≤ 4 / 5 := by linarith
    nlinarith

lemma hrate_strictMono (s : ℕ) (hs : 1 ≤ s) :
    StrictMonoOn (hrate s) (Set.Ici ((s : ℝ) + 1)) := by
  have hpos : ∀ r : ℝ, (s : ℝ) + 1 ≤ r → 0 < r := fun r h => by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun r hr => (hasDerivAt_hrate s (hpos r hr)).continuousAt.continuousWithinAt)
    (fun r hr => ?_)
  rw [interior_Ici] at hr
  have hr0 := hpos r (le_of_lt hr)
  rw [(hasDerivAt_hrate s hr0).deriv]
  have hf0 := pm_pos hr0 s
  have h1 : 0 < 1 - pm r s := sub_pos.2 (pm_lt_one hr0 s)
  have hlog := Real.one_sub_inv_le_log_of_pos h1
  have h2 : pm r s / (1 - pm r s) < (r - s) * pm r s / (1 - pm r s) := by
    apply div_lt_div_of_pos_right _ h1
    have : (1 : ℝ) < r - s := by
      have := Set.mem_Ioi.1 hr
      linarith
    nlinarith
  have h3 : 1 - (1 - pm r s)⁻¹ = -(pm r s / (1 - pm r s)) := by
    have := h1.ne'
    field_simp
    ring
  linarith

lemma c2_eq (t : ℕ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    c2 t r θ = θ / ((1 - θ) * -hrate (t - 1) r) := by
  unfold c2 hrate
  rw [poissonLaw_real_singleton hr]
  ring_nf

lemma hrate_neg (s : ℕ) {r : ℝ} (hr : 0 < r) : hrate s r < 0 :=
  mul_neg_of_pos_of_neg hr
    (Real.log_neg (sub_pos.2 (pm_lt_one hr s)) (sub_lt_self 1 (pm_pos hr s)))

lemma c2_lt {t : ℕ} {θ r r' : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hr : 0 < r) (hr' : 0 < r')
    (h : hrate (t - 1) r' < hrate (t - 1) r) : c2 t r' θ < c2 t r θ := by
  rw [c2_eq t hr.le, c2_eq t hr'.le]
  have hθ : 0 < 1 - θ := sub_pos.2 h1
  exact div_lt_div_of_pos_left h0 (mul_pos hθ (neg_pos.2 (hrate_neg _ hr)))
    (mul_lt_mul_of_pos_left (neg_lt_neg h) hθ)

lemma binEntropy_cdf_pos {r : ℝ} (hr : 0 < r) (s : ℕ) : 0 < Real.binEntropy (cdf r s) :=
  Real.binEntropy_pos (cdf_pos hr s) (cdf_lt_one hr s)

/-- `c₁` drops when `q` moves towards `1/2` from above. -/
lemma c1_lt_of_half_le {t : ℕ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : cdf r' (t - 1) < cdf r (t - 1)) (hh : 1 / 2 ≤ cdf r' (t - 1)) : c1 t r' < c1 t r := by
  unfold c1
  rw [qProb_eq hr.le, qProb_eq hr'.le]
  refine one_div_lt_one_div_of_lt (binEntropy_cdf_pos hr _) ?_
  refine Real.binEntropy_strictAntiOn ⟨?_, (cdf_lt_one hr' _).le⟩ ⟨?_, (cdf_lt_one hr _).le⟩ h
  · norm_num at hh ⊢; linarith
  · norm_num at hh ⊢; linarith

lemma c1_lt_of_le_half {t : ℕ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : cdf r (t - 1) < cdf r' (t - 1)) (hh : cdf r' (t - 1) ≤ 1 / 2) : c1 t r' < c1 t r := by
  unfold c1
  rw [qProb_eq hr.le, qProb_eq hr'.le]
  refine one_div_lt_one_div_of_lt (binEntropy_cdf_pos hr _) ?_
  refine Real.binEntropy_strictMonoOn ⟨(cdf_pos hr _).le, ?_⟩ ⟨(cdf_pos hr' _).le, ?_⟩ h
  · norm_num at hh ⊢; linarith
  · norm_num at hh ⊢; linarith

lemma cost_lt_below {t : ℕ} (ht : 2 ≤ t) {θ r : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hr : 0 < r)
    (hq : 1 / 2 < cdf r (t - 1)) :
    ∃ r' : ℝ, r < r' ∧ cost t θ r' < cost t θ r := by
  have hs : 1 ≤ t - 1 := by omega
  obtain ⟨δ, _, _, hhalf, hneg⟩ := exists_shift (t - 1) hs
  have hlt : r < ((t - 1 : ℕ) : ℝ) + δ := by
    by_contra hcon
    rw [not_lt] at hcon
    have := (cdf_antitone (t - 1)).antitoneOn
      (Set.mem_Ici.2 (le_trans (by positivity) (show ((t - 1 : ℕ) : ℝ) + δ ≤ ((t - 1 : ℕ) : ℝ) + δ
        from le_rfl))) (Set.mem_Ici.2 hr.le) hcon
    linarith
  have ev : ∀ᶠ x in 𝓝[>] r, r < x ∧ 1 / 2 < cdf x (t - 1) ∧ x < ((t - 1 : ℕ) : ℝ) + δ := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_))
    · exact (hasDerivAt_cdf r (t - 1)).continuousAt.eventually (lt_mem_nhds hq)
    · exact gt_mem_nhds hlt
  obtain ⟨x, hx1, hx2, hx3⟩ := ev.exists
  have hx0 : 0 < x := hr.trans hx1
  refine ⟨x, hx1, max_lt_max ?_ ?_⟩
  · refine c1_lt_of_half_le hr hx0 ?_ hx2.le
    exact cdf_antitone (t - 1) (Set.mem_Ici.2 hr.le) (Set.mem_Ici.2 hx0.le) hx1
  · refine c2_lt h0 h1 hr hx0 ?_
    have anti : StrictAntiOn (hrate (t - 1)) (Set.Icc r x) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc r x)
        (fun y hy => (hasDerivAt_hrate _ (hr.trans_le hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => ?_)
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hr.trans hy.1
      rw [(hasDerivAt_hrate _ hy0).deriv]
      exact hneg y hy0 (le_of_lt (hy.2.trans hx3))
    exact anti (Set.left_mem_Icc.2 hx1.le) (Set.right_mem_Icc.2 hx1.le) hx1

lemma cost_lt_above {t : ℕ} (ht : 2 ≤ t) {θ r : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hr : ((t - 1 : ℕ) : ℝ) + 1 < r) : cost t θ (((t - 1 : ℕ) : ℝ) + 1) < cost t θ r := by
  have hs : 1 ≤ t - 1 := by omega
  have hm : 0 < ((t - 1 : ℕ) : ℝ) + 1 := by positivity
  have hr0 : 0 < r := hm.trans hr
  refine max_lt_max ?_ ?_
  · refine c1_lt_of_le_half hr0 hm ?_ (cdf_shift_le_half (t - 1) hs (by norm_num) le_rfl)
    exact cdf_antitone (t - 1) (Set.mem_Ici.2 hm.le) (Set.mem_Ici.2 hr0.le) hr
  · refine c2_lt h0 h1 hr0 hm ?_
    exact hrate_strictMono (t - 1) hs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr.le) hr

lemma optimal_rate_bounds {t : ℕ} (ht : 2 ≤ t) {θ rs : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hrs : IsOptimalRate t θ rs) :
    ((t - 1 : ℕ) : ℝ) ≤ rs ∧ rs ≤ ((t - 1 : ℕ) : ℝ) + 1 ∧ cdf rs (t - 1) ≤ 1 / 2 := by
  obtain ⟨hpos, hmin⟩ := hrs
  have hs : 1 ≤ t - 1 := by omega
  have hq : cdf rs (t - 1) ≤ 1 / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨r', h2, h3⟩ := cost_lt_below ht h0 h1 hpos hcon
    exact absurd (hmin r' (hpos.trans h2)) (not_le.2 h3)
  refine ⟨?_, ?_, hq⟩
  · by_contra hcon
    rw [not_le] at hcon
    have h2 := cdf_antitone (t - 1) (Set.mem_Ici.2 hpos.le)
      (Set.mem_Ici.2 (Nat.cast_nonneg (t - 1))) hcon
    have h3 := half_le_cdf_diag (t - 1) hs
    simp only at h2
    linarith
  · by_contra hcon
    rw [not_le] at hcon
    exact absurd (hmin _ (by positivity)) (not_le.2 (cost_lt_above ht h0 h1 hcon))

/-- The minimiser `r*` exists, so Conjecture 1.2 is not vacuous. -/
theorem exists_optimal_rate {t : ℕ} (ht : 2 ≤ t) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ rs, IsOptimalRate t θ rs := by
  have hs : 1 ≤ t - 1 := by omega
  have hsr : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hs
  set a : ℝ := ((t - 1 : ℕ) : ℝ) with ha
  have hpos : ∀ r ∈ Set.Icc a (a + 1), 0 < r := fun r hr => by linarith [hr.1]
  have hcont : ContinuousOn (cost t θ) (Set.Icc a (a + 1)) := by
    have e : Set.EqOn (cost t θ) (fun r => max (1 / Real.binEntropy (cdf r (t - 1)))
        (θ / ((1 - θ) * -hrate (t - 1) r))) (Set.Icc a (a + 1)) := by
      intro r hr
      unfold cost c1
      rw [qProb_eq (hpos r hr).le, c2_eq t (hpos r hr).le]
    refine ContinuousOn.congr ?_ e
    intro r hr
    have hr0 := hpos r hr
    have k1 : ContinuousAt (fun r => 1 / Real.binEntropy (cdf r (t - 1))) r := by
      refine continuousAt_const.div ?_ (binEntropy_cdf_pos hr0 _).ne'
      exact Real.binEntropy_continuous.continuousAt.comp (hasDerivAt_cdf r (t - 1)).continuousAt
    have k2 : ContinuousAt (fun r => θ / ((1 - θ) * -hrate (t - 1) r)) r := by
      refine continuousAt_const.div
        (continuousAt_const.mul (hasDerivAt_hrate _ hr0).continuousAt.neg) ?_
      exact (mul_pos (sub_pos.2 h1) (neg_pos.2 (hrate_neg _ hr0))).ne'
    exact Filter.Tendsto.max k1.continuousWithinAt k2.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith : a ≤ a + 1)) hcont
  refine ⟨m, hpos m hm, fun r hr => ?_⟩
  rcases lt_or_ge r a with hlt | hge
  · have hq : 1 / 2 < cdf r (t - 1) := by
      have h2 := cdf_antitone (t - 1) (Set.mem_Ici.2 hr.le)
        (Set.mem_Ici.2 (Nat.cast_nonneg (t - 1))) hlt
      have h3 := half_le_cdf_diag (t - 1) hs
      simp only [← ha] at h2 h3
      linarith
    have key : cost t θ a ≤ cost t θ r := by
      have ha0 : 0 < a := by linarith
      obtain ⟨δ, hδ, _, _, hneg⟩ := exists_shift (t - 1) hs
      rw [← ha] at hneg
      refine (max_lt_max ?_ ?_).le
      · refine c1_lt_of_half_le hr ha0 ?_ (ha ▸ half_le_cdf_diag (t - 1) hs)
        exact cdf_antitone (t - 1) (Set.mem_Ici.2 hr.le) (Set.mem_Ici.2 ha0.le) hlt
      · refine c2_lt h0 h1 hr ha0 ?_
        have anti : StrictAntiOn (hrate (t - 1)) (Set.Icc r a) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc r a)
            (fun y hy => (hasDerivAt_hrate _ (hr.trans_le hy.1)).continuousAt.continuousWithinAt)
            (fun y hy => ?_)
          rw [interior_Icc] at hy
          have hy0 : 0 < y := hr.trans hy.1
          rw [(hasDerivAt_hrate _ hy0).deriv]
          exact hneg y hy0 (by linarith [hy.2])
        exact anti (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
    exact (hmin (Set.left_mem_Icc.2 (by linarith))).trans key
  · rcases le_or_gt r (a + 1) with hle | hgt
    · exact hmin ⟨hge, hle⟩
    · exact (hmin (Set.right_mem_Icc.2 (by linarith))).trans (cost_lt_above ht h0 h1 hgt).le

lemma cInf_eq {t : ℕ} {θ rs : ℝ} (hrs : IsOptimalRate t θ rs) : cInf t θ = cost t θ rs := by
  refine IsLeast.csInf_eq ⟨⟨rs, hrs.1, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hrs.2 r hr

/-! ### Lemma A: `r h² < -log q` on `[s, s + 1]`, where `h = P(Po(r) = s) / q` -/

lemma ratio_quadratic (s : ℕ) : ∀ r : ℝ, 0 < r → (s : ℝ) ≤ r →
    (cdf r s / pm r s) ^ 2 + (2 * (r - s) - 1) * (cdf r s / pm r s) - 2 * r ≤ 0 := by
  induction s with
  | zero =>
    intro r hr _
    have e : cdf r 0 / pm r 0 = 1 := by
      rw [show cdf r 0 = pm r 0 by simp [cdf]]
      exact div_self (pm_pos hr 0).ne'
    rw [e]; push_cast; linarith
  | succ s ih =>
    intro r hr hsr
    push_cast at hsr ⊢
    have h := ih r hr (by linarith)
    set T : ℝ := cdf r s / pm r s with hT
    have hT0 : 0 < T := div_pos (cdf_pos hr s) (pm_pos hr s)
    have e : cdf r (s + 1) / pm r (s + 1) = 1 + (s + 1) * T / r := by
      have h1 := (pm_pos hr s).ne'
      have h2 : (s : ℝ) + 1 ≠ 0 := by positivity
      rw [cdf_succ, pm_succ, hT]
      field_simp
      ring
    rw [e]
    set δ : ℝ := r - (s + 1) with hδ
    have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
    have hs1 : (s : ℝ) + 1 = r - δ := by rw [hδ]; ring
    have hrδ : 0 < r - δ := by rw [← hs1]; positivity
    have e1 : 2 * (r - (s + 1)) - 1 = 2 * δ - 1 := by rw [hδ]
    have e2 : 2 * (r - (s : ℝ)) - 1 = 2 * δ + 1 := by rw [hδ]; ring
    rw [e2] at h
    rw [e1, hs1]
    set D : ℝ := Real.sqrt ((2 * δ - 1) ^ 2 + 8 * r) with hD
    have hD2 : D ^ 2 = (2 * δ - 1) ^ 2 + 8 * r := Real.sq_sqrt (by positivity)
    have hD0 : 0 ≤ D := Real.sqrt_nonneg _
    set U : ℝ := (D - (2 * δ - 1)) / 2 with hU
    have hUq : U ^ 2 + (2 * δ - 1) * U - 2 * r = 0 := by rw [hU]; nlinarith
    have hU1 : 1 ≤ U := by
      have : (2 * δ + 1) ≤ D := by
        rw [hD]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith
      rw [hU]; linarith
    have hUle : U * (2 * δ + 1) ≤ 2 * r + 1 := by
      have : D ≤ (2 * (2 * r + 1)) / (2 * δ + 1) + (2 * δ - 1) := by
        have h3 : (2 * (2 * r + 1)) / (2 * δ + 1) + (2 * δ - 1)
            = (4 * r + 1 + 4 * δ ^ 2) / (2 * δ + 1) := by
          field_simp; ring
        rw [h3, le_div_iff₀ (by positivity)]
        have h4 : (D * (2 * δ + 1)) ^ 2 ≤ (4 * r + 1 + 4 * δ ^ 2) ^ 2 := by
          rw [mul_pow, hD2]
          nlinarith [sq_nonneg (r - δ)]
        nlinarith [sq_nonneg δ, mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ 2 * δ + 1)]
      have h5 : U ≤ (2 * r + 1) / (2 * δ + 1) := by
        rw [hU]
        have : (2 * (2 * r + 1)) / (2 * δ + 1) = 2 * ((2 * r + 1) / (2 * δ + 1)) := by ring
        linarith
      rwa [le_div_iff₀ (by positivity)] at h5
    set w : ℝ := r * (U - 1) / (r - δ) with hw
    have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hr.le (by linarith)) hrδ.le
    have hQw : 0 ≤ w ^ 2 + (2 * δ + 1) * w - 2 * r := by
      have h6 : w ^ 2 + (2 * δ + 1) * w - 2 * r
          = r * δ * (2 * r + 1 - (2 * δ + 1) * U) / (r - δ) ^ 2 := by
        have h7 : U ^ 2 = 2 * r - (2 * δ - 1) * U := by linarith
        rw [hw]
        field_simp
        linear_combination r * h7
      rw [h6]
      refine div_nonneg (mul_nonneg (mul_nonneg hr.le hδ0) (by linarith)) (sq_nonneg _)
    have hTw : T ≤ w := by
      by_contra hcon
      rw [not_le] at hcon
      have : 0 < (T - w) * (T + w + (2 * δ + 1)) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hyU : 1 + (r - δ) * T / r ≤ U := by
      have := mul_le_mul_of_nonneg_left hTw hrδ.le
      have h8 : (r - δ) * w = r * (U - 1) := by rw [hw]; field_simp
      rw [h8] at this
      have h9 : (r - δ) * T / r ≤ U - 1 := by
        rw [div_le_iff₀ hr]; linarith
      linarith
    have hy1 : 1 ≤ 1 + (r - δ) * T / r := by
      have : 0 ≤ (r - δ) * T / r := div_nonneg (mul_nonneg hrδ.le hT0.le) hr.le
      linarith
    set y := 1 + (r - δ) * T / r
    have : 0 ≤ (U - y) * (U + y + (2 * δ - 1)) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- `n P(Po(n) = n)² ≤ 1 / (2 π)`. -/
lemma pm_diag_sq_le (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) * pm n n ^ 2 ≤ 1 / (2 * Real.pi) := by
  have h := Stirling.le_factorial_stirling n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n ! := by positivity
  have e : pm n n = ((n : ℝ) / Real.exp 1) ^ n / n ! := by
    unfold pm
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    ring
  have h2 : pm n n * √(2 * Real.pi * n) ≤ 1 := by
    rw [e, div_mul_eq_mul_div, div_le_one hf, mul_comm]
    exact h
  have h3 := pow_le_pow_left₀ (mul_nonneg (pm_nonneg hn0.le n) (Real.sqrt_nonneg _)) h2 2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h3
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma sq_mul_neglog_ge {q : ℝ} (h1 : 4456 / 10000 ≤ q) (h2 : q ≤ 1 / 2) :
    1 / (2 * Real.pi) < q ^ 2 * -Real.log q := by
  set q0 : ℝ := 4456 / 10000 with hq0
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => x ^ 2 * -Real.log x)
      (x * (2 * -Real.log x - 1)) x := by
    intro x hx
    refine ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    ring
  have hpos : ∀ x ∈ Set.Icc q0 (1 / 2), 0 < x := fun x hx =>
    lt_of_lt_of_le (by rw [hq0]; norm_num) hx.1
  have mono : MonotoneOn (fun x => x ^ 2 * -Real.log x) (Set.Icc q0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x (hpos x hx).ne').continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hpos x (interior_subset hx)).ne').differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    have hx0 := hpos x (Set.Ioo_subset_Icc_self hx)
    rw [(hd x hx0.ne').deriv]
    refine mul_nonneg hx0.le ?_
    have h3 : Real.log x ≤ Real.log (1 / 2) := Real.log_le_log hx0 hx.2.le
    rw [one_div, Real.log_inv] at h3
    have := Real.log_two_gt_d9
    linarith
  have h3 := mono (a := q0) (b := q) ⟨le_rfl, by rw [hq0]; norm_num⟩ ⟨h1, h2⟩ h1
  simp only at h3
  refine lt_of_lt_of_le ?_ h3
  have hlog : (805 : ℝ) / 1000 ≤ -Real.log q0 := by
    have he : Real.exp (805 / 1000) ≤ q0⁻¹ := by
      refine (Real.exp_bound' (x := 805 / 1000) (by norm_num) (by norm_num) (n := 8)
        (by norm_num)).trans ?_
      rw [hq0]; norm_num [sum_range_succ, Nat.factorial]
    have h4 := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp, Real.log_inv] at h4
  have hpi := Real.pi_gt_d4
  have h5 : 1 / (2 * Real.pi) < q0 ^ 2 * (805 / 1000) := by
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < q0 ^ 2 * (805 / 1000) * (2 * 3.1415) := by rw [hq0]; norm_num
    have h6 : (0 : ℝ) < q0 ^ 2 * (805 / 1000) := by rw [hq0]; norm_num
    nlinarith
  exact h5.trans_le (mul_le_mul_of_nonneg_left hlog (sq_nonneg _))

lemma lemmaA_end_small (n : ℕ) (S e : ℝ) (hS : cdf n (n - 1) = Real.exp (-n) * S)
    (hp : pm n (n - 1) = Real.exp (-n) * e) (hS0 : 0 < S)
    (h : S < Real.exp (n - n * (e / S) ^ 2)) :
    (n : ℝ) * (pm n (n - 1) / cdf n (n - 1)) ^ 2 < -Real.log (cdf n (n - 1)) := by
  rw [hp, hS, mul_div_mul_left _ _ (Real.exp_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) hS0.ne', Real.log_exp]
  have := Real.log_lt_log hS0 h
  rw [Real.log_exp] at this
  linarith

lemma exp_gt_of_sum {S x : ℝ} (hx : 0 ≤ x) (h : S < ∑ i ∈ range 12, x ^ i / i !) :
    S < Real.exp x :=
  h.trans_le (Real.sum_le_exp_of_nonneg hx 12)

lemma lemmaA_end (s : ℕ) (hs : 1 ≤ s) :
    ((s : ℝ) + 1) * (pm ((s : ℝ) + 1) s / cdf ((s : ℝ) + 1) s) ^ 2
      < -Real.log (cdf ((s : ℝ) + 1) s) := by
  rcases lt_or_ge s 5 with h5 | h5
  · have small : ∀ n : ℕ, ∀ S e : ℝ, cdf n (n - 1) = Real.exp (-n) * S →
        pm n (n - 1) = Real.exp (-n) * e → 0 < S → 0 ≤ (n : ℝ) - n * (e / S) ^ 2 →
        S < ∑ i ∈ range 12, ((n : ℝ) - n * (e / S) ^ 2) ^ i / i ! →
        (n : ℝ) * (pm n (n - 1) / cdf n (n - 1)) ^ 2 < -Real.log (cdf n (n - 1)) :=
      fun n S e h1 h2 h3 h4 h6 => lemmaA_end_small n S e h1 h2 h3 (exp_gt_of_sum h4 h6)
    interval_cases s
    · have h := small 2 3 2 (by norm_num [cdf, pm, sum_range_succ, Nat.factorial]; ring)
        (by norm_num [pm, Nat.factorial]) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])
      norm_num at h ⊢; exact h
    · have h := small 3 (17 / 2) (9 / 2)
        (by norm_num [cdf, pm, sum_range_succ, Nat.factorial]; ring)
        (by norm_num [pm, Nat.factorial]; ring) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])
      norm_num at h ⊢; exact h
    · have h := small 4 (71 / 3) (32 / 3)
        (by norm_num [cdf, pm, sum_range_succ, Nat.factorial]; ring)
        (by norm_num [pm, Nat.factorial]; ring) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])
      norm_num at h ⊢; exact h
    · have h := small 5 (523 / 8) (625 / 24)
        (by norm_num [cdf, pm, sum_range_succ, Nat.factorial]; ring)
        (by norm_num [pm, Nat.factorial]; ring) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])
      norm_num at h ⊢; exact h
  · set q := cdf ((s : ℝ) + 1) s with hq
    have hq2 : q ≤ 1 / 2 := cdf_shift_le_half s hs (by norm_num) le_rfl
    have hq6 : 4456 / 10000 ≤ q := by
      have base : (4456 : ℝ) / 10000 ≤ cdf (((5 : ℕ) : ℝ) + 1) 5 := by
        have e : cdf (((5 : ℕ) : ℝ) + 1) 5 = 899 / 5 / Real.exp 1 ^ 6 := by
          rw [← Real.exp_nat_mul]
          norm_num [cdf, pm, sum_range_succ, Nat.factorial, Real.exp_neg]
          ring
        rw [e, le_div_iff₀ (by positivity)]
        have h6 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6
        refine le_trans (mul_le_mul_of_nonneg_left h6 (by norm_num)) ?_
        norm_num
      have mono : cdf (((5 : ℕ) : ℝ) + 1) 5 ≤ cdf ((s : ℝ) + 1) s := by
        clear hq hq2 hs
        induction s, h5 using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih =>
          rw [Nat.cast_succ k]
          exact ih.trans (cdf_shift_le_succ k (by omega) (δ := 1) (by norm_num) le_rfl)
      exact base.trans mono
    have hq0 : 0 < q := by linarith
    have e : pm ((s : ℝ) + 1) s = pm ((s + 1 : ℕ) : ℝ) (s + 1) := by
      rw [Nat.cast_succ, pm_succ, mul_div_cancel_right₀]
      positivity
    have h1 := pm_diag_sq_le (s + 1) (by omega)
    rw [← e, Nat.cast_succ] at h1
    have h2 := sq_mul_neglog_ge hq6 hq2
    have h3 : ((s : ℝ) + 1) * (pm ((s : ℝ) + 1) s / q) ^ 2
        = ((s : ℝ) + 1) * pm ((s : ℝ) + 1) s ^ 2 / q ^ 2 := by ring
    rw [h3, div_lt_iff₀ (pow_pos hq0 2)]
    linarith

lemma lemmaA (s : ℕ) (hs : 1 ≤ s) {r : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1) :
    r * (pm r s / cdf r s) ^ 2 < -Real.log (cdf r s) := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set F : ℝ → ℝ := fun x => -Real.log (cdf x s) - x * (pm x s / cdf x s) ^ 2 with hF
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt F
      ((pm x s / cdf x s) * (1 - (pm x s / cdf x s) *
        (1 + 2 * s - 2 * x + 2 * x * (pm x s / cdf x s)))) x := by
    intro x hx
    have hc := (cdf_pos hx s).ne'
    have k := ((hasDerivAt_cdf x s).log hc).neg.sub
      ((hasDerivAt_id x).mul (((hasDerivAt_pm hx.ne' s).div (hasDerivAt_cdf x s) hc).pow 2))
    refine k.congr_deriv ?_
    have := hx.ne'
    simp only [id, Pi.pow_apply, Pi.div_apply]
    push_cast
    field_simp
    ring
  have anti : AntitoneOn F (Set.Icc (s : ℝ) (s + 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [(hd x hx0).deriv]
    have hp := pm_pos hx0 s
    have hc := cdf_pos hx0 s
    refine mul_nonpos_of_nonneg_of_nonpos (div_pos hp hc).le ?_
    have q := ratio_quadratic s x hx0 hx.1.le
    set h := pm x s / cdf x s with hh
    have hh0 : 0 < h := div_pos hp hc
    have e : cdf x s / pm x s = 1 / h := by rw [hh, one_div_div]
    rw [e] at q
    have q2 := mul_le_mul_of_nonneg_right q (sq_nonneg h)
    have e2 : ((1 / h) ^ 2 + (2 * (x - s) - 1) * (1 / h) - 2 * x) * h ^ 2
        = 1 - h * (1 + 2 * s - 2 * x + 2 * x * h) := by
      field_simp
      ring
    rw [e2, zero_mul] at q2
    exact q2
  have h3 := anti (a := r) (b := s + 1) ⟨h1, h2⟩ (Set.right_mem_Icc.2 (by linarith)) h2
  have h4 := lemmaA_end s hs
  simp only [hF] at h3
  linarith

/-! ### Polynomial sign certificates -/

/-! Trivariate integer polynomials as nested coefficient lists. -/

def addL {α : Type} (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: addL add p q

def mulL {α : Type} (add mul : α → α → α) (zero : α) : List α → List α → List α
  | [], _ => []
  | a :: p, q => addL add (q.map (mul a)) (zero :: mulL add mul zero p q)

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

def add1 : P1 → P1 → P1 := addL Int.add
def mul1 : P1 → P1 → P1 := mulL Int.add Int.mul 0
def add2 : P2 → P2 → P2 := addL add1
def mul2 : P2 → P2 → P2 := mulL add1 mul1 []
def add3 : P3 → P3 → P3 := addL add2
def mul3 : P3 → P3 → P3 := mulL add2 mul2 []

def nonneg3 (p : P3) : Bool := p.all fun q => q.all fun c => c.all fun z => decide (0 ≤ z)

/-- Value of a coefficient list, lowest degree first. -/
def ev {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => f a + x * ev f x p

lemma ev_addL {α : Type} {f : α → ℝ} {add : α → α → α} (h : ∀ a b, f (add a b) = f a + f b)
    (x : ℝ) : ∀ p q : List α, ev f x (addL add p q) = ev f x p + ev f x q
  | [], q => by simp [addL, ev]
  | a :: p, [] => by simp [addL, ev]
  | a :: p, b :: q => by
    simp only [addL, ev, h, ev_addL h x p q]; ring

lemma ev_mulL {α : Type} {f : α → ℝ} {add mul : α → α → α} {zero : α}
    (ha : ∀ a b, f (add a b) = f a + f b) (hm : ∀ a b, f (mul a b) = f a * f b)
    (hz : f zero = 0) (x : ℝ) :
    ∀ p q : List α, ev f x (mulL add mul zero p q) = ev f x p * ev f x q
  | [], q => by simp [mulL, ev]
  | a :: p, q => by
    have hmap : ∀ q : List α, ev f x (q.map (mul a)) = f a * ev f x q := by
      intro q
      induction q with
      | nil => simp [ev]
      | cons b q ih => simp only [List.map_cons, ev, hm, ih]; ring
    simp only [mulL, ev, ev_addL ha, hmap, hz, ev_mulL ha hm hz x p q]; ring

def ev1 (t : ℝ) : P1 → ℝ := ev (fun z : ℤ => (z : ℝ)) t
def ev2 (y t : ℝ) : P2 → ℝ := ev (ev1 t) y
def ev3 (x y t : ℝ) : P3 → ℝ := ev (ev2 y t) x

lemma ev1_add (t : ℝ) (p q : P1) : ev1 t (add1 p q) = ev1 t p + ev1 t q :=
  ev_addL (fun a b => Int.cast_add a b) t p q

lemma ev1_mul (t : ℝ) (p q : P1) : ev1 t (mul1 p q) = ev1 t p * ev1 t q :=
  ev_mulL (fun a b => Int.cast_add a b) (fun a b => Int.cast_mul a b) Int.cast_zero t p q

lemma ev2_add (y t : ℝ) (p q : P2) : ev2 y t (add2 p q) = ev2 y t p + ev2 y t q :=
  ev_addL (ev1_add t) y p q

lemma ev2_mul (y t : ℝ) (p q : P2) : ev2 y t (mul2 p q) = ev2 y t p * ev2 y t q :=
  ev_mulL (ev1_add t) (ev1_mul t) rfl y p q

lemma ev3_add (x y t : ℝ) (p q : P3) : ev3 x y t (add3 p q) = ev3 x y t p + ev3 x y t q :=
  ev_addL (ev2_add y t) x p q

lemma ev3_mul (x y t : ℝ) (p q : P3) : ev3 x y t (mul3 p q) = ev3 x y t p * ev3 x y t q :=
  ev_mulL (ev2_add y t) (ev2_mul y t) rfl x p q

lemma ev_nonneg {α : Type} {f : α → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    ∀ p : List α, (∀ a ∈ p, 0 ≤ f a) → 0 ≤ ev f x p
  | [], _ => le_rfl
  | a :: p, h => by
    rw [ev]
    exact add_nonneg (h a (by simp))
      (mul_nonneg hx (ev_nonneg hx p fun b hb => h b (by simp [hb])))

lemma ev3_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (p : P3)
    (h : nonneg3 p = true) : 0 ≤ ev3 x y t p := by
  simp only [nonneg3, List.all_eq_true, decide_eq_true_eq] at h
  exact ev_nonneg hx p fun q hq => ev_nonneg hy q fun c hc =>
    ev_nonneg ht c fun z hz => Int.cast_nonneg (h q hq c hc z hz)

/-! Homogenisation `Σ cᵢ Xⁱ Dⁿ⁻ⁱ`. -/

def powG {α : Type} (mul : α → α → α) (one : α) (D : α) : ℕ → α
  | 0 => one
  | n + 1 => mul D (powG mul one D n)

def hom {α : Type} (add mul : α → α → α) (zero one X D : α) : List α → α
  | [] => zero
  | c :: cs => add (mul c (powG mul one D cs.length)) (mul X (hom add mul zero one X D cs))

lemma map_hom {α β : Type} {f : α → β} {add mul : α → α → α} {zero one : α}
    {add' mul' : β → β → β} {zero' one' : β}
    (ha : ∀ a b, f (add a b) = add' (f a) (f b)) (hm : ∀ a b, f (mul a b) = mul' (f a) (f b))
    (hz : f zero = zero') (ho : f one = one') (X D : α) (cs : List α) :
    f (hom add mul zero one X D cs) = hom add' mul' zero' one' (f X) (f D) (cs.map f) := by
  have hp : ∀ n, f (powG mul one D n) = powG mul' one' (f D) n := by
    intro n
    induction n with
    | zero => exact ho
    | succ n ih => simp only [powG, hm, ih]
  induction cs with
  | nil => exact hz
  | cons c cs ih => simp only [hom, List.map_cons, List.length_map, ha, hm, hp, ih]

/-- Homogenised value in `ℝ`. -/
noncomputable def homR (X D : ℝ) (cs : List ℝ) : ℝ := hom (· + ·) (· * ·) 0 1 X D cs

lemma powG_real (D : ℝ) (n : ℕ) : powG (· * ·) 1 D n = D ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powG, ih]; ring

lemma homR_eq (X : ℝ) {D : ℝ} (hD : D ≠ 0) (cs : List ℝ) (n : ℕ) (h : cs.length = n + 1) :
    homR X D cs = D ^ n * ev id (X / D) cs := by
  induction cs generalizing n with
  | nil => simp at h
  | cons c cs ih =>
    have hl : cs.length = n := by simpa using h
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simp [homR, hom, ev, powG]
    | succ m =>
      have := ih m hl
      unfold homR at this ⊢
      simp only [hom, ev, id, powG_real, hl]
      rw [this, pow_succ]
      field_simp

/-- A list of polynomial coefficients in `(a, r, s)`. -/
abbrev Coeffs := List (List (List ℤ))

/-- Value of the polynomial with coefficients `C` (indices: power of `a`, of `r`, of `s`). -/
noncomputable def val (C : Coeffs) (a r s : ℝ) : ℝ :=
  ev (fun cr => ev (fun cs => ev1 s cs) r cr) a C

def con (z : ℤ) : P3 := [[[z]]]

/-- The homogenised polynomial `A_den^na R_den^nr S_den^ns C(A/A_den, R/R_den, S/S_den)`. -/
def cert (C : Coeffs) (A AD R RD S SD : P3) : P3 :=
  hom add3 mul3 [] (con 1) A AD <| C.map fun cr =>
    hom add3 mul3 [] (con 1) R RD <| cr.map fun cs =>
      hom add3 mul3 [] (con 1) S SD <| cs.map con

lemma ev3_con (x y t : ℝ) (z : ℤ) : ev3 x y t (con z) = z := by
  simp [con, ev3, ev2, ev1, ev]

lemma ev3_hom (x y t : ℝ) (X D : P3) (cs : List P3) :
    ev3 x y t (hom add3 mul3 [] (con 1) X D cs)
      = homR (ev3 x y t X) (ev3 x y t D) (cs.map (ev3 x y t)) :=
  map_hom (ev3_add x y t) (ev3_mul x y t) rfl (by rw [ev3_con, Int.cast_one]) X D cs

lemma ev_map {α : Type} (f : α → ℝ) (x : ℝ) (p : List α) : ev id x (p.map f) = ev f x p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.map_cons, ev, ih, id]

/-- Shape condition: every row has the full length. -/
def Shape (C : Coeffs) (na nr ns : ℕ) : Prop :=
  C.length = na + 1 ∧ ∀ cr ∈ C, cr.length = nr + 1 ∧ ∀ cs ∈ cr, cs.length = ns + 1

lemma ev_congr {α : Type} {f g : α → ℝ} (x : ℝ) (p : List α) (h : ∀ a ∈ p, f a = g a) :
    ev f x p = ev g x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [ev, h a (by simp), ih fun b hb => h b (by simp [hb])]

lemma ev_mul_left {α : Type} (k : ℝ) (f : α → ℝ) (x : ℝ) (p : List α) :
    ev (fun a => k * f a) x p = k * ev f x p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp only [ev, ih]; ring

lemma ev3_cert {C : Coeffs} {na nr ns : ℕ} (hC : Shape C na nr ns) (x y t : ℝ)
    (A AD R RD S SD : P3) (hA : ev3 x y t AD ≠ 0) (hR : ev3 x y t RD ≠ 0)
    (hS : ev3 x y t SD ≠ 0) :
    ev3 x y t (cert C A AD R RD S SD)
      = ev3 x y t AD ^ na * ev3 x y t RD ^ nr * ev3 x y t SD ^ ns *
        val C (ev3 x y t A / ev3 x y t AD) (ev3 x y t R / ev3 x y t RD)
          (ev3 x y t S / ev3 x y t SD) := by
  set k := ev3 x y t RD ^ nr * ev3 x y t SD ^ ns with hk
  have inner : ∀ cr ∈ C, ev3 x y t (hom add3 mul3 [] (con 1) R RD <| cr.map fun cs =>
      hom add3 mul3 [] (con 1) S SD <| cs.map con)
      = k * ev (fun cs => ev1 (ev3 x y t S / ev3 x y t SD) cs)
          (ev3 x y t R / ev3 x y t RD) cr := by
    intro cr hcr
    obtain ⟨hl, hrow⟩ := hC.2 cr hcr
    have mid : ∀ cs ∈ cr, ev3 x y t (hom add3 mul3 [] (con 1) S SD <| cs.map con)
        = ev3 x y t SD ^ ns * ev1 (ev3 x y t S / ev3 x y t SD) cs := by
      intro cs hcs
      rw [ev3_hom, List.map_map,
        homR_eq _ hS _ ns (by rw [List.length_map]; exact hrow cs hcs), ev_map]
      congr 1
      exact ev_congr _ _ fun z _ => ev3_con x y t z
    rw [ev3_hom, List.map_map, homR_eq _ hR _ nr (by rw [List.length_map]; exact hl), ev_map]
    rw [hk, mul_assoc, ← ev_mul_left (ev3 x y t SD ^ ns)]
    congr 1
    exact ev_congr _ _ fun cs hcs => mid cs hcs
  unfold cert val
  rw [ev3_hom, List.map_map, homR_eq _ hA _ na (by rw [List.length_map]; exact hC.1), ev_map]
  have : ev3 x y t AD ^ na * ev3 x y t RD ^ nr * ev3 x y t SD ^ ns
      = ev3 x y t AD ^ na * k := by rw [hk]; ring
  rw [this, mul_assoc, ← ev_mul_left k]
  congr 1
  exact ev_congr _ _ fun cr hcr => inner cr hcr

/-- A certificate with non-negative coefficients gives the sign of the polynomial. -/
lemma val_nonneg_of_cert {C : Coeffs} {na nr ns : ℕ} (hC : Shape C na nr ns) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) {A AD R RD S SD : P3}
    (h : nonneg3 (cert C A AD R RD S SD) = true)
    (hA : 0 < ev3 x y t AD) (hR : 0 < ev3 x y t RD) (hS : 0 < ev3 x y t SD)
    {a r s : ℝ} (ea : ev3 x y t A / ev3 x y t AD = a) (er : ev3 x y t R / ev3 x y t RD = r)
    (es : ev3 x y t S / ev3 x y t SD = s) : 0 ≤ val C a r s := by
  have h1 := ev3_nonneg hx hy ht _ h
  rw [ev3_cert hC x y t A AD R RD S SD hA.ne' hR.ne' hS.ne', ea, er, es] at h1
  exact nonneg_of_mul_nonneg_right h1
    (mul_pos (mul_pos (pow_pos hA na) (pow_pos hR nr)) (pow_pos hS ns))

/-! The three polynomials. -/

def piCoeffs : List (List (List ℤ)) :=
   [[[0, 0, 0], [0, -2, 4], [0, -8, 0], [4, 0, 0]],
    [[0, 1, -4], [0, 14, 4], [-18, -8, 0], [4, 0, 0]],
    [[0, -5, 4], [16, -4, -16], [-10, 32, 0], [-16, 0, 0]],
    [[-4, 5, 12], [4, -60, -16], [48, 32, 0], [-16, 0, 0]],
    [[0, 23, -12], [-36, 8, 24], [16, -48, 0], [24, 0, 0]],
    [[8, -25, -12], [24, 80, 24], [-52, -48, 0], [24, 0, 0]],
    [[-16, -19, 12], [40, 4, -16], [-4, 32, 0], [-16, 0, 0]],
    [[-4, 19, 4], [-12, -36, -16], [32, 32, 0], [-16, 0, 0]],
    [[0, 1, -4], [-4, -6, 4], [0, -8, 0], [4, 0, 0]],
    [[0, 0, 0], [0, 2, 4], [-10, -8, 0], [4, 0, 0]],
    [[0, 0, 0], [0, 0, 0], [-2, 0, 0], [0, 0, 0]]]

def m1Coeffs : List (List (List ℤ)) :=
   [[[0, 0], [-2, 0]],
    [[1, -2], [0, 0]],
    [[0, 0], [4, 0]],
    [[-2, 4], [0, 0]],
    [[4, 0], [-2, 0]],
    [[1, -2], [0, 0]]]

def negPiCoeffs : List (List (List ℤ)) :=
   [[[0, 0, 0], [0, 2, -4], [0, 8, 0], [-4, 0, 0]],
    [[0, -1, 4], [0, -14, -4], [18, 8, 0], [-4, 0, 0]],
    [[0, 5, -4], [-16, 4, 16], [10, -32, 0], [16, 0, 0]],
    [[4, -5, -12], [-4, 60, 16], [-48, -32, 0], [16, 0, 0]],
    [[0, -23, 12], [36, -8, -24], [-16, 48, 0], [-24, 0, 0]],
    [[-8, 25, 12], [-24, -80, -24], [52, 48, 0], [-24, 0, 0]],
    [[16, 19, -12], [-40, -4, 16], [4, -32, 0], [16, 0, 0]],
    [[4, -19, -4], [12, 36, 16], [-32, -32, 0], [16, 0, 0]],
    [[0, -1, 4], [4, 6, -4], [0, 8, 0], [-4, 0, 0]],
    [[0, 0, 0], [0, -2, -4], [10, 8, 0], [-4, 0, 0]],
    [[0, 0, 0], [0, 0, 0], [2, 0, 0], [0, 0, 0]]]

lemma piShape : Shape piCoeffs 10 3 2 := by
  simp [Shape, piCoeffs]

lemma negPiShape : Shape negPiCoeffs 10 3 2 := by
  simp [Shape, negPiCoeffs]

lemma m1Shape : Shape m1Coeffs 5 1 1 := by
  simp [Shape, m1Coeffs]

/-! Variables of the certificates and the substitutions for the four regions. -/

def vx : P3 := [[], [[1]]]
def vy : P3 := [[[], [1]]]
def vt : P3 := [[[0, 1]]]

lemma ev3_vx (x y t : ℝ) : ev3 x y t vx = x := by simp [vx, ev3, ev2, ev1, ev]
lemma ev3_vy (x y t : ℝ) : ev3 x y t vy = y := by simp [vy, ev3, ev2, ev1, ev]
lemma ev3_vt (x y t : ℝ) : ev3 x y t vt = t := by simp [vt, ev3, ev2, ev1, ev]

/- Regions A and B1: `r = 2 + t + y / (1 + y)`, `s = 2 + t`. -/
def rNum : P3 := add3 (mul3 (add3 (con 2) vt) (add3 (con 1) vy)) vy
def rDen : P3 := add3 (con 1) vy
def sVal : P3 := add3 (con 2) vt
def aDenA : P3 := mul3 (con 4) (mul3 rNum (add3 (con 1) vx))
def aNumA : P3 := add3 aDenA (mul3 (con (-1)) (mul3 vx rDen))
def aDenB1 : P3 := mul3 (con 2) (add3 (con 1) vx)

/- Regions B2 and C: `√r = (7 + 5 t) / 5`, `s = r - y / (1 + y)`. -/
def rho : P3 := add3 (con 7) (mul3 (con 5) vt)
def rNum2 : P3 := mul3 rho rho
def sNum2 : P3 := add3 (mul3 rNum2 (add3 (con 1) vy)) (mul3 (con (-25)) vy)
def sDen2 : P3 := mul3 (con 25) (add3 (con 1) vy)
def aDen2 : P3 := mul3 (con 14) (mul3 rho (add3 (con 1) vx))
def bNumB2 : P3 := add3 (mul3 (con 25) (add3 (con 1) vx))
  (mul3 vx (add3 (mul3 (con 7) rho) (con (-25))))
def aNumB2 : P3 := add3 aDen2 (mul3 (con (-1)) bNumB2)
def aNumC : P3 := add3 aDen2 (mul3 (con (-25)) vx)

lemma certA_m1 : nonneg3 (cert m1Coeffs aNumA aDenA rNum rDen sVal (con 1)) = true := by
  decide +kernel

lemma certA_pi : nonneg3 (cert piCoeffs aNumA aDenA rNum rDen sVal (con 1)) = true := by
  decide +kernel

lemma certB1_pi : nonneg3 (cert negPiCoeffs (con 1) aDenB1 rNum rDen sVal (con 1)) = true := by
  decide +kernel

lemma certB2_pi : nonneg3 (cert negPiCoeffs aNumB2 aDen2 rNum2 (con 25) sNum2 sDen2) = true := by
  decide +kernel

lemma certC_m1 : nonneg3 (cert m1Coeffs aNumC aDen2 rNum2 (con 25) sNum2 sDen2) = true := by
  decide +kernel

/-! ### Signs of the two polynomials on the four regions -/

/-- The linear coefficient `m₁`. -/
noncomputable def M1 (a r s : ℝ) : ℝ := val m1Coeffs a r s

/-- The polynomial of the resultant. -/
noncomputable def PI (a r s : ℝ) : ℝ := val piCoeffs a r s

lemma val_negPi (a r s : ℝ) : val negPiCoeffs a r s = -PI a r s := by
  simp only [PI, val, negPiCoeffs, piCoeffs, ev, ev1]
  push_cast
  ring

lemma M1_eq (a r s : ℝ) : M1 a r s = -2 * a ^ 5 * s + a ^ 5 - 2 * a ^ 4 * r + 4 * a ^ 4
    + 4 * a ^ 3 * s - 2 * a ^ 3 + 4 * a ^ 2 * r - 2 * a * s + a - 2 * r := by
  simp only [M1, val, m1Coeffs, ev, ev1]
  push_cast
  ring

lemma continuousOn_ev {α : Type} (f : α → ℝ → ℝ) {x : ℝ → ℝ} {S : Set ℝ} (hx : ContinuousOn x S)
    (p : List α) (hf : ∀ a ∈ p, ContinuousOn (f a) S) :
    ContinuousOn (fun d => ev (fun a => f a d) (x d) p) S := by
  induction p with
  | nil => exact continuousOn_const
  | cons a p ih =>
    exact (hf a (by simp)).add (hx.mul (ih fun b hb => hf b (by simp [hb])))

lemma continuousOn_val (C : Coeffs) {a r s : ℝ → ℝ} {S : Set ℝ} (ha : ContinuousOn a S)
    (hr : ContinuousOn r S) (hs : ContinuousOn s S) :
    ContinuousOn (fun d => val C (a d) (r d) (s d)) S := by
  unfold val ev1
  refine continuousOn_ev (fun cr d => ev (fun cs => ev (fun z : ℤ => (z : ℝ)) (s d) cs) (r d) cr)
    ha C fun cr _ => ?_
  refine continuousOn_ev (fun cs d => ev (fun z : ℤ => (z : ℝ)) (s d) cs) hr cr fun cs _ => ?_
  exact continuousOn_ev (fun (z : ℤ) (_ : ℝ) => (z : ℝ)) hs cs fun _ _ => continuousOn_const

lemma nonneg_closure {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ d ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f d) : ∀ d ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f d := by
  have e : closure (Set.Ico (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ico zero_ne_one
  intro d hd
  rw [← e] at hf hd
  exact le_on_closure h continuousOn_const hf hd

lemma frac_y {d : ℝ} (hd : d < 1) : d / (1 - d) / (1 + d / (1 - d)) = d := by
  have : 1 - d ≠ 0 := by linarith
  field_simp
  ring

lemma regionA {w d t : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 ≤ M1 (1 - w / (4 * (2 + t + d))) (2 + t + d) (2 + t) ∧
      0 ≤ PI (1 - w / (4 * (2 + t + d))) (2 + t + d) (2 + t) := by
  have main : ∀ (C : Coeffs) (na nr ns : ℕ), Shape C na nr ns →
      nonneg3 (cert C aNumA aDenA rNum rDen sVal (con 1)) = true →
      0 ≤ val C (1 - w / (4 * (2 + t + d))) (2 + t + d) (2 + t) := by
    intro C na nr ns hC hcert
    refine nonneg_closure (f := fun d => val C (1 - w / (4 * (2 + t + d))) (2 + t + d) (2 + t))
      ?_ (fun d hd => ?_) d hd
    · refine continuousOn_val C ?_ (by fun_prop) continuousOn_const
      refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun e he => ?_)
      have := he.1
      positivity
    · have hd0 := hd.1
      have hx : 0 ≤ w / (1 - w) := div_nonneg hw0 (by linarith)
      have hy : 0 ≤ d / (1 - d) := div_nonneg hd0 (by linarith [hd.2])
      have ex := frac_y hw1
      have ey := frac_y hd.2
      set x := w / (1 - w)
      set y := d / (1 - d)
      have e1 : ev3 x y t rDen = 1 + y := by
        simp [rDen, ev3_add, ev3_con, ev3_vy]
      have e2 : ev3 x y t rNum = (2 + t + d) * (1 + y) := by
        have : ev3 x y t rNum = (2 + t) * (1 + y) + y := by
          simp [rNum, ev3_add, ev3_mul, ev3_con, ev3_vy, ev3_vt]
        have h : y = d * (1 + y) := by
          have h1 : 1 + y ≠ 0 := by positivity
          calc y = y / (1 + y) * (1 + y) := by field_simp
            _ = d * (1 + y) := by rw [ey]
        rw [this]; linear_combination h
      have e3 : ev3 x y t aDenA = 4 * ((2 + t + d) * (1 + y)) * (1 + x) := by
        simp [aDenA, ev3_add, ev3_mul, ev3_con, ev3_vx, e2]; ring
      have e4 : ev3 x y t aNumA = ev3 x y t aDenA - x * (1 + y) := by
        simp [aNumA, ev3_add, ev3_mul, ev3_con, ev3_vx, e1]; ring
      refine val_nonneg_of_cert hC hx hy ht hcert ?_ ?_ ?_ ?_ ?_ ?_
      · rw [e3]; positivity
      · rw [e1]; positivity
      · simp [ev3_con]
      · rw [e4, e3, ← ex]
        have h1 : (1 : ℝ) + x ≠ 0 := by positivity
        have h2 : (1 : ℝ) + y ≠ 0 := by positivity
        have h3 : 2 + t + d ≠ 0 := by positivity
        field_simp
      · rw [e2, e1]
        have h2 : (1 : ℝ) + y ≠ 0 := by positivity
        field_simp
      · simp [sVal, ev3_add, ev3_con, ev3_vt]
  exact ⟨main _ _ _ _ m1Shape certA_m1, main _ _ _ _ piShape certA_pi⟩

lemma regionB1 {b d t : ℝ} (hb0 : 1 / 2 ≤ b) (hb1 : b < 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) : PI (1 - b) (2 + t + d) (2 + t) ≤ 0 := by
  have h : 0 ≤ val negPiCoeffs (1 - b) (2 + t + d) (2 + t) := by
    refine nonneg_closure (f := fun d => val negPiCoeffs (1 - b) (2 + t + d) (2 + t))
      ?_ (fun d hd => ?_) d hd
    · exact continuousOn_val _ continuousOn_const (by fun_prop) continuousOn_const
    · have hd0 := hd.1
      have hb : 0 < 1 - b := by linarith
      set x := (b - 1 / 2) / (1 - b) with hxdef
      have hx : 0 ≤ x := div_nonneg (by linarith) hb.le
      have hy : 0 ≤ d / (1 - d) := div_nonneg hd0 (by linarith [hd.2])
      have ey := frac_y hd.2
      set y := d / (1 - d)
      have e1 : ev3 x y t rDen = 1 + y := by
        simp [rDen, ev3_add, ev3_con, ev3_vy]
      have e2 : ev3 x y t rNum = (2 + t + d) * (1 + y) := by
        have : ev3 x y t rNum = (2 + t) * (1 + y) + y := by
          simp [rNum, ev3_add, ev3_mul, ev3_con, ev3_vy, ev3_vt]
        have h : y = d * (1 + y) := by
          have h1 : 1 + y ≠ 0 := by positivity
          calc y = y / (1 + y) * (1 + y) := by field_simp
            _ = d * (1 + y) := by rw [ey]
        rw [this]; linear_combination h
      have e3 : ev3 x y t aDenB1 = 2 * (1 + x) := by
        simp [aDenB1, ev3_add, ev3_mul, ev3_con, ev3_vx]
      refine val_nonneg_of_cert negPiShape hx hy ht certB1_pi ?_ ?_ ?_ ?_ ?_ ?_
      · rw [e3]; positivity
      · rw [e1]; positivity
      · simp [ev3_con]
      · rw [e3, ev3_con]
        have h1 : 1 + x = 1 / (2 * (1 - b)) := by
          rw [hxdef]; field_simp; ring
        rw [h1]; push_cast; field_simp
      · rw [e2, e1]
        have h2 : (1 : ℝ) + y ≠ 0 := by positivity
        field_simp
      · simp [sVal, ev3_add, ev3_con, ev3_vt]
  rw [val_negPi] at h
  linarith

lemma ev3_rho (x y t : ℝ) : ev3 x y t rho = 7 + 5 * t := by
  simp [rho, ev3_add, ev3_mul, ev3_con, ev3_vt]

lemma regionB2C_vars (x y t d : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ey : y / (1 + y) = d) :
    0 < ev3 x y t aDen2 ∧ 0 < ev3 x y t (con 25) ∧ 0 < ev3 x y t sDen2 ∧
      ev3 x y t aDen2 = 14 * (7 + 5 * t) * (1 + x) ∧
      ev3 x y t rNum2 / ev3 x y t (con 25) = ((7 + 5 * t) / 5) ^ 2 ∧
      ev3 x y t sNum2 / ev3 x y t sDen2 = ((7 + 5 * t) / 5) ^ 2 - d := by
  have e1 : ev3 x y t aDen2 = 14 * (7 + 5 * t) * (1 + x) := by
    simp [aDen2, ev3_add, ev3_mul, ev3_con, ev3_vx, ev3_rho]; ring
  have e2 : ev3 x y t sDen2 = 25 * (1 + y) := by
    simp [sDen2, ev3_add, ev3_mul, ev3_con, ev3_vy]
  have e3 : ev3 x y t rNum2 = (7 + 5 * t) ^ 2 := by
    simp [rNum2, ev3_mul, ev3_rho, sq]
  have e4 : ev3 x y t sNum2 = (7 + 5 * t) ^ 2 * (1 + y) - 25 * y := by
    simp [sNum2, ev3_add, ev3_mul, ev3_con, ev3_vy, e3]; ring
  have e5 : ev3 x y t (con 25) = 25 := by simp [ev3_con]
  refine ⟨by rw [e1]; positivity, by rw [e5]; norm_num, by rw [e2]; positivity, e1, ?_, ?_⟩
  · rw [e3, e5]; ring
  · rw [e4, e2, ← ey]
    have h2 : (1 : ℝ) + y ≠ 0 := by positivity
    field_simp
    ring

lemma regionB2 {w d t : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    PI (1 - (25 / (14 * (7 + 5 * t)) + w * (1 / 2 - 25 / (14 * (7 + 5 * t)))))
      (((7 + 5 * t) / 5) ^ 2) (((7 + 5 * t) / 5) ^ 2 - d) ≤ 0 := by
  set b := 25 / (14 * (7 + 5 * t)) + w * (1 / 2 - 25 / (14 * (7 + 5 * t))) with hb
  have h : 0 ≤ val negPiCoeffs (1 - b) (((7 + 5 * t) / 5) ^ 2) (((7 + 5 * t) / 5) ^ 2 - d) := by
    refine nonneg_closure (f := fun d => val negPiCoeffs (1 - b) (((7 + 5 * t) / 5) ^ 2)
      (((7 + 5 * t) / 5) ^ 2 - d)) ?_ (fun d hd => ?_) d hd
    · exact continuousOn_val _ continuousOn_const continuousOn_const (by fun_prop)
    · have hd0 := hd.1
      have hx : 0 ≤ w / (1 - w) := div_nonneg hw0 (by linarith)
      have hy : 0 ≤ d / (1 - d) := div_nonneg hd0 (by linarith [hd.2])
      have ex := frac_y hw1
      have ey := frac_y hd.2
      set x := w / (1 - w)
      set y := d / (1 - d)
      obtain ⟨p1, p2, p3, e1, e2, e3⟩ := regionB2C_vars x y t d hx hy ht ey
      refine val_nonneg_of_cert negPiShape hx hy ht certB2_pi p1 p2 p3 ?_ e2 e3
      have e4 : ev3 x y t aNumB2
          = ev3 x y t aDen2 - (25 * (1 + x) + x * (7 * (7 + 5 * t) - 25)) := by
        simp [aNumB2, bNumB2, ev3_add, ev3_mul, ev3_con, ev3_vx, ev3_rho]; ring
      rw [e4, e1, hb, ← ex]
      have h1 : (1 : ℝ) + x ≠ 0 := by positivity
      have h2 : (7 : ℝ) + 5 * t ≠ 0 := by positivity
      field_simp
      ring
  rw [val_negPi] at h
  linarith

lemma regionC {w d t : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 ≤ M1 (1 - w * (25 / (14 * (7 + 5 * t))))
      (((7 + 5 * t) / 5) ^ 2) (((7 + 5 * t) / 5) ^ 2 - d) := by
  refine nonneg_closure (f := fun d => val m1Coeffs (1 - w * (25 / (14 * (7 + 5 * t))))
    (((7 + 5 * t) / 5) ^ 2) (((7 + 5 * t) / 5) ^ 2 - d)) ?_ (fun d hd => ?_) d hd
  · exact continuousOn_val _ continuousOn_const continuousOn_const (by fun_prop)
  · have hd0 := hd.1
    have hx : 0 ≤ w / (1 - w) := div_nonneg hw0 (by linarith)
    have hy : 0 ≤ d / (1 - d) := div_nonneg hd0 (by linarith [hd.2])
    have ex := frac_y hw1
    have ey := frac_y hd.2
    set x := w / (1 - w)
    set y := d / (1 - d)
    obtain ⟨p1, p2, p3, e1, e2, e3⟩ := regionB2C_vars x y t d hx hy ht ey
    refine val_nonneg_of_cert m1Shape hx hy ht certC_m1 p1 p2 p3 ?_ e2 e3
    have e4 : ev3 x y t aNumC = ev3 x y t aDen2 - 25 * x := by
      simp [aNumC, ev3_add, ev3_mul, ev3_con, ev3_vx]; ring
    rw [e4, e1, ← ex]
    have h1 : (1 : ℝ) + x ≠ 0 := by positivity
    have h2 : (7 : ℝ) + 5 * t ≠ 0 := by positivity
    field_simp

/-! ### The flow inequality -/

/-- The three sign facts, for `r ∈ [s, s + 1]`, `s ≥ 2` and `b = 1 - a ∈ (0, 1)`. -/
lemma sign_facts (s : ℕ) (hs : 2 ≤ s) {r a : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a < 1 / (4 * r) → 0 ≤ M1 a r s ∧ 0 ≤ PI a r s) ∧
    (1 - a < 5 / 14 / Real.sqrt r → 0 ≤ M1 a r s) ∧
    (5 / 14 / Real.sqrt r ≤ 1 - a → PI a r s ≤ 0) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < r := by linarith
  obtain ⟨t, ht, hst⟩ : ∃ t : ℝ, 0 ≤ t ∧ (s : ℝ) = 2 + t := ⟨s - 2, by linarith, by ring⟩
  obtain ⟨d, hd, hrd⟩ : ∃ d ∈ Set.Icc (0 : ℝ) 1, r = s + d :=
    ⟨r - s, ⟨by linarith, by linarith⟩, by ring⟩
  have hρ : 7 / 5 ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  set u := Real.sqrt r - 7 / 5 with hu
  have hu0 : 0 ≤ u := by linarith
  have hρu : (7 + 5 * u) / 5 = Real.sqrt r := by rw [hu]; ring
  have hsq : ((7 + 5 * u) / 5) ^ 2 = r := by rw [hρu, Real.sq_sqrt hr.le]
  have hρ0 : 0 < Real.sqrt r := by linarith
  have hc : 25 / (14 * (7 + 5 * u)) = 5 / 14 / Real.sqrt r := by
    rw [← hρu]
    have : (7 : ℝ) + 5 * u ≠ 0 := by positivity
    field_simp
    ring
  have hsr : r - d = (s : ℝ) := by rw [hrd]; ring
  have hc0 : 0 < 5 / 14 / Real.sqrt r := div_pos (by norm_num) hρ0
  have hc1 : 5 / 14 / Real.sqrt r < 1 / 2 := by
    rw [div_lt_iff₀ hρ0]; linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have key := regionA (w := 4 * r * (1 - a)) (d := d) (t := t)
      (mul_nonneg (by positivity) (by linarith))
      (by rw [lt_div_iff₀ (by positivity)] at h; linarith) hd ht
    rw [← hst, ← hrd] at key
    have e : 1 - 4 * r * (1 - a) / (4 * r) = a := by field_simp; ring
    rwa [e] at key
  · have key := regionC (w := (1 - a) / (5 / 14 / Real.sqrt r)) (d := d) (t := u)
      (div_nonneg (by linarith) hc0.le) (by rwa [div_lt_one hc0]) hd hu0
    rw [hc, hsq, hsr, div_mul_cancel₀ _ hc0.ne', sub_sub_cancel] at key
    exact key
  · rcases lt_or_ge (1 - a) (1 / 2) with hb | hb
    · set c := 5 / 14 / Real.sqrt r with hcdef
      have hden : 0 < 1 / 2 - c := by linarith
      have key := regionB2 (w := (1 - a - c) / (1 / 2 - c)) (d := d) (t := u)
        (div_nonneg (by linarith) hden.le) (by rw [div_lt_one hden]; linarith) hd hu0
      rw [hc, hsq, hsr, div_mul_cancel₀ _ hden.ne'] at key
      have e : 1 - (c + (1 - a - c)) = a := by ring
      rwa [e] at key
    · have key := regionB1 (b := 1 - a) (d := d) (t := t) hb (by linarith) hd ht
      rwa [← hst, ← hrd, sub_sub_cancel] at key

lemma flow_nonneg (s : ℕ) (hs : 2 ≤ s) {r a f : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hf : 0 ≤ f) (Bv Cv m0 : ℝ) (hC : Cv < 0)
    (hQ : f ^ 2 + Bv * f + Cv = 0)
    (hm0 : m0 = s * (1 - a) ^ 2 * (2 * r * (1 - a) * (1 + a) ^ 3 - a * (1 + 2 * a - a ^ 2)))
    (hres : m0 ^ 2 - Bv * m0 * M1 a r s + Cv * (M1 a r s) ^ 2
      = -(a * s * (1 - a) ^ 2 * PI a r s) / (1 + a)) :
    0 ≤ M1 a r s * f + m0 := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < r := by linarith
  have hb : 0 < 1 - a := by linarith
  have hk : 0 < a * s * (1 - a) ^ 2 := by
    have : (0 : ℝ) < s := by linarith
    positivity
  obtain ⟨sA, sC, sB⟩ := sign_facts s hs h1 h2 ha0 ha1
  set m1 := M1 a r s
  have quad : ∀ x : ℝ, m1 ^ 2 * (x ^ 2 + Bv * x + Cv)
      = (m1 * x) ^ 2 + Bv * (m1 * x) * m1 + Cv * m1 ^ 2 := fun x => by ring
  have m0pos : 1 / (4 * r) ≤ 1 - a → 0 ≤ m0 := by
    intro h
    rw [div_le_iff₀ (by positivity)] at h
    have h3 : a * (1 + 2 * a - a ^ 2) ≤ (1 + a) ^ 3 / 2 := by
      nlinarith [pow_nonneg ha0.le 3, sq_nonneg (a - 1 / 2)]
    have h4 : (1 + a) ^ 3 / 2 ≤ 2 * r * (1 - a) * (1 + a) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (1 + a) ^ 3 / 2)
      linarith
    rw [hm0]
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  -- `f` is the unique non-negative root of the quadratic
  have above : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 + Bv * x + Cv → f ≤ x := by
    intro x hx hQx
    by_contra hcon
    rw [not_le] at hcon
    have hfb : 0 < f + Bv := by
      have hf0 : 0 < f := lt_of_le_of_lt hx hcon
      have : 0 < f * (f + Bv) := by nlinarith
      exact pos_of_mul_pos_right this hf0.le
    have : 0 < (f - x) * (f + x + Bv) := mul_pos (by linarith) (by linarith)
    nlinarith
  have below : ∀ x : ℝ, 0 ≤ x → x ^ 2 + Bv * x + Cv ≤ 0 → x ≤ f := by
    intro x hx hQx
    by_contra hcon
    rw [not_le] at hcon
    have hfb : 0 < f + Bv := by
      rcases eq_or_lt_of_le hf with h | h
      · rw [← h] at hQ; linarith
      · have : 0 < f * (f + Bv) := by nlinarith
        exact pos_of_mul_pos_right this h.le
    have : 0 < (x - f) * (x + f + Bv) := mul_pos (by linarith) (by linarith)
    nlinarith
  rcases lt_or_ge (1 - a) (1 / (4 * r)) with hA | hA
  · obtain ⟨hm1, hPi⟩ := sA hA
    rcases le_or_gt 0 m0 with h0 | h0
    · exact add_nonneg (mul_nonneg hm1 hf) h0
    have hres0 : m0 ^ 2 - Bv * m0 * m1 + Cv * m1 ^ 2 ≤ 0 := by
      rw [hres]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hk.le hPi)) (by linarith)
    rcases eq_or_lt_of_le hm1 with hz | hz
    · exfalso
      rw [← hz] at hres0
      nlinarith
    have hx : 0 ≤ -m0 / m1 := div_nonneg (by linarith) hz.le
    have hQx : (-m0 / m1) ^ 2 + Bv * (-m0 / m1) + Cv ≤ 0 := by
      have e : m1 * (-m0 / m1) = -m0 := by field_simp
      have := quad (-m0 / m1)
      rw [e] at this
      have h5 : m1 ^ 2 * ((-m0 / m1) ^ 2 + Bv * (-m0 / m1) + Cv) ≤ 0 := by
        rw [this]; linarith
      exact nonpos_of_mul_nonpos_right h5 (pow_pos hz 2)
    have h6 := below _ hx hQx
    rw [div_le_iff₀ hz] at h6
    linarith
  · have h0 := m0pos hA
    rcases le_or_gt 0 m1 with hm1 | hm1
    · exact add_nonneg (mul_nonneg hm1 hf) h0
    have hB : 5 / 14 / Real.sqrt r ≤ 1 - a := by
      by_contra hcon
      rw [not_le] at hcon
      exact absurd (sC hcon) (not_le.2 hm1)
    have hPi := sB hB
    have hres0 : 0 ≤ m0 ^ 2 - Bv * m0 * m1 + Cv * m1 ^ 2 := by
      rw [hres]
      refine div_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hk.le hPi)) (by linarith)
    have hx : 0 ≤ m0 / -m1 := div_nonneg h0 (by linarith)
    have hQx : 0 ≤ (m0 / -m1) ^ 2 + Bv * (m0 / -m1) + Cv := by
      have e : m1 * (m0 / -m1) = -m0 := by
        have := hm1.ne
        field_simp
      have := quad (m0 / -m1)
      rw [e] at this
      have h5 : 0 ≤ m1 ^ 2 * ((m0 / -m1) ^ 2 + Bv * (m0 / -m1) + Cv) := by
        rw [this]; linarith
      exact nonneg_of_mul_nonneg_right h5 (sq_pos_of_neg hm1)
    have h6 := above _ hx hQx
    rw [le_div_iff₀ (by linarith)] at h6
    linarith

lemma resultant_identity {a r s : ℝ} (ha0 : 0 < a) :
    (s * (1 - a) ^ 2 * (2 * r * (1 - a) * (1 + a) ^ 3 - a * (1 + 2 * a - a ^ 2))) ^ 2
      - ((a ^ 4 * r + a ^ 3 - 2 * a ^ 2 * r + 2 * a ^ 2 - a + r) / (a * (a + 1) ^ 2))
        * (s * (1 - a) ^ 2 * (2 * r * (1 - a) * (1 + a) ^ 3 - a * (1 + 2 * a - a ^ 2)))
        * M1 a r s
      + (-(s * (a - 1) ^ 2 * (a ^ 2 * r + 2 * a * r - a + r)) / (a * (a + 1) ^ 2))
        * (M1 a r s) ^ 2
      = -(a * s * (1 - a) ^ 2 * PI a r s) / (1 + a) := by
  have h1 : a ≠ 0 := ha0.ne'
  have h2 : a + 1 ≠ 0 := by positivity
  have h3 : 1 + a ≠ 0 := by positivity
  rw [M1_eq]
  simp only [PI, val, piCoeffs, ev, ev1]
  push_cast
  field_simp
  ring

/-! ### Lemma B: log-convexity of `P(α) = α^s Λ(r (1 - α)² / α)` -/

open Polynomial in
/-- `Λ(z) = Σ_j (s choose j) z^j / j!`, so that `Λ(z) = L_s(-z)` (Laguerre). -/
noncomputable def lam (s : ℕ) : ℝ[X] :=
  ∑ j ∈ range (s + 1), Polynomial.C ((s.choose j : ℝ) / j !) * Polynomial.X ^ j

lemma lam_coeff (s n : ℕ) : (lam s).coeff n = (s.choose n : ℝ) / n ! := by
  unfold lam
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq (range (s + 1)) n (fun j => (s.choose j : ℝ) / j !)]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma lam_rec (s n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * (lam s).coeff (n + 1) = ((s : ℝ) - n) * (lam s).coeff n := by
  rw [lam_coeff, lam_coeff]
  have h : (s.choose (n + 1) : ℝ) * (n + 1) = (s.choose n : ℝ) * ((s : ℝ) - n) := by
    rcases le_or_gt n s with hn | hn
    · have h := Nat.choose_succ_right_eq s n
      have h' := congrArg (fun k : ℕ => (k : ℝ)) h
      push_cast [Nat.cast_sub hn] at h'
      exact h'
    · rw [Nat.choose_eq_zero_of_lt (by omega : s < n + 1), Nat.choose_eq_zero_of_lt hn]
      simp
  rw [Nat.factorial_succ]
  push_cast
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination h

/-- Laguerre's differential equation for `Λ`, evaluated at `z`. -/
lemma lam_ode (s : ℕ) (z : ℝ) :
    z * (lam s).derivative.derivative.eval z + (1 + z) * (lam s).derivative.eval z
      = s * (lam s).eval z := by
  have key : Polynomial.X * (lam s).derivative.derivative
      + (1 + Polynomial.X) * (lam s).derivative = Polynomial.C (s : ℝ) * lam s := by
    ext n
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have r := lam_rec s n
    cases n with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, Nat.cast_zero] at r ⊢
      linear_combination r
    | succ m =>
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at r ⊢
      push_cast at r ⊢
      linear_combination r
  have h := congrArg (Polynomial.eval z) key
  simpa using h

lemma eval_nonneg_of_coeff (p : Polynomial ℝ) (h : ∀ n, 0 ≤ p.coeff n) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ p.eval z := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact sum_nonneg fun n _ => mul_nonneg (h n) (pow_nonneg hz n)

lemma lam_eval_pos (s : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < (lam s).eval z := by
  have e : (lam s).eval z = ∑ j ∈ range (s + 1), (s.choose j : ℝ) / j ! * z ^ j := by
    simp [lam, Polynomial.eval_finsetSum]
  rw [e]
  refine sum_pos' (fun j _ => by positivity) ⟨0, by simp, by simp⟩

lemma lam_deriv_eval_nonneg (s : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ (lam s).derivative.eval z := by
  refine eval_nonneg_of_coeff _ (fun n => ?_) hz
  rw [Polynomial.coeff_derivative, lam_coeff]
  positivity

/-- `v = z Λ'(z) / Λ(z)` along `z = r (1 - α)² / α`. -/
noncomputable def vfun (s : ℕ) (r a : ℝ) : ℝ :=
  r * (1 - a) ^ 2 / a * (lam s).derivative.eval (r * (1 - a) ^ 2 / a)
    / (lam s).eval (r * (1 - a) ^ 2 / a)

lemma hasDerivAt_z (r : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun x => r * (1 - x) ^ 2 / x) (r * (a ^ 2 - 1) / a ^ 2) a := by
  refine (((((hasDerivAt_id a).const_sub 1).pow 2).const_mul r).div (hasDerivAt_id a)
    ha).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  push_cast
  ring

/-- The Riccati equation `v' = -((1 + α) / (α (1 - α))) (s z - z v - v²)`. -/
lemma hasDerivAt_vfun (s : ℕ) {r a : ℝ} (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (vfun s r)
      (-((1 + a) / (a * (1 - a))) *
        (s * (r * (1 - a) ^ 2 / a) - r * (1 - a) ^ 2 / a * vfun s r a - vfun s r a ^ 2)) a := by
  have hb : 0 < 1 - a := by linarith
  set z := r * (1 - a) ^ 2 / a with hz
  have hz0 : 0 < z := by positivity
  have hL := (lam_eval_pos s hz0.le).ne'
  have hzd := hasDerivAt_z r ha0.ne'
  have h1 := ((lam s).derivative.hasDerivAt z).comp a hzd
  have h2 := ((lam s).hasDerivAt z).comp a hzd
  have h := (hzd.mul h1).div h2 hL
  refine h.congr_deriv ?_
  have ode := lam_ode s z
  have e2 : (lam s).derivative.derivative.eval z
      = (s * (lam s).eval z - (1 + z) * (lam s).derivative.eval z) / z := by
    rw [eq_div_iff hz0.ne']
    linear_combination ode
  have e3 : r * (a ^ 2 - 1) / a ^ 2 = -(z * ((1 + a) / (a * (1 - a)))) := by
    rw [hz]
    have := hb.ne'
    have := ha0.ne'
    field_simp
    ring
  unfold vfun
  rw [← hz]
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [← hz, e2, e3]
  have := hz0.ne'
  generalize (lam s).eval z = L at hL ⊢
  generalize (lam s).derivative.eval z = L1
  generalize (1 + a) / (a * (1 - a)) = k
  field_simp
  ring

lemma continuousAt_vfun (s : ℕ) {r a : ℝ} (hr : 0 < r) (ha0 : 0 < a) :
    ContinuousAt (vfun s r) a := by
  have hz : 0 ≤ r * (1 - a) ^ 2 / a := by positivity
  have c := (hasDerivAt_z r ha0.ne').continuousAt
  unfold vfun
  refine ContinuousAt.div (c.mul ?_) ?_ (lam_eval_pos s hz).ne'
  · exact ((lam s).derivative.continuous.continuousAt).comp c
  · exact ((lam s).continuous.continuousAt).comp c

lemma vfun_nonneg (s : ℕ) {r a : ℝ} (hr : 0 < r) (ha0 : 0 < a) : 0 ≤ vfun s r a := by
  have hz : 0 ≤ r * (1 - a) ^ 2 / a := by positivity
  exact div_nonneg (mul_nonneg hz (lam_deriv_eval_nonneg s hz)) (lam_eval_pos s hz).le

lemma vfun_one (s : ℕ) (r : ℝ) : vfun s r 1 = 0 := by simp [vfun]

/-- The coefficients of the quadratic `Q`. -/
noncomputable def Bq (r a : ℝ) : ℝ :=
  (a ^ 4 * r + a ^ 3 - 2 * a ^ 2 * r + 2 * a ^ 2 - a + r) / (a * (a + 1) ^ 2)

noncomputable def Cq (s r a : ℝ) : ℝ :=
  -(s * (a - 1) ^ 2 * (a ^ 2 * r + 2 * a * r - a + r)) / (a * (a + 1) ^ 2)

/-- The positive root of `Q`. -/
noncomputable def phi (s r a : ℝ) : ℝ :=
  (-Bq r a + Real.sqrt (Bq r a ^ 2 - 4 * Cq s r a)) / 2

lemma Cq_neg {s r a : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (ha0 : 0 < a) (ha1 : a < 1) :
    Cq s r a < 0 := by
  have h1 : 0 < a ^ 2 * r + 2 * a * r - a + r := by
    nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hr), sq_nonneg a]
  have h2 : 0 < (a - 1) ^ 2 := by
    have : a - 1 ≠ 0 := by linarith
    positivity
  unfold Cq
  refine div_neg_of_neg_of_pos (neg_neg_of_pos ?_) (by positivity)
  exact mul_pos (mul_pos hs h2) h1

lemma disc_pos {s r a : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    0 < Bq r a ^ 2 - 4 * Cq s r a := by
  rcases eq_or_lt_of_le ha1 with h | h
  · subst h
    have e1 : Bq r 1 = 1 / 2 := by unfold Bq; ring
    have e2 : Cq s r 1 = 0 := by simp [Cq]
    rw [e1, e2]; norm_num
  · have := Cq_neg hs hr ha0 h
    nlinarith [sq_nonneg (Bq r a)]

lemma phi_quad {s r a : ℝ} (hD : 0 < Bq r a ^ 2 - 4 * Cq s r a) :
    phi s r a ^ 2 + Bq r a * phi s r a + Cq s r a = 0 := by
  have h := Real.sq_sqrt hD.le
  unfold phi
  linear_combination h / 4

lemma phi_add_pos {s r a : ℝ} (hD : 0 < Bq r a ^ 2 - 4 * Cq s r a) :
    0 < 2 * phi s r a + Bq r a := by
  have := Real.sqrt_pos.2 hD
  unfold phi
  linarith

lemma phi_pos {s r a : ℝ} (hC : Cq s r a < 0) : 0 < phi s r a := by
  have h : |Bq r a| < Real.sqrt (Bq r a ^ 2 - 4 * Cq s r a) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have := le_abs_self (Bq r a)
  unfold phi
  linarith

noncomputable def Bq' (r a : ℝ) : ℝ :=
  (a ^ 5 * r + 3 * a ^ 4 * r + 2 * a ^ 3 * r - 2 * a ^ 2 * r + 4 * a ^ 2 - 3 * a * r - r)
    / (a ^ 2 * (a + 1) ^ 3)

noncomputable def Cq' (s r a : ℝ) : ℝ :=
  -(s * (a - 1) * (a ^ 4 * r + 4 * a ^ 3 * r + 6 * a ^ 2 * r - 4 * a ^ 2 + 4 * a * r + r))
    / (a ^ 2 * (a + 1) ^ 3)

lemma hasDerivAt_Bq (r : ℝ) {a : ℝ} (ha : 0 < a) : HasDerivAt (Bq r) (Bq' r a) a := by
  have num := ((((((hasDerivAt_pow 4 a).mul_const r).add (hasDerivAt_pow 3 a)).sub
    (((hasDerivAt_pow 2 a).const_mul 2).mul_const r)).add
    ((hasDerivAt_pow 2 a).const_mul 2)).sub (hasDerivAt_id a)).add_const r
  have den := (hasDerivAt_id a).mul (((hasDerivAt_id a).add_const 1).pow 2)
  have h1 : a ≠ 0 := ha.ne'
  have h2 : a + 1 ≠ 0 := by positivity
  have h := num.div den (mul_ne_zero h1 (pow_ne_zero 2 h2))
  refine h.congr_deriv ?_
  unfold Bq'
  simp only [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

lemma hasDerivAt_Cq (s r : ℝ) {a : ℝ} (ha : 0 < a) : HasDerivAt (Cq s r) (Cq' s r a) a := by
  have num := (((((hasDerivAt_id a).sub_const 1).pow 2).const_mul s).mul
    (((((hasDerivAt_pow 2 a).mul_const r).add
      (((hasDerivAt_id a).const_mul 2).mul_const r)).sub (hasDerivAt_id a)).add_const r)).neg
  have den := (hasDerivAt_id a).mul (((hasDerivAt_id a).add_const 1).pow 2)
  have h1 : a ≠ 0 := ha.ne'
  have h2 : a + 1 ≠ 0 := by positivity
  have h := num.div den (mul_ne_zero h1 (pow_ne_zero 2 h2))
  refine h.congr_deriv ?_
  unfold Cq'
  simp only [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  push_cast
  field_simp
  ring

lemma hasDerivAt_phi {s r a : ℝ} (ha : 0 < a) (hD : 0 < Bq r a ^ 2 - 4 * Cq s r a) :
    HasDerivAt (phi s r)
      (-(Bq' r a * phi s r a + Cq' s r a) / (2 * phi s r a + Bq r a)) a := by
  have hB := hasDerivAt_Bq r ha
  have hC := hasDerivAt_Cq s r ha
  have h := (hB.neg.add (((hB.pow 2).sub (hC.const_mul 4)).sqrt hD.ne')).div_const 2
  refine h.congr_deriv ?_
  have hsq : Real.sqrt (Bq r a ^ 2 - 4 * Cq s r a) = 2 * phi s r a + Bq r a := by
    unfold phi; ring
  have hpos := (phi_add_pos hD).ne'
  simp only [Pi.sub_apply, Pi.pow_apply]
  rw [hsq]
  push_cast
  field_simp
  ring

/-- `v ≤ φ` on `(0, 1]`, by comparison of the two flows backwards from `α = 1`. -/
lemma vfun_le_phi (s : ℕ) (hs : 2 ≤ s) {r : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1)
    {α : ℝ} (h0 : 0 < α) (h3 : α < 1) : vfun s r α ≤ phi s r α := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  set e : ℝ → ℝ := fun a => vfun s r a - phi s r a with he
  by_contra hcon
  rw [not_le] at hcon
  have hα : 0 < e α := by simp only [he]; linarith
  have e1 : e 1 = 0 := by
    have hB : Bq r 1 = 1 / 2 := by unfold Bq; ring
    have hC : Cq s r 1 = 0 := by simp [Cq]
    have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 2 - 4 * 0) = 1 / 2 := by
      rw [mul_zero, sub_zero, Real.sqrt_sq (by norm_num)]
    simp only [he, vfun_one, phi, hB, hC, hsq]
    norm_num
  have cont : ContinuousOn e (Set.Icc α 1) := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le h0 ha.1
    have hD := disc_pos hs0 hr1 ha0 ha.2
    exact ((continuousAt_vfun s hr ha0).sub
      (hasDerivAt_phi ha0 hD).continuousAt).continuousWithinAt
  -- the first point after `α` where `e` is not positive
  set Z : Set ℝ := Set.Icc α 1 ∩ e ⁻¹' Set.Iic 0 with hZ
  have Zne : Z.Nonempty := ⟨1, ⟨h3.le, le_rfl⟩, le_of_eq e1⟩
  have Zclosed : IsClosed Z := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Zbdd : BddBelow Z := ⟨α, fun x hx => hx.1.1⟩
  have hm := Zclosed.csInf_mem Zne Zbdd
  set x1 := sInf Z with hx1
  have hx1α : α ≤ x1 := hm.1.1
  have hx11 : x1 ≤ 1 := hm.1.2
  have hex1 : e x1 ≤ 0 := hm.2
  have pos : ∀ x ∈ Set.Ioo α x1, 0 < e x := by
    intro x hx
    by_contra h
    rw [not_lt] at h
    have : x1 ≤ x := csInf_le Zbdd ⟨⟨hx.1.le, le_trans hx.2.le hx11⟩, h⟩
    linarith [hx.2]
  have mono : MonotoneOn e (Set.Icc α x1) := by
    have der : ∀ x ∈ Set.Ioo α x1, ∃ e' : ℝ, HasDerivAt e e' x ∧ 0 ≤ e' := by
      intro x hx
      have hx0 : 0 < x := h0.trans hx.1
      have hx1' : x < 1 := lt_of_lt_of_le hx.2 hx11
      have hb : 0 < 1 - x := by linarith
      have hD := disc_pos hs0 hr1 hx0 hx1'.le
      have hC := Cq_neg hs0 hr1 hx0 hx1'
      have hv := hasDerivAt_vfun s hr hx0 hx1'
      have hφ := hasDerivAt_phi hx0 hD
      refine ⟨_, hv.sub hφ, ?_⟩
      have hQ := phi_quad hD
      have hsum := phi_add_pos hD
      have hφ0 := (phi_pos hC).le
      have hex := pos x hx
      simp only [he] at hex
      set f := phi s r x with hf
      set v := vfun s r x with hvdef
      set z := r * (1 - x) ^ 2 / x with hz
      set k := (1 + x) / (x * (1 - x)) with hk
      have hk0 : 0 < k := by rw [hk]; positivity
      have hz0 : 0 ≤ z := by positivity
      have flow := flow_nonneg s hs h1 h2 hx0 hx1' hφ0 (Bq r x) (Cq s r x) _ hC hQ rfl
        (resultant_identity (a := x) (r := r) (s := s) hx0)
      set X := M1 x r s * f + (s * (1 - x) ^ 2 *
        (2 * r * (1 - x) * (1 + x) ^ 3 - x * (1 + 2 * x - x ^ 2))) with hX
      have idn : Bq' r x * f + Cq' s r x + (2 * f + Bq r x) * -(k * (s * z - z * f - f ^ 2))
          = k * X / (x * (1 + x) ^ 4) := by
        have lin : Bq' r x * f + Cq' s r x + (2 * f + Bq r x) * -(k * (s * z - z * f - f ^ 2))
            - k * X / (x * (1 + x) ^ 4)
            = (-(x ^ 4 * r + 2 * x ^ 3 * f - x ^ 3 + 4 * x ^ 2 * f - 2 * x ^ 2 * r
                - 2 * x ^ 2 + 2 * x * f + x + r) / (x ^ 2 * (x - 1) * (x + 1)))
              * (f ^ 2 + Bq r x * f + Cq s r x) := by
          have g1 : x ≠ 0 := hx0.ne'
          have g2 : x + 1 ≠ 0 := by positivity
          have g3 : 1 + x ≠ 0 := by positivity
          have g4 : 1 - x ≠ 0 := hb.ne'
          have g5 : x - 1 ≠ 0 := by intro h; apply g4; linarith
          rw [hX, M1_eq, hk, hz]
          unfold Bq' Cq' Bq Cq
          field_simp
          ring
        rw [hQ, mul_zero, sub_eq_zero] at lin
        exact lin
      have hψ : 0 ≤ Bq' r x * f + Cq' s r x + (2 * f + Bq r x) * -(k * (s * z - z * f - f ^ 2)) := by
        rw [idn]
        exact div_nonneg (mul_nonneg hk0.le flow) (by positivity)
      have hφ' : -(Bq' r x * f + Cq' s r x) / (2 * f + Bq r x)
          ≤ -(k * (s * z - z * f - f ^ 2)) := by
        rw [div_le_iff₀ hsum]
        linarith
      have hmon : -(k * (s * z - z * f - f ^ 2)) ≤ -(k * (s * z - z * v - v ^ 2)) := by
        have : 0 ≤ k * ((v - f) * (z + v + f)) :=
          mul_nonneg hk0.le (mul_nonneg hex.le (by linarith))
        linarith
      have := hφ'.trans hmon
      rw [neg_mul]
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc α x1)
      (cont.mono (Set.Icc_subset_Icc le_rfl hx11)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      obtain ⟨e', h, _⟩ := der x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      obtain ⟨e', h, h'⟩ := der x hx
      rw [h.deriv]; exact h'
  have := mono (Set.left_mem_Icc.2 hx1α) (Set.right_mem_Icc.2 hx1α) hx1α
  linarith

/-- `P'(α) / P(α)`, written through `v`. -/
noncomputable def kP (s : ℕ) (r a : ℝ) : ℝ := s / a - (1 + a) / (a * (1 - a)) * vfun s r a

lemma kP_monotone (s : ℕ) (hs : 2 ≤ s) {r : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1) :
    MonotoneOn (kP s r) (Set.Ioo 0 1) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have der : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ k' : ℝ, HasDerivAt (kP s r) k' x ∧ 0 ≤ k' := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hb : 0 < 1 - x := by linarith
    have g1 : x ≠ 0 := hx0.ne'
    have g4 : 1 - x ≠ 0 := hb.ne'
    have g2 : x + 1 ≠ 0 := by positivity
    have hD := disc_pos hs0 hr1 hx0 hx1.le
    have hC := Cq_neg hs0 hr1 hx0 hx1
    have hv := hasDerivAt_vfun s hr hx0 hx1
    have hA := (hasDerivAt_const x (s : ℝ)).div (hasDerivAt_id x) g1
    have hK := ((hasDerivAt_id x).const_add 1).div
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)) (mul_ne_zero g1 g4)
    have h := hA.sub (hK.mul hv)
    refine ⟨_, h, ?_⟩
    have hQ := phi_quad hD
    have hsum := phi_add_pos hD
    have hle := vfun_le_phi s hs h1 h2 hx0 hx1
    have hv0 := vfun_nonneg s (a := x) hr hx0
    simp only [id, Pi.mul_apply, Pi.div_apply]
    set f := phi s r x with hf
    set v := vfun s r x with hvdef
    have hQv : v ^ 2 + Bq r x * v + Cq s r x ≤ 0 := by
      have hf0 : 0 < f := phi_pos hC
      have hfb : 0 < f + Bq r x := by
        have : 0 < f * (f + Bq r x) := by nlinarith
        exact pos_of_mul_pos_right this hf0.le
      have : (v - f) * (v + f + Bq r x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith
    have e : (0 * x - (s : ℝ) * 1) / x ^ 2
        - ((1 * (x * (1 - x)) - (1 + x) * (1 * (1 - x) + x * -1)) / (x * (1 - x)) ^ 2 * v
          + (1 + x) / (x * (1 - x)) * (-((1 + x) / (x * (1 - x))) *
            (s * (r * (1 - x) ^ 2 / x) - r * (1 - x) ^ 2 / x * v - v ^ 2)))
        = -((1 + x) ^ 2 * (v ^ 2 + Bq r x * v + Cq s r x)) / (x * (1 - x)) ^ 2 := by
      unfold Bq Cq
      field_simp
      ring
    rw [e]
    refine div_nonneg (neg_nonneg.2 ?_) (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQv
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · obtain ⟨_, h, _⟩ := der x hx
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    obtain ⟨_, h, _⟩ := der x hx
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at hx
    obtain ⟨_, h, h'⟩ := der x hx
    rw [h.deriv]; exact h'

/-! ### The inequality `p < q ^ (2 - α)` -/

/-- `P(α) = α^s Λ(r (1 - α)² / α)` written without the division. -/
noncomputable def Ppoly (s : ℕ) (r α : ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), (s.choose j : ℝ) * r ^ j / j ! * (1 - α) ^ (2 * j) * α ^ (s - j)

noncomputable def pSum (s : ℕ) (r α : ℝ) : ℝ :=
  ∑ b ∈ range (s + 1), pm (α * r) b * cdf ((1 - α) * r) (s - b) ^ 2

noncomputable def dSum (s : ℕ) (r α : ℝ) : ℝ :=
  ∑ b ∈ range (s + 1), pm (α * r) b * pm ((1 - α) * r) (s - b) ^ 2

/-- `P(Po(x) < n)`. -/
noncomputable def cdfLt (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, pm x k

lemma cdf_eq_cdfLt (x : ℝ) (n : ℕ) : cdf x n = cdfLt x n + pm x n := sum_range_succ _ _

lemma hasDerivAt_pSum (s : ℕ) (r α : ℝ) :
    HasDerivAt (pSum s r) (r * dSum s r α) α := by
  set x := α * r with hx
  set y := (1 - α) * r with hy
  let prev : ℕ → ℝ := fun b => match b with
    | 0 => 0
    | k + 1 => pm x k
  have hpm : ∀ b : ℕ, HasDerivAt (fun z => pm z b) (prev b - pm x b) x := by
    intro b
    cases b with
    | zero => simpa [prev] using hasDerivAt_pm_zero x
    | succ k => exact hasDerivAt_pm_succ x k
  have hterm : ∀ b ∈ range (s + 1),
      HasDerivAt (fun a => pm (a * r) b * cdf ((1 - a) * r) (s - b) ^ 2)
        ((prev b - pm x b) * r * cdf y (s - b) ^ 2
          + pm x b * ((2 : ℕ) * cdf y (s - b) ^ (2 - 1) * (-pm y (s - b) * (-1 * r)))) α := by
    intro b _
    have hi : HasDerivAt (fun a => a * r) r α := by simpa using (hasDerivAt_id α).mul_const r
    have ho : HasDerivAt (fun a => (1 - a) * r) (-1 * r) α :=
      ((hasDerivAt_id α).const_sub 1).mul_const r
    have k1 := HasDerivAt.comp α (h₂ := fun z => pm z b) (by rw [← hx]; exact hpm b) hi
    have k2 := HasDerivAt.comp α (h₂ := fun z => cdf z (s - b))
      (by rw [← hy]; exact hasDerivAt_cdf y (s - b)) ho
    exact k1.mul (k2.pow 2)
  have h := HasDerivAt.fun_sum hterm
  refine h.congr_deriv ?_
  have shift : ∑ b ∈ range (s + 1), prev b * cdf y (s - b) ^ 2
      = ∑ b ∈ range (s + 1), pm x b * cdfLt y (s - b) ^ 2 := by
    rw [sum_range_succ', sum_range_succ]
    have z1 : prev 0 = 0 := rfl
    have z2 : cdfLt y (s - s) = 0 := by simp [cdfLt]
    rw [z1, z2]
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have e : cdf y (s - (k + 1)) = cdfLt y (s - k) := by
      unfold cdf cdfLt
      rw [show s - (k + 1) + 1 = s - k by omega]
    show pm x k * cdf y (s - (k + 1)) ^ 2 = _
    rw [e]
  have split : ∀ b : ℕ, (prev b - pm x b) * r * cdf y (s - b) ^ 2
        + pm x b * ((2 : ℕ) * cdf y (s - b) ^ (2 - 1) * (-pm y (s - b) * (-1 * r)))
      = r * (prev b * cdf y (s - b) ^ 2)
        - r * (pm x b * cdfLt y (s - b) ^ 2) + r * (pm x b * pm y (s - b) ^ 2) := by
    intro b
    rw [cdf_eq_cdfLt]
    push_cast
    ring
  simp only [split]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, shift, sub_self,
    zero_add]
  rfl

lemma dSum_eq (s : ℕ) (r α : ℝ) :
    dSum s r α = Real.exp (-(r * (2 - α))) * r ^ s / s ! * Ppoly s r α := by
  unfold dSum Ppoly
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hj' : j ≤ s := by omega
  have e1 : s + 1 - 1 - j = s - j := by omega
  have e2 : s - (s - j) = j := by omega
  rw [e1, e2]
  have e3 : Real.exp (-(r * (2 - α)))
      = Real.exp (-(α * r)) * Real.exp (-((1 - α) * r)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e4 : r ^ s = r ^ (s - j) * r ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  have e5 : (s.choose j : ℝ) = s ! / (j ! * (s - j) !) := by
    rw [Nat.cast_choose ℝ hj']
  unfold pm
  rw [e3, e4, e5, pow_mul, mul_pow α r, mul_pow (1 - α) r]
  have f1 : (s ! : ℝ) ≠ 0 := by positivity
  have f2 : (j ! : ℝ) ≠ 0 := by positivity
  have f3 : ((s - j) ! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [pow_right_comm (1 - α) j 2]
  ring

lemma Ppoly_eq (s : ℕ) (r : ℝ) {α : ℝ} (h : α ≠ 0) :
    Ppoly s r α = α ^ s * (lam s).eval (r * (1 - α) ^ 2 / α) := by
  have e : (lam s).eval (r * (1 - α) ^ 2 / α)
      = ∑ j ∈ range (s + 1), (s.choose j : ℝ) / j ! * (r * (1 - α) ^ 2 / α) ^ j := by
    simp [lam, Polynomial.eval_finsetSum]
  rw [e, Ppoly, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hj' : j ≤ s := by omega
  have e1 : α ^ s = α ^ (s - j) * α ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [e1, div_pow, mul_pow, ← pow_mul]
  have f1 : α ^ j ≠ 0 := pow_ne_zero _ h
  field_simp

lemma Ppoly_pos (s : ℕ) {r α : ℝ} (hr : 0 < r) (h0 : 0 < α) : 0 < Ppoly s r α := by
  rw [Ppoly_eq s r h0.ne']
  exact mul_pos (pow_pos h0 s) (lam_eval_pos s (by positivity))

lemma hasDerivAt_Ppoly (s : ℕ) {r α : ℝ} (hr : 0 < r) (h0 : 0 < α) (h1 : α < 1) :
    HasDerivAt (Ppoly s r) (Ppoly s r α * kP s r α) α := by
  have hb : 0 < 1 - α := by linarith
  have ev : Ppoly s r =ᶠ[𝓝 α] fun x => x ^ s * (lam s).eval (r * (1 - x) ^ 2 / x) := by
    filter_upwards [lt_mem_nhds h0] with x hx
    exact Ppoly_eq s r hx.ne'
  have hcomp : HasDerivAt (fun x => (lam s).eval (r * (1 - x) ^ 2 / x))
      ((lam s).derivative.eval (r * (1 - α) ^ 2 / α) * (r * (α ^ 2 - 1) / α ^ 2)) α :=
    HasDerivAt.comp α (h := fun x => r * (1 - x) ^ 2 / x) (h₂ := fun z => (lam s).eval z)
      ((lam s).hasDerivAt (r * (1 - α) ^ 2 / α)) (hasDerivAt_z r h0.ne')
  have h := (hasDerivAt_pow s α).mul hcomp
  refine (h.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [Ppoly_eq s r h0.ne']
  unfold kP vfun
  have hL := (lam_eval_pos s (z := r * (1 - α) ^ 2 / α) (by positivity)).ne'
  generalize (lam s).eval (r * (1 - α) ^ 2 / α) = L at hL ⊢
  generalize (lam s).derivative.eval (r * (1 - α) ^ 2 / α) = L1
  cases s with
  | zero =>
    have := h0.ne'
    have := hb.ne'
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    field_simp
    ring
  | succ n =>
    have := h0.ne'
    have := hb.ne'
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- The sign of `(log d)' - L` changes at most once, from negative to positive. -/
def SingleCrossing (s : ℕ) (r L : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → y < 1 → 0 < r + kP s r x - L → 0 < r + kP s r y - L

lemma singleCrossing_of_two_le (s : ℕ) (hs : 2 ≤ s) {r : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1)
    (L : ℝ) : SingleCrossing s r L := by
  intro x y hx hxy hy h
  have := kP_monotone s hs h1 h2 ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy.le
  linarith

lemma singleCrossing_one {r L : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (hL : L = -Real.log (cdf r 1)) :
    SingleCrossing 1 r L := by
  have hr : 0 < r := by linarith
  have hcdf : cdf r 1 = Real.exp (-r) * (1 + r) := by
    norm_num [cdf, pm, sum_range_succ]
    ring
  have hL' : L = r - Real.log (1 + r) := by
    rw [hL, hcdf, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    ring
  set c := r - L with hc
  have hc' : c = Real.log (1 + r) := by rw [hc, hL']; ring
  have hc0 : 0 ≤ c := by rw [hc']; exact Real.log_nonneg (by linarith)
  have key : ∀ x : ℝ, 0 < x → x < 1 →
      (r + kP 1 r x - L) * Ppoly 1 r x
        = c * (x + r * (1 - x) ^ 2) + (1 - 2 * r * (1 - x)) := by
    intro x hx hx1
    have hP : ∀ a : ℝ, Ppoly 1 r a = a + r * (1 - a) ^ 2 := by
      intro a
      simp [Ppoly, sum_range_succ]
    have hd : HasDerivAt (Ppoly 1 r) (1 - 2 * r * (1 - x)) x := by
      have e : Ppoly 1 r = fun a => a + r * (1 - a) ^ 2 := funext hP
      rw [e]
      refine ((hasDerivAt_id x).add
        ((((hasDerivAt_id x).const_sub 1).pow 2).const_mul r)).congr_deriv ?_
      simp only [id]
      push_cast
      ring
    have u := (hasDerivAt_Ppoly 1 hr hx hx1).unique hd
    rw [hP] at u ⊢
    rw [hc]
    linear_combination u
  intro x y hx hxy hy h
  have hx1 : x < 1 := hxy.trans hy
  have hy0 : 0 < y := hx.trans hxy
  have px := Ppoly_pos 1 hr hx
  have py := Ppoly_pos 1 hr hy0
  have kx : 0 < c * (x + r * (1 - x) ^ 2) + (1 - 2 * r * (1 - x)) := by
    rw [← key x hx hx1]; exact mul_pos h px
  have ky : 0 < c * (y + r * (1 - y) ^ 2) + (1 - 2 * r * (1 - y)) := by
    by_contra hcon
    rw [not_lt] at hcon
    have hk1 : c * (0 + r * (1 - 0) ^ 2) + (1 - 2 * r * (1 - 0)) < 0 := by
      have h3 : c - 2 < -(9 / 10) + (r - 2) * 0 := by
        have h4 : c ≤ Real.log 3 := by
          rw [hc']; exact Real.log_le_log (by positivity) (by linarith)
        have h5 : Real.log 3 < 11 / 10 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have h6 := Real.sum_le_exp_of_nonneg (x := 11 / 10) (by norm_num) 8
          norm_num [sum_range_succ, Nat.factorial] at h6
          linarith
        linarith
      rcases le_or_gt r (6 / 5) with h7 | h7
      · have h4 : c ≤ Real.log (11 / 5) := by
          rw [hc']; exact Real.log_le_log (by positivity) (by linarith)
        have h5 : Real.log (11 / 5) < 4 / 5 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have h6 := Real.sum_le_exp_of_nonneg (x := 4 / 5) (by norm_num) 8
          norm_num [sum_range_succ, Nat.factorial] at h6
          linarith
        have := mul_le_mul_of_nonneg_right (h4.trans h5.le) hr.le
        nlinarith
      · have := mul_lt_mul_of_pos_right (show c - 2 < -(9 / 10) by linarith) hr
        nlinarith
    have : 0 < (y - x) * 1 := by linarith
    -- convexity: a convex quadratic that is non-positive at `0` and `y` is so in between
    have conv : y * (c * (x + r * (1 - x) ^ 2) + (1 - 2 * r * (1 - x)))
        = x * (c * (y + r * (1 - y) ^ 2) + (1 - 2 * r * (1 - y)))
          + (y - x) * (c * (0 + r * (1 - 0) ^ 2) + (1 - 2 * r * (1 - 0)))
          - c * r * x * y * (y - x) := by ring
    have p1 := mul_pos hy0 kx
    have p2 := mul_nonpos_of_nonneg_of_nonpos hx.le hcon
    have p3 := mul_neg_of_pos_of_neg (sub_pos.2 hxy) hk1
    have p4 : 0 ≤ c * r * x * y * (y - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 hr.le) hx.le) hy0.le)
        (sub_pos.2 hxy).le
    linarith
  rw [← key y hy0 hy] at ky
  exact pos_of_mul_pos_left ky py.le

lemma continuous_pm_comp {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous fun a => pm (f a) k := by
  unfold pm
  fun_prop

lemma pSum_lt (s : ℕ) (hs : 1 ≤ s) {r : ℝ} (h1 : (s : ℝ) ≤ r) (h2 : r ≤ s + 1)
    (hcross : SingleCrossing s r (-Real.log (cdf r s))) {α : ℝ} (h0 : 0 < α) (h3 : α < 1) :
    Real.log (pSum s r α) < (2 - α) * Real.log (cdf r s) ∧ 0 < pSum s r α := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < r := by linarith
  set q := cdf r s with hq
  have hq0 : 0 < q := cdf_pos hr s
  set L := -Real.log q with hL
  have ppos : ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 < pSum s r a := by
    intro a ha
    have hx : 0 ≤ a * r := mul_nonneg ha.1 hr.le
    have hy : 0 ≤ (1 - a) * r := mul_nonneg (by linarith [ha.2]) hr.le
    have cpos : ∀ n, 0 < cdf ((1 - a) * r) n := by
      intro n
      refine lt_of_lt_of_le ?_ (single_le_sum (fun k _ => pm_nonneg hy k)
        (show 0 ∈ range (n + 1) by simp))
      simp [pm, Real.exp_pos]
    refine sum_pos' (fun b _ => mul_nonneg (pm_nonneg hx b) (sq_nonneg _)) ⟨0, by simp, ?_⟩
    have : 0 < pm (a * r) 0 := by simp [pm, Real.exp_pos]
    exact mul_pos this (pow_pos (cpos _) 2)
  refine ⟨?_, ppos α ⟨h0.le, h3.le⟩⟩
  have p0 : pSum s r 0 = q ^ 2 := by
    unfold pSum
    rw [sum_eq_single 0]
    · simp [pm, hq]
    · intro b _ hb
      simp [pm, zero_pow hb]
    · simp
  have p1 : pSum s r 1 = q := by
    unfold pSum
    rw [hq, cdf]
    refine sum_congr rfl fun b _ => ?_
    have : ∀ n, cdf 0 n = 1 := by
      intro n
      unfold cdf
      rw [sum_eq_single 0]
      · simp [pm]
      · intro b _ hb
        simp [pm, zero_pow hb]
      · simp
    simp [this]
  have d0 : dSum s r 0 = pm r s ^ 2 := by
    unfold dSum
    rw [sum_eq_single 0]
    · simp [pm]
    · intro b _ hb
      simp [pm, zero_pow hb]
    · simp
  set f : ℝ → ℝ := fun a => Real.log (pSum s r a) - (2 - a) * Real.log q with hf
  set g : ℝ → ℝ := fun a => r * dSum s r a - L * pSum s r a with hg
  have pcont : Continuous (pSum s r) :=
    continuous_iff_continuousAt.2 fun a => (hasDerivAt_pSum s r a).continuousAt
  have dcont : Continuous (dSum s r) := by
    unfold dSum
    refine continuous_finsetSum _ fun b _ => ?_
    exact (continuous_pm_comp (by fun_prop) b).mul ((continuous_pm_comp (by fun_prop) _).pow 2)
  have fcont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub (pcont.continuousOn.log fun a ha => (ppos a ha).ne') ?_
    exact (by fun_prop : Continuous fun a : ℝ => (2 - a) * Real.log q).continuousOn
  have gcont : Continuous g := (continuous_const.mul dcont).sub (continuous_const.mul pcont)
  have fd : ∀ a ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g a / pSum s r a) a := by
    intro a ha
    have pa := (ppos a (Set.Ioo_subset_Icc_self ha)).ne'
    have h := ((hasDerivAt_pSum s r a).log pa).sub
      (((hasDerivAt_id a).const_sub 2).mul_const (Real.log q))
    refine h.congr_deriv ?_
    simp only [hg, hL]
    field_simp
  have gd : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (r * dSum s r a * (r + kP s r a - L)) a := by
    intro a ha
    have hex : HasDerivAt (fun x => Real.exp (-(r * (2 - x))) * r ^ s / s !)
        (Real.exp (-(r * (2 - a))) * r ^ s / s ! * r) a := by
      have h := ((((hasDerivAt_id a).const_sub 2).const_mul r).neg.exp.mul_const (r ^ s)).div_const
        (s ! : ℝ)
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]
      ring
    have hd : HasDerivAt (dSum s r) (dSum s r a * (r + kP s r a)) a := by
      have h := hex.mul (hasDerivAt_Ppoly s hr ha.1 ha.2)
      have e : dSum s r = fun x => Real.exp (-(r * (2 - x))) * r ^ s / s ! * Ppoly s r x :=
        funext fun x => dSum_eq s r x
      rw [e]
      refine h.congr_deriv ?_
      ring
    have h := (hd.const_mul r).sub ((hasDerivAt_pSum s r a).const_mul L)
    refine h.congr_deriv ?_
    ring
  have g0 : g 0 < 0 := by
    have hA := lemmaA s hs h1 h2
    rw [← hq] at hA
    simp only [hg, d0, p0]
    have := mul_lt_mul_of_pos_right hA (pow_pos hq0 2)
    have e : r * (pm r s / q) ^ 2 * q ^ 2 = r * pm r s ^ 2 := by
      have := hq0.ne'
      field_simp
    rw [e] at this
    rw [hL]
    linarith
  have f0 : f 0 = 0 := by
    simp only [hf, p0, sub_zero]
    rw [Real.log_pow]
    push_cast
    ring
  have f1 : f 1 = 0 := by
    simp only [hf, p1]
    ring
  suffices f α < 0 by simp only [hf] at this; linarith
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨c1', hc1, e1⟩ := exists_hasDerivAt_eq_slope f (fun a => g a / pSum s r a) h0
    (fcont.mono (Set.Icc_subset_Icc le_rfl h3.le))
    (fun a ha => fd a ⟨ha.1, ha.2.trans h3⟩)
  obtain ⟨c2', hc2, e2⟩ := exists_hasDerivAt_eq_slope f (fun a => g a / pSum s r a) h3
    (fcont.mono (Set.Icc_subset_Icc h0.le le_rfl))
    (fun a ha => fd a ⟨h0.trans ha.1, ha.2⟩)
  have c11 : c1' < 1 := hc1.2.trans h3
  have c20 : 0 < c2' := h0.trans hc2.1
  have c12 : c1' < c2' := hc1.2.trans hc2.1
  have g1 : 0 ≤ g c1' := by
    have h : 0 ≤ g c1' / pSum s r c1' := by
      rw [e1, f0]
      exact div_nonneg (by linarith) (by linarith)
    have := mul_nonneg h (ppos c1' ⟨hc1.1.le, c11.le⟩).le
    rwa [div_mul_cancel₀ _ (ppos c1' ⟨hc1.1.le, c11.le⟩).ne'] at this
  have g2 : g c2' ≤ 0 := by
    have h : g c2' / pSum s r c2' ≤ 0 := by
      rw [e2, f1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg h (ppos c2' ⟨c20.le, hc2.2.le⟩).le
    rwa [div_mul_cancel₀ _ (ppos c2' ⟨c20.le, hc2.2.le⟩).ne'] at this
  obtain ⟨e0, he0, ee⟩ := exists_hasDerivAt_eq_slope g
    (fun a => r * dSum s r a * (r + kP s r a - L)) hc1.1 gcont.continuousOn
    (fun a ha => gd a ⟨ha.1, ha.2.trans c11⟩)
  have dpos : ∀ a : ℝ, 0 < a → 0 < r * dSum s r a := by
    intro a ha
    rw [dSum_eq]
    exact mul_pos hr (mul_pos (by positivity) (Ppoly_pos s hr ha))
  have ke : 0 < r + kP s r e0 - L := by
    have h : 0 < r * dSum s r e0 * (r + kP s r e0 - L) := by
      rw [ee]
      exact div_pos (by linarith) (by linarith [hc1.1])
    exact pos_of_mul_pos_right h (dpos e0 he0.1).le
  have mono : StrictMonoOn g (Set.Icc c1' c2') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) gcont.continuousOn (fun a ha => ?_)
    rw [interior_Icc] at ha
    have a0 : 0 < a := hc1.1.trans ha.1
    have a1 : a < 1 := ha.2.trans hc2.2
    rw [(gd a ⟨a0, a1⟩).deriv]
    exact mul_pos (dpos a a0) (hcross e0 a he0.1 (he0.2.trans ha.1) a1 ke)
  have := mono (Set.left_mem_Icc.2 c12.le) (Set.right_mem_Icc.2 c12.le) c12
  linarith

/-! ### Reduction (Proposition 1.7 of the source) and the conjecture -/

/-- Lemma D.3 of the source. -/
lemma lemmaD3 {β x : ℝ} (h1 : 1 ≤ β) (h2 : β ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ 2 * x - 1 + (1 - x) ^ β - x ^ β := by
  set F : ℝ → ℝ := fun x => 2 * x - 1 + (1 - x) ^ β - x ^ β with hF
  set F' : ℝ → ℝ := fun x => 2 - β * (1 - x) ^ (β - 1) - β * x ^ (β - 1) with hF'
  have hd : ∀ y, HasDerivAt F (F' y) y := by
    intro y
    have k1 := ((hasDerivAt_id y).const_sub 1).rpow_const (p := β) (Or.inr h1)
    have k2 := (hasDerivAt_id y).rpow_const (p := β) (Or.inr h1)
    have h := ((((hasDerivAt_id y).const_mul 2).sub_const 1).add k1).sub k2
    refine h.congr_deriv ?_
    simp only [hF', id]
    ring
  have anti : AntitoneOn F' (Set.Ioo 0 (1 / 2)) := by
    have hd' : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F'
        (-(β * (-1 * (β - 1) * (1 - y) ^ (β - 1 - 1))) - β * (1 * (β - 1) * y ^ (β - 1 - 1))) y := by
      intro y hy
      have n1 : (1 : ℝ) - y ≠ 0 := by
        have := hy.2
        intro h; linarith
      have k1 := ((hasDerivAt_id y).const_sub 1).rpow_const (p := β - 1) (Or.inl n1)
      have k2 := (hasDerivAt_id y).rpow_const (p := β - 1) (Or.inl hy.1.ne')
      exact ((k1.const_mul β).const_sub 2).sub (k2.const_mul β)
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun y hy => (hd' y hy).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ioo] at hy
      exact (hd' y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hy
      rw [(hd' y hy).deriv]
      have hle : (1 - y) ^ (β - 1 - 1) ≤ y ^ (β - 1 - 1) :=
        Real.rpow_le_rpow_of_nonpos hy.1 (by linarith [hy.2]) (by linarith)
      have := mul_le_mul_of_nonneg_left hle
        (mul_nonneg (by linarith : (0 : ℝ) ≤ β) (by linarith : (0 : ℝ) ≤ β - 1))
      nlinarith
  have conc : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) F := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    have e : deriv F = F' := funext fun y => (hd y).deriv
    rw [interior_Icc, e]
    exact anti
  have F0 : F 0 = 0 := by
    simp [hF, Real.zero_rpow (by linarith : β ≠ 0)]
  have Fh : F (1 / 2) = 0 := by
    simp only [hF]
    norm_num
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have mh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have wa : (0 : ℝ) ≤ 1 - 2 * x := by linarith
  have wb : (0 : ℝ) ≤ 2 * x := by linarith
  have h := conc.2 m0 mh wa wb (by ring)
  rw [F0, Fh] at h
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at h
  have e : 2 * x * (1 / 2) = x := by ring
  rw [e] at h
  exact h

/-- `p(r, α) < q(r) ^ (2 - α)` for all `r ∈ [t - 1, t]`, condition (9) of the source. -/
theorem pProb_lt_rpow_of_mem {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (b1 : (t : ℝ) - 1 ≤ r) (b2 : r ≤ t)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    pProb t r α < qProb t r ^ (2 - α) ∧ 0 < pProb t r α := by
  have hs : 1 ≤ t - 1 := by omega
  have hc : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hr : 0 < r := by linarith
  replace b1 : ((t - 1 : ℕ) : ℝ) ≤ r := by rw [hc]; exact b1
  replace b2 : r ≤ ((t - 1 : ℕ) : ℝ) + 1 := by rw [hc]; linarith
  have cross : SingleCrossing (t - 1) r (-Real.log (cdf r (t - 1))) := by
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]
      rw [← h] at b1 b2
      push_cast at b1 b2
      exact singleCrossing_one b1 (by linarith) rfl
    · exact singleCrossing_of_two_le _ h b1 b2 _
  obtain ⟨k1, k2⟩ := pSum_lt (t - 1) hs b1 b2 cross h0 h1
  have e : pProb t r α = pSum (t - 1) r α := pProb_eq hr.le h0.le h1.le t
  rw [e, qProb_eq hr.le]
  exact ⟨(Real.lt_rpow_iff_log_lt k2 (cdf_pos hr _)).2 k1, k2⟩

/-- The key inequality `p(r*, α) < q(r*) ^ (2 - α)`, equation (6) of the source. -/
theorem pProb_lt_rpow {t : ℕ} (ht : 2 ≤ t) {θ rs : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrs : IsOptimalRate t θ rs) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    pProb t rs α < qProb t rs ^ (2 - α) ∧ 0 < pProb t rs α := by
  obtain ⟨b1, b2, _⟩ := optimal_rate_bounds ht hθ0 hθ1 hrs
  have hc : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  rw [hc] at b1 b2
  exact pProb_lt_rpow_of_mem ht b1 (by linarith) h0 h1

/-- **Conjecture 1.2** of van der Hofstad, Müller and Riddlesden, for every `t ≥ 2`. -/
theorem conjecture_1_2 : Conjecture12 := by
  intro t ht θ hθ0 hθ1 rs hrs c hc α h0 h1
  obtain ⟨_, _, hq2⟩ := optimal_rate_bounds ht hθ0 hθ1 hrs
  obtain ⟨hp, hp0⟩ := pProb_lt_rpow ht hθ0 hθ1 hrs h0 h1
  have hr : 0 < rs := hrs.1
  rw [← qProb_eq hr.le] at hq2
  have hq0 : 0 < qProb t rs := by rw [qProb_eq hr.le]; exact cdf_pos hr _
  set q := qProb t rs with hq
  set p := pProb t rs α with hpdef
  have hH : 0 < Real.binEntropy q := Real.binEntropy_pos hq0 (by linarith)
  have hcH : 1 ≤ c * Real.binEntropy q := by
    rw [cInf_eq hrs] at hc
    have h2 : c1 t rs < c := lt_of_le_of_lt (le_max_left _ _) hc
    unfold c1 at h2
    rw [← hq, div_lt_iff₀ hH] at h2
    exact h2.le
  have hc0 : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hcH) hH.le
  have h1q : 0 < 1 - q := by linarith
  have t1 : Real.log (p / q) < (1 - α) * Real.log q := by
    rw [Real.log_div hp0.ne' hq0.ne']
    have := Real.log_lt_log hp0 hp
    rw [Real.log_rpow hq0] at this
    linarith
  have d3 := lemmaD3 (β := 2 - α) (x := q) (by linarith) (by linarith) hq0.le hq2
  have pos : 0 < 1 - 2 * q + p := by linarith
  have t2 : Real.log ((1 - 2 * q + p) / (1 - q)) < (1 - α) * Real.log (1 - q) := by
    have h2 : 1 - 2 * q + p < (1 - q) ^ (2 - α) := by linarith
    have := Real.log_lt_log pos h2
    rw [Real.log_rpow h1q] at this
    rw [Real.log_div pos.ne' h1q.ne']
    linarith
  have sum : q * Real.log (p / q) + (1 - q) * Real.log ((1 - 2 * q + p) / (1 - q))
      < -((1 - α) * Real.binEntropy q) := by
    have a1 := mul_lt_mul_of_pos_left t1 hq0
    have a2 := mul_lt_mul_of_pos_left t2 h1q
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    linarith
  unfold W
  rw [← hq, ← hpdef]
  have h3 := mul_lt_mul_of_pos_left sum hc0
  have h4 : (1 - α) * 1 ≤ (1 - α) * (c * Real.binEntropy q) :=
    mul_le_mul_of_nonneg_left hcH (by linarith)
  linarith
end AppliedTheorems.GroupTesting
