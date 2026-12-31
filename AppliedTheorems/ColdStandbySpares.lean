import Mathlib

/-!
# Cold standby spares: is log-concavity of the spare lifetime needed?

## Source
Xiaoyu Zhang, Yiying Zhang, Rui Fang, "Allocations of Cold Standbys to Series and Parallel Systems
with Dependent Components", arXiv:1808.02214v4. Journal version: Applied Stochastic Models in
Business and Industry 36(3), 432-451, doi:10.1002/asmb.2497. The statements below were compared with
the arXiv version; the text of the journal version was not available to us.

Theorems 4.1 and 4.5 assume that the common density of the spare lifetimes is log-concave. After
them the authors leave open whether this assumption can be relaxed or removed.

## The model
Component lifetimes `X` are nonnegative. Spares have independent, identically distributed lifetimes,
independent of `X`. A cold standby spare does not age before it is used, so a component with `k`
spares lives for its own lifetime plus the sum of `k` spare lifetimes. A series system lives for the
minimum of the component lifetimes, a parallel system for the maximum. An allocation `r` with
`r_i >= r_j` gives at least as many spares to component `i` as to component `j`; `tau r` swaps the
two. `SAI`, `LWSAI`, `RWSAI` are the dependence notions of Definition 2.2 of the source:
`E g(X) >= E g(tau X)` for all `g` in the classes `ClassS`, `ClassL`, `ClassR` for which both
expectations exist. `LWSAIn` and `RWSAIn` are the versions for `n` components and the pair `(i, j)`.

The four parts of the two theorems are:
* 4.1(i): `X` LWSAI, series system, `r` is at least as good as `tau r` in the increasing concave order.
* 4.1(ii): `X` RWSAI, series system, the same in the usual stochastic order.
* 4.5(i): `X` LWSAI, parallel system, `tau r` is at least as large as `r` in the usual stochastic order.
* 4.5(ii): `X` RWSAI, parallel system, the same in the increasing convex order.

## What is refuted
The log-concavity assumption cannot be removed from 4.1(ii) or from 4.5(i). The data: two
independent exponential components with rates `4 log 2` and `3 log 2`; spares with density uniform
on `[1, 1+e]` and `[3, 3+e]`, `0 < e <= 1/1000`; allocation `r = (2, 1)`.

* `series_violation`: for these data `P(S(2,1) > 3) < P(S(1,2) > 3)`, where `S` is the lifetime of
  the series system.
* `parallel_violation`: for these data `P(T(2,1) <= 4) < P(T(1,2) <= 4)`, where `T` is the lifetime
  of the parallel system.
* `not_seriesStWithoutLogConcavity`: the statement "for all nonnegative RWSAI lifetimes of two
  components, all nonnegative spare laws with a density and all `t >= 0`,
  `P(S(1,2) > t) <= P(S(2,1) > t)`" is false.
* `not_parallelStWithoutLogConcavity`: the statement "for all nonnegative LWSAI lifetimes of two
  components, all nonnegative spare laws with a density and all `t >= 0`,
  `P(T(2,1) > t) <= P(T(1,2) > t)`" is false.
* `SAI_muX`: independent exponentials with rates `l1 >= l2 > 0` are SAI, hence LWSAI and RWSAI
  (`LWSAI_of_SAI`, `RWSAI_of_SAI`).
* `q_not_logConcave`: the spare density used is not log-concave (shown for `0 < e < 1/2`).

The spare density has a gap. The two inequalities are strict, so mixing in a very small weight of an
everywhere positive density should preserve them; this remark is not formalised.

## What is proved
4.1(i) and 4.5(ii) do not need log-concavity, nor any density. In the statements below `A` and `B`
are independent with the same law `nu` (the total lifetime of `r_j` spares, one total for component
`i` and one for component `j`), `W >= 0` has law `kappa` (the `r_i - r_j` surplus spares), and the
spare totals of the other components have joint law `eta`; `X`, `A`, `B`, `W` and the last vector
are independent. For independent components these two parts are essentially known, see below.

* `series_icv_general` (two components: `series_icv`): for `n` components, `LWSAIn i j` lifetimes
  and every increasing `u` that is concave on the whole real line, the expectation of `u` of the
  series lifetime with `A + W` at `i` and `B` at `j` is at least that with `A` at `i` and `B + W`
  at `j`. Integrability of the payoffs, also for each fixed value of `X`, is a hypothesis.
* `series_icv_min`: if moreover `X`, `A`, `B`, `W` and the other spare totals are almost surely
  nonnegative, the same holds for `u(t) = min(t, s)` for every real `s`, with no integrability
  hypothesis. It is a standard fact, not proved here, that these functions characterise the
  increasing concave order.
* `parallel_icx_general` (two components: `parallel_icx`): for `RWSAIn i j` lifetimes and every
  increasing `u` that is convex on the whole real line, the expectation of `u` of the parallel
  lifetime with `A` at `i` and `B + W` at `j` is at least that with `A + W` at `i` and `B` at `j`.
  Integrability of the payoffs, also for each fixed value of `X`, is a hypothesis; this asks for
  more than the existence of the two expectations. Convexity on the whole line is no loss for
  nonnegative lifetimes, since an increasing convex `u` on `[0, inf)` extends as `u(max(t, 0))`.
* `integrable_of_bounded` helps with the integrability hypotheses for bounded lifetimes, and
  `LWSAIn_dirac`, `RWSAIn_dirac` show that the `n`-component dependence assumptions can be met.

## What is not proved
* Whether an assumption weaker than log-concavity would save 4.1(ii) or 4.5(i).
* The step from one common spare law to `nu`, `kappa`, `eta` (they are its convolution powers) is
  not carried out in Lean.

## Proof idea
Counterexamples: round each spare down to 1 or 3. The probabilities then become finite sums of powers
of 1/2, and the rounding error costs a factor close to 1. Positive results: split the `r_i` spares of
component `i` into a block `A` of size `r_j` and a surplus `W`, and call the block of component `j`
`B`. `A` and `B` are exchangeable. After exchanging them, the inequality needed for the class
`ClassL` (resp. `ClassR`) holds pointwise by concavity (resp. convexity), and the dependence property
of `X` finishes.

## Known before
* The source itself, Corollaries 3.5 and 3.8: with one spare of arbitrary lifetime for one component
  and none for the other, all four orders hold for dependent components without log-concavity.
  Taking the spare to be the total of `r_i` spares, this covers `r_j = 0`. So log-concavity can only
  matter when `r_j >= 1`, and `r = (2, 1)` is the smallest allocation for a counterexample.
* N. Misra, A. K. Misra, I. D. Dhariyal, "Standby redundancy allocations in series and parallel
  systems", J. Appl. Probab. 48 (2011), 43-55, doi:10.1239/jap/1300198135, Theorems 2.1 and 2.2,
  Corollary 2.1(i) and Remark 2.1: independent components and spares with densities, without
  log-concavity, in the increasing concave order (series) and increasing convex order (parallel).
  Adding `r_j` spares to each of the two components and treating the surplus as a single spare, the
  positive parts 4.1(i) and 4.5(ii) follow from these theorems for independent components. This
  reduction is a short argument by hand, not checked in Lean.
* R. Zhuang and X. Li, Comm. Statist. Theory Methods 44 (2015), 5109-5119,
  doi:10.1080/03610926.2013.813046 (only the abstract was read): for independent components it
  states that giving more standby spares to the weaker (stronger) component gives a larger series
  (parallel) lifetime in the increasing concave (convex) order. The source says that its
  Corollary 4.4 partially generalises Theorem 4.2 of that paper.
* L. W. Liyanage and J. G. Shanthikumar (1992), IMS Lecture Notes 22, 253-273: related orderings
  without densities, for independent components under further conditions.
* We did not find the positive statements for dependent (LWSAI or RWSAI) components with
  `r_j >= 1` in earlier work, nor a counterexample or a proof for 4.1(ii) or 4.5(i) without
  log-concavity. The search covered the titles and available abstracts of the citing papers listed
  by OpenAlex and Semantic Scholar, not their full texts. The arguments are elementary and may well
  be folklore.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace AppliedTheorems.ColdStandbySpares

/-- The source's class `G_s`. -/
def ClassS (g : ℝ × ℝ → ℝ) : Prop := ∀ a b : ℝ, a ≤ b → g (b, a) ≤ g (a, b)

/-- The source's class `G_l`: `g x - g (swap x)` is decreasing in `x₁ ≤ x₂`. -/
def ClassL (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ a a' b : ℝ, a ≤ a' → a' ≤ b → g (a', b) - g (b, a') ≤ g (a, b) - g (b, a)

/-- The source's class `G_r`: `g x - g (swap x)` is increasing in `x₂ ≥ x₁`. -/
def ClassR (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ a b b' : ℝ, a ≤ b → b ≤ b' → g (a, b) - g (b, a) ≤ g (a, b') - g (b', a)

def ArrInc (G : (ℝ × ℝ → ℝ) → Prop) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ g : ℝ × ℝ → ℝ, G g → Measurable g → Integrable g μ → Integrable (fun x => g x.swap) μ →
    ∫ x, g x.swap ∂μ ≤ ∫ x, g x ∂μ

def SAI (μ : Measure (ℝ × ℝ)) : Prop := ArrInc ClassS μ
def LWSAI (μ : Measure (ℝ × ℝ)) : Prop := ArrInc ClassL μ
def RWSAI (μ : Measure (ℝ × ℝ)) : Prop := ArrInc ClassR μ

lemma classS_of_classL {g} (h : ClassL g) : ClassS g := by
  intro a b hab
  have := h a b b hab le_rfl
  linarith

lemma classS_of_classR {g} (h : ClassR g) : ClassS g := by
  intro a b hab
  have := h a a b le_rfl hab
  linarith

lemma LWSAI_of_SAI {μ} (h : SAI μ) : LWSAI μ := fun g hg => h g (classS_of_classL hg)
lemma RWSAI_of_SAI {μ} (h : SAI μ) : RWSAI μ := fun g hg => h g (classS_of_classR hg)

/-- Joint law of independent `X₁ ~ Exp(l₁)`, `X₂ ~ Exp(l₂)`. -/
noncomputable def muX (l₁ l₂ : ℝ) : Measure (ℝ × ℝ) := (expMeasure l₁).prod (expMeasure l₂)

noncomputable def dens (l₁ l₂ : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := exponentialPDF l₁ z.1 * exponentialPDF l₂ z.2

lemma measurable_expPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

lemma measurable_dens (l₁ l₂ : ℝ) : Measurable (dens l₁ l₂) :=
  ((measurable_expPDF l₁).comp measurable_fst).mul ((measurable_expPDF l₂).comp measurable_snd)

lemma muX_eq (l₁ l₂ : ℝ) :
    muX l₁ l₂ = (volume : Measure (ℝ × ℝ)).withDensity (dens l₁ l₂) := by
  have e : ∀ r, expMeasure r = volume.withDensity (exponentialPDF r) := fun _ => rfl
  rw [muX, e, e, prod_withDensity (measurable_expPDF _) (measurable_expPDF _),
    ← Measure.volume_eq_prod]
  rfl

lemma dens_lt_top (l₁ l₂ : ℝ) (z) : dens l₁ l₂ z < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma dens_toReal_mono {l₁ l₂ a b : ℝ} (h₂ : 0 < l₂) (h : l₂ ≤ l₁) (hab : a ≤ b) :
    (dens l₁ l₂ (b, a)).toReal ≤ (dens l₁ l₂ (a, b)).toReal := by
  have h₁ : 0 < l₁ := lt_of_lt_of_le h₂ h
  unfold dens
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    rw [exponentialPDF_of_nonneg ha, exponentialPDF_of_nonneg hb, exponentialPDF_of_nonneg ha,
      exponentialPDF_of_nonneg hb]
    simp only [ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have key : rexp (-(l₁ * b)) * rexp (-(l₂ * a)) ≤ rexp (-(l₁ * a)) * rexp (-(l₂ * b)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)]
    have := mul_le_mul_of_nonneg_left key (mul_pos h₁ h₂).le
    calc _ = l₁ * l₂ * (rexp (-(l₁ * b)) * rexp (-(l₂ * a))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · push Not at ha
    simp [exponentialPDF_of_neg ha]

/-- Independent exponentials with `l₂ ≤ l₁` are stochastically arrangement increasing. -/
theorem SAI_muX {l₁ l₂ : ℝ} (h₂ : 0 < l₂) (h : l₂ ≤ l₁) : SAI (muX l₁ l₂) := by
  intro g hg _ hi hs
  set f : ℝ × ℝ → ℝ := fun z => (dens l₁ l₂ z).toReal with hf
  set H : ℝ × ℝ → ℝ := fun z => g z - g z.swap with hH
  have hHi : Integrable H (muX l₁ l₂) := hi.sub hs
  have conv : ∀ u : ℝ × ℝ → ℝ, ∫ x, u x ∂(muX l₁ l₂) = ∫ z, f z * u z := by
    intro u
    rw [muX_eq, integral_withDensity_eq_integral_toReal_smul (measurable_dens _ _)
      (ae_of_all _ (dens_lt_top _ _))]
    rfl
  have i1 : Integrable (fun z => f z * H z) := by
    have := hHi
    rw [muX_eq, integrable_withDensity_iff_integrable_smul' (measurable_dens _ _)
      (ae_of_all _ (dens_lt_top _ _))] at this
    exact this
  have mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have emb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have i2 : Integrable (fun z : ℝ × ℝ => f z.swap * H z.swap) :=
    (mp.integrable_comp_emb emb).2 i1
  have Hsw : ∀ z : ℝ × ℝ, H z.swap = -H z := fun z => by
    simp only [hH, Prod.swap_swap]; ring
  have e2 : ∫ z, f z * H z = ∫ z : ℝ × ℝ, f z.swap * H z.swap := (mp.integral_comp emb _).symm
  have nonneg : 0 ≤ ∫ z : ℝ × ℝ, (f z * H z + f z.swap * H z.swap) := by
    refine integral_nonneg fun z => ?_
    obtain ⟨a, b⟩ := z
    have eq : f (a, b) * H (a, b) + f (b, a) * H (b, a) = (f (a, b) - f (b, a)) * H (a, b) := by
      have := Hsw (a, b)
      simp only [Prod.swap_prod_mk] at this
      rw [this]; ring
    show 0 ≤ f (a, b) * H (a, b) + f (b, a) * H (b, a)
    rw [eq]
    rcases le_total a b with hab | hab
    · exact mul_nonneg (sub_nonneg.2 (dens_toReal_mono h₂ h hab))
        (sub_nonneg.2 (hg a b hab))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (dens_toReal_mono h₂ h hab))
        (sub_nonpos.2 (hg b a hab))
  rw [integral_add i1 i2, ← e2] at nonneg
  have : 0 ≤ ∫ x, H x ∂(muX l₁ l₂) := by rw [conv]; linarith
  rw [hH, integral_sub hi hs] at this
  linarith

/-! ### The spare lifetime -/

/-- Density of the spare: uniform weight on `[1, 1+ε] ∪ [3, 3+ε]`. -/
noncomputable def q (ε : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc 1 (1 + ε) ∪ Icc 3 (3 + ε)).indicator fun _ => ENNReal.ofReal (1 / (2 * ε))

noncomputable def muY (ε : ℝ) : Measure ℝ := volume.withDensity (q ε)

/-- Rounds a spare lifetime down to `1` or `3`. -/
noncomputable def phi (y : ℝ) : ℝ := if y < 2 then 1 else 3

lemma measurable_phi : Measurable phi :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma measurable_q (ε : ℝ) : Measurable (q ε) :=
  measurable_const.indicator (measurableSet_Icc.union measurableSet_Icc)

lemma muY_eq {ε : ℝ} (h1 : ε < 1) : muY ε = ENNReal.ofReal (1 / (2 * ε)) •
    (volume.restrict (Icc 1 (1 + ε)) + volume.restrict (Icc 3 (3 + ε))) := by
  have hd : Disjoint (Icc (1 : ℝ) (1 + ε)) (Icc 3 (3 + ε)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  rw [muY, q, withDensity_indicator (measurableSet_Icc.union measurableSet_Icc), withDensity_const,
    Measure.restrict_union hd measurableSet_Icc]

lemma prob_muY {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : IsProbabilityMeasure (muY ε) := by
  refine ⟨?_⟩
  rw [muY_eq h1, Measure.smul_apply, Measure.add_apply, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Icc, smul_eq_mul,
    show (1 : ℝ) + ε - 1 = ε by ring, show (3 : ℝ) + ε - 3 = ε by ring,
    ← ENNReal.ofReal_add h0.le h0.le, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (2 * ε) * (ε + ε) = 1 by field_simp; ring, ENNReal.ofReal_one]

lemma ae_muY {ε : ℝ} (h1 : ε < 1) : ∀ᵐ y ∂(muY ε), phi y ≤ y ∧ y ≤ phi y + ε := by
  rw [muY_eq h1]
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => ?_)
    have : y < 2 := by linarith [hy.2]
    simp only [phi, ite_eq_left this]
    exact hy
  · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => ?_)
    have : ¬ y < 2 := by push Not; linarith [hy.1]
    simp only [phi, ite_eq_right this]
    exact hy

lemma integral_phi {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (h : ℝ → ℝ) :
    ∫ y, h (phi y) ∂(muY ε) = (h 1 + h 3) / 2 := by
  have e1 : EqOn (fun y => h (phi y)) (fun _ => h 1) (Icc 1 (1 + ε)) := fun y hy => by
    have : y < 2 := by linarith [hy.2]
    simp only [phi, ite_eq_left this]
  have e3 : EqOn (fun y => h (phi y)) (fun _ => h 3) (Icc 3 (3 + ε)) := fun y hy => by
    have : ¬ y < 2 := by push Not; linarith [hy.1]
    simp only [phi, ite_eq_right this]
  have i1 : IntegrableOn (fun y => h (phi y)) (Icc 1 (1 + ε)) :=
    (integrableOn_const (by simp)).congr_fun e1.symm measurableSet_Icc
  have i3 : IntegrableOn (fun y => h (phi y)) (Icc 3 (3 + ε)) :=
    (integrableOn_const (by simp)).congr_fun e3.symm measurableSet_Icc
  rw [muY_eq h1, integral_smul_measure, integral_add_measure i1 i3,
    setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Icc e3,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-! ### Three i.i.d. spares -/

noncomputable def nu (μ : Measure ℝ) : Measure (ℝ × ℝ × ℝ) := μ.prod (μ.prod μ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (nu μ) := by
  unfold nu; infer_instance

lemma ae_nu {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∀ᵐ y ∂(nu (muY ε)),
    (phi y.1 ≤ y.1 ∧ y.1 ≤ phi y.1 + ε) ∧ (phi y.2.1 ≤ y.2.1 ∧ y.2.1 ≤ phi y.2.1 + ε) ∧
      (phi y.2.2 ≤ y.2.2 ∧ y.2.2 ≤ phi y.2.2 + ε) := by
  have := prob_muY h0 h1
  have h := ae_muY h1
  have a1 := (Measure.quasiMeasurePreserving_fst (μ := muY ε)
    (ν := (muY ε).prod (muY ε))).ae h
  have a2 := (Measure.quasiMeasurePreserving_snd (μ := muY ε)
    (ν := (muY ε).prod (muY ε))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := muY ε) (ν := muY ε)).ae h)
  have a3 := (Measure.quasiMeasurePreserving_snd (μ := muY ε)
    (ν := (muY ε).prod (muY ε))).ae
    ((Measure.quasiMeasurePreserving_snd (μ := muY ε) (ν := muY ε)).ae h)
  filter_upwards [a1, a2, a3] with y x1 x2 x3
  exact ⟨x1, x2, x3⟩

lemma integrable_unit {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hm : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 <| ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h x).1]; exact (h x).2

lemma measurable_comp_phi (G : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable fun y : ℝ × ℝ × ℝ => G y.1 y.2.1 y.2.2) :
    Measurable fun y : ℝ × ℝ × ℝ => G (phi y.1) (phi y.2.1) (phi y.2.2) :=
  hm.comp ((measurable_phi.comp measurable_fst).prodMk
    ((measurable_phi.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_phi.comp (measurable_snd.comp measurable_snd))))

lemma integral_nu {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (G : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable fun y : ℝ × ℝ × ℝ => G y.1 y.2.1 y.2.2)
    (hb : ∀ a b c, 0 ≤ G a b c ∧ G a b c ≤ 1) :
    ∫ y, G (phi y.1) (phi y.2.1) (phi y.2.2) ∂(nu (muY ε)) =
      (G 1 1 1 + G 1 1 3 + G 1 3 1 + G 1 3 3 + G 3 1 1 + G 3 1 3 + G 3 3 1 + G 3 3 3) / 8 := by
  have := prob_muY h0 h1
  have m := measurable_comp_phi G hm
  have i := integrable_unit (nu (muY ε)) _ m fun _ => hb _ _ _
  unfold nu at i ⊢
  rw [integral_prod _ i]
  have inner : ∀ a : ℝ, ∫ z : ℝ × ℝ, G (phi a) (phi z.1) (phi z.2) ∂((muY ε).prod (muY ε)) =
      (G (phi a) 1 1 + G (phi a) 1 3 + G (phi a) 3 1 + G (phi a) 3 3) / 4 := by
    intro a
    have m' : Measurable fun z : ℝ × ℝ => G (phi a) (phi z.1) (phi z.2) :=
      m.comp (measurable_const.prodMk measurable_id : Measurable fun z : ℝ × ℝ => (a, z))
    rw [integral_prod _ (integrable_unit _ _ m' fun _ => hb _ _ _)]
    have : ∀ b : ℝ, ∫ c, G (phi a) (phi b) (phi c) ∂(muY ε) =
        (G (phi a) (phi b) 1 + G (phi a) (phi b) 3) / 2 :=
      fun b => integral_phi h0 h1 fun c => G (phi a) (phi b) c
    simp only [this]
    rw [integral_phi h0 h1 fun b => (G (phi a) b 1 + G (phi a) b 3) / 2]
    ring
  simp only [inner]
  rw [integral_phi h0 h1 fun a => (G a 1 1 + G a 1 3 + G a 3 1 + G a 3 3) / 4]
  ring

/-! ### Exponential components -/

noncomputable def tail (r a : ℝ) : ℝ := rexp (-(r * max a 0))

lemma tail_unit {r a : ℝ} (hr : 0 < r) : 0 ≤ tail r a ∧ tail r a ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
  have := mul_nonneg hr.le (le_max_right a 0)
  linarith

lemma tail_anti {r a b : ℝ} (hr : 0 < r) (h : a ≤ b) : tail r b ≤ tail r a := by
  unfold tail
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (max_le_max h le_rfl) hr.le

lemma measurable_tail (r : ℝ) : Measurable (tail r) :=
  ((measurable_id.max measurable_const).const_mul r).neg.exp

lemma exp_Iic {r : ℝ} (hr : 0 < r) (a : ℝ) : (expMeasure r).real (Iic a) = 1 - tail r a := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, tail]
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_lt (not_le.1 h))]; simp

lemma exp_Ioi {r : ℝ} (hr : 0 < r) (a : ℝ) : (expMeasure r).real (Ioi a) = tail r a := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, exp_Iic hr]
  ring

/-! ### System lifetimes -/

/-- `((X₁, X₂), (Y₁, Y₂, Y₃))`, all independent groups. -/
noncomputable def model (μX : Measure (ℝ × ℝ)) (μY : Measure ℝ) :
    Measure ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) := μX.prod (nu μY)

/-- Series system, allocation `r = (2, 1)`. -/
def S21 (ω : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ := min (ω.1.1 + ω.2.1 + ω.2.2.1) (ω.1.2 + ω.2.2.2)
/-- Series system, swapped allocation `(1, 2)`. -/
def S12 (ω : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ := min (ω.1.1 + ω.2.1) (ω.1.2 + ω.2.2.1 + ω.2.2.2)
/-- Parallel system, allocation `r = (2, 1)`. -/
def T21 (ω : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ := max (ω.1.1 + ω.2.1 + ω.2.2.1) (ω.1.2 + ω.2.2.2)
/-- Parallel system, swapped allocation `(1, 2)`. -/
def T12 (ω : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ := max (ω.1.1 + ω.2.1) (ω.1.2 + ω.2.2.1 + ω.2.2.2)

lemma measurable_S21 : Measurable S21 := by unfold S21; fun_prop
lemma measurable_S12 : Measurable S12 := by unfold S12; fun_prop
lemma measurable_T21 : Measurable T21 := by unfold T21; fun_prop
lemma measurable_T12 : Measurable T12 := by unfold T12; fun_prop

lemma slice (μX : Measure (ℝ × ℝ)) [IsProbabilityMeasure μX] (μY : Measure ℝ)
    [IsProbabilityMeasure μY] (s : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ))) (hs : MeasurableSet s) :
    (model μX μY).real s = ∫ y, μX.real ((fun x => (x, y)) ⁻¹' s) ∂(nu μY) := by
  unfold model nu
  simp only [measureReal_def]
  rw [Measure.prod_apply_symm hs, integral_toReal]
  · exact (measurable_measure_prodMk_right hs).aemeasurable
  · exact ae_of_all _ fun _ => measure_lt_top _ _

variable {l₁ l₂ : ℝ}

lemma prob_muX (h₁ : 0 < l₁) (h₂ : 0 < l₂) : IsProbabilityMeasure (muX l₁ l₂) := by
  have := isProbabilityMeasure_expMeasure h₁
  have := isProbabilityMeasure_expMeasure h₂
  unfold muX
  infer_instance

lemma muX_prod (h₁ : 0 < l₁) (h₂ : 0 < l₂) (s t : Set ℝ) :
    (muX l₁ l₂).real (s ×ˢ t) = (expMeasure l₁).real s * (expMeasure l₂).real t := by
  have := isProbabilityMeasure_expMeasure h₁
  have := isProbabilityMeasure_expMeasure h₂
  exact measureReal_prod_prod s t

lemma series21 (h₁ : 0 < l₁) (h₂ : 0 < l₂) (μY : Measure ℝ) [IsProbabilityMeasure μY] (t : ℝ) :
    (model (muX l₁ l₂) μY).real {ω | t < S21 ω} =
      ∫ y, tail l₁ (t - (y.1 + y.2.1)) * tail l₂ (t - y.2.2) ∂(nu μY) := by
  have := prob_muX h₁ h₂
  rw [slice _ _ _ (measurableSet_lt measurable_const measurable_S21)]
  congr 1; funext y
  have : (fun x => (x, y)) ⁻¹' {ω | t < S21 ω} = Ioi (t - (y.1 + y.2.1)) ×ˢ Ioi (t - y.2.2) := by
    ext x
    simp only [S21, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioi, lt_min_iff]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this, muX_prod h₁ h₂, exp_Ioi h₁, exp_Ioi h₂]

lemma series12 (h₁ : 0 < l₁) (h₂ : 0 < l₂) (μY : Measure ℝ) [IsProbabilityMeasure μY] (t : ℝ) :
    (model (muX l₁ l₂) μY).real {ω | t < S12 ω} =
      ∫ y, tail l₁ (t - y.1) * tail l₂ (t - (y.2.1 + y.2.2)) ∂(nu μY) := by
  have := prob_muX h₁ h₂
  rw [slice _ _ _ (measurableSet_lt measurable_const measurable_S12)]
  congr 1; funext y
  have : (fun x => (x, y)) ⁻¹' {ω | t < S12 ω} = Ioi (t - y.1) ×ˢ Ioi (t - (y.2.1 + y.2.2)) := by
    ext x
    simp only [S12, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioi, lt_min_iff]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this, muX_prod h₁ h₂, exp_Ioi h₁, exp_Ioi h₂]

lemma par21 (h₁ : 0 < l₁) (h₂ : 0 < l₂) (μY : Measure ℝ) [IsProbabilityMeasure μY] (t : ℝ) :
    (model (muX l₁ l₂) μY).real {ω | T21 ω ≤ t} =
      ∫ y, (1 - tail l₁ (t - (y.1 + y.2.1))) * (1 - tail l₂ (t - y.2.2)) ∂(nu μY) := by
  have := prob_muX h₁ h₂
  rw [slice _ _ _ (measurableSet_le measurable_T21 measurable_const)]
  congr 1; funext y
  have : (fun x => (x, y)) ⁻¹' {ω | T21 ω ≤ t} = Iic (t - (y.1 + y.2.1)) ×ˢ Iic (t - y.2.2) := by
    ext x
    simp only [T21, mem_preimage, mem_ofPred_eq, mem_prod, mem_Iic, max_le_iff]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this, muX_prod h₁ h₂, exp_Iic h₁, exp_Iic h₂]

lemma par12 (h₁ : 0 < l₁) (h₂ : 0 < l₂) (μY : Measure ℝ) [IsProbabilityMeasure μY] (t : ℝ) :
    (model (muX l₁ l₂) μY).real {ω | T12 ω ≤ t} =
      ∫ y, (1 - tail l₁ (t - y.1)) * (1 - tail l₂ (t - (y.2.1 + y.2.2))) ∂(nu μY) := by
  have := prob_muX h₁ h₂
  rw [slice _ _ _ (measurableSet_le measurable_T12 measurable_const)]
  congr 1; funext y
  have : (fun x => (x, y)) ⁻¹' {ω | T12 ω ≤ t} = Iic (t - y.1) ×ˢ Iic (t - (y.2.1 + y.2.2)) := by
    ext x
    simp only [T12, mem_preimage, mem_ofPred_eq, mem_prod, mem_Iic, max_le_iff]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this, muX_prod h₁ h₂, exp_Iic h₁, exp_Iic h₂]

/-! ### The counterexample -/

/-- `2 ^ ε`. -/
noncomputable def al (ε : ℝ) : ℝ := rexp (ε * Real.log 2)

lemma al_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) : 1 ≤ al ε ∧ al ε ≤ 1001 / 1000 := by
  refine ⟨Real.one_le_exp (mul_nonneg h0.le (Real.log_nonneg one_le_two)), ?_⟩
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (p := ε) (by norm_num) h0.le (by linarith)
  rw [Real.rpow_def_of_pos (by norm_num), show (1 : ℝ) + 1 = 2 by norm_num, mul_comm] at h
  unfold al
  linarith

lemma tail_val (n k m : ℕ) (ε d : ℝ) (hd : d = k - m * ε) (h : 0 ≤ d) :
    tail (n * Real.log 2) d = (1 / 2) ^ (n * k) * al ε ^ (n * m) := by
  have e2 : rexp (Real.log 2) = 2 := Real.exp_log two_pos
  have e : -(n * Real.log 2 * d) =
      -(((n * k : ℕ) : ℝ) * Real.log 2) + ((n * m : ℕ) : ℝ) * (ε * Real.log 2) := by
    rw [hd]; push_cast; ring
  rw [tail, max_eq_left h, e, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, e2,
    one_div, inv_pow]
  rfl

lemma tail_zero (r : ℝ) {d : ℝ} (h : d ≤ 0) : tail r d = 1 := by
  simp [tail, max_eq_right h]

/-- Rate of the first (weaker) component. -/
noncomputable def L1 : ℝ := (4 : ℕ) * Real.log 2
/-- Rate of the second component. -/
noncomputable def L2 : ℝ := (3 : ℕ) * Real.log 2

lemma L2_pos : 0 < L2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
lemma L1_pos : 0 < L1 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
lemma L2_le_L1 : L2 ≤ L1 :=
  mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg one_le_two)

variable {ε : ℝ}

/-- Product of two numbers in `[0, 1]`. -/
lemma unit_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma one_sub_unit {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) : 0 ≤ 1 - a ∧ 1 - a ≤ 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- `E G(Y)` for `G` with values in `[0,1]` is at most the average of an upper step function. -/
lemma nu_le (h0 : 0 < ε) (h1 : ε < 1) (F G : ℝ → ℝ → ℝ → ℝ)
    (hF : Measurable fun y : ℝ × ℝ × ℝ => F y.1 y.2.1 y.2.2)
    (hG : Measurable fun y : ℝ × ℝ × ℝ => G y.1 y.2.1 y.2.2)
    (bF : ∀ a b c, 0 ≤ F a b c ∧ F a b c ≤ 1) (bG : ∀ a b c, 0 ≤ G a b c ∧ G a b c ≤ 1)
    (le : ∀ y : ℝ × ℝ × ℝ,
      (phi y.1 ≤ y.1 ∧ y.1 ≤ phi y.1 + ε) ∧ (phi y.2.1 ≤ y.2.1 ∧ y.2.1 ≤ phi y.2.1 + ε) ∧
        (phi y.2.2 ≤ y.2.2 ∧ y.2.2 ≤ phi y.2.2 + ε) →
      F y.1 y.2.1 y.2.2 ≤ G (phi y.1) (phi y.2.1) (phi y.2.2)) :
    ∫ y, F y.1 y.2.1 y.2.2 ∂(nu (muY ε)) ≤
      (G 1 1 1 + G 1 1 3 + G 1 3 1 + G 1 3 3 + G 3 1 1 + G 3 1 3 + G 3 3 1 + G 3 3 3) / 8 := by
  have := prob_muY h0 h1
  rw [← integral_nu h0 h1 G hG bG]
  refine integral_mono_ae (integrable_unit _ _ hF fun _ => bF _ _ _)
    (integrable_unit _ _ (measurable_comp_phi G hG) fun _ => bG _ _ _) ?_
  filter_upwards [ae_nu h0 h1] with y hy
  exact le y hy

lemma le_nu (h0 : 0 < ε) (h1 : ε < 1) (F G : ℝ → ℝ → ℝ → ℝ)
    (hF : Measurable fun y : ℝ × ℝ × ℝ => F y.1 y.2.1 y.2.2)
    (hG : Measurable fun y : ℝ × ℝ × ℝ => G y.1 y.2.1 y.2.2)
    (bF : ∀ a b c, 0 ≤ F a b c ∧ F a b c ≤ 1) (bG : ∀ a b c, 0 ≤ G a b c ∧ G a b c ≤ 1)
    (le : ∀ y : ℝ × ℝ × ℝ,
      (phi y.1 ≤ y.1 ∧ y.1 ≤ phi y.1 + ε) ∧ (phi y.2.1 ≤ y.2.1 ∧ y.2.1 ≤ phi y.2.1 + ε) ∧
        (phi y.2.2 ≤ y.2.2 ∧ y.2.2 ≤ phi y.2.2 + ε) →
      G (phi y.1) (phi y.2.1) (phi y.2.2) ≤ F y.1 y.2.1 y.2.2) :
    (G 1 1 1 + G 1 1 3 + G 1 3 1 + G 1 3 3 + G 3 1 1 + G 3 1 3 + G 3 3 1 + G 3 3 3) / 8 ≤
      ∫ y, F y.1 y.2.1 y.2.2 ∂(nu (muY ε)) := by
  have := prob_muY h0 h1
  rw [← integral_nu h0 h1 G hG bG]
  refine integral_mono_ae (integrable_unit _ _ (measurable_comp_phi G hG) fun _ => bG _ _ _)
    (integrable_unit _ _ hF fun _ => bF _ _ _) ?_
  filter_upwards [ae_nu h0 h1] with y hy
  exact le y hy

/-! ### Series system -/

noncomputable def F21 (a b c : ℝ) : ℝ := tail L1 (3 - (a + b)) * tail L2 (3 - c)
noncomputable def F12 (a b c : ℝ) : ℝ := tail L1 (3 - a) * tail L2 (3 - (b + c))

lemma F21_unit (a b c : ℝ) : 0 ≤ F21 a b c ∧ F21 a b c ≤ 1 :=
  unit_mul (tail_unit L1_pos) (tail_unit L2_pos)
lemma F12_unit (a b c : ℝ) : 0 ≤ F12 a b c ∧ F12 a b c ≤ 1 :=
  unit_mul (tail_unit L1_pos) (tail_unit L2_pos)

lemma measurable_F21 (e : ℝ) :
    Measurable fun y : ℝ × ℝ × ℝ => F21 (y.1 + e) (y.2.1 + e) (y.2.2 + e) := by
  have := measurable_tail L1
  have := measurable_tail L2
  unfold F21; fun_prop

lemma measurable_F12 : Measurable fun y : ℝ × ℝ × ℝ => F12 y.1 y.2.1 y.2.2 := by
  have := measurable_tail L1
  have := measurable_tail L2
  unfold F12; fun_prop

lemma series21_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    (model (muX L1 L2) (muY ε)).real {ω | 3 < S21 ω} ≤
      (al ε ^ 8 / 16 + 3) / 4 * ((al ε ^ 3 / 64 + 1) / 2) := by
  have hε : ε < 1 := by linarith
  have := prob_muY h0 hε
  rw [series21 L1_pos L2_pos]
  refine (nu_le h0 hε F21 (fun a b c => F21 (a + ε) (b + ε) (c + ε))
    (by simpa using measurable_F21 0) (measurable_F21 ε) F21_unit
    (fun _ _ _ => F21_unit _ _ _) ?_).trans (le_of_eq ?_)
  · rintro y ⟨⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩⟩
    exact mul_le_mul (tail_anti L1_pos (by linarith)) (tail_anti L2_pos (by linarith))
      (tail_unit L2_pos).1 (tail_unit L1_pos).1
  · have a : tail L1 (3 - ((1 + ε) + (1 + ε))) = al ε ^ 8 / 16 := by
      rw [L1, tail_val 4 1 2 ε _ (by push_cast; ring) (by linarith)]; ring
    have b : tail L1 (3 - ((1 + ε) + (3 + ε))) = 1 := tail_zero _ (by linarith)
    have c : tail L1 (3 - ((3 + ε) + (1 + ε))) = 1 := tail_zero _ (by linarith)
    have d : tail L1 (3 - ((3 + ε) + (3 + ε))) = 1 := tail_zero _ (by linarith)
    have e : tail L2 (3 - (1 + ε)) = al ε ^ 3 / 64 := by
      rw [L2, tail_val 3 2 1 ε _ (by push_cast; ring) (by linarith)]; ring
    have f : tail L2 (3 - (3 + ε)) = 1 := tail_zero _ (by linarith)
    simp only [F21, a, b, c, d, e, f]
    ring

lemma le_series12 (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    6425 / 16384 ≤ (model (muX L1 L2) (muY ε)).real {ω | 3 < S12 ω} := by
  have hε : ε < 1 := by linarith
  have := prob_muY h0 hε
  rw [series12 L1_pos L2_pos]
  refine le_trans (le_of_eq ?_) (le_nu h0 hε F12 F12 measurable_F12 measurable_F12 F12_unit
    F12_unit ?_)
  · have a : tail L1 (3 - 1) = 1 / 256 := by
      rw [L1, tail_val 4 2 0 ε _ (by push_cast; ring) (by norm_num)]; norm_num
    have b : tail L1 (3 - 3) = 1 := tail_zero _ (by norm_num)
    have c : tail L2 (3 - (1 + 1)) = 1 / 8 := by
      rw [L2, tail_val 3 1 0 ε _ (by push_cast; ring) (by norm_num)]; norm_num
    have d : tail L2 (3 - (1 + 3)) = 1 := tail_zero _ (by norm_num)
    have e : tail L2 (3 - (3 + 1)) = 1 := tail_zero _ (by norm_num)
    have f : tail L2 (3 - (3 + 3)) = 1 := tail_zero _ (by norm_num)
    simp only [F12, a, b, c, d, e, f]
    norm_num
  · rintro y ⟨⟨l1, _⟩, ⟨l2, _⟩, ⟨l3, _⟩⟩
    exact mul_le_mul (tail_anti L1_pos (by linarith)) (tail_anti L2_pos (by linarith))
      (tail_unit L2_pos).1 (tail_unit L1_pos).1

/-- **Series system: without log-concavity Theorem 4.1(ii) fails**: `P(S(2,1) > 3) < P(S(1,2) > 3)`. -/
theorem series_violation (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    (model (muX L1 L2) (muY ε)).real {ω | 3 < S21 ω} <
      (model (muX L1 L2) (muY ε)).real {ω | 3 < S12 ω} := by
  refine lt_of_le_of_lt (series21_le h0 h1) (lt_of_lt_of_le ?_ (le_series12 h0 h1))
  obtain ⟨a1, a2⟩ := al_bounds h0 h1
  have p : 0 ≤ al ε := by linarith
  calc (al ε ^ 8 / 16 + 3) / 4 * ((al ε ^ 3 / 64 + 1) / 2)
      ≤ ((1001 / 1000) ^ 8 / 16 + 3) / 4 * (((1001 / 1000) ^ 3 / 64 + 1) / 2) := by gcongr
    _ < 6425 / 16384 := by norm_num

/-! ### Parallel system -/

noncomputable def H21 (a b c : ℝ) : ℝ := (1 - tail L1 (4 - (a + b))) * (1 - tail L2 (4 - c))
noncomputable def H12 (a b c : ℝ) : ℝ := (1 - tail L1 (4 - a)) * (1 - tail L2 (4 - (b + c)))

lemma H21_unit (a b c : ℝ) : 0 ≤ H21 a b c ∧ H21 a b c ≤ 1 :=
  unit_mul (one_sub_unit (tail_unit L1_pos)) (one_sub_unit (tail_unit L2_pos))
lemma H12_unit (a b c : ℝ) : 0 ≤ H12 a b c ∧ H12 a b c ≤ 1 :=
  unit_mul (one_sub_unit (tail_unit L1_pos)) (one_sub_unit (tail_unit L2_pos))

lemma measurable_H21 : Measurable fun y : ℝ × ℝ × ℝ => H21 y.1 y.2.1 y.2.2 := by
  have := measurable_tail L1
  have := measurable_tail L2
  unfold H21; fun_prop

lemma measurable_H12 (e : ℝ) :
    Measurable fun y : ℝ × ℝ × ℝ => H12 (y.1 + e) (y.2.1 + e) (y.2.2 + e) := by
  have := measurable_tail L1
  have := measurable_tail L2
  unfold H12; fun_prop

lemma par21_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    (model (muX L1 L2) (muY ε)).real {ω | T21 ω ≤ 4} ≤ 244545 / 1048576 := by
  have hε : ε < 1 := by linarith
  have := prob_muY h0 hε
  rw [par21 L1_pos L2_pos]
  refine (nu_le h0 hε H21 H21 measurable_H21 measurable_H21 H21_unit H21_unit ?_).trans
    (le_of_eq ?_)
  · rintro y ⟨⟨l1, _⟩, ⟨l2, _⟩, ⟨l3, _⟩⟩
    exact mul_le_mul (sub_le_sub_left (tail_anti L1_pos (by linarith)) _)
      (sub_le_sub_left (tail_anti L2_pos (by linarith)) _)
      (one_sub_unit (tail_unit L2_pos)).1 (one_sub_unit (tail_unit L1_pos)).1
  · have a : tail L1 (4 - (1 + 1)) = 1 / 256 := by
      rw [L1, tail_val 4 2 0 ε _ (by push_cast; ring) (by norm_num)]; norm_num
    have b : tail L1 (4 - (1 + 3)) = 1 := tail_zero _ (by norm_num)
    have c : tail L1 (4 - (3 + 1)) = 1 := tail_zero _ (by norm_num)
    have d : tail L1 (4 - (3 + 3)) = 1 := tail_zero _ (by norm_num)
    have e : tail L2 (4 - 1) = 1 / 512 := by
      rw [L2, tail_val 3 3 0 ε _ (by push_cast; ring) (by norm_num)]; norm_num
    have f : tail L2 (4 - 3) = 1 / 8 := by
      rw [L2, tail_val 3 1 0 ε _ (by push_cast; ring) (by norm_num)]; norm_num
    simp only [H21, a, b, c, d, e, f]
    norm_num

lemma le_par12 (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    ((1 - al ε ^ 4 / 4096) + (1 - al ε ^ 4 / 16)) / 2 * ((1 - al ε ^ 6 / 64) / 4) ≤
      (model (muX L1 L2) (muY ε)).real {ω | T12 ω ≤ 4} := by
  have hε : ε < 1 := by linarith
  have := prob_muY h0 hε
  rw [par12 L1_pos L2_pos]
  refine le_trans (le_of_eq ?_) (le_nu h0 hε H12 (fun a b c => H12 (a + ε) (b + ε) (c + ε))
    (by simpa using measurable_H12 0) (measurable_H12 ε) H12_unit
    (fun _ _ _ => H12_unit _ _ _) ?_)
  · have a : tail L1 (4 - (1 + ε)) = al ε ^ 4 / 4096 := by
      rw [L1, tail_val 4 3 1 ε _ (by push_cast; ring) (by linarith)]; ring
    have b : tail L1 (4 - (3 + ε)) = al ε ^ 4 / 16 := by
      rw [L1, tail_val 4 1 1 ε _ (by push_cast; ring) (by linarith)]; ring
    have c : tail L2 (4 - ((1 + ε) + (1 + ε))) = al ε ^ 6 / 64 := by
      rw [L2, tail_val 3 2 2 ε _ (by push_cast; ring) (by linarith)]; ring
    have d : tail L2 (4 - ((1 + ε) + (3 + ε))) = 1 := tail_zero _ (by linarith)
    have e : tail L2 (4 - ((3 + ε) + (1 + ε))) = 1 := tail_zero _ (by linarith)
    have f : tail L2 (4 - ((3 + ε) + (3 + ε))) = 1 := tail_zero _ (by linarith)
    simp only [H12, a, b, c, d, e, f]
    ring
  · rintro y ⟨⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩⟩
    exact mul_le_mul (sub_le_sub_left (tail_anti L1_pos (by linarith)) _)
      (sub_le_sub_left (tail_anti L2_pos (by linarith)) _)
      (one_sub_unit (tail_unit L2_pos)).1 (one_sub_unit (tail_unit L1_pos)).1

/-- **Parallel system: without log-concavity Theorem 4.5(i) fails**: `P(T(2,1) ≤ 4) < P(T(1,2) ≤ 4)`. -/
theorem parallel_violation (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) :
    (model (muX L1 L2) (muY ε)).real {ω | T21 ω ≤ 4} <
      (model (muX L1 L2) (muY ε)).real {ω | T12 ω ≤ 4} := by
  refine lt_of_le_of_lt (par21_le h0 h1) (lt_of_lt_of_le ?_ (le_par12 h0 h1))
  obtain ⟨a1, a2⟩ := al_bounds h0 h1
  have p : 0 ≤ al ε := by linarith
  have u4 : al ε ^ 4 ≤ (1001 / 1000) ^ 4 := pow_le_pow_left₀ p a2 4
  have u6 : al ε ^ 6 ≤ (1001 / 1000) ^ 6 := pow_le_pow_left₀ p a2 6
  have n4 : (1001 / 1000 : ℝ) ^ 4 ≤ 101 / 100 := by norm_num
  have n6 : (1001 / 1000 : ℝ) ^ 6 ≤ 101 / 100 := by norm_num
  calc (244545 / 1048576 : ℝ)
      < ((1 - (1001 / 1000) ^ 4 / 4096) + (1 - (1001 / 1000) ^ 4 / 16)) / 2 *
          ((1 - (1001 / 1000) ^ 6 / 64) / 4) := by norm_num
    _ ≤ _ := by
      apply mul_le_mul
      · linarith
      · linarith
      · linarith
      · linarith

/-! ### The other two parts hold without log-concavity

`A` and `B` are two independent copies of the total lifetime of `r_j` spares (law `ν`),
`W` is the total lifetime of the `r_i - r_j` surplus spares (law `κ`). The allocation `r`
gives the lifetimes `x₁ + A + W`, `x₂ + B`; the swapped one gives `x₁ + A`, `x₂ + B + W`. -/

/-- Law of `(A, B, W)`. -/
noncomputable def rho (ν κ : Measure ℝ) : Measure (ℝ × ℝ × ℝ) := ν.prod (ν.prod κ)

instance (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (rho ν κ) := by
  unfold rho; infer_instance

/-- `A` and `B` are exchangeable. -/
lemma integral_exchange (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (F : ℝ → ℝ → ℝ → ℝ) :
    ∫ s, F s.2.1 s.1 s.2.2 ∂(rho ν κ) = ∫ s, F s.1 s.2.1 s.2.2 ∂(rho ν κ) := by
  let e : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)).trans
      MeasurableEquiv.prodAssoc)
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
      (rho ν κ) ((ν.prod ν).prod κ) :=
    (measurePreserving_prodAssoc ν ν κ).symm _
  have h2 : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ))
      ((ν.prod ν).prod κ) ((ν.prod ν).prod κ) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id κ)
  have h : MeasurePreserving e (rho ν κ) (rho ν κ) :=
    (measurePreserving_prodAssoc ν ν κ).comp (h2.comp h1)
  exact h.integral_comp e.measurableEmbedding fun s => F s.1 s.2.1 s.2.2

/-- Convex functions have increasing increments. -/
lemma convex_shift {u : ℝ → ℝ} (hu : ConvexOn ℝ univ u) {s s' α : ℝ} (h : s ≤ s') (hα : 0 ≤ α) :
    u (s + α) - u s ≤ u (s' + α) - u s' := by
  rcases hα.eq_or_lt with rfl | hα'
  · simp
  have hD : 0 < s' - s + α := by linarith
  set l := α / (s' - s + α) with hl
  have l0 : 0 ≤ l := div_nonneg hα hD.le
  have l1 : 0 ≤ 1 - l := by
    rw [sub_nonneg, hl, div_le_one hD]; linarith
  have a := hu.2 (mem_univ s) (mem_univ (s' + α)) l1 l0 (by ring)
  have b := hu.2 (mem_univ s) (mem_univ (s' + α)) l0 l1 (by ring)
  have ea : (1 - l) • s + l • (s' + α) = s + α := by
    simp only [smul_eq_mul, hl]; field_simp; ring
  have eb : l • s + (1 - l) • (s' + α) = s' := by
    simp only [smul_eq_mul, hl]; field_simp; ring
  rw [ea] at a
  rw [eb] at b
  simp only [smul_eq_mul] at a b
  nlinarith

lemma concave_shift {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) {s s' α : ℝ} (h : s ≤ s') (hα : 0 ≤ α) :
    u (s' + α) - u s' ≤ u (s + α) - u s := by
  have := convex_shift hu.neg h hα
  simp only [Pi.neg_apply] at this
  linarith

/-- Pointwise inequality behind the series statement. -/
lemma key_min {u : ℝ → ℝ} (hm : Monotone u) (hc : ConcaveOn ℝ univ u) {x x' y a b w : ℝ}
    (hx : x ≤ x') (hw : 0 ≤ w) :
    u (min (x' + a + w) (y + b)) - u (min (x + a + w) (y + b)) ≤
      u (min (x' + a) (y + b + w)) - u (min (x + a) (y + b + w)) := by
  have mono : u (min (x + a) (y + b + w)) ≤ u (min (x' + a) (y + b + w)) :=
    hm (min_le_min (by linarith) le_rfl)
  rcases le_total (x + a) (y + b) with h | h
  · set s := min (x + a + w) (y + b) with hs
    set t := min (x + a) (y + b + w) with ht
    set α := min (x' + a + w) (y + b) - s with hα
    have α0 : 0 ≤ α := sub_nonneg.2 (min_le_min (by linarith) le_rfl)
    have et : t = x + a := min_eq_left (by linarith)
    have ts : t ≤ s := by rw [et]; exact le_min (by linarith) h
    have len : t + α ≤ min (x' + a) (y + b + w) := by
      have h1 : α ≤ x' - x := by
        rw [hα, hs]
        rcases le_total (x + a + w) (y + b) with k | k
        · rw [min_eq_left k]; linarith [min_le_left (x' + a + w) (y + b)]
        · rw [min_eq_right k]; linarith [min_le_right (x' + a + w) (y + b)]
      have h2 : α ≤ y + b + w - (x + a) := by
        have : x + a ≤ s := le_min (by linarith) h
        linarith [min_le_right (x' + a + w) (y + b)]
      exact le_min (by linarith) (by linarith)
    have c := concave_shift hc ts α0
    rw [show s + α = min (x' + a + w) (y + b) by rw [hα]; ring] at c
    have := hm len
    linarith
  · have e1 : min (x + a + w) (y + b) = y + b := min_eq_right (by linarith)
    have e2 : min (x' + a + w) (y + b) = y + b := min_eq_right (by linarith)
    rw [e1, e2]
    linarith

/-- Pointwise inequality behind the parallel statement. -/
lemma key_max {u : ℝ → ℝ} (hm : Monotone u) (hc : ConvexOn ℝ univ u) {x y y' a b w : ℝ}
    (hy : y ≤ y') (hw : 0 ≤ w) :
    u (max (x + a + w) (y' + b)) - u (max (x + a + w) (y + b)) ≤
      u (max (x + a) (y' + b + w)) - u (max (x + a) (y + b + w)) := by
  have mono : u (max (x + a) (y + b + w)) ≤ u (max (x + a) (y' + b + w)) :=
    hm (max_le_max le_rfl (by linarith))
  rcases le_or_gt (y' + b) (x + a + w) with h | h
  · rw [max_eq_left h, max_eq_left (by linarith : y + b ≤ x + a + w)]
    linarith
  · set s := max (x + a + w) (y + b) with hs
    set t := max (x + a) (y + b + w) with ht
    have e' : max (x + a + w) (y' + b) = y' + b := max_eq_right h.le
    have et' : max (x + a) (y' + b + w) = y' + b + w := max_eq_right (by linarith)
    rw [e', et']
    set α := y' + b - s with hα
    have sle : s ≤ y' + b := max_le h.le (by linarith)
    have α0 : 0 ≤ α := by linarith
    have s1 : x + a + w ≤ s := le_max_left _ _
    have s2 : y + b ≤ s := le_max_right _ _
    have tle : t ≤ y' + b + w - α := max_le (by linarith) (by linarith)
    have c := convex_shift hc (show s ≤ y' + b + w - α by linarith) α0
    rw [show s + α = y' + b by rw [hα]; ring,
      show y' + b + w - α + α = y' + b + w by ring] at c
    have := hm tle
    linarith

/-- **Theorem 4.1(i) holds for every spare law** (no density, no log-concavity). -/
theorem series_icv (μX : Measure (ℝ × ℝ)) [IsProbabilityMeasure μX]
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (hκ : ∀ᵐ w ∂κ, 0 ≤ w)
    (u : ℝ → ℝ) (hm : Monotone u) (hc : ConcaveOn ℝ univ u) (hX : LWSAI μX)
    (wd : ∀ x y : ℝ, Integrable (fun s => u (min (x + s.1 + s.2.2) (y + s.2.1))) (rho ν κ))
    (wd' : ∀ x y : ℝ, Integrable (fun s => u (min (x + s.1) (y + s.2.1 + s.2.2))) (rho ν κ))
    (i1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      u (min (p.1.1 + p.2.1 + p.2.2.2) (p.1.2 + p.2.2.1))) (μX.prod (rho ν κ)))
    (i2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      u (min (p.1.1 + p.2.1) (p.1.2 + p.2.2.1 + p.2.2.2))) (μX.prod (rho ν κ))) :
    ∫ p, u (min (p.1.1 + p.2.1) (p.1.2 + p.2.2.1 + p.2.2.2)) ∂(μX.prod (rho ν κ)) ≤
      ∫ p, u (min (p.1.1 + p.2.1 + p.2.2.2) (p.1.2 + p.2.2.1)) ∂(μX.prod (rho ν κ)) := by
  set g : ℝ × ℝ → ℝ := fun x => ∫ s, u (min (x.1 + s.1 + s.2.2) (x.2 + s.2.1)) ∂(rho ν κ) with hg
  set g' : ℝ × ℝ → ℝ := fun x => ∫ s, u (min (x.1 + s.1) (x.2 + s.2.1 + s.2.2)) ∂(rho ν κ) with hg'
  have sw : ∀ x : ℝ × ℝ, g x.swap = g' x := by
    intro x
    simp only [hg, hg', Prod.fst_swap, Prod.snd_swap]
    rw [← integral_exchange ν κ fun a b w => u (min (x.1 + a) (x.2 + b + w))]
    congr 1; funext s
    rw [min_comm]
  have mg : Measurable g := by
    have := hm.measurable
    refine (StronglyMeasurable.integral_prod_right' (ν := rho ν κ)
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        u (min (p.1.1 + p.2.1 + p.2.2.2) (p.1.2 + p.2.2.1))) ?_).measurable
    exact (show Measurable _ by fun_prop).stronglyMeasurable
  have gi : Integrable g μX := i1.integral_prod_left
  have gi' : Integrable (fun x => g x.swap) μX := by
    simp only [sw]; exact i2.integral_prod_left
  have cl : ClassL g := by
    intro a a' b haa _
    have e1 : g (b, a') = g' (a', b) := sw (a', b)
    have e2 : g (b, a) = g' (a, b) := sw (a, b)
    rw [e1, e2]
    have : g (a', b) - g (a, b) ≤ g' (a', b) - g' (a, b) := by
      simp only [hg, hg']
      rw [← integral_sub (wd _ _) (wd _ _), ← integral_sub (wd' _ _) (wd' _ _)]
      refine integral_mono_ae ((wd _ _).sub (wd _ _)) ((wd' _ _).sub (wd' _ _)) ?_
      have hw : ∀ᵐ s ∂(rho ν κ), 0 ≤ s.2.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
          ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)).ae hκ)
      filter_upwards [hw] with s hs
      exact key_min hm hc haa hs
    linarith
  have main := hX g cl mg gi gi'
  simp only [sw] at main
  rw [integral_prod _ i1, integral_prod _ i2]
  exact main

/-- **Theorem 4.5(ii) holds for every spare law** (no density, no log-concavity). -/
theorem parallel_icx (μX : Measure (ℝ × ℝ)) [IsProbabilityMeasure μX]
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (hκ : ∀ᵐ w ∂κ, 0 ≤ w)
    (u : ℝ → ℝ) (hm : Monotone u) (hc : ConvexOn ℝ univ u) (hX : RWSAI μX)
    (wd : ∀ x y : ℝ, Integrable (fun s => u (max (x + s.1 + s.2.2) (y + s.2.1))) (rho ν κ))
    (wd' : ∀ x y : ℝ, Integrable (fun s => u (max (x + s.1) (y + s.2.1 + s.2.2))) (rho ν κ))
    (i1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      u (max (p.1.1 + p.2.1 + p.2.2.2) (p.1.2 + p.2.2.1))) (μX.prod (rho ν κ)))
    (i2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      u (max (p.1.1 + p.2.1) (p.1.2 + p.2.2.1 + p.2.2.2))) (μX.prod (rho ν κ))) :
    ∫ p, u (max (p.1.1 + p.2.1 + p.2.2.2) (p.1.2 + p.2.2.1)) ∂(μX.prod (rho ν κ)) ≤
      ∫ p, u (max (p.1.1 + p.2.1) (p.1.2 + p.2.2.1 + p.2.2.2)) ∂(μX.prod (rho ν κ)) := by
  set g : ℝ × ℝ → ℝ := fun x => ∫ s, u (max (x.1 + s.1 + s.2.2) (x.2 + s.2.1)) ∂(rho ν κ) with hg
  set g' : ℝ × ℝ → ℝ := fun x => ∫ s, u (max (x.1 + s.1) (x.2 + s.2.1 + s.2.2)) ∂(rho ν κ) with hg'
  have sw : ∀ x : ℝ × ℝ, g' x.swap = g x := by
    intro x
    simp only [hg, hg', Prod.fst_swap, Prod.snd_swap]
    rw [← integral_exchange ν κ fun a b w => u (max (x.2 + a) (x.1 + b + w))]
    congr 1; funext s
    rw [max_comm]
  have mg : Measurable g' := by
    have := hm.measurable
    refine (StronglyMeasurable.integral_prod_right' (ν := rho ν κ)
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        u (max (p.1.1 + p.2.1) (p.1.2 + p.2.2.1 + p.2.2.2))) ?_).measurable
    exact (show Measurable _ by fun_prop).stronglyMeasurable
  have gi : Integrable g' μX := i2.integral_prod_left
  have gi' : Integrable (fun x => g' x.swap) μX := by
    simp only [sw]; exact i1.integral_prod_left
  have cl : ClassR g' := by
    intro a b b' _ hbb
    have e1 : g' (b, a) = g (a, b) := sw (a, b)
    have e2 : g' (b', a) = g (a, b') := sw (a, b')
    rw [e1, e2]
    have : g (a, b') - g (a, b) ≤ g' (a, b') - g' (a, b) := by
      simp only [hg, hg']
      rw [← integral_sub (wd _ _) (wd _ _), ← integral_sub (wd' _ _) (wd' _ _)]
      refine integral_mono_ae ((wd _ _).sub (wd _ _)) ((wd' _ _).sub (wd' _ _)) ?_
      have hw : ∀ᵐ s ∂(rho ν κ), 0 ≤ s.2.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
          ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)).ae hκ)
      filter_upwards [hw] with s hs
      exact key_max hm hc hbb hs
    linarith
  have main := hX g' cl mg gi gi'
  simp only [sw] at main
  rw [integral_prod _ i1, integral_prod _ i2]
  exact main

/-! ### Final statements -/

/-- The components are nonnegative almost surely. -/
lemma muX_nonneg (l₁ l₂ : ℝ) : ∀ᵐ x ∂(muX l₁ l₂), 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rw [muX_eq, ae_withDensity_iff (measurable_dens _ _)]
  refine ae_of_all _ fun x hx => ?_
  have h := mul_ne_zero_iff.1 hx
  exact ⟨not_lt.1 fun c => h.1 (exponentialPDF_of_neg c),
    not_lt.1 fun c => h.2 (exponentialPDF_of_neg c)⟩

lemma q_neg {ε y : ℝ} (hy : y < 0) : q ε y = 0 := by
  refine indicator_of_notMem (fun h => ?_) _
  rcases h with h | h <;> linarith [h.1]

/-- Log-concavity of a density. -/
def LogConcaveDensity (f : ℝ → ℝ≥0∞) : Prop :=
  ∀ x y a : ℝ, 0 ≤ a → a ≤ 1 → f x ^ a * f y ^ (1 - a) ≤ f (a * x + (1 - a) * y)

/-- The spare density used here is not log-concave. -/
theorem q_not_logConcave {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : ¬ LogConcaveDensity (q ε) := by
  intro h
  have m := h 1 3 (1 / 2) (by norm_num) (by norm_num)
  have e1 : q ε 1 = ENNReal.ofReal (1 / (2 * ε)) := by
    have mem : (1 : ℝ) ∈ Icc 1 (1 + ε) ∪ Icc 3 (3 + ε) := by
      left; exact ⟨le_rfl, by linarith⟩
    exact indicator_of_mem mem _
  have e3 : q ε 3 = ENNReal.ofReal (1 / (2 * ε)) := by
    have mem : (3 : ℝ) ∈ Icc 1 (1 + ε) ∪ Icc 3 (3 + ε) := by
      right; exact ⟨le_rfl, by linarith⟩
    exact indicator_of_mem mem _
  have e2 : q ε (1 / 2 * 1 + (1 - 1 / 2) * 3) = 0 := by
    refine indicator_of_notMem (fun c => ?_) _
    rcases c with c | c
    · linarith [c.2]
    · linarith [c.1]
  have pos : ENNReal.ofReal (1 / (2 * ε)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [e1, e2, e3, nonpos_iff_eq_zero, mul_eq_zero] at m
  rcases m with m | m <;> rw [ENNReal.rpow_eq_zero_iff] at m <;>
    rcases m with ⟨c, _⟩ | ⟨c, _⟩
  all_goals first | exact pos c | exact ENNReal.ofReal_ne_top c

/-- Theorem 4.1(ii) with "log-concave density" weakened to "density". -/
def SeriesStWithoutLogConcavity : Prop :=
  ∀ (μX : Measure (ℝ × ℝ)) (f : ℝ → ℝ≥0∞), IsProbabilityMeasure μX →
    (∀ᵐ x ∂μX, 0 ≤ x.1 ∧ 0 ≤ x.2) → RWSAI μX → Measurable f →
    IsProbabilityMeasure (volume.withDensity f) → (∀ y < 0, f y = 0) → ∀ t : ℝ, 0 ≤ t →
    (model μX (volume.withDensity f)).real {ω | t < S12 ω} ≤
      (model μX (volume.withDensity f)).real {ω | t < S21 ω}

/-- Theorem 4.5(i) with "log-concave density" weakened to "density". -/
def ParallelStWithoutLogConcavity : Prop :=
  ∀ (μX : Measure (ℝ × ℝ)) (f : ℝ → ℝ≥0∞), IsProbabilityMeasure μX →
    (∀ᵐ x ∂μX, 0 ≤ x.1 ∧ 0 ≤ x.2) → LWSAI μX → Measurable f →
    IsProbabilityMeasure (volume.withDensity f) → (∀ y < 0, f y = 0) → ∀ t : ℝ, 0 ≤ t →
    (model μX (volume.withDensity f)).real {ω | t < T21 ω} ≤
      (model μX (volume.withDensity f)).real {ω | t < T12 ω}

theorem not_seriesStWithoutLogConcavity : ¬ SeriesStWithoutLogConcavity := by
  intro h
  have h0 : (0 : ℝ) < 1 / 1000 := by norm_num
  have h1 : (1 / 1000 : ℝ) < 1 := by norm_num
  have := h (muX L1 L2) (q (1 / 1000)) (prob_muX L1_pos L2_pos) (muX_nonneg _ _)
    (RWSAI_of_SAI (SAI_muX L2_pos L2_le_L1)) (measurable_q _) (prob_muY h0 h1)
    (fun y hy => q_neg hy) 3 (by norm_num)
  exact absurd this (not_le.2 (series_violation h0 le_rfl))

theorem not_parallelStWithoutLogConcavity : ¬ ParallelStWithoutLogConcavity := by
  intro h
  have h0 : (0 : ℝ) < 1 / 1000 := by norm_num
  have h1 : (1 / 1000 : ℝ) < 1 := by norm_num
  have := h (muX L1 L2) (q (1 / 1000)) (prob_muX L1_pos L2_pos) (muX_nonneg _ _)
    (LWSAI_of_SAI (SAI_muX L2_pos L2_le_L1)) (measurable_q _) (prob_muY h0 h1)
    (fun y hy => q_neg hy) 4 (by norm_num)
  have := prob_muY h0 h1
  have := prob_muX L1_pos L2_pos
  have : IsProbabilityMeasure (model (muX L1 L2) (muY (1 / 1000))) := by
    unfold model; infer_instance
  have c : ∀ T : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ, Measurable T →
      (model (muX L1 L2) (muY (1 / 1000))).real {ω | 4 < T ω} =
        1 - (model (muX L1 L2) (muY (1 / 1000))).real {ω | T ω ≤ 4} := by
    intro T hT
    rw [← probReal_compl_eq_one_sub (measurableSet_le hT measurable_const)]
    congr 1; ext ω; simp
  change (model (muX L1 L2) (muY (1 / 1000))).real {ω | 4 < T21 ω} ≤
    (model (muX L1 L2) (muY (1 / 1000))).real {ω | 4 < T12 ω} at *
  rw [c _ measurable_T21, c _ measurable_T12] at this
  have v := parallel_violation h0 (le_refl (1 / 1000 : ℝ))
  linarith

/-- The integrability assumptions of `series_icv` and `parallel_icx` hold for bounded spares
and bounded components, for every monotone `u`. -/
lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {u : ℝ → ℝ} (hm : Monotone u) (f : α → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (h : ∀ᵐ x ∂μ, lo ≤ f x ∧ f x ≤ hi) : Integrable (fun x => u (f x)) μ := by
  refine Integrable.of_bound (hm.measurable.comp hf).aestronglyMeasurable
    (max |u lo| |u hi|) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hm hx.1) (hm hx.2)

/-! ### The two positive results for `n` components

Component `i` gets `A + W`, component `j` gets `B` (swapped: `i` gets `A`, `j` gets `B + W`),
every other component `l` gets `z l`, where `z` is independent of `(A, B, W)`. -/

section General

variable {n : ℕ}

/-- `x` with coordinates `i`, `j` replaced by `a`, `b`. -/
def pairAt (i j : Fin n) (x : Fin n → ℝ) (a b : ℝ) : Fin n → ℝ :=
  Function.update (Function.update x i a) j b

/-- `LWSAI` for the pair `(i, j)`: class `G_l^{ij}(n)` of the paper. -/
def LWSAIn (i j : Fin n) (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ g : (Fin n → ℝ) → ℝ,
    (∀ (x : Fin n → ℝ) (a a' b : ℝ), a ≤ a' → a' ≤ b →
      g (pairAt i j x a' b) - g (pairAt i j x b a') ≤
        g (pairAt i j x a b) - g (pairAt i j x b a)) →
    Measurable g → Integrable g μ → Integrable (fun x => g (x ∘ Equiv.swap i j)) μ →
    ∫ x, g (x ∘ Equiv.swap i j) ∂μ ≤ ∫ x, g x ∂μ

/-- `RWSAI` for the pair `(i, j)`: class `G_r^{ij}(n)` of the paper. -/
def RWSAIn (i j : Fin n) (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ g : (Fin n → ℝ) → ℝ,
    (∀ (x : Fin n → ℝ) (a b b' : ℝ), a ≤ b → b ≤ b' →
      g (pairAt i j x a b) - g (pairAt i j x b a) ≤
        g (pairAt i j x a b') - g (pairAt i j x b' a)) →
    Measurable g → Integrable g μ → Integrable (fun x => g (x ∘ Equiv.swap i j)) μ →
    ∫ x, g (x ∘ Equiv.swap i j) ∂μ ≤ ∫ x, g x ∂μ

/-- Lifetime of component `l` when `i` gets `p`, `j` gets `q`, the others `z l`. -/
def life (i j : Fin n) (x : Fin n → ℝ) (p q : ℝ) (z : Fin n → ℝ) (l : Fin n) : ℝ :=
  x l + if l = i then p else if l = j then q else z l

def seriesLife (i j : Fin n) (x : Fin n → ℝ) (p q : ℝ) (z : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨i⟩) (life i j x p q z)

def parallelLife (i j : Fin n) (x : Fin n → ℝ) (p q : ℝ) (z : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨i⟩) (life i j x p q z)

def others (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun l => l ≠ i ∧ l ≠ j

lemma mem_others {i j l : Fin n} : l ∈ others i j ↔ l ≠ i ∧ l ≠ j := by simp [others]

lemma forall_split (i j : Fin n) (P : Fin n → Prop) :
    (∀ l ∈ Finset.univ, P l) ↔ (P i ∧ P j) ∧ ∀ l ∈ others i j, P l := by
  constructor
  · intro h
    exact ⟨⟨h i (Finset.mem_univ _), h j (Finset.mem_univ _)⟩,
      fun l _ => h l (Finset.mem_univ _)⟩
  · rintro ⟨⟨hi, hj⟩, h⟩ l _
    by_cases a : l = i
    · exact a ▸ hi
    by_cases b : l = j
    · exact b ▸ hj
    exact h l (mem_others.2 ⟨a, b⟩)

lemma series_split {i j : Fin n} (hij : i ≠ j) (z x0 : Fin n → ℝ) :
    ∃ cap : ℝ → ℝ, Monotone cap ∧ ConcaveOn ℝ univ cap ∧
      ∀ (x : Fin n → ℝ), (∀ l ∈ others i j, x l = x0 l) → ∀ p q : ℝ,
        seriesLife i j x p q z = cap (min (x i + p) (x j + q)) := by
  have vi : ∀ x p q, life i j x p q z i = x i + p := fun x p q => by simp [life]
  have vj : ∀ x p q, life i j x p q z j = x j + q := fun x p q => by simp [life, hij.symm]
  have vo : ∀ x p q, ∀ l ∈ others i j, life i j x p q z l = x l + z l := fun x p q l hl => by
    obtain ⟨a, b⟩ := mem_others.1 hl
    simp [life, a, b]
  by_cases h : (others i j).Nonempty
  · set C := (others i j).inf' h (fun l => x0 l + z l) with hC
    refine ⟨fun t => min t C, fun _ _ h => min_le_min h le_rfl,
      (concaveOn_id convex_univ).inf (concaveOn_const C convex_univ), fun x hx p q => ?_⟩
    refine eq_of_forall_le_iff fun c => ?_
    rw [seriesLife, Finset.le_inf'_iff, forall_split i j, le_min_iff, le_min_iff, vi, vj, hC,
      Finset.le_inf'_iff]
    refine and_congr Iff.rfl (forall₂_congr fun l hl => ?_)
    rw [vo x p q l hl, hx l hl]
  · refine ⟨id, monotone_id, concaveOn_id convex_univ, fun x _ p q => ?_⟩
    refine eq_of_forall_le_iff fun c => ?_
    rw [seriesLife, Finset.le_inf'_iff, forall_split i j, id, le_min_iff, vi, vj]
    exact and_iff_left fun l hl => absurd ⟨l, hl⟩ h

lemma parallel_split {i j : Fin n} (hij : i ≠ j) (z x0 : Fin n → ℝ) :
    ∃ cap : ℝ → ℝ, Monotone cap ∧ ConvexOn ℝ univ cap ∧
      ∀ (x : Fin n → ℝ), (∀ l ∈ others i j, x l = x0 l) → ∀ p q : ℝ,
        parallelLife i j x p q z = cap (max (x i + p) (x j + q)) := by
  have vi : ∀ x p q, life i j x p q z i = x i + p := fun x p q => by simp [life]
  have vj : ∀ x p q, life i j x p q z j = x j + q := fun x p q => by simp [life, hij.symm]
  have vo : ∀ x p q, ∀ l ∈ others i j, life i j x p q z l = x l + z l := fun x p q l hl => by
    obtain ⟨a, b⟩ := mem_others.1 hl
    simp [life, a, b]
  by_cases h : (others i j).Nonempty
  · set C := (others i j).sup' h (fun l => x0 l + z l) with hC
    refine ⟨fun t => max t C, fun _ _ h => max_le_max h le_rfl,
      (convexOn_id convex_univ).sup (convexOn_const C convex_univ), fun x hx p q => ?_⟩
    refine eq_of_forall_ge_iff fun c => ?_
    rw [parallelLife, Finset.sup'_le_iff, forall_split i j, max_le_iff, max_le_iff, vi, vj, hC,
      Finset.sup'_le_iff]
    refine and_congr Iff.rfl (forall₂_congr fun l hl => ?_)
    rw [vo x p q l hl, hx l hl]
  · refine ⟨id, monotone_id, convexOn_id convex_univ, fun x _ p q => ?_⟩
    refine eq_of_forall_ge_iff fun c => ?_
    rw [parallelLife, Finset.sup'_le_iff, forall_split i j, id, max_le_iff, vi, vj]
    exact and_iff_left fun l hl => absurd ⟨l, hl⟩ h

lemma pairAt_i {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) (a b : ℝ) : pairAt i j x a b i = a := by
  simp [pairAt, hij]

lemma pairAt_j (i j : Fin n) (x : Fin n → ℝ) (a b : ℝ) : pairAt i j x a b j = b := by
  simp [pairAt]

lemma pairAt_others {i j : Fin n} (x : Fin n → ℝ) (a b : ℝ) :
    ∀ l ∈ others i j, pairAt i j x a b l = x l := fun l hl => by
  obtain ⟨c, d⟩ := mem_others.1 hl
  simp [pairAt, c, d]

lemma swap_others {i j : Fin n} (x : Fin n → ℝ) :
    ∀ l ∈ others i j, (x ∘ Equiv.swap i j) l = x l := fun l hl => by
  obtain ⟨c, d⟩ := mem_others.1 hl
  simp [Equiv.swap_apply_of_ne_of_ne c d]

lemma measurable_life (i j : Fin n) {α : Type*} [MeasurableSpace α] (x z : α → Fin n → ℝ)
    (p q : α → ℝ) (hx : Measurable x) (hz : Measurable z) (hp : Measurable p) (hq : Measurable q)
    (l : Fin n) : Measurable fun t => life i j (x t) (p t) (q t) (z t) l := by
  unfold life
  refine ((measurable_pi_apply l).comp hx).add ?_
  split_ifs
  exacts [hp, hq, (measurable_pi_apply l).comp hz]

lemma measurable_seriesLife (i j : Fin n) {α : Type*} [MeasurableSpace α] (x z : α → Fin n → ℝ)
    (p q : α → ℝ) (hx : Measurable x) (hz : Measurable z) (hp : Measurable p) (hq : Measurable q) :
    Measurable fun t => seriesLife i j (x t) (p t) (q t) (z t) := by
  have h : Measurable (Finset.univ.inf'
      (Finset.univ_nonempty_iff.2 ⟨i⟩)
      fun l t => life i j (x t) (p t) (q t) (z t) l) :=
    Finset.inf'_induction _ _ (p := fun f : α → ℝ => Measurable f) (fun _ ha _ hb => ha.min hb)
      fun l _ => measurable_life i j x z p q hx hz hp hq l
  convert h using 1
  funext t
  rw [Finset.inf'_apply]
  rfl

lemma measurable_parallelLife (i j : Fin n) {α : Type*} [MeasurableSpace α] (x z : α → Fin n → ℝ)
    (p q : α → ℝ) (hx : Measurable x) (hz : Measurable z) (hp : Measurable p) (hq : Measurable q) :
    Measurable fun t => parallelLife i j (x t) (p t) (q t) (z t) := by
  have h := Finset.measurable_sup' (s := Finset.univ) (Finset.univ_nonempty_iff.2 ⟨i⟩)
    (f := fun l t => life i j (x t) (p t) (q t) (z t) l)
    fun l _ => measurable_life i j x z p q hx hz hp hq l
  convert h using 1
  funext t
  rw [Finset.sup'_apply]
  rfl

/-- Exchange of `A` and `B` in the presence of the other spares. -/
lemma integral_exchange' (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η] (F : ℝ → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h1 : Integrable (fun t => F t.1.1 t.1.2.1 t.1.2.2 t.2) ((rho ν κ).prod η))
    (h2 : Integrable (fun t => F t.1.2.1 t.1.1 t.1.2.2 t.2) ((rho ν κ).prod η)) :
    ∫ t, F t.1.2.1 t.1.1 t.1.2.2 t.2 ∂((rho ν κ).prod η) =
      ∫ t, F t.1.1 t.1.2.1 t.1.2.2 t.2 ∂((rho ν κ).prod η) := by
  rw [integral_prod_symm _ h2, integral_prod_symm _ h1]
  congr 1; funext z
  exact integral_exchange ν κ fun a b w => F a b w z

/-- **Theorem 4.1(i), `n` components, every spare law.** -/
theorem series_icv_general {i j : Fin n} (hij : i ≠ j)
    (μX : Measure (Fin n → ℝ)) [IsProbabilityMeasure μX]
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (hκ : ∀ᵐ w ∂κ, 0 ≤ w)
    (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η]
    (u : ℝ → ℝ) (hm : Monotone u) (hc : ConcaveOn ℝ univ u) (hX : LWSAIn i j μX)
    (wd : ∀ x, Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
      u (seriesLife i j x (t.1.1 + t.1.2.2) t.1.2.1 t.2)) ((rho ν κ).prod η))
    (wd' : ∀ x, Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
      u (seriesLife i j x t.1.1 (t.1.2.1 + t.1.2.2) t.2)) ((rho ν κ).prod η))
    (i1 : Integrable (fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
      u (seriesLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2)) (μX.prod ((rho ν κ).prod η)))
    (i2 : Integrable (fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
      u (seriesLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2)) (μX.prod ((rho ν κ).prod η))) :
    ∫ p, u (seriesLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2)
        ∂(μX.prod ((rho ν κ).prod η)) ≤
      ∫ p, u (seriesLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2)
        ∂(μX.prod ((rho ν κ).prod η)) := by
  set g : (Fin n → ℝ) → ℝ := fun x => ∫ t : (ℝ × ℝ × ℝ) × (Fin n → ℝ),
    u (seriesLife i j x (t.1.1 + t.1.2.2) t.1.2.1 t.2) ∂((rho ν κ).prod η) with hg
  set g' : (Fin n → ℝ) → ℝ := fun x => ∫ t : (ℝ × ℝ × ℝ) × (Fin n → ℝ),
    u (seriesLife i j x t.1.1 (t.1.2.1 + t.1.2.2) t.2) ∂((rho ν κ).prod η) with hg'
  have sw : ∀ x, g (x ∘ Equiv.swap i j) = g' x := by
    intro x
    have e : ∀ (t : (ℝ × ℝ × ℝ) × (Fin n → ℝ)),
        seriesLife i j (x ∘ Equiv.swap i j) (t.1.1 + t.1.2.2) t.1.2.1 t.2 =
          seriesLife i j x t.1.2.1 (t.1.1 + t.1.2.2) t.2 := by
      intro t
      obtain ⟨cap, _, _, h⟩ := series_split hij t.2 x
      rw [h _ (swap_others x), h x (fun _ _ => rfl)]
      simp [min_comm]
    have i' : Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
        u (seriesLife i j x t.1.2.1 (t.1.1 + t.1.2.2) t.2)) ((rho ν κ).prod η) := by
      simpa only [e] using wd (x ∘ Equiv.swap i j)
    simp only [hg, hg', e]
    exact integral_exchange' ν κ η (fun a b w z => u (seriesLife i j x a (b + w) z)) (wd' x) i'
  have mg : Measurable g := by
    have := hm.measurable
    refine (StronglyMeasurable.integral_prod_right' (ν := (rho ν κ).prod η)
      (f := fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
        u (seriesLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2)) ?_).measurable
    exact (hm.measurable.comp (measurable_seriesLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))).stronglyMeasurable
  have gi : Integrable g μX := i1.integral_prod_left
  have gi' : Integrable (fun x => g (x ∘ Equiv.swap i j)) μX := by
    simp only [sw]; exact i2.integral_prod_left
  have main := hX g (by
    intro x a a' b haa _
    have sp : ∀ c d, pairAt i j x c d ∘ Equiv.swap i j = pairAt i j x d c := by
      intro c d
      funext l
      by_cases h1 : l = i
      · subst h1; simp [pairAt_j, pairAt_i hij]
      by_cases h2 : l = j
      · subst h2; simp [pairAt_j, pairAt_i hij]
      simp [pairAt, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    have e1 : g (pairAt i j x b a') = g' (pairAt i j x a' b) := by rw [← sp a' b, sw]
    have e2 : g (pairAt i j x b a) = g' (pairAt i j x a b) := by rw [← sp a b, sw]
    rw [e1, e2]
    have : g (pairAt i j x a' b) - g (pairAt i j x a b) ≤
        g' (pairAt i j x a' b) - g' (pairAt i j x a b) := by
      simp only [hg, hg']
      rw [← integral_sub (wd _) (wd _), ← integral_sub (wd' _) (wd' _)]
      refine integral_mono_ae ((wd _).sub (wd _)) ((wd' _).sub (wd' _)) ?_
      have hw : ∀ᵐ s ∂(rho ν κ), 0 ≤ s.2.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
          ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)).ae hκ)
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := rho ν κ) (ν := η)).ae hw]
        with t ht
      obtain ⟨cap, capm, capc, h⟩ := series_split hij t.2 x
      simp only [h _ (pairAt_others x _ _), pairAt_i hij, pairAt_j]
      have hmc : Monotone (u ∘ cap) := hm.comp capm
      have hcc : ConcaveOn ℝ univ (u ∘ cap) :=
        ⟨convex_univ, fun p _ q _ a b ha hb hab =>
          (hc.2 (mem_univ _) (mem_univ _) ha hb hab).trans
            (hm (capc.2 (mem_univ p) (mem_univ q) ha hb hab))⟩
      have k := key_min (x := a) (x' := a') (y := b) (a := t.1.1) (b := t.1.2.1)
        (w := t.1.2.2) hmc hcc haa ht
      simpa only [add_assoc, Function.comp] using k
    linarith) mg gi gi'
  simp only [sw] at main
  rw [integral_prod _ i1, integral_prod _ i2]
  exact main

/-- **Theorem 4.5(ii), `n` components, every spare law.** -/
theorem parallel_icx_general {i j : Fin n} (hij : i ≠ j)
    (μX : Measure (Fin n → ℝ)) [IsProbabilityMeasure μX]
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (hκ : ∀ᵐ w ∂κ, 0 ≤ w)
    (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η]
    (u : ℝ → ℝ) (hm : Monotone u) (hc : ConvexOn ℝ univ u) (hX : RWSAIn i j μX)
    (wd : ∀ x, Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
      u (parallelLife i j x (t.1.1 + t.1.2.2) t.1.2.1 t.2)) ((rho ν κ).prod η))
    (wd' : ∀ x, Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
      u (parallelLife i j x t.1.1 (t.1.2.1 + t.1.2.2) t.2)) ((rho ν κ).prod η))
    (i1 : Integrable (fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
      u (parallelLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2)) (μX.prod ((rho ν κ).prod η)))
    (i2 : Integrable (fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
      u (parallelLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2))
      (μX.prod ((rho ν κ).prod η))) :
    ∫ p, u (parallelLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2)
        ∂(μX.prod ((rho ν κ).prod η)) ≤
      ∫ p, u (parallelLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2)
        ∂(μX.prod ((rho ν κ).prod η)) := by
  set g : (Fin n → ℝ) → ℝ := fun x => ∫ t : (ℝ × ℝ × ℝ) × (Fin n → ℝ),
    u (parallelLife i j x (t.1.1 + t.1.2.2) t.1.2.1 t.2) ∂((rho ν κ).prod η) with hg
  set g' : (Fin n → ℝ) → ℝ := fun x => ∫ t : (ℝ × ℝ × ℝ) × (Fin n → ℝ),
    u (parallelLife i j x t.1.1 (t.1.2.1 + t.1.2.2) t.2) ∂((rho ν κ).prod η) with hg'
  have sw : ∀ x, g' (x ∘ Equiv.swap i j) = g x := by
    intro x
    have e : ∀ (t : (ℝ × ℝ × ℝ) × (Fin n → ℝ)),
        parallelLife i j (x ∘ Equiv.swap i j) t.1.1 (t.1.2.1 + t.1.2.2) t.2 =
          parallelLife i j x (t.1.2.1 + t.1.2.2) t.1.1 t.2 := by
      intro t
      obtain ⟨cap, _, _, h⟩ := parallel_split hij t.2 x
      rw [h _ (swap_others x), h x (fun _ _ => rfl)]
      simp [max_comm]
    have i' : Integrable (fun t : (ℝ × ℝ × ℝ) × (Fin n → ℝ) =>
        u (parallelLife i j x (t.1.2.1 + t.1.2.2) t.1.1 t.2)) ((rho ν κ).prod η) := by
      simpa only [e] using wd' (x ∘ Equiv.swap i j)
    simp only [hg, hg', e]
    exact integral_exchange' ν κ η (fun a b w z => u (parallelLife i j x (a + w) b z)) (wd x) i'
  have mg : Measurable g' := by
    have := hm.measurable
    refine (StronglyMeasurable.integral_prod_right' (ν := (rho ν κ).prod η)
      (f := fun p : (Fin n → ℝ) × ((ℝ × ℝ × ℝ) × (Fin n → ℝ)) =>
        u (parallelLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2)) ?_).measurable
    exact (hm.measurable.comp (measurable_parallelLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))).stronglyMeasurable
  have gi : Integrable g' μX := i2.integral_prod_left
  have gi' : Integrable (fun x => g' (x ∘ Equiv.swap i j)) μX := by
    simp only [sw]; exact i1.integral_prod_left
  have main := hX g' (by
    intro x a b b' _ hbb
    have sp : ∀ c d, pairAt i j x c d ∘ Equiv.swap i j = pairAt i j x d c := by
      intro c d
      funext l
      by_cases h1 : l = i
      · subst h1; simp [pairAt_j, pairAt_i hij]
      by_cases h2 : l = j
      · subst h2; simp [pairAt_j, pairAt_i hij]
      simp [pairAt, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    have e1 : g' (pairAt i j x b a) = g (pairAt i j x a b) := by rw [← sp a b, sw]
    have e2 : g' (pairAt i j x b' a) = g (pairAt i j x a b') := by rw [← sp a b', sw]
    rw [e1, e2]
    have : g (pairAt i j x a b') - g (pairAt i j x a b) ≤
        g' (pairAt i j x a b') - g' (pairAt i j x a b) := by
      simp only [hg, hg']
      rw [← integral_sub (wd _) (wd _), ← integral_sub (wd' _) (wd' _)]
      refine integral_mono_ae ((wd _).sub (wd _)) ((wd' _).sub (wd' _)) ?_
      have hw : ∀ᵐ s ∂(rho ν κ), 0 ≤ s.2.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
          ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)).ae hκ)
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := rho ν κ) (ν := η)).ae hw]
        with t ht
      obtain ⟨cap, capm, capc, h⟩ := parallel_split hij t.2 x
      simp only [h _ (pairAt_others x _ _), pairAt_i hij, pairAt_j]
      have hmc : Monotone (u ∘ cap) := hm.comp capm
      have hcc : ConvexOn ℝ univ (u ∘ cap) :=
        ⟨convex_univ, fun p _ q _ a b ha hb hab =>
          (hm (capc.2 (mem_univ p) (mem_univ q) ha hb hab)).trans
            (hc.2 (mem_univ _) (mem_univ _) ha hb hab)⟩
      have k := key_max (x := a) (y := b) (y' := b') (a := t.1.1) (b := t.1.2.1)
        (w := t.1.2.2) hmc hcc hbb ht
      simpa only [add_assoc, Function.comp] using k
    linarith) mg gi gi'
  simp only [sw] at main
  rw [integral_prod _ i1, integral_prod _ i2]
  exact main

/-- The dependence assumption of `series_icv_general` can be met: fixed lifetimes with
`x i <= x j`. -/
theorem LWSAIn_dirac {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) (h : x i ≤ x j) :
    LWSAIn i j (Measure.dirac x) := by
  intro g hg _ _ _
  rw [integral_dirac, integral_dirac]
  have e1 : pairAt i j x (x i) (x j) = x := by simp [pairAt]
  have e2 : pairAt i j x (x j) (x i) = x ∘ Equiv.swap i j := by
    funext l
    by_cases h1 : l = i
    · subst h1; simp [pairAt_i hij]
    by_cases h2 : l = j
    · subst h2; simp [pairAt_j]
    simp [pairAt, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  have := hg x (x i) (x j) (x j) h le_rfl
  rw [e1, e2] at this
  linarith

/-- The dependence assumption of `parallel_icx_general` can be met. -/
theorem RWSAIn_dirac {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) (h : x i ≤ x j) :
    RWSAIn i j (Measure.dirac x) := by
  intro g hg _ _ _
  rw [integral_dirac, integral_dirac]
  have e1 : pairAt i j x (x i) (x j) = x := by simp [pairAt]
  have e2 : pairAt i j x (x j) (x i) = x ∘ Equiv.swap i j := by
    funext l
    by_cases h1 : l = i
    · subst h1; simp [pairAt_i hij]
    by_cases h2 : l = j
    · subst h2; simp [pairAt_j]
    simp [pairAt, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  have := hg x (x i) (x i) (x j) le_rfl h
  rw [e1, e2] at this
  linarith

end General

/-! ### The series result on `min · s` -/

/-- A measurable function bounded below, cut off at `s`, is integrable. -/
lemma integrable_min_const {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (lo s : ℝ) (h : ∀ᵐ x ∂μ, lo ≤ f x) :
    Integrable (fun x => min (f x) s) μ := by
  refine Integrable.of_bound (hf.min measurable_const).aestronglyMeasurable (|lo| + |s|) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_le]
  have := neg_abs_le lo; have := neg_abs_le s; have := le_abs_self s
  have := abs_nonneg lo; have := abs_nonneg s
  exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- 4.1(i) on the test functions `min · s`, for nonnegative lifetimes, with no integrability
hypotheses. -/
theorem series_icv_min {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (μX : Measure (Fin n → ℝ)) [IsProbabilityMeasure μX]
    (hX0 : ∀ᵐ x ∂μX, ∀ l, 0 ≤ x l)
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (hν : ∀ᵐ a ∂ν, 0 ≤ a) (hκ : ∀ᵐ w ∂κ, 0 ≤ w)
    (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η] (hη : ∀ᵐ z ∂η, ∀ l, 0 ≤ z l)
    (hX : LWSAIn i j μX) (s : ℝ) :
    ∫ p, min (seriesLife i j p.1 p.2.1.1 (p.2.1.2.1 + p.2.1.2.2) p.2.2) s
        ∂(μX.prod ((rho ν κ).prod η)) ≤
      ∫ p, min (seriesLife i j p.1 (p.2.1.1 + p.2.1.2.2) p.2.1.2.1 p.2.2) s
        ∂(μX.prod ((rho ν κ).prod η)) := by
  have hm : Monotone (fun t : ℝ => min t s) := fun _ _ h => min_le_min h le_rfl
  have hc : ConcaveOn ℝ Set.univ (fun t : ℝ => min t s) :=
    (concaveOn_id convex_univ).inf (concaveOn_const s convex_univ)
  have hr : ∀ᵐ r ∂(rho ν κ), 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 := by
    have a := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν.prod κ)).ae hν
    have b := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := κ)).ae hν)
    have c := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod κ)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)).ae hκ)
    filter_upwards [a, b, c] with r x y z
    exact ⟨x, y, z⟩
  have ht : ∀ᵐ t ∂((rho ν κ).prod η), (0 ≤ t.1.1 ∧ 0 ≤ t.1.2.1 ∧ 0 ≤ t.1.2.2) ∧ ∀ l, 0 ≤ t.2 l := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := rho ν κ) (ν := η)).ae hr,
      (Measure.quasiMeasurePreserving_snd (μ := rho ν κ) (ν := η)).ae hη] with t a b
    exact ⟨a, b⟩
  have low : ∀ (x : Fin n → ℝ) (lo p q : ℝ) (z : Fin n → ℝ), (∀ l, lo ≤ x l) → 0 ≤ p → 0 ≤ q →
      (∀ l, 0 ≤ z l) → lo ≤ seriesLife i j x p q z := by
    intro x lo p q z hx hp hq hz
    refine Finset.le_inf' _ _ fun l _ => ?_
    have := hx l; have := hz l
    unfold life; split_ifs <;> linarith
  have lbx : ∀ (x : Fin n → ℝ) l, -(∑ k, |x k|) ≤ x l := by
    intro x l
    have h1 : |x l| ≤ ∑ k, |x k| :=
      Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have := neg_abs_le (x l); linarith
  have hp : ∀ᵐ p ∂(μX.prod ((rho ν κ).prod η)), (∀ l, 0 ≤ p.1 l) ∧
      ((0 ≤ p.2.1.1 ∧ 0 ≤ p.2.1.2.1 ∧ 0 ≤ p.2.1.2.2) ∧ ∀ l, 0 ≤ p.2.2 l) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (rho ν κ).prod η)).ae hX0,
      (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := (rho ν κ).prod η)).ae ht] with p a b
    exact ⟨a, b⟩
  refine series_icv_general hij μX ν κ hκ η _ hm hc hX ?_ ?_ ?_ ?_
  · intro x
    refine integrable_min_const _ _ (measurable_seriesLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)) (-(∑ k, |x k|)) s ?_
    filter_upwards [ht] with t h
    exact low _ _ _ _ _ (lbx x) (add_nonneg h.1.1 h.1.2.2) h.1.2.1 h.2
  · intro x
    refine integrable_min_const _ _ (measurable_seriesLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)) (-(∑ k, |x k|)) s ?_
    filter_upwards [ht] with t h
    exact low _ _ _ _ _ (lbx x) h.1.1 (add_nonneg h.1.2.1 h.1.2.2) h.2
  · refine integrable_min_const _ _ (measurable_seriesLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)) 0 s ?_
    filter_upwards [hp] with p h
    exact low _ _ _ _ _ h.1 (add_nonneg h.2.1.1 h.2.1.2.2) h.2.1.2.1 h.2.2
  · refine integrable_min_const _ _ (measurable_seriesLife i j _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)) 0 s ?_
    filter_upwards [hp] with p h
    exact low _ _ _ _ _ h.1 h.2.1.1 (add_nonneg h.2.1.2.1 h.2.1.2.2) h.2.2

end AppliedTheorems.ColdStandbySpares
