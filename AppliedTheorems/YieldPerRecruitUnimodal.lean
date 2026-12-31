import Mathlib

/-!
# Yield per recruit with arbitrary selectivity: one peak in cohort biomass, one peak in yield

## Model (continuous age only)

`lam ∈ (0, ∞]` is the maximal age, `M ≥ 0` natural mortality and `s ≥ 0` selectivity, both locally
integrable on `[0, lam)`, `w ≥ 0` measurable weight at age. With
`S a = ∫_0^a s` (`cumSel`), `g a = w a * exp (-∫_0^a M)` (`biomass`) and `F > 0`,

  `Y F = ∫_0^lam F * s a * g a * exp (-F * S a) da`  (`ypr`).

`Standing P s` says: `g` is bounded and `0 < ∫ s g < ∞`; this integral (`slope0`) is `Y'(0+)`.
`UnimodalAt P astar` says: `astar ∈ [0, lam]`, `g` is nondecreasing on the ages before `astar` and
nonincreasing on the ages after it. Nothing is asked of the single value `g astar`.
`critMass` is `m = S astar` (the limit `S (lam-)` if `astar = lam`); `mass_ne_top` shows that it
is finite.

## What is proved

Under `Standing` and `UnimodalAt`:

* (1) `second_order_inequality`: `Y'' + m Y' ≤ 0` for `F > 0`.
* (2) `deriv_sign_changes_once`, `concave_where_increasing`: `Y'` changes sign at most once, from
  `+` to `-`, and `Y'' ≤ 0` wherever `Y' ≥ 0`.
* (3) `reference_point`, `F01_bound`: for `0 < x < 1` there is exactly one `F_x > 0` with
  `Y'(F_x) = x Y'(0+)`, and `m F_x ≤ ln (1/x)`; in particular `m F_0.1 ≤ ln 10`.
  `reference_point_sharp`: for every `m > 0` an example attains equality for all `x`.
* (4) `maximiser_iff`: `Y` has a maximiser in `(0, ∞)` iff `h u = g (inf {a | S a > u})`, on
  `u ∈ (0, S (lam-))`, is not almost everywhere equal to a nonincreasing function; the maximiser is
  then unique. `maximiser_iff_of_strictMono`: if `g` is strictly increasing before `astar`, this
  means `m > 0`.

Without `UnimodalAt`:

* (5) `local_maxima_le`: if the ages split into `n` consecutive blocks, on each of which `g` is
  nondecreasing and then nonincreasing (either part may be empty), then `Y` has at most `n` local
  maxima in `(0, ∞)`, for every selectivity with `Standing`. In terms of the peaks of `g`: peaks at
  either end of the age range count as well as interior ones.
* (6) `converse_three_blocks`: if `g` is continuous, bounded and not quasi-concave, there is a
  measurable selectivity `0 ≤ s ≤ 1` on three age blocks, with `Standing`, for which `Y` is not
  quasi-concave. `quasiconcave_for_every_selectivity_iff`: hence, for continuous bounded `g`, `Y`
  is quasi-concave for every selectivity iff `g` is quasi-concave. The direction from `g` to `Y`
  (`quasiconcaveOn_ypr`) needs neither continuity nor `0 < ∫ s g < ∞`.

Corollary (`vonBertalanffy_unimodal`): with age `0` the age of recruitment, `t₀ < 0`,
`x a = 1 - exp (-K (a - t₀))`, `K > 0`, `b > 0`, `W ≥ 0`, `w = W x^b`,
`M = c x^(-γ) + μ a`, `c ≥ 0`, `γ ≤ 1`, `μ ≥ 0` nondecreasing: `g` is bounded and satisfies
`UnimodalAt` for some `astar`, so (1) to (4) apply when `0 < ∫ s g < ∞`.

## What is not proved, and limits of the model

* Annual age-class models with the Baranov catch equation are the case of `M`, `s`, `w` constant within
  each year. There `g` is in general a sawtooth and not unimodal, so (1) to (4) do not apply, only
  the bound (5)
  does. `Y` can then have two maxima; no such example is formalised here.
* One cohort and one growth curve. Sums over sexes or morphs with different curves are not covered.
  Several fleets are covered only with a common weight at age and all `F` scaled together, `s`
  being the weighted sum of the fleet selectivities.
* `M` and `w` do not depend on density or on `F`: this is yield per recruit, not yield with a
  stock-recruitment relation, so nothing is said about maximum sustainable yield.
* In the corollary `γ` is the exponent in length `x`. A Lorenzen law written in weight,
  `M` proportional to `weight^(-d)`, has `γ = b d` and is covered only if `b d ≤ 1`.
* Nothing is claimed about quasi-concavity for discontinuous `g` in the direction of (6).

## Proof idea

The new clock `u = S a` carries `s a da` to Lebesgue measure on `(0, S (lam-))` (`map_cumSel`), so
`Y F = F ∫ exp (-F u) h u du` is `F` times a Laplace transform. All properties of `s` are absorbed
into `h`, and monotonicity of `g` passes to `h`.

* (1): `Y'' + m Y' = ∫ h φ'` with `φ u = (m - u) u exp (-F u)`. Here `φ` vanishes at `0` and at
  infinity, is nonnegative before `m` and nonpositive after it. Writing `h` through its level sets
  gives the sign of the integral without differentiating `h`.
* (2), (3): by (1), `exp (m F) Y' F` is nonincreasing.
* (4): if `h` is nonincreasing then `Y F = ∫ exp (-t) h (t / F) dt` never decreases; analyticity
  then excludes a maximiser. Otherwise `Y'` is negative somewhere.
* (5): a Rolle argument (Descartes rule of signs for the Laplace kernel).
* (6): pick ages `a₁ < a₂ < a₃` with `g a₂` below both neighbours, put selectivity `ε², ε, 1` on
  short blocks there, `ε = 1 / K²`. For large `K` there are `F₃ < F₂ < F₁` at which `Y` is close
  to `g a₃`, at most about `g a₂`, and close to `g a₁`.
* Corollary: with `e = max γ 0`, `x^e` times the logarithmic derivative of `g` is nonincreasing.

## Sources and priority

The model is the classical yield per recruit of Beverton and Holt (1957); that book was not read.
The notes below come from a separate literature check; the sources were not re-read when this file
was written.

* A. Laurec and J.-C. Le Guen, "Dynamique des populations marines exploitées, tome 1", 1981,
  printed pages 82 to 85, states the knife-edge selectivity case of (4), without proof.
* (2) and (5) follow, after the change of clock, from the variation-diminishing property of the
  exponential kernel (S. Karlin, "Total Positivity", chapter 5). Credit for this step is Karlin's.
* The claim to novelty rests on applying that property to arbitrary selectivity, together with (1),
  the bound on `F_x` and the converse (6). No earlier statement of these was found, but the search
  was not exhaustive. Not checked: Beverton and Holt 1957, the book by Quinn and Deriso, Karlin's
  book, the theory of age-structured harvesting (Reed; Getz and Haight), and the equations of
  Cadigan and Wang 2016. Of Deriso 1987 only the abstract was seen.

The mathematics is elementary.
-/

namespace AppliedTheorems.YieldPerRecruitUnimodal

open MeasureTheory Set Filter Polynomial
open scoped ENNReal Topology

/-! ## The Laplace side -/

/-- A measurable weight with values in `[0, B]`. -/
structure BoundedWeight (H : ℝ → ℝ) (B : ℝ) : Prop where
  meas : Measurable H
  nonneg : ∀ u, 0 ≤ H u
  le : ∀ u, H u ≤ B

/-- `∫_0^∞ p(u) e^{-Fu} H(u) du`. -/
noncomputable def kern (H : ℝ → ℝ) (p : ℝ[X]) (F : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), p.eval u * Real.exp (-(F * u)) * H u

/-- `∫_0^∞ (p'(u) - F p(u)) e^{-Fu} H(u) du`, the integral of `H` against `(p e^{-F u})'`. -/
noncomputable def tker (H : ℝ → ℝ) (p : ℝ[X]) (F : ℝ) : ℝ :=
  kern H (derivative p) F - F * kern H p F

variable {H : ℝ → ℝ} {B : ℝ}

lemma integrableOn_poly_exp (p : ℝ[X]) {F : ℝ} (hF : 0 < F) :
    IntegrableOn (fun u => p.eval u * Real.exp (-(F * u))) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun u => (p + q).eval u * Real.exp (-(F * u)))
        = (fun u => p.eval u * Real.exp (-(F * u)) + q.eval u * Real.exp (-(F * u))) := by
      funext u; rw [eval_add, add_mul]
    rw [this]; exact hp.add hq
  | monomial n a =>
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := F)
      (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hF
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul] at h
    have : (fun u => (monomial n a).eval u * Real.exp (-(F * u)))
        = (fun u => a * (u ^ n * Real.exp (-(F * u)))) := by
      funext u; rw [eval_monomial, mul_assoc]
    rw [this]; exact Integrable.const_mul h a

lemma integrableOn_kern (hH : BoundedWeight H B) (p : ℝ[X]) {F : ℝ} (hF : 0 < F) :
    IntegrableOn (fun u => p.eval u * Real.exp (-(F * u)) * H u) (Ioi 0) := by
  refine Integrable.mul_bdd (c := B) (integrableOn_poly_exp p hF) hH.meas.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (hH.nonneg u)]; exact hH.le u

lemma kern_add (hH : BoundedWeight H B) (p q : ℝ[X]) {F : ℝ} (hF : 0 < F) :
    kern H (p + q) F = kern H p F + kern H q F := by
  unfold kern
  rw [← integral_add (integrableOn_kern hH p hF) (integrableOn_kern hH q hF)]
  congr 1; funext u; rw [eval_add]; ring

lemma kern_C_mul (a : ℝ) (p : ℝ[X]) (F : ℝ) : kern H (C a * p) F = a * kern H p F := by
  unfold kern
  rw [← integral_const_mul]
  congr 1; funext u; rw [eval_mul, eval_C]; ring

lemma kern_neg (p : ℝ[X]) (F : ℝ) : kern H (-p) F = -kern H p F := by
  have := kern_C_mul (H := H) (-1) p F
  simpa using this

lemma kern_sub (hH : BoundedWeight H B) (p q : ℝ[X]) {F : ℝ} (hF : 0 < F) :
    kern H (p - q) F = kern H p F - kern H q F := by
  rw [sub_eq_add_neg, kern_add hH _ _ hF, kern_neg, ← sub_eq_add_neg]

lemma tker_neg (p : ℝ[X]) (F : ℝ) : tker H (-p) F = -tker H p F := by
  unfold tker
  rw [derivative_neg, kern_neg, kern_neg]; ring

lemma hasDerivAt_kern (hH : BoundedWeight H B) (p : ℝ[X]) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (kern H p) (-kern H (X * p) F) F := by
  have hB : 0 ≤ B := le_trans (hH.nonneg 0) (hH.le 0)
  have hF2 : 0 < F / 2 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun G u => p.eval u * Real.exp (-(G * u)) * H u)
    (F' := fun G u => -((X * p).eval u * Real.exp (-(G * u)) * H u))
    (x₀ := F) (s := Ioi (F / 2))
    (bound := fun u => ‖(X * p).eval u * Real.exp (-(F / 2 * u))‖ * B)
    (Ioi_mem_nhds (by linarith)) ?_ (integrableOn_kern hH p hF) ?_ ?_ ?_ ?_
  · have h2 := key.2
    rw [integral_neg] at h2
    exact h2
  · filter_upwards [Ioi_mem_nhds hF] with G hG
    exact (integrableOn_kern hH p hG).aestronglyMeasurable
  · exact (integrableOn_kern hH (X * p) hF).aestronglyMeasurable.neg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu G hG
    have hu0 : (0:ℝ) < u := hu
    have he : Real.exp (-(G * u)) ≤ Real.exp (-(F / 2 * u)) := by
      apply Real.exp_le_exp.mpr
      have : F / 2 * u ≤ G * u := mul_le_mul_of_nonneg_right (le_of_lt hG) hu0.le
      linarith
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hH.nonneg u),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (hH.le u) (hH.nonneg u)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  · exact (integrableOn_poly_exp (X * p) hF2).norm.mul_const B
  · filter_upwards with u G _
    have h1 : HasDerivAt (fun G : ℝ => -(G * u)) (-u) G := by
      exact (((hasDerivAt_id G).mul_const u).neg).congr_deriv (by ring)
    have h2 := ((h1.exp).const_mul (p.eval u)).mul_const (H u)
    refine h2.congr_deriv ?_
    rw [eval_mul, eval_X]; ring

lemma hasDerivAt_tker (hH : BoundedWeight H B) (p : ℝ[X]) (c : ℝ) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (tker H p) (tker H ((C c - X) * p) F - c * tker H p F) F := by
  have h1 := (hasDerivAt_kern hH (derivative p) hF).sub
    ((hasDerivAt_id F).mul (hasDerivAt_kern hH p hF))
  refine h1.congr_deriv ?_
  have hd : derivative ((C c - X) * p)
      = C c * derivative p - X * derivative p - p := by
    rw [derivative_mul, derivative_sub, derivative_C, derivative_X]; ring
  have hm : (C c - X) * p = C c * p - X * p := by ring
  unfold tker
  rw [hd, hm, kern_sub hH _ _ hF, kern_sub hH _ _ hF, kern_sub hH _ _ hF, kern_C_mul,
    kern_C_mul]
  simp only [id_eq]
  ring

/-! ### Sign alternations and Rolle -/

/-- `f` takes strictly alternating signs at `k + 1` increasing positive points. -/
def Alternates (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ x : Fin (k + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
    ∀ i : Fin k, f (x i.castSucc) * f (x i.succ) < 0

lemma alternates_rolle {f f' g : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hf : ∀ F, 0 < F → HasDerivAt f (f' F) F) (hg : ∀ F, 0 < F → g F = f' F + c * f F)
    (h : Alternates f (k + 1)) : Alternates g k := by
  obtain ⟨x, hx, hpos, halt⟩ := h
  have step : ∀ i : Fin (k + 1), ∃ y, x i.castSucc < y ∧ y < x i.succ ∧ 0 < g y * f (x i.succ) := by
    intro i
    have hab : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    have hd : ∀ y ∈ Icc (x i.castSucc) (x i.succ), HasDerivAt (fun F => Real.exp (c * F) * f F)
        (Real.exp (c * y) * (f' y + c * f y)) y := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le (hpos _) hy.1
      have h1 : HasDerivAt (fun F : ℝ => c * F) c y := by
        simpa using (hasDerivAt_id y).const_mul c
      exact (h1.exp.mul (hf y hy0)).congr_deriv (by ring)
    obtain ⟨y, hy, hye⟩ := exists_hasDerivAt_eq_slope _ _ hab
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => hd y (Ioo_subset_Icc_self hy))
    refine ⟨y, hy.1, hy.2, ?_⟩
    have hy0 : 0 < y := lt_trans (hpos _) hy.1
    have hfb : f (x i.succ) ≠ 0 := by
      intro h0; have := halt i; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    have hnum : 0 < (Real.exp (c * x i.succ) * f (x i.succ)
        - Real.exp (c * x i.castSucc) * f (x i.castSucc)) * f (x i.succ) := by
      have h1 : 0 < Real.exp (c * x i.succ) * (f (x i.succ) * f (x i.succ)) :=
        mul_pos (Real.exp_pos _) (mul_self_pos.mpr hfb)
      have h2 : Real.exp (c * x i.castSucc) * (f (x i.castSucc) * f (x i.succ)) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (halt i)
      linear_combination h1 + h2
    have : 0 < Real.exp (c * y) * (g y * f (x i.succ)) := by
      have e : Real.exp (c * y) * (g y * f (x i.succ))
          = (Real.exp (c * y) * (f' y + c * f y)) * f (x i.succ) := by
        rw [hg y hy0]; ring
      rw [e, hye, div_mul_eq_mul_div]
      exact div_pos hnum (sub_pos.mpr hab)
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  choose y hy1 hy2 hy3 using step
  refine ⟨y, ?_, fun i => lt_trans (hpos _) (hy1 i), fun i => ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    have := hy1 i.succ
    rw [← Fin.succ_castSucc] at this
    exact lt_trans (hy2 i.castSucc) this
  · have h1 := hy3 i.castSucc
    have h2 := hy3 i.succ
    have h3 := halt i.succ
    rw [← Fin.succ_castSucc] at h3
    have h4 := mul_pos h1 h2
    by_contra hcon
    push Not at hcon
    have h5 := mul_nonpos_of_nonneg_of_nonpos hcon h3.le
    have e : g (y i.castSucc) * f (x i.castSucc.succ) * (g (y i.succ) * f (x i.succ.succ))
        = g (y i.castSucc) * g (y i.succ) * (f (x i.castSucc.succ) * f (x i.succ.succ)) := by ring
    rw [e] at h4
    exact absurd h4 (not_lt.mpr h5)

lemma not_alternates_of_factors (hH : BoundedWeight H B) (l : List ℝ) (p : ℝ[X])
    (h : ¬ Alternates (tker H ((l.map fun c => C c - X).prod * p)) 1) :
    ¬ Alternates (tker H p) (l.length + 1) := by
  induction l generalizing p with
  | nil => simpa using h
  | cons c l ih =>
    intro hcon
    refine ih ((C c - X) * p) ?_ ?_
    · have e : ((c :: l).map fun c => C c - X).prod * p
          = (l.map fun c => C c - X).prod * ((C c - X) * p) := by
        rw [List.map_cons, List.prod_cons]; ring
      rwa [e] at h
    · exact alternates_rolle (fun F hF => hasDerivAt_tker hH p c hF)
        (fun F _ => by ring) hcon

/-! ### The layer cake argument -/

lemma layer_cake (hH : BoundedWeight H B) {φ' : ℝ → ℝ} {S : Set ℝ}
    (hφ' : IntegrableOn φ' S)
    (h : ∀ t, 0 < t → 0 ≤ ∫ u in S ∩ {u | t < H u}, φ' u) :
    0 ≤ ∫ u in S, H u * φ' u := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 < H q.1} :=
    measurableSet_lt measurable_snd (hH.meas.comp measurable_fst)
  have hint : Integrable (Function.uncurry fun u t => {v | t < H v}.indicator φ' u)
      ((volume.restrict S).prod (volume.restrict (Ioc 0 B))) := by
    have e : (Function.uncurry fun u t => {v | t < H v}.indicator φ' u)
        = {q : ℝ × ℝ | q.2 < H q.1}.indicator (fun q => φ' q.1) := by
      funext q; rfl
    rw [e]
    exact (Integrable.comp_fst hφ' _).indicator hmeas
  have inner : ∀ u, ∫ t in Ioc 0 B, {v | t < H v}.indicator φ' u = H u * φ' u := by
    intro u
    have e : (fun t => {v | t < H v}.indicator φ' u)
        = (Iio (H u)).indicator (fun _ => φ' u) := by
      funext t; rfl
    rw [e, setIntegral_indicator measurableSet_Iio, setIntegral_const]
    have hs : Ioc 0 B ∩ Iio (H u) = Ioo 0 (H u) := by
      ext t
      constructor
      · intro ht; exact ⟨ht.1.1, ht.2⟩
      · intro ht; exact ⟨⟨ht.1, le_trans ht.2.le (hH.le u)⟩, ht.2⟩
    rw [hs, Real.volume_real_Ioo_of_le (hH.nonneg u), sub_zero, smul_eq_mul]
  have swap := integral_integral_swap hint
  simp only [inner] at swap
  rw [swap]
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  have hm : MeasurableSet {u | t < H u} := measurableSet_lt measurable_const hH.meas
  rw [setIntegral_indicator hm]
  exact h t ht.1

section Levels

variable {φ φ' : ℝ → ℝ}

lemma integral_Ioo_deriv (hd : ∀ u, HasDerivAt φ (φ' u) u) (hc : Continuous φ') {a b : ℝ}
    (hab : a ≤ b) : ∫ u in Ioo a b, φ' u = φ b - φ a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable _ _)

/-- The integral of `φ'` over a set squeezed between `Ioo a b` and `Icc a b` is `φ b - φ a`. -/
lemma integral_squeezed (hd : ∀ u, HasDerivAt φ (φ' u) u) (hc : Continuous φ') {a b : ℝ}
    (hab : a ≤ b) {E : Set ℝ} (h1 : Ioo a b ⊆ E) (h2 : E ⊆ Icc a b) :
    ∫ u in E, φ' u = φ b - φ a := by
  have : E =ᵐ[volume] Ioo a b := by
    refine Filter.EventuallyLE.antisymm ?_ h1.eventuallyLE
    exact h2.eventuallyLE.trans (Ioo_ae_eq_Icc (μ := volume)).symm.le
  rw [setIntegral_congr_set this, integral_Ioo_deriv hd hc hab]

lemma levels_up (hd : ∀ u, HasDerivAt φ (φ' u) u) (hc : Continuous φ') {a b : ℝ}
    (hb : φ b = 0) (hφ : ∀ u ∈ Icc a b, φ u ≤ 0) {E : Set ℝ} (hE : E ⊆ Ioo a b)
    (hup : ∀ x ∈ E, ∀ y ∈ Ioo a b, x ≤ y → y ∈ E) : 0 ≤ ∫ u in E, φ' u := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddBelow E := ⟨a, fun x hx => (hE hx).1.le⟩
  have h1 : a ≤ sInf E := le_csInf hne fun x hx => (hE hx).1.le
  have h2 : sInf E ≤ b := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (csInf_le hbdd hx) (hE hx).2.le
  rw [integral_squeezed hd hc h2 (E := E), hb]
  · have := hφ (sInf E) ⟨h1, h2⟩; linarith
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy.1
    exact hup x hx y ⟨lt_of_le_of_lt h1 hy.1, hy.2⟩ hxy.le
  · intro x hx
    exact ⟨csInf_le hbdd hx, (hE hx).2.le⟩

lemma levels_down (hd : ∀ u, HasDerivAt φ (φ' u) u) (hc : Continuous φ') {a : ℝ}
    (ha : φ a = 0) {E : Set ℝ} (hE : E ⊆ Ioi a) (hbdd : BddAbove E) (hφ : ∀ u ∈ E, ∀ v, a ≤ v → v ≤ sSup E → 0 ≤ φ v)
    (hdown : ∀ x ∈ E, ∀ y, a < y → y ≤ x → y ∈ E) : 0 ≤ ∫ u in E, φ' u := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x0, hx0⟩ := hne
  have h1 : a ≤ sSup E := le_trans (le_of_lt (hE hx0)) (le_csSup hbdd hx0)
  rw [integral_squeezed hd hc h1 (E := E), ha, sub_zero]
  · exact hφ x0 hx0 _ h1 le_rfl
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_lt_csSup ⟨x0, hx0⟩ hy.2
    exact hdown x hx y hy.1 hxy.le
  · intro x hx
    exact ⟨le_of_lt (hE hx), le_csSup hbdd hx⟩

lemma layer_bounded (hH : BoundedWeight H B) (hd : ∀ u, HasDerivAt φ (φ' u) u)
    (hc : Continuous φ') {a b : ℝ} (ha : φ a = 0) (hb : φ b = 0)
    (hcase : (MonotoneOn H (Ioo a b) ∧ ∀ u ∈ Icc a b, φ u ≤ 0) ∨
      (AntitoneOn H (Ioo a b) ∧ ∀ u ∈ Icc a b, 0 ≤ φ u)) :
    0 ≤ ∫ u in Ioo a b, H u * φ' u := by
  refine layer_cake hH (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) fun t _ => ?_
  rcases hcase with ⟨hm, hφ⟩ | ⟨hm, hφ⟩
  · refine levels_up hd hc hb hφ inter_subset_left fun x hx y hy hxy => ⟨hy, ?_⟩
    exact lt_of_lt_of_le hx.2 (hm hx.1 hy hxy)
  · have hbdd : BddAbove (Ioo a b ∩ {u | t < H u}) := ⟨b, fun x hx => hx.1.2.le⟩
    refine levels_down hd hc ha (fun x hx => hx.1.1) hbdd (fun u hu v hv1 hv2 => ?_)
      fun x hx y hy1 hy2 => ?_
    · refine hφ v ⟨hv1, le_trans hv2 (csSup_le ⟨u, hu⟩ fun x hx => hx.1.2.le)⟩
    · have hy : y ∈ Ioo a b := ⟨hy1, lt_of_le_of_lt hy2 hx.1.2⟩
      exact ⟨hy, lt_of_lt_of_le hx.2 (hm hy hx.1 hy2)⟩

lemma layer_tail (hH : BoundedWeight H B) (hd : ∀ u, HasDerivAt φ (φ' u) u)
    (hc : Continuous φ') {a : ℝ} (ha : φ a = 0) (hint : IntegrableOn φ' (Ioi a))
    (hlim : Tendsto φ atTop (𝓝 0)) (hm : AntitoneOn H (Ioi a)) (hφ : ∀ u, a ≤ u → 0 ≤ φ u) :
    0 ≤ ∫ u in Ioi a, H u * φ' u := by
  refine layer_cake hH hint fun t _ => ?_
  have hdown : ∀ x ∈ Ioi a ∩ {u | t < H u}, ∀ y, a < y → y ≤ x →
      y ∈ Ioi a ∩ {u | t < H u} := fun x hx y hy1 hy2 =>
    ⟨hy1, lt_of_lt_of_le hx.2 (hm hy1 hx.1 hy2)⟩
  by_cases hbdd : BddAbove (Ioi a ∩ {u | t < H u})
  · exact levels_down hd hc ha inter_subset_left hbdd (fun _ _ v hv _ => hφ v hv) hdown
  · have e : Ioi a ∩ {u | t < H u} = Ioi a := by
      refine Subset.antisymm inter_subset_left fun y hy => ?_
      obtain ⟨x, hx, hxy⟩ := not_bddAbove_iff.mp hbdd y
      exact hdown x hx y hy hxy.le
    rw [e, integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hint hlim, ha, sub_zero]

end Levels

/-! ### The sign of the iterated operator -/

lemma setIntegral_Ioi_split {f : ℝ → ℝ} {c : ℕ → ℝ} (hc : Monotone c)
    (hf : IntegrableOn f (Ioi (c 0))) (N : ℕ) :
    ∫ u in Ioi (c 0), f u
      = (∑ j ∈ Finset.range N, ∫ u in Ioo (c j) (c (j + 1)), f u) + ∫ u in Ioi (c N), f u := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmono : c N ≤ c (N + 1) := hc (Nat.le_succ N)
    have h1 : IntegrableOn f (Ioi (c N)) := hf.mono_set (Ioi_subset_Ioi (hc (Nat.zero_le _)))
    have split : ∫ u in Ioi (c N), f u
        = (∫ u in Ioo (c N) (c (N + 1)), f u) + ∫ u in Ioi (c (N + 1)), f u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (h1.mono_set Ioc_subset_Ioi_self)
        (h1.mono_set (Ioi_subset_Ioi hmono)), Ioc_union_Ioi_eq_Ioi hmono]
    rw [ih, split, Finset.sum_range_succ]; ring

/-- The pattern "nondecreasing, then nonincreasing, repeatedly": on the clock axis the change
points are `0 = c 0 ≤ c 1 ≤ ... ≤ c N`, with `N` odd. -/
structure Pattern (H : ℝ → ℝ) (c : ℕ → ℝ) (N : ℕ) : Prop where
  odd : Odd N
  mono : Monotone c
  zero : c 0 = 0
  up : ∀ k < N, Even k → MonotoneOn H (Ioo (c k) (c (k + 1)))
  down : ∀ k < N, Odd k → AntitoneOn H (Ioo (c k) (c (k + 1)))
  tail : AntitoneOn H (Ioi (c N))

lemma prod_sign (N j : ℕ) (hj : j ≤ N) (f : ℕ → ℝ) (h1 : ∀ k < j, 0 ≤ f k)
    (h2 : ∀ k, j ≤ k → k < N → f k ≤ 0) : 0 ≤ (-1) ^ (N - j) * ∏ k ∈ Finset.range N, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Finset.prod_range_add, Nat.add_sub_cancel_left]
  have e : (-1 : ℝ) ^ m * ∏ x ∈ Finset.range m, f (j + x) = ∏ x ∈ Finset.range m, -f (j + x) := by
    rw [Finset.prod_neg, Finset.card_range]
  rw [mul_left_comm, e]
  refine mul_nonneg (Finset.prod_nonneg fun k hk => h1 k (Finset.mem_range.mp hk))
    (Finset.prod_nonneg fun k hk => ?_)
  have := h2 (j + k) (Nat.le_add_right _ _) (by have := Finset.mem_range.mp hk; omega)
  linarith

lemma tker_nonneg_of_pattern (hH : BoundedWeight H B) {c : ℕ → ℝ} {N : ℕ} (hp : Pattern H c N)
    {F : ℝ} (hF : 0 < F) :
    0 ≤ tker H (X * ∏ k ∈ Finset.range N, (X - C (c (k + 1)))) F := by
  set q : ℝ[X] := X * ∏ k ∈ Finset.range N, (X - C (c (k + 1))) with hq
  set φ : ℝ → ℝ := fun u => q.eval u * Real.exp (-(F * u)) with hφdef
  set φ' : ℝ → ℝ := fun u => (derivative q - C F * q).eval u * Real.exp (-(F * u)) with hφ'def
  have hd : ∀ u, HasDerivAt φ (φ' u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(F * u)) (-F) u := by
      exact (((hasDerivAt_id u).const_mul F).neg).congr_deriv (by ring)
    refine ((q.hasDerivAt u).mul h1.exp).congr_deriv ?_
    simp only [hφ'def, eval_sub, eval_mul, eval_C]; ring
  have hcont : Continuous φ' := by
    rw [hφ'def]
    exact (Polynomial.continuous _).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have heval : ∀ u, q.eval u = u * ∏ k ∈ Finset.range N, (u - c (k + 1)) := by
    intro u; simp [hq, eval_prod]
  have hzero : ∀ j ≤ N, φ (c j) = 0 := by
    intro j hj
    have : q.eval (c j) = 0 := by
      rw [heval]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.zero, zero_mul]
      · rw [Finset.prod_eq_zero (i := j - 1) (Finset.mem_range.mpr (by omega)), mul_zero]
        rw [Nat.sub_add_cancel hj0, sub_self]
    simp [hφdef, this]
  have hsign : ∀ j ≤ N, ∀ u, c j ≤ u → (j < N → u ≤ c (j + 1)) →
      0 ≤ (-1) ^ (N - j) * φ u := by
    intro j hj u hu1 hu2
    have hu0 : 0 ≤ u := by
      have := hp.mono (Nat.zero_le j); rw [hp.zero] at this; linarith
    have hprod : 0 ≤ (-1) ^ (N - j) * ∏ k ∈ Finset.range N, (u - c (k + 1)) := by
      refine prod_sign N j hj _ (fun k hk => ?_) fun k hk1 hk2 => ?_
      · have := hp.mono (show k + 1 ≤ j by omega); linarith
      · have h1 := hu2 (by omega)
        have := hp.mono (show j + 1 ≤ k + 1 by omega); linarith
    have e : (-1) ^ (N - j) * φ u
        = u * ((-1) ^ (N - j) * ∏ k ∈ Finset.range N, (u - c (k + 1))) * Real.exp (-(F * u)) := by
      simp only [hφdef, heval]; ring
    rw [e]
    exact mul_nonneg (mul_nonneg hu0 hprod) (Real.exp_pos _).le
  have hint : IntegrableOn (fun u => H u * φ' u) (Ioi (c 0)) := by
    rw [hp.zero]
    refine (integrableOn_kern hH (derivative q - C F * q) hF).congr_fun (fun u _ => ?_)
      measurableSet_Ioi
    simp only [hφ'def]; ring
  have htot : tker H q F = ∫ u in Ioi (c 0), H u * φ' u := by
    have e : tker H q F = kern H (derivative q - C F * q) F := by
      rw [kern_sub hH _ _ hF, kern_C_mul]; rfl
    rw [e, hp.zero]
    unfold kern
    congr 1; funext u; simp only [hφ'def]; ring
  rw [htot, setIntegral_Ioi_split hp.mono hint N]
  refine add_nonneg (Finset.sum_nonneg fun j hj => ?_) ?_
  · have hjN : j < N := Finset.mem_range.mp hj
    refine layer_bounded hH hd hcont (hzero j hjN.le) (hzero (j + 1) hjN) ?_
    rcases Nat.even_or_odd j with he | ho
    · refine Or.inl ⟨hp.up j hjN he, fun u hu => ?_⟩
      have hodd : Odd (N - j) := Nat.Odd.sub_even hjN.le hp.odd he
      have := hsign j hjN.le u hu.1 (fun _ => hu.2)
      rw [hodd.neg_one_pow] at this; linarith
    · refine Or.inr ⟨hp.down j hjN ho, fun u hu => ?_⟩
      have hev : Even (N - j) := Nat.Odd.sub_odd hp.odd ho
      have := hsign j hjN.le u hu.1 (fun _ => hu.2)
      rwa [hev.neg_one_pow, one_mul] at this
  · have htailint : IntegrableOn φ' (Ioi (c N)) := by
      have h0 : 0 ≤ c N := by
        have := hp.mono (Nat.zero_le N); rwa [hp.zero] at this
      exact (integrableOn_poly_exp (derivative q - C F * q) hF).mono_set (Ioi_subset_Ioi h0)
    have hlim : Tendsto φ atTop (𝓝 0) := by
      have h1 := q.tendsto_div_exp_atTop
      have h2 : Tendsto (fun u => (q.comp (C F⁻¹ * X)).eval (F * u) / Real.exp (F * u))
          atTop (𝓝 0) :=
        (q.comp (C F⁻¹ * X)).tendsto_div_exp_atTop.comp (tendsto_id.const_mul_atTop hF)
      refine h2.congr fun u => ?_
      simp only [hφdef, eval_comp, eval_mul, eval_C, eval_X]
      rw [inv_mul_cancel_left₀ hF.ne', Real.exp_neg, div_eq_mul_inv]
    refine layer_tail hH hd hcont (hzero N le_rfl) htailint hlim hp.tail fun u hu => ?_
    have := hsign N le_rfl u hu (fun h => absurd h (lt_irrefl _))
    simpa using this

/-- `(D + c N) ... (D + c 1) Y' ≤ 0`. -/
lemma tker_factors_nonpos (hH : BoundedWeight H B) {c : ℕ → ℝ} {N : ℕ} (hp : Pattern H c N)
    {F : ℝ} (hF : 0 < F) :
    tker H ((∏ k ∈ Finset.range N, (C (c (k + 1)) - X)) * X) F ≤ 0 := by
  have e : (∏ k ∈ Finset.range N, (C (c (k + 1)) - X)) * X
      = -(X * ∏ k ∈ Finset.range N, (X - C (c (k + 1)))) := by
    have : ∀ k ∈ Finset.range N, (C (c (k + 1)) - X : ℝ[X]) = -(X - C (c (k + 1))) :=
      fun k _ => (neg_sub _ _).symm
    rw [Finset.prod_congr rfl this, Finset.prod_neg, Finset.card_range, hp.odd.neg_one_pow]
    ring
  rw [e, tker_neg]
  have := tker_nonneg_of_pattern hH hp hF
  linarith

lemma not_alternates_of_pattern (hH : BoundedWeight H B) {c : ℕ → ℝ} {N : ℕ}
    (hp : Pattern H c N) : ¬ Alternates (tker H X) (N + 1) := by
  have key := not_alternates_of_factors hH ((List.range N).map fun k => c (k + 1)) X
  rw [List.length_map, List.length_range] at key
  apply key
  have e : (((List.range N).map fun k => c (k + 1)).map fun d => C d - X).prod
      = ∏ k ∈ Finset.range N, (C (c (k + 1)) - X) := by
    rw [List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  rw [e]
  rintro ⟨x, _, hpos, halt⟩
  have h0 := halt 0
  have h1 := tker_factors_nonpos hH hp (hpos (Fin.castSucc 0))
  have h2 := tker_factors_nonpos hH hp (hpos (Fin.succ 0))
  exact absurd h0 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h1 h2))

/-! ### Analyticity, limits and the consequences for `Y(F) = F ∫ e^{-Fu} H` -/

/-- `Y` on the Laplace side. -/
noncomputable def lapY (H : ℝ → ℝ) (F : ℝ) : ℝ := F * kern H 1 F

lemma tker_X (F : ℝ) : tker H X F = kern H 1 F - F * kern H X F := by
  unfold tker; rw [derivative_X]

lemma hasDerivAt_lapY (hH : BoundedWeight H B) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (lapY H) (tker H X F) F := by
  refine ((hasDerivAt_id F).mul (hasDerivAt_kern hH 1 hF)).congr_deriv ?_
  rw [tker_X, mul_one, id_eq]; ring

lemma kern_one_eq_mgf (hH : BoundedWeight H B) (F : ℝ) :
    kern H 1 F = ProbabilityTheory.mgf (fun u => -u)
      ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (H u)) F := by
  unfold kern ProbabilityTheory.mgf
  rw [integral_withDensity_eq_integral_toReal_smul₀ hH.meas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext u
  rw [ENNReal.toReal_ofReal (hH.nonneg u), eval_one, one_mul, smul_eq_mul, mul_neg, mul_comm]

lemma analyticOnNhd_kern_one (hH : BoundedWeight H B) : AnalyticOnNhd ℝ (kern H 1) (Ioi 0) := by
  intro F hF
  have hsub : Ioi (0:ℝ) ⊆ ProbabilityTheory.integrableExpSet (fun u => -u)
      ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (H u)) := by
    intro G hG
    change Integrable (fun u => Real.exp (G * -u))
      ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (H u))
    rw [integrable_withDensity_iff_integrable_smul' hH.meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (integrableOn_kern hH 1 hG).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (hH.nonneg u), eval_one, one_mul, smul_eq_mul, mul_neg]
    ring
  have hint : F ∈ interior (ProbabilityTheory.integrableExpSet (fun u => -u)
      ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (H u))) :=
    interior_maximal hsub isOpen_Ioi hF
  have e : kern H 1 = ProbabilityTheory.mgf (fun u => -u)
      ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (H u)) :=
    funext (kern_one_eq_mgf hH)
  rw [e]
  exact ProbabilityTheory.analyticAt_mgf hint

lemma analyticOnNhd_tker_X (hH : BoundedWeight H B) : AnalyticOnNhd ℝ (tker H X) (Ioi 0) := by
  have h1 := analyticOnNhd_kern_one hH
  have h2 : AnalyticOnNhd ℝ (fun F => -deriv (kern H 1) F) (Ioi 0) := h1.deriv.neg
  have h3 : AnalyticOnNhd ℝ (fun F => kern H 1 F - F * (-deriv (kern H 1) F)) (Ioi 0) :=
    h1.sub (analyticOnNhd_id.mul h2)
  refine h3.congr isOpen_Ioi fun F hF => ?_
  have := (hasDerivAt_kern hH 1 hF).deriv
  rw [mul_one] at this
  simp only [tker_X, this, neg_neg]

/-- If `Y'` is constant on a nonempty open interval then it is constant on `(0, ∞)`. -/
lemma tker_X_const (hH : BoundedWeight H B) {a b v : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ F ∈ Ioo a b, tker H X F = v) : ∀ F, 0 < F → tker H X F = v := by
  have hz : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hz0 : (a + b) / 2 ∈ Ioi (0:ℝ) := lt_trans ha hz.1
  have hev : tker H X =ᶠ[𝓝 ((a + b) / 2)] fun _ => v := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with F hF using h F hF
  intro F hF
  exact (analyticOnNhd_tker_X hH).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioi hz0 hev hF

lemma tendsto_tker_X_zero (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0)) :
    Tendsto (tker H X) (𝓝[>] 0) (𝓝 (∫ u in Ioi (0:ℝ), H u)) := by
  have e : ∀ F, 0 < F → tker H X F
      = ∫ u in Ioi (0:ℝ), (1 - F * u) * Real.exp (-(F * u)) * H u := by
    intro F hF
    have h1 : tker H X F = kern H (1 - C F * X) F := by
      rw [kern_sub hH _ _ hF, kern_C_mul, tker_X]
    rw [h1]
    unfold kern
    congr 1; funext u; simp
  have h2 : Tendsto (fun F => ∫ u in Ioi (0:ℝ), (1 - F * u) * Real.exp (-(F * u)) * H u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0:ℝ), H u)) := by
    refine tendsto_integral_filter_of_dominated_convergence H ?_ ?_ hi ?_
    · filter_upwards with F
      exact (((measurable_const.sub (measurable_const.mul measurable_id)).mul
        (measurable_const.mul measurable_id).neg.exp).mul hH.meas).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with F hF
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hx : 0 ≤ F * u := mul_nonneg (le_of_lt hF) (le_of_lt hu)
      have hb : ‖(1 - F * u) * Real.exp (-(F * u))‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
          ← div_eq_mul_inv, div_le_one (Real.exp_pos _), abs_le]
        have := Real.add_one_le_exp (F * u)
        constructor <;> linarith
      rw [norm_mul, Real.norm_of_nonneg (hH.nonneg u)]
      exact mul_le_of_le_one_left (hH.nonneg u) hb
    · filter_upwards with u
      have hc : Continuous fun F : ℝ => (1 - F * u) * Real.exp (-(F * u)) * H u :=
        ((continuous_const.sub (continuous_id.mul continuous_const)).mul
          (continuous_id.mul continuous_const).neg.rexp).mul continuous_const
      have := hc.tendsto 0
      simp only [zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F hF using (e F hF).symm

lemma integral_exp_neg_mul {F a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioo a b, F * Real.exp (-(F * u)) = Real.exp (-(F * a)) - Real.exp (-(F * b)) := by
  have hd : ∀ u, HasDerivAt (fun u => -Real.exp (-(F * u))) (F * Real.exp (-(F * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(F * u)) (-F) u :=
      (((hasDerivAt_id u).const_mul F).neg).congr_deriv (by ring)
    exact (h1.exp.neg).congr_deriv (by ring)
  rw [integral_Ioo_deriv hd (by fun_prop) hab]; ring

lemma abs_tker_X_le (hH : BoundedWeight H B) {F : ℝ} (hF : 0 < F) :
    |tker H X F| ≤ B * (2 / F) := by
  set Φ : ℝ → ℝ := fun u => -((u + 2 / F) * Real.exp (-(F * u))) with hΦ
  have hd : ∀ u, HasDerivAt Φ ((1 + F * u) * Real.exp (-(F * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(F * u)) (-F) u :=
      (((hasDerivAt_id u).const_mul F).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => u + 2 / F) 1 u := (hasDerivAt_id u).add_const _
    refine ((h2.mul h1.exp).neg).congr_deriv ?_
    have : 2 / F * F = 2 := div_mul_cancel₀ _ hF.ne'
    linear_combination (Real.exp (-(F * u))) * this
  have hint : IntegrableOn (fun u => (1 + F * u) * Real.exp (-(F * u))) (Ioi 0) := by
    refine (integrableOn_poly_exp (1 + C F * X) hF).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have h0 := ((X + C (2 / F)).comp (C F⁻¹ * X)).tendsto_div_exp_atTop.comp
      (tendsto_id.const_mul_atTop hF)
    have h1 := h0.neg
    rw [neg_zero] at h1
    refine h1.congr fun u => ?_
    simp only [hΦ, Function.comp_apply, id_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    rw [inv_mul_cancel_left₀ hF.ne', Real.exp_neg, div_eq_mul_inv]
  have htot : ∫ u in Ioi (0:ℝ), (1 + F * u) * Real.exp (-(F * u)) = 2 / F := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hint hlim]
    simp [hΦ]
  have h1 : tker H X F = kern H (1 - C F * X) F := by
    rw [kern_sub hH _ _ hF, kern_C_mul, tker_X]
  rw [h1, ← htot, ← integral_const_mul, ← Real.norm_eq_abs]
  unfold kern
  refine norm_integral_le_of_norm_le (Integrable.const_mul hint B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hx : 0 ≤ F * u := mul_nonneg hF.le (le_of_lt hu)
  have hb : |1 - F * u| ≤ 1 + F * u := by rw [abs_le]; constructor <;> linarith
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (hH.nonneg u), mul_comm B]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (hH.le u) (hH.nonneg u)
    (mul_nonneg (by linarith) (Real.exp_pos _).le)

lemma tendsto_tker_X_atTop (hH : BoundedWeight H B) : Tendsto (tker H X) atTop (𝓝 0) := by
  have h : Tendsto (fun F : ℝ => B * (2 / F)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using this.const_mul B
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with F hF
  rw [Real.norm_eq_abs]; exact abs_tker_X_le hH hF

/-! ### The unimodal case -/

/-- `H` nondecreasing on `(0, m)` and nonincreasing on `(m, ∞)`. -/
structure Peak (H : ℝ → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  up : MonotoneOn H (Ioo 0 m)
  down : AntitoneOn H (Ioi m)

lemma Peak.pattern {m : ℝ} (h : Peak H m) :
    Pattern H (fun k => if k = 0 then 0 else m) 1 where
  odd := odd_one
  mono := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, h.nonneg]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  zero := rfl
  up k hk _ := by
    obtain rfl : k = 0 := by omega
    simpa using h.up
  down k hk ho := by
    obtain rfl : k = 0 := by omega
    exact absurd ho (by decide)
  tail := by simpa using h.down

/-- The second derivative on the Laplace side. -/
noncomputable def lapD2 (H : ℝ → ℝ) (F : ℝ) : ℝ := tker H ((C 0 - X) * X) F

lemma hasDerivAt_tker_X (hH : BoundedWeight H B) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (tker H X) (lapD2 H F) F := by
  refine (hasDerivAt_tker hH X 0 hF).congr_deriv ?_
  rw [zero_mul, sub_zero]; rfl

lemma lap_ineq (hH : BoundedWeight H B) {m : ℝ} (h : Peak H m) {F : ℝ} (hF : 0 < F) :
    lapD2 H F + m * tker H X F ≤ 0 := by
  have h1 := tker_factors_nonpos hH h.pattern hF
  simp only [Finset.range_one, Finset.prod_singleton, zero_add, one_ne_zero, ite_false] at h1
  have h2 := (hasDerivAt_tker hH X m hF).unique (hasDerivAt_tker_X hH hF)
  linarith

lemma antitoneOn_exp_mul (hH : BoundedWeight H B) {m : ℝ} (h : Peak H m) :
    AntitoneOn (fun F => Real.exp (m * F) * tker H X F) (Ioi 0) := by
  have hd : ∀ F, 0 < F → HasDerivAt (fun F => Real.exp (m * F) * tker H X F)
      (Real.exp (m * F) * (lapD2 H F + m * tker H X F)) F := by
    intro F hF
    have h1 : HasDerivAt (fun F : ℝ => m * F) m F := by
      simpa using (hasDerivAt_id F).const_mul m
    exact (h1.exp.mul (hasDerivAt_tker_X hH hF)).congr_deriv (by ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun F hF => (hd F hF).continuousAt.continuousWithinAt)
    (f' := fun F => Real.exp (m * F) * (lapD2 H F + m * tker H X F))
    (fun F hF => ?_) fun F hF => ?_
  · rw [interior_Ioi] at hF; exact (hd F hF).hasDerivWithinAt
  · rw [interior_Ioi] at hF
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (lap_ineq hH h hF)

lemma sign_once (hH : BoundedWeight H B) {m : ℝ} (h : Peak H m) {F₁ F₂ : ℝ} (h1 : 0 < F₁)
    (h12 : F₁ ≤ F₂) :
    (tker H X F₁ ≤ 0 → tker H X F₂ ≤ 0) ∧ (tker H X F₁ < 0 → tker H X F₂ < 0) := by
  have key := antitoneOn_exp_mul hH h (mem_Ioi.mpr h1) (mem_Ioi.mpr (lt_of_lt_of_le h1 h12)) h12
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have := le_trans key (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn)
    exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  · have := lt_of_le_of_lt key (mul_neg_of_pos_of_neg (Real.exp_pos _) hn)
    exact neg_of_mul_neg_right this (Real.exp_pos _).le

/-- Existence, uniqueness and the bound for the point where `Y' = x * Y'(0+)`. -/
lemma lap_Fx (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0))
    (hP : 0 < ∫ u in Ioi (0:ℝ), H u) {m : ℝ} (h : Peak H m) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∃! F, 0 < F ∧ tker H X F = x * ∫ u in Ioi (0:ℝ), H u) ∧
      ∀ F, 0 < F → tker H X F = x * (∫ u in Ioi (0:ℝ), H u) → m * F ≤ Real.log (1 / x) := by
  set P := ∫ u in Ioi (0:ℝ), H u with hPdef
  have hxP : 0 < x * P := mul_pos hx0 hP
  have hxP1 : x * P < P := mul_lt_of_lt_one_left hP hx1
  have h0 := tendsto_tker_X_zero hH hi
  have bound : ∀ F, 0 < F → tker H X F = x * P → m * F ≤ Real.log (1 / x) := by
    intro F hF heq
    have h1 : Real.exp (m * F) * (x * P) ≤ P := by
      have hlim : Tendsto (fun G => Real.exp (m * G) * tker H X G) (𝓝[>] 0) (𝓝 P) := by
        have hc : Continuous fun G => Real.exp (m * G) := by fun_prop
        have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        simp only [mul_zero, Real.exp_zero] at he
        have := he.mul h0
        rwa [one_mul] at this
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hF] with G hG
      have := antitoneOn_exp_mul hH h (mem_Ioi.mpr hG.1) (mem_Ioi.mpr hF) hG.2.le
      simpa only [heq] using this
    have h2 : Real.exp (m * F) ≤ 1 / x := by
      rw [le_div_iff₀ hx0]
      have : Real.exp (m * F) * x * P ≤ 1 * P := by rw [one_mul, mul_assoc]; exact h1
      exact le_of_mul_le_mul_right this hP
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h2
  refine ⟨?_, bound⟩
  have ex : ∃ F, 0 < F ∧ tker H X F = x * P := by
    have e1 : ∀ᶠ F in atTop, tker H X F < x * P :=
      (tendsto_tker_X_atTop hH).eventually_lt_const hxP
    obtain ⟨b, hb, hb0⟩ := (e1.and (eventually_gt_atTop 0)).exists
    have e2 : ∀ᶠ F in 𝓝[>] (0:ℝ), x * P < tker H X F := h0.eventually_const_lt hxP1
    obtain ⟨a, ha, haI⟩ := (e2.and (Ioo_mem_nhdsGT hb0)).exists
    have hcont : ContinuousOn (tker H X) (Icc a b) := fun F hF =>
      (hasDerivAt_tker_X hH (lt_of_lt_of_le haI.1 hF.1)).continuousAt.continuousWithinAt
    obtain ⟨F, hF, hFe⟩ := intermediate_value_Icc' haI.2.le hcont ⟨hb.le, ha.le⟩
    exact ⟨F, lt_of_lt_of_le haI.1 hF.1, hFe⟩
  have uniq : ∀ F₁ F₂, 0 < F₁ → F₁ < F₂ → tker H X F₁ = x * P → tker H X F₂ = x * P → False := by
    intro F₁ F₂ h1 h12 e1 e2
    have h2 : 0 < F₂ := h1.trans h12
    have key := antitoneOn_exp_mul hH h (mem_Ioi.mpr h1) (mem_Ioi.mpr h2) h12.le
    simp only [e1, e2] at key
    have k2 := Real.exp_le_exp.mp (le_of_mul_le_mul_right key hxP)
    have hm0 : m = 0 := by
      refine le_antisymm ?_ h.nonneg
      by_contra hc
      push Not at hc
      exact absurd k2 (not_le.mpr (mul_lt_mul_of_pos_left h12 hc))
    have hanti := antitoneOn_exp_mul hH h
    simp only [hm0, zero_mul, Real.exp_zero, one_mul] at hanti
    have hconst : ∀ F ∈ Ioo F₁ F₂, tker H X F = x * P := by
      intro F hF
      have hF0 : 0 < F := h1.trans hF.1
      refine le_antisymm ?_ ?_
      · rw [← e1]; exact hanti (mem_Ioi.mpr h1) (mem_Ioi.mpr hF0) hF.1.le
      · rw [← e2]; exact hanti (mem_Ioi.mpr hF0) (mem_Ioi.mpr h2) hF.2.le
    have hall := tker_X_const hH h1 h12 hconst
    have : Tendsto (tker H X) (𝓝[>] 0) (𝓝 (x * P)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with F hF using (hall F hF).symm
    have := tendsto_nhds_unique h0 this
    linarith
  obtain ⟨F, hF⟩ := ex
  refine ⟨F, hF, fun G hG => ?_⟩
  rcases lt_trichotomy G F with hlt | heq | hgt
  · exact (uniq G F hG.1 hlt hG.2 hF.2).elim
  · exact heq
  · exact (uniq F G hF.1 hgt hF.2 hG.2).elim

/-! ### The maximiser -/

/-- `H` agrees almost everywhere on `J` with a function that is nonincreasing on `J`. -/
def AEAntitone (H : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ k : ℝ → ℝ, AntitoneOn k J ∧ H =ᵐ[volume.restrict J] k

lemma no_max_of_aeAntitone (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0))
    (hP : 0 < ∫ u in Ioi (0:ℝ), H u) (ha : AEAntitone H (Ioi 0)) :
    ∀ F, 0 < F → 0 < tker H X F := by
  obtain ⟨k, hk, hke⟩ := ha
  have hB : 0 ≤ B := le_trans (hH.nonneg 0) (hH.le 0)
  set k' : ℝ → ℝ := fun u => if 0 < u then max 0 (min B (k u)) else B with hk'def
  have hk' : Antitone k' := by
    intro u v huv
    by_cases hv : 0 < v
    · by_cases hu : 0 < u
      · simp only [hk'def, ite_eq_left hu, ite_eq_left hv]
        exact max_le_max le_rfl (min_le_min le_rfl (hk hu hv huv))
      · simp only [hk'def, ite_eq_right hu, ite_eq_left hv]
        exact max_le hB (min_le_left _ _)
    · have hu : ¬ 0 < u := fun hu => hv (lt_of_lt_of_le hu huv)
      simp [hk'def, hu, hv]
  have hw : BoundedWeight k' B := by
    refine ⟨hk'.measurable, fun u => ?_, fun u => ?_⟩ <;> simp only [hk'def] <;> split_ifs
    · exact le_max_left _ _
    · exact hB
    · exact max_le hB (min_le_left _ _)
    · exact le_rfl
  have hae : H =ᵐ[volume.restrict (Ioi 0)] k' := by
    filter_upwards [hke, ae_restrict_mem measurableSet_Ioi] with u hu hu0
    have hu0' : 0 < u := hu0
    simp only [hk'def, ite_eq_left hu0', ← hu, min_eq_right (hH.le u), max_eq_right (hH.nonneg u)]
  have hkern : ∀ p F, kern H p F = kern k' p F := by
    intro p F
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    rw [hu]
  have htk : tker H X = tker k' X := by
    funext F; simp only [tker, hkern]
  have hi' : IntegrableOn k' (Ioi 0) := hi.congr_fun_ae hae
  have hP' : 0 < ∫ u in Ioi (0:ℝ), k' u := by rwa [← integral_congr_ae hae]
  have hpk : Peak k' 0 := ⟨le_rfl, by rw [Ioo_self]; exact fun a ha => ha.elim, hk'.antitoneOn _⟩
  have hanti := antitoneOn_exp_mul hw hpk
  simp only [zero_mul, Real.exp_zero, one_mul] at hanti
  have hnn : ∀ F, 0 < F → 0 ≤ tker k' X F := by
    intro F hF
    refine le_of_tendsto (tendsto_tker_X_atTop hw) ?_
    filter_upwards [eventually_ge_atTop F] with G hG
    exact hanti (mem_Ioi.mpr hF) (mem_Ioi.mpr (lt_of_lt_of_le hF hG)) hG
  intro F hF
  rw [htk]
  refine lt_of_le_of_ne (hnn F hF) fun h0 => ?_
  have hz : ∀ G ∈ Ioo F (F + 1), tker k' X G = 0 := by
    intro G hG
    have hG0 : 0 < G := hF.trans hG.1
    refine le_antisymm ?_ (hnn G hG0)
    rw [h0]; exact hanti (mem_Ioi.mpr hF) (mem_Ioi.mpr hG0) hG.1.le
  have hall := tker_X_const hw hF (by linarith) hz
  have : Tendsto (tker k' X) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with G hG using (hall G hG).symm
  have := tendsto_nhds_unique (tendsto_tker_X_zero hw hi') this
  linarith

lemma lapY_eq_integral (F : ℝ) :
    lapY H F = ∫ u in Ioi (0:ℝ), F * Real.exp (-(F * u)) * H u := by
  unfold lapY kern
  rw [← integral_const_mul]
  congr 1; funext u; rw [eval_one]; ring

lemma integrableOn_lapY (hH : BoundedWeight H B) {F : ℝ} (hF : 0 < F) :
    IntegrableOn (fun u => F * Real.exp (-(F * u)) * H u) (Ioi 0) := by
  refine (integrableOn_kern hH (C F) hF).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp

lemma integral_exp_Ioi {F a : ℝ} (hF : 0 < F) :
    ∫ u in Ioi a, F * Real.exp (-(F * u)) = Real.exp (-(F * a)) := by
  have e : ∀ u, F * Real.exp (-(F * u)) = F * Real.exp (-F * u) := fun u => by rw [neg_mul]
  simp only [e]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -F < 0)]
  field_simp

lemma integrableOn_exp_Ioi {F a : ℝ} (hF : 0 < F) :
    IntegrableOn (fun u => F * Real.exp (-(F * u))) (Ioi a) := by
  have := (exp_neg_integrableOn_Ioi a hF).const_mul F
  simp only [neg_mul] at this
  exact this

lemma lapY_lower (hH : BoundedWeight H B) {c v δ₀ δ₁ F : ℝ} (hF : 0 < F) (hc : 0 < c)
    (hcv : c ≤ v) (h0 : ∀ u ∈ Ioo 0 c, δ₀ ≤ H u) (h1 : ∀ u ∈ Ioo c v, δ₁ ≤ H u) :
    δ₀ * (1 - Real.exp (-(F * c))) + δ₁ * (Real.exp (-(F * c)) - Real.exp (-(F * v)))
      ≤ lapY H F := by
  have hint := integrableOn_lapY hH hF
  have piece : ∀ a b δ : ℝ, 0 ≤ a → a ≤ b → (∀ u ∈ Ioo a b, δ ≤ H u) →
      δ * (Real.exp (-(F * a)) - Real.exp (-(F * b)))
        ≤ ∫ u in Ioo a b, F * Real.exp (-(F * u)) * H u := by
    intro a b δ ha hab hδ
    rw [← integral_exp_neg_mul hab, ← integral_const_mul]
    have hs : Ioo a b ⊆ Ioi 0 := fun u hu => lt_of_le_of_lt ha hu.1
    refine setIntegral_mono_on ?_ (hint.mono_set hs) measurableSet_Ioo fun u hu => ?_
    · have hc' : Continuous fun u => δ * (F * Real.exp (-(F * u))) := by fun_prop
      exact hc'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hδ u hu) (mul_nonneg hF.le (Real.exp_pos _).le)
  have p0 := piece 0 c δ₀ le_rfl hc.le h0
  have p1 := piece c v δ₁ hc.le hcv h1
  rw [mul_zero, neg_zero, Real.exp_zero] at p0
  have hs : Ioo 0 c ∪ Ioo c v ⊆ Ioi 0 := by
    rintro u (hu | hu)
    · exact hu.1
    · exact hc.trans hu.1
  have hd : Disjoint (Ioo 0 c) (Ioo c v) :=
    disjoint_left.mpr fun u hu hu' => lt_asymm hu.2 hu'.1
  have hmono : ∫ u in Ioo 0 c ∪ Ioo c v, F * Real.exp (-(F * u)) * H u
      ≤ ∫ u in Ioi 0, F * Real.exp (-(F * u)) * H u := by
    refine setIntegral_mono_set hint ?_ hs.eventuallyLE
    filter_upwards with u
    exact mul_nonneg (mul_nonneg hF.le (Real.exp_pos _).le) (hH.nonneg u)
  rw [setIntegral_union hd measurableSet_Ioo (hint.mono_set (subset_union_left.trans hs))
    (hint.mono_set (subset_union_right.trans hs))] at hmono
  rw [lapY_eq_integral]
  linarith

lemma lapY_upper (hH : BoundedWeight H B) {v δ F : ℝ} (hF : 0 < F) (hv : 0 ≤ v)
    (h : ∀ u ∈ Ioo 0 v, H u ≤ δ) (hδ : 0 ≤ δ) :
    lapY H F ≤ δ + B * Real.exp (-(F * v)) := by
  have hint := integrableOn_lapY hH hF
  have hs : Ioi v ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hv
  rw [lapY_eq_integral, ← Ioc_union_Ioi_eq_Ioi hv, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set hs),
    integral_Ioc_eq_integral_Ioo]
  have hc : Continuous fun u => F * Real.exp (-(F * u)) := by fun_prop
  have p1 : ∫ u in Ioo 0 v, F * Real.exp (-(F * u)) * H u
      ≤ δ * (1 - Real.exp (-(F * v))) := by
    have e := integral_exp_neg_mul (F := F) hv
    rw [mul_zero, neg_zero, Real.exp_zero] at e
    rw [← e, ← integral_const_mul]
    refine setIntegral_mono_on (hint.mono_set Ioo_subset_Ioi_self)
      ((hc.const_mul δ).integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      fun u hu => ?_
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (h u hu) (mul_nonneg hF.le (Real.exp_pos _).le)
  have p2 : ∫ u in Ioi v, F * Real.exp (-(F * u)) * H u ≤ B * Real.exp (-(F * v)) := by
    rw [← integral_exp_Ioi (a := v) hF, ← integral_const_mul]
    refine setIntegral_mono_on (hint.mono_set hs) ((integrableOn_exp_Ioi hF).const_mul B)
      measurableSet_Ioi fun u _ => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hH.le u) (mul_nonneg hF.le (Real.exp_pos _).le)
  have : δ * (1 - Real.exp (-(F * v))) ≤ δ :=
    mul_le_of_le_one_right hδ (by linarith [Real.exp_pos (-(F * v))])
  linarith

lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun F => Real.exp (-(F * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)

lemma exists_neg_of_not_aeAntitone (hH : BoundedWeight H B) {m : ℝ} (h : Peak H m)
    (hna : ¬ AEAntitone H (Ioi 0)) : ∃ F, 0 < F ∧ tker H X F < 0 := by
  by_contra hcon
  push Not at hcon
  have hm : 0 < m := by
    refine lt_of_le_of_ne h.nonneg fun h0 => hna ⟨H, ?_, Filter.EventuallyEq.rfl⟩
    rw [h0]; exact h.down
  have hmono : MonotoneOn (lapY H) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun F hF => (hasDerivAt_lapY hH hF).continuousAt.continuousWithinAt)
      (f' := tker H X) (fun F hF => ?_) fun F hF => ?_
    · rw [interior_Ioi] at hF; exact (hasDerivAt_lapY hH hF).hasDerivWithinAt
    · rw [interior_Ioi] at hF; exact hcon F hF
  set H₀ := sInf (H '' Ioo 0 m) with hH₀
  have hne : (H '' Ioo 0 m).Nonempty := (nonempty_Ioo.mpr hm).image H
  have hbdd : BddBelow (H '' Ioo 0 m) := ⟨0, by rintro y ⟨u, _, rfl⟩; exact hH.nonneg u⟩
  have hlow : ∀ u ∈ Ioo 0 m, H₀ ≤ H u := fun u hu => csInf_le hbdd (mem_image_of_mem H hu)
  have hH₀0 : 0 ≤ H₀ := le_csInf hne (by rintro y ⟨u, _, rfl⟩; exact hH.nonneg u)
  have upper : ∀ G, 0 < G → lapY H G ≤ H₀ := by
    intro G hG
    refine le_csInf hne ?_
    rintro y ⟨v, hv, rfl⟩
    have hlim : Tendsto (fun F => H v + B * Real.exp (-(F * v))) atTop (𝓝 (H v)) := by
      simpa using ((tendsto_exp_neg_mul hv.1).const_mul B).const_add (H v)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop G] with F hF
    have hF0 : 0 < F := lt_of_lt_of_le hG hF
    refine le_trans (hmono (mem_Ioi.mpr hG) (mem_Ioi.mpr hF0) hF) ?_
    exact lapY_upper hH hF0 hv.1.le
      (fun u hu => h.up ⟨hu.1, hu.2.trans hv.2⟩ hv hu.2.le) (hH.nonneg v)
  have lower : ∀ c v δ : ℝ, 0 < c → c < v → H₀ < δ → (∀ u ∈ Ioo 0 c, H₀ ≤ H u) →
      (∀ u ∈ Ioo c v, δ ≤ H u) → False := by
    intro c v δ hc hcv hδ h0 h1
    have hδ0 : 0 < δ := lt_of_le_of_lt hH₀0 hδ
    have hlim : Tendsto (fun F => δ - H₀ - δ * Real.exp (-(F * (v - c)))) atTop (𝓝 (δ - H₀)) := by
      simpa using ((tendsto_exp_neg_mul (sub_pos.mpr hcv)).const_mul δ).const_sub (δ - H₀)
    obtain ⟨F, hF, hF0⟩ := ((hlim.eventually_const_lt (sub_pos.mpr hδ)).and
      (eventually_gt_atTop 0)).exists
    have h2 := lapY_lower hH hF0 hc hcv.le h0 h1
    have h3 := upper F hF0
    have e : Real.exp (-(F * v)) = Real.exp (-(F * c)) * Real.exp (-(F * (v - c))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 := mul_pos (Real.exp_pos (-(F * c))) hF
    have e2 : H₀ * (1 - Real.exp (-(F * c)))
        + δ * (Real.exp (-(F * c)) - Real.exp (-(F * v)))
        = H₀ + Real.exp (-(F * c)) * (δ - H₀ - δ * Real.exp (-(F * (v - c)))) := by
      rw [e]; ring
    linarith
  have c1 : ∀ c ∈ Ioo 0 m, H c ≤ H₀ := by
    intro c hc
    by_contra hlt
    push Not at hlt
    exact lower c m (H c) hc.1 hc.2 hlt (fun u hu => hlow u ⟨hu.1, hu.2.trans hc.2⟩)
      fun u hu => h.up hc ⟨hc.1.trans hu.1, hu.2⟩ hu.1.le
  have c2 : ∀ v, m < v → H v ≤ H₀ := by
    intro v hv
    by_contra hlt
    push Not at hlt
    exact lower m v (H v) hm hv hlt hlow fun u hu => h.down hu.1 hv hu.2.le
  refine hna ⟨fun u => if u ≤ m then H₀ else H u, ?_, ?_⟩
  · intro u _ v _ huv
    by_cases hv : v ≤ m
    · simp [hv, huv.trans hv]
    · push Not at hv
      by_cases hu : u ≤ m
      · simp only [ite_eq_left hu, ite_eq_right (not_le.mpr hv)]; exact c2 v hv
      · push Not at hu
        simp only [ite_eq_right (not_le.mpr hu), ite_eq_right (not_le.mpr hv)]
        exact h.down hu hv huv
  · have hne_m : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), u ≠ m :=
      ae_restrict_of_ae (Measure.ae_ne volume m)
    filter_upwards [hne_m, ae_restrict_mem measurableSet_Ioi] with u hu hu0
    by_cases hum : u ≤ m
    · have hum' : u ∈ Ioo 0 m := ⟨hu0, lt_of_le_of_ne hum hu⟩
      rw [ite_eq_left hum]
      exact le_antisymm (c1 u hum') (hlow u hum')
    · rw [ite_eq_right hum]

lemma local_max_signs (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0))
    (hP : 0 < ∫ u in Ioi (0:ℝ), H u) {G : ℝ} (hG : 0 < G) (hmax : IsLocalMax (lapY H) G)
    {δ : ℝ} (hδ : 0 < δ) (hδG : δ < G) :
    (∃ a ∈ Ioo (G - δ) G, 0 < tker H X a) ∧ ∃ b ∈ Ioo G (G + δ), tker H X b < 0 := by
  have nz : ∀ a b : ℝ, 0 < a → a < b → (∀ F ∈ Ioo a b, tker H X F = 0) → False := by
    intro a b ha hab hz
    have hall := tker_X_const hH ha hab hz
    have : Tendsto (tker H X) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with F hF using (hall F hF).symm
    have := tendsto_nhds_unique (tendsto_tker_X_zero hH hi) this
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  set η := min δ (ε / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηε : η < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpos : ∀ F ∈ Icc (G - η) (G + η), 0 < F := fun F hF => by linarith [hF.1]
  have hcont : ∀ s ⊆ Icc (G - η) (G + η), ContinuousOn (lapY H) s := fun s hs F hF =>
    (hasDerivAt_lapY hH (hpos F (hs hF))).continuousAt.continuousWithinAt
  have hle : ∀ F ∈ Icc (G - η) (G + η), lapY H F ≤ lapY H G := by
    intro F hF
    refine hball ?_
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hF.1], by linarith [hF.2]⟩) hηε
  have s1 : Icc (G - η) G ⊆ Icc (G - η) (G + η) := Icc_subset_Icc le_rfl (by linarith)
  have s2 : Icc G (G + η) ⊆ Icc (G - η) (G + η) := Icc_subset_Icc (by linarith) le_rfl
  constructor
  · by_contra hcon
    push Not at hcon
    have hanti : AntitoneOn (lapY H) (Icc (G - η) G) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont _ s1)
        (f' := tker H X) (fun F hF => ?_) fun F hF => ?_
      · rw [interior_Icc] at hF
        exact (hasDerivAt_lapY hH (hpos F (s1 (Ioo_subset_Icc_self hF)))).hasDerivWithinAt
      · rw [interior_Icc] at hF
        exact hcon F ⟨lt_of_le_of_lt (by linarith) hF.1, hF.2⟩
    have hconst : ∀ F ∈ Ioo (G - η) G, lapY H F = lapY H G := fun F hF =>
      le_antisymm (hle F (s1 (Ioo_subset_Icc_self hF)))
        (hanti (Ioo_subset_Icc_self hF) (right_mem_Icc.mpr (by linarith)) hF.2.le)
    refine nz (G - η) G (hpos _ (left_mem_Icc.mpr (by linarith))) (by linarith) fun F hF => ?_
    have hF0 : 0 < F := hpos F (s1 (Ioo_subset_Icc_self hF))
    have hev : lapY H =ᶠ[𝓝 F] fun _ => lapY H G := by
      filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx using hconst x hx
    exact (hasDerivAt_lapY hH hF0).unique ((hasDerivAt_const F _).congr_of_eventuallyEq hev)
  · by_contra hcon
    push Not at hcon
    have hmon : MonotoneOn (lapY H) (Icc G (G + η)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont _ s2)
        (f' := tker H X) (fun F hF => ?_) fun F hF => ?_
      · rw [interior_Icc] at hF
        exact (hasDerivAt_lapY hH (hpos F (s2 (Ioo_subset_Icc_self hF)))).hasDerivWithinAt
      · rw [interior_Icc] at hF
        exact hcon F ⟨hF.1, lt_of_lt_of_le hF.2 (by linarith)⟩
    have hconst : ∀ F ∈ Ioo G (G + η), lapY H F = lapY H G := fun F hF =>
      le_antisymm (hle F (s2 (Ioo_subset_Icc_self hF)))
        (hmon (left_mem_Icc.mpr (by linarith)) (Ioo_subset_Icc_self hF) hF.1.le)
    refine nz G (G + η) hG (by linarith) fun F hF => ?_
    have hF0 : 0 < F := hpos F (s2 (Ioo_subset_Icc_self hF))
    have hev : lapY H =ᶠ[𝓝 F] fun _ => lapY H G := by
      filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx using hconst x hx
    exact (hasDerivAt_lapY hH hF0).unique ((hasDerivAt_const F _).congr_of_eventuallyEq hev)

/-- Maximisers of `Y` on `(0, ∞)`. -/
lemma lap_max (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0))
    (hP : 0 < ∫ u in Ioi (0:ℝ), H u) {m : ℝ} (h : Peak H m) :
    ((∃ F, 0 < F ∧ IsMaxOn (lapY H) (Ioi 0) F) ↔ ¬ AEAntitone H (Ioi 0)) ∧
      ∀ F₁ F₂, 0 < F₁ → 0 < F₂ → IsMaxOn (lapY H) (Ioi 0) F₁ → IsMaxOn (lapY H) (Ioi 0) F₂ →
        F₁ = F₂ := by
  have crit : ∀ F, 0 < F → IsMaxOn (lapY H) (Ioi 0) F → tker H X F = 0 := by
    intro F hF hm
    exact (hm.isLocalMax (Ioi_mem_nhds hF)).hasDerivAt_eq_zero (hasDerivAt_lapY hH hF)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨F, hF, hm⟩ ha
    exact (no_max_of_aeAntitone hH hi hP ha F hF).ne' (crit F hF hm)
  · intro hna
    obtain ⟨G, hG, hGneg⟩ := exists_neg_of_not_aeAntitone hH h hna
    have e2 : ∀ᶠ F in 𝓝[>] (0:ℝ), 0 < tker H X F :=
      (tendsto_tker_X_zero hH hi).eventually_const_lt hP
    obtain ⟨a, ha, haI⟩ := (e2.and (Ioo_mem_nhdsGT hG)).exists
    have hcont : ContinuousOn (tker H X) (Icc a G) := fun F hF =>
      (hasDerivAt_tker_X hH (lt_of_lt_of_le haI.1 hF.1)).continuousAt.continuousWithinAt
    obtain ⟨F, hF, hFe⟩ := intermediate_value_Icc' haI.2.le hcont ⟨hGneg.le, ha.le⟩
    have hF0 : 0 < F := lt_of_lt_of_le haI.1 hF.1
    refine ⟨F, hF0, fun x hx => ?_⟩
    have hx0 : (0:ℝ) < x := hx
    have hc : ∀ s ⊆ Ioi (0:ℝ), ContinuousOn (lapY H) s := fun s hs y hy =>
      (hasDerivAt_lapY hH (hs hy)).continuousAt.continuousWithinAt
    change lapY H x ≤ lapY H F
    rcases le_total x F with hxF | hFx
    · have hs : Icc x F ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hx0 hy.1
      have hmon : MonotoneOn (lapY H) (Icc x F) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc _ hs)
          (f' := tker H X) (fun y hy => ?_) fun y hy => ?_
        · exact (hasDerivAt_lapY hH (hs (interior_subset hy))).hasDerivWithinAt
        · rw [interior_Icc] at hy
          by_contra hn
          push Not at hn
          have := (sign_once hH h (lt_trans hx0 hy.1) hy.2.le).2 hn
          rw [hFe] at this
          exact lt_irrefl _ this
      exact hmon (left_mem_Icc.mpr hxF) (right_mem_Icc.mpr hxF) hxF
    · have hs : Icc F x ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hF0 hy.1
      have hanti : AntitoneOn (lapY H) (Icc F x) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc _ hs)
          (f' := tker H X) (fun y hy => ?_) fun y hy => ?_
        · exact (hasDerivAt_lapY hH (hs (interior_subset hy))).hasDerivWithinAt
        · rw [interior_Icc] at hy
          exact (sign_once hH h hF0 hy.1.le).1 hFe.le
      exact hanti (left_mem_Icc.mpr hFx) (right_mem_Icc.mpr hFx) hFx
  · have key : ∀ F₁ F₂, 0 < F₁ → F₁ < F₂ → tker H X F₁ = 0 → tker H X F₂ = 0 → False := by
      intro F₁ F₂ h1 h12 e1 e2
      have h2 := h1.trans h12
      have hz : ∀ F ∈ Ioo F₁ F₂, tker H X F = 0 := by
        intro F hF
        have hF0 := h1.trans hF.1
        refine le_antisymm ((sign_once hH h h1 hF.1.le).1 e1.le) ?_
        by_contra hn
        push Not at hn
        have := (sign_once hH h hF0 hF.2.le).2 hn
        rw [e2] at this
        exact lt_irrefl _ this
      have hall := tker_X_const hH h1 h12 hz
      have : Tendsto (tker H X) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with F hF using (hall F hF).symm
      have := tendsto_nhds_unique (tendsto_tker_X_zero hH hi) this
      linarith
    intro F₁ F₂ h1 h2 m1 m2
    rcases lt_trichotomy F₁ F₂ with hlt | heq | hgt
    · exact (key F₁ F₂ h1 hlt (crit _ h1 m1) (crit _ h2 m2)).elim
    · exact heq
    · exact (key F₂ F₁ h2 hgt (crit _ h2 m2) (crit _ h1 m1)).elim

/-! ### At most `n` local maxima -/

lemma lap_count (hH : BoundedWeight H B) (hi : IntegrableOn H (Ioi 0))
    (hP : 0 < ∫ u in Ioi (0:ℝ), H u) {c : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hp : Pattern H c (2 * n - 1)) (T : Finset ℝ)
    (hT : ∀ F ∈ T, 0 < F ∧ IsLocalMax (lapY H) F) : T.card ≤ n := by
  by_contra hcard
  push Not at hcard
  obtain ⟨T', hsub, hT'⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  set G : Fin (n + 1) → ℝ := fun i => T'.orderEmbOfFin hT' i with hG
  have hGmono : StrictMono G := (T'.orderEmbOfFin hT').strictMono
  have hGmem : ∀ i, G i ∈ T := fun i => hsub (T'.orderEmbOfFin_mem hT' i)
  have hδ : ∃ δ > 0, (∀ i, δ < G i) ∧ ∀ i : Fin n, 2 * δ ≤ G i.succ - G i.castSucc := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ < G i := by
      rw [eventually_all]
      intro i
      exact nhdsWithin_le_nhds (eventually_lt_nhds (hT _ (hGmem i)).1)
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i : Fin n, 2 * δ ≤ G i.succ - G i.castSucc := by
      rw [eventually_all]
      intro i
      have hgap : 0 < (G i.succ - G i.castSucc) / 2 := by
        have := hGmono (Fin.castSucc_lt_succ (i := i)); linarith
      refine nhdsWithin_le_nhds ((eventually_lt_nhds hgap).mono fun δ h => by linarith)
    obtain ⟨δ, h3, h4⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3.1, h3.2⟩
  obtain ⟨δ, hδ0, hδG, hgap⟩ := hδ
  have pts := fun i => local_max_signs hH hi hP (hT _ (hGmem i)).1 (hT _ (hGmem i)).2 hδ0 (hδG i)
  choose a ha haD using fun i => (pts i).1
  choose b hb hbD using fun i => (pts i).2
  set x : Fin (2 * n + 1) → ℝ := fun j =>
    if j.val % 2 = 0 then a ⟨j.val / 2, by omega⟩ else b ⟨j.val / 2, by omega⟩ with hx
  have xeven : ∀ (j : Fin (2 * n + 1)) (i : Fin (n + 1)), j.val = 2 * i.val → x j = a i := by
    intro j i h
    have h1 : j.val % 2 = 0 := by omega
    have h2 : (⟨j.val / 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
    simp only [hx, ite_eq_left h1, h2]
  have xodd : ∀ (j : Fin (2 * n + 1)) (i : Fin (n + 1)), j.val = 2 * i.val + 1 → x j = b i := by
    intro j i h
    have h1 : ¬ j.val % 2 = 0 := by omega
    have h2 : (⟨j.val / 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
    simp only [hx, ite_eq_right h1, h2]
  have step : ∀ k : Fin (2 * n), x k.castSucc < x k.succ ∧
      tker H X (x k.castSucc) * tker H X (x k.succ) < 0 := by
    intro k
    rcases Nat.even_or_odd k.val with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hrn : r < n := by omega
      set i : Fin (n + 1) := ⟨r, by omega⟩ with hidef
      have e1 : x k.castSucc = a i := xeven _ _ (by simp [hidef]; omega)
      have e2 : x k.succ = b i := xodd _ _ (by simp [hidef]; omega)
      rw [e1, e2]
      exact ⟨lt_trans (ha i).2 (hb i).1, mul_neg_of_pos_of_neg (haD i) (hbD i)⟩
    · have hrn : r < n := by omega
      set i : Fin n := ⟨r, hrn⟩ with hidef
      have e1 : x k.castSucc = b i.castSucc := xodd _ _ (by simp [hidef]; omega)
      have e2 : x k.succ = a i.succ := xeven _ _ (by simp [hidef]; omega)
      rw [e1, e2]
      refine ⟨?_, mul_neg_of_neg_of_pos (hbD _) (haD _)⟩
      have h1 := (hb i.castSucc).2
      have h2 := (ha i.succ).1
      have h3 := hgap i
      linarith
  have hxmono : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun k => (step k).1
  have hx0 : ∀ j, 0 < x j := by
    intro j
    have h0 : 0 < x 0 := by
      have e : x 0 = a 0 := xeven 0 0 (by simp)
      rw [e]
      have := (ha 0).1
      have := hδG 0
      linarith
    exact lt_of_lt_of_le h0 (hxmono.monotone (Fin.zero_le j))
  have halt : Alternates (tker H X) (2 * n) := ⟨x, hxmono, hx0, fun k => (step k).2⟩
  refine not_alternates_of_pattern hH hp ?_
  have e : 2 * n - 1 + 1 = 2 * n := by omega
  rwa [e]

/-! ## The age model -/

/-- The age range `[0, lam)`, with `0 < lam ≤ ∞`. -/
def ages (lam : ℝ≥0∞) : Set ℝ := {a | 0 ≤ a ∧ ENNReal.ofReal a < lam}

/-- A fish stock: maximal age `lam`, natural mortality `M`, weight or value per fish `w`. -/
structure Stock where
  lam : ℝ≥0∞
  M : ℝ → ℝ
  w : ℝ → ℝ
  lam_pos : 0 < lam
  M_nonneg : ∀ a ∈ ages lam, 0 ≤ M a
  M_int : LocallyIntegrableOn M (ages lam)
  w_nonneg : ∀ a ∈ ages lam, 0 ≤ w a
  w_meas : Measurable w

/-- A selectivity: nonnegative and locally integrable on `[0, lam)`. -/
structure IsSelectivity (lam : ℝ≥0∞) (s : ℝ → ℝ) : Prop where
  nonneg : ∀ a ∈ ages lam, 0 ≤ s a
  int : LocallyIntegrableOn s (ages lam)

/-- Cumulative selectivity `S(a) = ∫_0^a s`. -/
noncomputable def cumSel (s : ℝ → ℝ) (a : ℝ) : ℝ := ∫ t in (0:ℝ)..a, s t

/-- Unfished cohort biomass `g(a) = w(a) exp(-∫_0^a M)`. -/
noncomputable def biomass (P : Stock) (a : ℝ) : ℝ :=
  P.w a * Real.exp (-∫ t in (0:ℝ)..a, P.M t)

/-- Yield per recruit `Y(F) = ∫_0^lam F s(a) g(a) exp(-F S(a)) da`. -/
noncomputable def ypr (P : Stock) (s : ℝ → ℝ) (F : ℝ) : ℝ :=
  ∫ a in ages P.lam, F * s a * biomass P a * Real.exp (-(F * cumSel s a))

/-- `∫_0^lam s g`, which is `Y'(0+)`. -/
noncomputable def slope0 (P : Stock) (s : ℝ → ℝ) : ℝ := ∫ a in ages P.lam, s a * biomass P a

/-- The standing assumption: `g` bounded and `0 < ∫ s g < ∞`. -/
structure Standing (P : Stock) (s : ℝ → ℝ) : Prop where
  sel : IsSelectivity P.lam s
  bounded : BddAbove (biomass P '' ages P.lam)
  integrable : IntegrableOn (fun a => s a * biomass P a) (ages P.lam)
  pos : 0 < slope0 P s

/-- `g` is nondecreasing before the age `astar ∈ [0, lam]` and nonincreasing after it. -/
structure UnimodalAt (P : Stock) (astar : ℝ≥0∞) : Prop where
  le_lam : astar ≤ P.lam
  up : MonotoneOn (biomass P) {a | a ∈ ages P.lam ∧ ENNReal.ofReal a < astar}
  down : AntitoneOn (biomass P) {a | a ∈ ages P.lam ∧ astar < ENNReal.ofReal a}

/-- Cumulative selectivity up to `x ∈ [0, ∞]`, as an extended nonnegative number. -/
noncomputable def mass (lam : ℝ≥0∞) (s : ℝ → ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ a in ages lam ∩ {a | ENNReal.ofReal a ≤ x}, ENNReal.ofReal (s a)

/-- `m = S(astar)`, or the limit of `S` at `lam` when `astar = lam`. -/
noncomputable def critMass (P : Stock) (s : ℝ → ℝ) (astar : ℝ≥0∞) : ℝ :=
  (mass P.lam s astar).toReal

/-- The clock values `u ∈ (0, S(lam-))`. -/
def clock (lam : ℝ≥0∞) (s : ℝ → ℝ) : Set ℝ := {u | 0 < u ∧ ENNReal.ofReal u < mass lam s lam}

/-- The age at which the clock `S` passes `u`: `inf {a : S(a) > u}`. -/
noncomputable def ageAt (lam : ℝ≥0∞) (s : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {a | a ∈ ages lam ∧ u < cumSel s a}

/-- Cohort biomass on the clock of cumulative selectivity: `h(u) = g(inf {a : S(a) > u})`. -/
noncomputable def hclock (P : Stock) (s : ℝ → ℝ) (u : ℝ) : ℝ := biomass P (ageAt P.lam s u)

/-! ### The age range and the clock -/

section Clock

variable {lam : ℝ≥0∞} {s : ℝ → ℝ}

lemma measurableSet_ages : MeasurableSet (ages lam) :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

lemma zero_mem_ages (h : 0 < lam) : (0:ℝ) ∈ ages lam := ⟨le_rfl, by simpa using h⟩

lemma mem_ages_of_le {a b : ℝ} (hb : b ∈ ages lam) (ha : 0 ≤ a) (hab : a ≤ b) : a ∈ ages lam :=
  ⟨ha, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hb.2⟩

lemma Icc_subset_ages {a : ℝ} (ha : a ∈ ages lam) : Icc 0 a ⊆ ages lam :=
  fun _ hx => mem_ages_of_le ha hx.1 hx.2

lemma ordConnected_ages : (ages lam).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => mem_ages_of_le hy (le_trans hx.1 hz.1) hz.2⟩

lemma exists_gt_mem_ages {a : ℝ} (ha : a ∈ ages lam) : ∃ b ∈ ages lam, a < b := by
  obtain ⟨x, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha.2
  have hax : a < x := (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1
  exact ⟨x, ⟨le_trans ha.1 hax.le, h2⟩, hax⟩

lemma integrableOn_sel (hs : IsSelectivity lam s) {a : ℝ} (ha : a ∈ ages lam) :
    IntegrableOn s (Icc 0 a) :=
  hs.int.integrableOn_compact_subset (Icc_subset_ages ha) isCompact_Icc

lemma continuousOn_cumSel (hs : IsSelectivity lam s) {a : ℝ} (ha : a ∈ ages lam) :
    ContinuousOn (cumSel s) (Icc 0 a) := by
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := a) (f := s)
    (μ := volume) (by rw [uIcc_of_le ha.1]; exact integrableOn_sel hs ha)
  rwa [uIcc_of_le ha.1] at h

lemma cumSel_zero : cumSel s 0 = 0 := intervalIntegral.integral_same

/-- The measure `s(a) da` on the age range. -/
noncomputable def selMeasure (lam : ℝ≥0∞) (s : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (ages lam)).withDensity fun a => ENNReal.ofReal (s a)

lemma selMeasure_apply {t : Set ℝ} (ht : MeasurableSet t) :
    selMeasure lam s t = ∫⁻ a in ages lam ∩ t, ENNReal.ofReal (s a) := by
  unfold selMeasure
  rw [withDensity_apply _ ht, Measure.restrict_restrict ht, inter_comm]

lemma selMeasure_le_eq_mass (x : ℝ≥0∞) :
    selMeasure lam s {a | ENNReal.ofReal a ≤ x} = mass lam s x := by
  rw [selMeasure_apply (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  rfl

lemma mass_mono : Monotone (mass lam s) := fun x y hxy => by
  unfold mass
  exact lintegral_mono_set (inter_subset_inter_right _ fun _ ha => le_trans ha hxy)

lemma mass_zero : mass lam s 0 = 0 := by
  unfold mass
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (Real.volume_singleton (a := 0)))
  intro a ha
  have h1 : a ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm ha.2 zero_le)
  exact le_antisymm h1 ha.1.1

lemma selMeasure_Icc (hs : IsSelectivity lam s) {a : ℝ} (ha : a ∈ ages lam) :
    selMeasure lam s (Iic a) = ENNReal.ofReal (cumSel s a) := by
  rw [selMeasure_apply measurableSet_Iic]
  have e : ages lam ∩ Iic a = Icc 0 a := by
    ext x
    constructor
    · intro hx; exact ⟨hx.1.1, hx.2⟩
    · intro hx; exact ⟨Icc_subset_ages ha hx, hx.2⟩
  rw [e]
  unfold cumSel
  rw [intervalIntegral.integral_of_le ha.1, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_sel hs ha)]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hs.nonneg x (Icc_subset_ages ha hx)

lemma cumSel_nonneg (hs : IsSelectivity lam s) {a : ℝ} (ha : a ∈ ages lam) : 0 ≤ cumSel s a := by
  refine intervalIntegral.integral_nonneg ha.1 fun x hx => hs.nonneg x (Icc_subset_ages ha hx)

lemma cumSel_mono (hs : IsSelectivity lam s) : MonotoneOn (cumSel s) (ages lam) := by
  intro a ha b hb hab
  have h : ENNReal.ofReal (cumSel s a) ≤ ENNReal.ofReal (cumSel s b) := by
    rw [← selMeasure_Icc hs ha, ← selMeasure_Icc hs hb]
    exact measure_mono (Iic_subset_Iic.mpr hab)
  exact (ENNReal.ofReal_le_ofReal_iff (cumSel_nonneg hs hb)).mp h

lemma mass_ofReal (hs : IsSelectivity lam s) {a : ℝ} (ha : a ∈ ages lam) :
    mass lam s (ENNReal.ofReal a) = ENNReal.ofReal (cumSel s a) := by
  rw [← selMeasure_Icc hs ha, ← selMeasure_le_eq_mass]
  congr 1; ext x
  exact ENNReal.ofReal_le_ofReal_iff ha.1

lemma selMeasure_compl_ages : selMeasure lam s (ages lam)ᶜ = 0 := by
  rw [selMeasure_apply measurableSet_ages.compl, inter_compl_self]
  simp

lemma selMeasure_univ : selMeasure lam s univ = mass lam s lam := by
  rw [selMeasure_apply MeasurableSet.univ, inter_univ]
  unfold mass
  have : ages lam ∩ {a | ENNReal.ofReal a ≤ lam} = ages lam :=
    inter_eq_left.mpr fun a ha => le_of_lt ha.2
  rw [this]

lemma aemeasurable_cumSel (hs : IsSelectivity lam s) :
    AEMeasurable (cumSel s) (selMeasure lam s) := by
  have : ContinuousOn (cumSel s) (ages lam) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := exists_gt_mem_ages ha
    refine (continuousOn_cumSel hs hb a ⟨ha.1, hab.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun x hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩
  exact (this.aemeasurable measurableSet_ages).mono_ac (withDensity_absolutelyContinuous _ _)

/-- The mass of `{S ≤ t}` is `min t (S(lam-))`. -/
lemma selMeasure_cumSel_le (hs : IsSelectivity lam s) (_hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    selMeasure lam s (cumSel s ⁻¹' Iic t) = min (ENNReal.ofReal t) (mass lam s lam) := by
  have hres : selMeasure lam s (cumSel s ⁻¹' Iic t)
      = selMeasure lam s (cumSel s ⁻¹' Iic t ∩ ages lam) :=
    (measure_inter_conull selMeasure_compl_ages).symm
  rw [hres]
  by_cases h : ∃ b ∈ ages lam, t < cumSel s b
  · obtain ⟨b, hb, htb⟩ := h
    set E := {a | a ∈ Icc 0 b ∧ cumSel s a ≤ t} with hE
    have hEne : E.Nonempty := ⟨0, ⟨le_rfl, hb.1⟩, by rw [cumSel_zero]; exact ht⟩
    have hEbdd : BddAbove E := ⟨b, fun a ha => ha.1.2⟩
    have hEclosed : IsClosed E :=
      (continuousOn_cumSel hs hb).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set c := sSup E with hc
    have hcE : c ∈ E := hEclosed.csSup_mem hEne hEbdd
    have hcages : c ∈ ages lam := Icc_subset_ages hb hcE.1
    have hSc : cumSel s c = t := by
      refine le_antisymm hcE.2 ?_
      have hiv := intermediate_value_Icc hcE.1.2
        ((continuousOn_cumSel hs hb).mono (Icc_subset_Icc hcE.1.1 le_rfl))
      obtain ⟨d, hd, hde⟩ := hiv ⟨hcE.2, htb.le⟩
      have hdE : d ∈ E := ⟨⟨le_trans hcE.1.1 hd.1, hd.2⟩, hde.le⟩
      have hdc : d = c := le_antisymm (le_csSup hEbdd hdE) hd.1
      rw [← hdc, hde]
    have hset : cumSel s ⁻¹' Iic t ∩ ages lam = Iic c ∩ ages lam := by
      ext a
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hab : a ≤ b := by
          by_contra hn
          push Not at hn
          exact absurd (le_trans (cumSel_mono hs hb h2 hn.le) h1) (not_le.mpr htb)
        exact le_csSup hEbdd ⟨⟨h2.1, hab⟩, h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        exact le_trans (cumSel_mono hs h2 hcages h1) hSc.le
    rw [hset, measure_inter_conull selMeasure_compl_ages, selMeasure_Icc hs hcages, hSc]
    refine (min_eq_left ?_).symm
    refine le_trans (ENNReal.ofReal_le_ofReal htb.le) ?_
    rw [← selMeasure_Icc hs hb, ← selMeasure_univ]
    exact measure_mono (subset_univ _)
  · push Not at h
    have hset : cumSel s ⁻¹' Iic t ∩ ages lam = ages lam :=
      inter_eq_right.mpr fun a ha => h a ha
    have hall : selMeasure lam s (ages lam) = mass lam s lam := by
      rw [← selMeasure_univ, ← measure_inter_conull selMeasure_compl_ages (s := univ),
        univ_inter]
    rw [hset, hall]
    refine (min_eq_right ?_).symm
    have hcover : ages lam = ⋃ q ∈ {q : ℚ | (q:ℝ) ∈ ages lam}, Iic (q:ℝ) ∩ ages lam := by
      ext a
      simp only [mem_iUnion, mem_inter_iff, mem_Iic, mem_ofPred_eq, exists_prop]
      constructor
      · intro ha
        obtain ⟨b, hb, hab⟩ := exists_gt_mem_ages ha
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
        exact ⟨q, mem_ages_of_le hb (le_trans ha.1 hq1.le) hq2.le, hq1.le, ha⟩
      · rintro ⟨q, _, _, ha⟩; exact ha
    rw [← hall]
    conv_lhs => rw [hcover]
    rw [measure_biUnion_eq_iSup (to_countable _)]
    · refine iSup₂_le fun q hq => ?_
      rw [measure_inter_conull selMeasure_compl_ages, selMeasure_Icc hs hq]
      exact ENNReal.ofReal_le_ofReal (h _ hq)
    · intro p hp q hq
      refine ⟨max p q, ?_, ?_, ?_⟩
      · rcases max_choice p q with e | e <;> rw [e] <;> assumption
      · exact inter_subset_inter_left _ (Iic_subset_Iic.mpr (by exact_mod_cast le_max_left p q))
      · exact inter_subset_inter_left _ (Iic_subset_Iic.mpr (by exact_mod_cast le_max_right p q))

lemma measurableSet_clock : MeasurableSet (clock lam s) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

lemma volume_clock_Iic {t : ℝ} (_ht : 0 ≤ t) :
    volume (Iic t ∩ clock lam s) = min (ENNReal.ofReal t) (mass lam s lam) := by
  set U := mass lam s lam with hU
  by_cases h : ENNReal.ofReal t < U
  · have e : Iic t ∩ clock lam s = Ioc 0 t := by
      ext u
      constructor
      · intro hu; exact ⟨hu.2.1, hu.1⟩
      · intro hu; exact ⟨hu.2, hu.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) h⟩
    rw [e, Real.volume_Ioc, sub_zero, min_eq_left h.le]
  · push Not at h
    have hfin : U ≠ ⊤ := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
    have e : Iic t ∩ clock lam s = Ioo 0 U.toReal := by
      ext u
      constructor
      · intro hu
        exact ⟨hu.2.1, (ENNReal.ofReal_lt_iff_lt_toReal hu.2.1.le hfin).mp hu.2.2⟩
      · intro hu
        have h1 : ENNReal.ofReal u < U :=
          (ENNReal.ofReal_lt_iff_lt_toReal hu.1.le hfin).mpr hu.2
        have h2 := lt_of_lt_of_le h1 h
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff'.mp h2).1.le, hu.1, h1⟩
    rw [e, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hfin, min_eq_right h]

/-- The clock change: `S` carries `s(a) da` on `[0, lam)` to Lebesgue measure on `(0, S(lam-))`. -/
theorem map_cumSel (hs : IsSelectivity lam s) (hlam : 0 < lam) :
    Measure.map (cumSel s) (selMeasure lam s) = volume.restrict (clock lam s) := by
  have hae := aemeasurable_cumSel hs
  have hIic : ∀ t, Measure.map (cumSel s) (selMeasure lam s) (Iic t)
      = volume.restrict (clock lam s) (Iic t) := by
    intro t
    rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt 0 t with ht | ht
    · rw [selMeasure_cumSel_le hs hlam ht, volume_clock_Iic ht]
    · have e1 : Iic t ∩ clock lam s = ∅ :=
        eq_empty_of_forall_notMem fun u hu => by
          have h1 : u ≤ t := hu.1
          have h2 : 0 < u := hu.2.1
          linarith
      have e2 : selMeasure lam s (cumSel s ⁻¹' Iic t) = 0 := by
        rw [← measure_inter_conull selMeasure_compl_ages]
        have : cumSel s ⁻¹' Iic t ∩ ages lam = ∅ :=
          eq_empty_of_forall_notMem fun a ha => by
            have h1 : cumSel s a ≤ t := ha.1
            have h2 := cumSel_nonneg hs ha.2
            linarith
        rw [this, measure_empty]
      rw [e1, e2, measure_empty]
  have hfin : ∀ t, Measure.map (cumSel s) (selMeasure lam s) (Iic t) ≠ ⊤ := by
    intro t
    rw [hIic, Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt 0 t with ht | ht
    · rw [volume_clock_Iic ht]
      exact (lt_of_le_of_lt (min_le_left _ _) ENNReal.ofReal_lt_top).ne
    · have e1 : Iic t ∩ clock lam s = ∅ :=
        eq_empty_of_forall_notMem fun u hu => by
          have h1 : u ≤ t := hu.1
          have h2 : 0 < u := hu.2.1
          linarith
      rw [e1, measure_empty]; exact ENNReal.zero_ne_top
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) fun a b hab => ?_
  · exact ((lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (lt_top_iff_ne_top.mpr (hfin b)))).ne
  · have e : Ioc a b = Iic b \ Iic a := by
      ext x; simp [and_comm]
    have hfin' : volume.restrict (clock lam s) (Iic a) ≠ ⊤ := by rw [← hIic]; exact hfin a
    rw [e, measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet hfin',
      hIic, hIic]

/-- Facts on `ageAt u` for a clock value `u`. -/
lemma ageAt_spec (hs : IsSelectivity lam s) (hlam : 0 < lam) {u : ℝ} (hu : u ∈ clock lam s) :
    ageAt lam s u ∈ ages lam ∧ cumSel s (ageAt lam s u) = u ∧
      ∀ a ∈ ages lam, u < cumSel s a ↔ ageAt lam s u < a := by
  set E := {a | a ∈ ages lam ∧ u < cumSel s a} with hE
  have hne : E.Nonempty := by
    by_contra h
    have hall : ∀ a ∈ ages lam, cumSel s a ≤ u := fun a ha => by
      by_contra hn
      push Not at hn
      exact h ⟨a, ha, hn⟩
    have h1 := selMeasure_cumSel_le hs hlam hu.1.le
    have h2 : selMeasure lam s (cumSel s ⁻¹' Iic u) = mass lam s lam := by
      rw [← measure_inter_conull selMeasure_compl_ages,
        inter_eq_right.mpr (show ages lam ⊆ cumSel s ⁻¹' Iic u from hall),
        ← selMeasure_univ, ← measure_inter_conull selMeasure_compl_ages (s := univ), univ_inter]
    rw [h2] at h1
    have : mass lam s lam ≤ ENNReal.ofReal u := h1 ▸ min_le_left _ _
    exact absurd hu.2 (not_lt.mpr this)
  have hbdd : BddBelow E := ⟨0, fun a ha => ha.1.1⟩
  have hz : ageAt lam s u = sInf E := rfl
  rw [hz]
  set z := sInf E with hzdef
  obtain ⟨b, hb⟩ := hne
  have hz0 : 0 ≤ z := le_csInf ⟨b, hb⟩ fun a ha => ha.1.1
  have hzb : z ≤ b := csInf_le hbdd hb
  have hzages : z ∈ ages lam := mem_ages_of_le hb.1 hz0 hzb
  have hSz : cumSel s z = u := by
    refine le_antisymm ?_ ?_
    · by_contra hn
      push Not at hn
      have hiv := intermediate_value_Icc hz0 (continuousOn_cumSel hs hzages)
      obtain ⟨d, hd, hde⟩ := hiv (show (u + cumSel s z) / 2 ∈ Icc (cumSel s 0) (cumSel s z) by
        rw [cumSel_zero]; constructor <;> linarith [hu.1])
      have hdE : d ∈ E := ⟨mem_ages_of_le hzages hd.1 hd.2, by rw [hde]; linarith⟩
      have hdz : d = z := le_antisymm hd.2 (csInf_le hbdd hdE)
      rw [hdz] at hde
      linarith
    · by_contra hn
      push Not at hn
      have hiv := intermediate_value_Icc hzb
        ((continuousOn_cumSel hs hb.1).mono (Icc_subset_Icc hz0 le_rfl))
      obtain ⟨d, hd, hde⟩ := hiv ⟨hn.le, hb.2.le⟩
      have hdages : d ∈ ages lam := mem_ages_of_le hb.1 (le_trans hz0 hd.1) hd.2
      have hdz : d ≤ z := by
        refine le_csInf ⟨b, hb⟩ fun e he => ?_
        by_contra hed
        push Not at hed
        have := cumSel_mono hs he.1 hdages hed.le
        exact absurd (lt_of_lt_of_le he.2 this) (by rw [hde]; exact lt_irrefl _)
      have : d = z := le_antisymm hdz hd.1
      rw [this] at hde
      linarith
  refine ⟨hzages, hSz, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    push Not at hn
    have := cumSel_mono hs ha hzages hn
    linarith
  · obtain ⟨e, he, hea⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ h
    exact lt_of_lt_of_le he.2 (cumSel_mono hs he.1 ha hea.le)

lemma ageAt_strictMono (hs : IsSelectivity lam s) (hlam : 0 < lam) :
    StrictMonoOn (ageAt lam s) (clock lam s) := by
  intro u hu v hv huv
  obtain ⟨hu1, hu2, _⟩ := ageAt_spec hs hlam hu
  obtain ⟨hv1, hv2, _⟩ := ageAt_spec hs hlam hv
  by_contra h
  push Not at h
  have := cumSel_mono hs hv1 hu1 h
  linarith

/-- If `u` lies strictly between `S(x)` and `S(y)` then the age at `u` lies between `x` and `y`. -/
lemma ageAt_between (hs : IsSelectivity lam s) (hlam : 0 < lam) {u : ℝ} (hu : u ∈ clock lam s)
    {x y : ℝ≥0∞} (hx : mass lam s x < ENNReal.ofReal u) (hy : ENNReal.ofReal u < mass lam s y) :
    x < ENNReal.ofReal (ageAt lam s u) ∧ ENNReal.ofReal (ageAt lam s u) < y := by
  obtain ⟨h1, h2, _⟩ := ageAt_spec hs hlam hu
  set z := ageAt lam s u with hz
  have hmz : mass lam s (ENNReal.ofReal z) = ENNReal.ofReal u := by rw [mass_ofReal hs h1, h2]
  constructor
  · by_contra h
    push Not at h
    exact absurd (lt_of_le_of_lt (hmz ▸ mass_mono h) hx) (lt_irrefl _)
  · by_contra h
    push Not at h
    exact absurd (lt_of_lt_of_le hy (hmz ▸ mass_mono h)) (lt_irrefl _)

/-- For `s(a) da` almost every age, the age at `S(a)` is `a`, and `S(a)` is a clock value. -/
lemma ae_ageAt_cumSel (hs : IsSelectivity lam s) (hlam : 0 < lam) :
    ∀ᵐ a ∂selMeasure lam s, cumSel s a ∈ clock lam s ∧ ageAt lam s (cumSel s a) = a := by
  set C : Set ℝ := cumSel s '' (ages lam ∩ range ((↑) : ℚ → ℝ)) with hC
  have hCc : C.Countable :=
    ((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right).image _
  have h1 : ∀ᵐ u ∂Measure.map (cumSel s) (selMeasure lam s), u ∈ clock lam s ∧ u ∉ C := by
    rw [map_cumSel hs hlam]
    refine (ae_restrict_mem measurableSet_clock).and (ae_restrict_of_ae ?_)
    exact hCc.ae_notMem volume
  have h2 := ae_of_ae_map (aemeasurable_cumSel hs) h1
  have h3 : ∀ᵐ a ∂selMeasure lam s, a ∈ ages lam := by
    rw [ae_iff]; exact selMeasure_compl_ages
  filter_upwards [h2, h3] with a ha ha'
  refine ⟨ha.1, ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := ageAt_spec hs hlam ha.1
  set z := ageAt lam s (cumSel s a) with hz
  have haz : a ≤ z := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((hz3 a ha').mpr h)
  refine le_antisymm ?_ haz
  by_contra h
  push Not at h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
  have hq : (q:ℝ) ∈ ages lam := mem_ages_of_le hz1 (le_trans ha'.1 hq1.le) hq2.le
  have e1 := cumSel_mono hs ha' hq hq1.le
  have e2 := cumSel_mono hs hq hz1 hq2.le
  rw [hz2] at e2
  exact ha.2 ⟨q, ⟨hq, mem_range_self q⟩, le_antisymm e2 e1⟩

/-- `∫ s(a) k(S(a)) da = ∫_0^{S(lam-)} k(u) du`. -/
lemma integral_clock (hs : IsSelectivity lam s) (hlam : 0 < lam) {k : ℝ → ℝ}
    (hk : Measurable k) :
    ∫ a in ages lam, s a * k (cumSel s a) = ∫ u in clock lam s, k u := by
  rw [← map_cumSel hs hlam, integral_map (aemeasurable_cumSel hs) hk.aestronglyMeasurable]
  unfold selMeasure
  have hsm : AEMeasurable s (volume.restrict (ages lam)) :=
    hs.int.aestronglyMeasurable.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hsm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ages fun a ha => ?_
  simp only [ENNReal.toReal_ofReal (hs.nonneg a ha), smul_eq_mul]

lemma integrable_clock_iff (hs : IsSelectivity lam s) (hlam : 0 < lam) {k : ℝ → ℝ}
    (hk : Measurable k) :
    IntegrableOn (fun a => s a * k (cumSel s a)) (ages lam) ↔ IntegrableOn k (clock lam s) := by
  unfold IntegrableOn
  rw [← map_cumSel hs hlam, integrable_map_measure hk.aestronglyMeasurable
    (aemeasurable_cumSel hs)]
  unfold selMeasure
  have hsm : AEMeasurable s (volume.restrict (ages lam)) :=
    hs.int.aestronglyMeasurable.aemeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hsm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ages] with a ha
  simp only [ENNReal.toReal_ofReal (hs.nonneg a ha), smul_eq_mul, Function.comp_apply]

end Clock

/-! ### Cohort biomass on the clock -/

section Reduction

variable {P : Stock} {s : ℝ → ℝ}

lemma biomass_nonneg {a : ℝ} (ha : a ∈ ages P.lam) : 0 ≤ biomass P a :=
  mul_nonneg (P.w_nonneg a ha) (Real.exp_pos _).le

lemma continuousOn_intM {a : ℝ} (ha : a ∈ ages P.lam) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..x, P.M t) (Icc 0 a) := by
  have hi : IntegrableOn P.M (Icc 0 a) :=
    P.M_int.integrableOn_compact_subset (Icc_subset_ages ha) isCompact_Icc
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := a) (f := P.M)
    (μ := volume) (by rw [uIcc_of_le ha.1]; exact hi)
  rwa [uIcc_of_le ha.1] at h

lemma continuousOn_intM_ages : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, P.M t) (ages P.lam) := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := exists_gt_mem_ages ha
  refine (continuousOn_intM hb a ⟨ha.1, hab.le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun x hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩

lemma measurable_indicator_biomass : Measurable ((ages P.lam).indicator (biomass P)) := by
  classical
  have h1 : Measurable ((ages P.lam).piecewise
      (fun a => Real.exp (-∫ t in (0:ℝ)..a, P.M t)) fun _ => 0) :=
    (continuousOn_intM_ages.neg.rexp).measurable_piecewise continuousOn_const measurableSet_ages
  have e : (ages P.lam).indicator (biomass P) = fun a => P.w a *
      (ages P.lam).piecewise (fun a => Real.exp (-∫ t in (0:ℝ)..a, P.M t)) (fun _ => 0) a := by
    funext a
    by_cases ha : a ∈ ages P.lam
    · simp [ha, biomass]
    · simp [ha]
  rw [e]; exact P.w_meas.mul h1

/-- `h` on the clock, extended by zero. -/
noncomputable def Hfun (P : Stock) (s : ℝ → ℝ) : ℝ → ℝ :=
  (clock P.lam s).indicator (hclock P s)

lemma measurable_Hfun (hs : IsSelectivity P.lam s) : Measurable (Hfun P s) := by
  classical
  have hA : Monotone (fun u : clock P.lam s => ageAt P.lam s u) :=
    fun u v huv => (ageAt_strictMono hs P.lam_pos).monotoneOn u.2 v.2 huv
  have e : Hfun P s = fun u => if h : u ∈ clock P.lam s
      then (ages P.lam).indicator (biomass P) (ageAt P.lam s (⟨u, h⟩ : clock P.lam s)) else 0 := by
    funext u
    unfold Hfun
    by_cases h : u ∈ clock P.lam s
    · rw [indicator_of_mem h, dite_eq_left h]
      rw [indicator_of_mem (ageAt_spec hs P.lam_pos h).1]; rfl
    · rw [indicator_of_notMem h, dite_eq_right h]
  rw [e]
  exact Measurable.dite (measurable_indicator_biomass.comp hA.measurable) measurable_const
    measurableSet_clock

lemma Hfun_of_mem {u : ℝ} (hu : u ∈ clock P.lam s) : Hfun P s u = biomass P (ageAt P.lam s u) :=
  indicator_of_mem hu _

lemma Hfun_of_notMem {u : ℝ} (hu : u ∉ clock P.lam s) : Hfun P s u = 0 :=
  indicator_of_notMem hu _

lemma Hfun_nonneg (hs : IsSelectivity P.lam s) (u : ℝ) : 0 ≤ Hfun P s u := by
  by_cases hu : u ∈ clock P.lam s
  · rw [Hfun_of_mem hu]; exact biomass_nonneg (ageAt_spec hs P.lam_pos hu).1
  · rw [Hfun_of_notMem hu]

lemma exists_boundedWeight (hs : IsSelectivity P.lam s)
    (hb : BddAbove (biomass P '' ages P.lam)) : ∃ B, BoundedWeight (Hfun P s) B := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨max B 0, measurable_Hfun hs, Hfun_nonneg hs, fun u => ?_⟩
  by_cases hu : u ∈ clock P.lam s
  · rw [Hfun_of_mem hu]
    exact le_trans (hB (mem_image_of_mem _ (ageAt_spec hs P.lam_pos hu).1)) (le_max_left _ _)
  · rw [Hfun_of_notMem hu]; exact le_max_right _ _

lemma clock_subset_Ioi : clock P.lam s ⊆ Ioi 0 := fun _ hu => hu.1

lemma setIntegral_Ioi_eq_clock {f : ℝ → ℝ} (hf : ∀ u ∉ clock P.lam s, f u = 0) :
    ∫ u in Ioi (0:ℝ), f u = ∫ u in clock P.lam s, f u :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi clock_subset_Ioi
    fun u hu => hf u hu.2

lemma ae_biomass_eq (hs : IsSelectivity P.lam s) :
    ∀ᵐ a ∂volume.restrict (ages P.lam), s a * biomass P a = s a * Hfun P s (cumSel s a) := by
  have h := ae_ageAt_cumSel hs P.lam_pos
  unfold selMeasure at h
  have hsm : AEMeasurable s (volume.restrict (ages P.lam)) :=
    hs.int.aestronglyMeasurable.aemeasurable
  rw [ae_withDensity_iff' hsm.ennreal_ofReal] at h
  filter_upwards [h, ae_restrict_mem measurableSet_ages] with a ha hmem
  rcases (hs.nonneg a hmem).lt_or_eq with hpos | hzero
  · obtain ⟨h1, h2⟩ := ha (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [Hfun_of_mem h1, h2]
  · rw [← hzero, zero_mul, zero_mul]

/-- The clock change for yield per recruit: `Y(F) = F ∫_0^∞ e^{-Fu} H(u) du`. -/
lemma ypr_eq_lapY (hs : IsSelectivity P.lam s) : ypr P s = lapY (Hfun P s) := by
  funext F
  have hm : Measurable fun u => F * Real.exp (-(F * u)) * Hfun P s u :=
    (measurable_const.mul (measurable_const.mul measurable_id).neg.exp).mul (measurable_Hfun hs)
  have h1 : ypr P s F
      = ∫ a in ages P.lam, s a * (F * Real.exp (-(F * cumSel s a)) * Hfun P s (cumSel s a)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_biomass_eq hs] with a ha
    linear_combination (F * Real.exp (-(F * cumSel s a))) * ha
  rw [h1, integral_clock (k := fun u => F * Real.exp (-(F * u)) * Hfun P s u) hs P.lam_pos hm,
    lapY_eq_integral]
  refine (setIntegral_Ioi_eq_clock fun u hu => ?_).symm
  rw [Hfun_of_notMem hu, mul_zero]

/-- The integrand of `Y` is integrable, so `ypr` is not a junk value. -/
theorem integrableOn_ypr (hs : IsSelectivity P.lam s) (hb : BddAbove (biomass P '' ages P.lam))
    {F : ℝ} (hF : 0 < F) : IntegrableOn
      (fun a => F * s a * biomass P a * Real.exp (-(F * cumSel s a))) (ages P.lam) := by
  obtain ⟨B, hH⟩ := exists_boundedWeight hs hb
  have hm : Measurable fun u => F * Real.exp (-(F * u)) * Hfun P s u :=
    (measurable_const.mul (measurable_const.mul measurable_id).neg.exp).mul (measurable_Hfun hs)
  have h1 := (integrable_clock_iff hs P.lam_pos hm).mpr
    ((integrableOn_lapY hH hF).mono_set clock_subset_Ioi)
  refine h1.congr ?_
  filter_upwards [ae_biomass_eq hs] with a ha
  linear_combination (-(F * Real.exp (-(F * cumSel s a)))) * ha

lemma integrableOn_Hfun (h : Standing P s) : IntegrableOn (Hfun P s) (Ioi 0) := by
  have h1 : IntegrableOn (fun a => s a * Hfun P s (cumSel s a)) (ages P.lam) :=
    h.integrable.congr (ae_biomass_eq h.sel)
  have h2 := (integrable_clock_iff h.sel P.lam_pos (measurable_Hfun h.sel)).mp h1
  exact h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun u hu => Hfun_of_notMem hu.2

lemma slope0_eq (h : Standing P s) : slope0 P s = ∫ u in Ioi (0:ℝ), Hfun P s u := by
  rw [setIntegral_Ioi_eq_clock (P := P) (s := s) fun u hu => Hfun_of_notMem hu,
    ← integral_clock h.sel P.lam_pos (measurable_Hfun h.sel)]
  exact integral_congr_ae (ae_biomass_eq h.sel)

lemma Hfun_integral_pos (h : Standing P s) : 0 < ∫ u in Ioi (0:ℝ), Hfun P s u := by
  rw [← slope0_eq h]; exact h.pos

lemma deriv_ypr (hs : IsSelectivity P.lam s) {B : ℝ} (hH : BoundedWeight (Hfun P s) B) {F : ℝ}
    (hF : 0 < F) : deriv (ypr P s) F = tker (Hfun P s) X F := by
  rw [ypr_eq_lapY hs]; exact (hasDerivAt_lapY hH hF).deriv

lemma deriv2_ypr (hs : IsSelectivity P.lam s) {B : ℝ} (hH : BoundedWeight (Hfun P s) B) {F : ℝ}
    (hF : 0 < F) : deriv (deriv (ypr P s)) F = lapD2 (Hfun P s) F := by
  have e : deriv (ypr P s) =ᶠ[𝓝 F] tker (Hfun P s) X := by
    filter_upwards [Ioi_mem_nhds hF] with G hG using deriv_ypr hs hH hG
  rw [e.deriv_eq]; exact (hasDerivAt_tker_X hH hF).deriv

/-- A nonnegative integrable function that is nondecreasing on a half line vanishes there. -/
lemma eq_zero_of_monotone_tail {H : ℝ → ℝ} {a : ℝ} (hn : ∀ u, 0 ≤ H u)
    (hm : MonotoneOn H (Ioi a)) (hi : IntegrableOn H (Ioi a)) : ∀ u, a < u → H u = 0 := by
  intro u hu
  by_contra hne
  have hpos : 0 < H u := lt_of_le_of_ne (hn u) (Ne.symm hne)
  have hc : IntegrableOn (fun _ => H u) (Ioi u) := by
    refine Integrable.mono' (hi.mono_set (Ioi_subset_Ioi hu.le)) aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg hpos.le]
    exact hm hu (lt_trans hu hv) (le_of_lt hv)
  rw [integrableOn_const_iff] at hc
  rcases hc with h | h
  · exact hne (enorm_eq_zero.mp h)
  · rw [Real.volume_Ioi] at h; exact lt_irrefl _ h

/-- Monotonicity of `g` between the ages `x` and `y` passes to `H` between `S(x)` and `S(y)`. -/
lemma Hfun_monotoneOn (hs : IsSelectivity P.lam s) {x y : ℝ≥0∞}
    (hm : MonotoneOn (biomass P)
      {a | a ∈ ages P.lam ∧ x < ENNReal.ofReal a ∧ ENNReal.ofReal a < y})
    {J : Set ℝ} (hJ : ∀ u ∈ J, u ∈ clock P.lam s ∧ mass P.lam s x < ENNReal.ofReal u ∧
      ENNReal.ofReal u < mass P.lam s y) : MonotoneOn (Hfun P s) J := by
  intro u hu v hv huv
  obtain ⟨hu1, hu2, hu3⟩ := hJ u hu
  obtain ⟨hv1, hv2, hv3⟩ := hJ v hv
  rw [Hfun_of_mem hu1, Hfun_of_mem hv1]
  exact hm ⟨(ageAt_spec hs P.lam_pos hu1).1, ageAt_between hs P.lam_pos hu1 hu2 hu3⟩
    ⟨(ageAt_spec hs P.lam_pos hv1).1, ageAt_between hs P.lam_pos hv1 hv2 hv3⟩
    ((ageAt_strictMono hs P.lam_pos).monotoneOn hu1 hv1 huv)

lemma Hfun_antitoneOn (hs : IsSelectivity P.lam s) {x y : ℝ≥0∞}
    (hm : AntitoneOn (biomass P)
      {a | a ∈ ages P.lam ∧ x < ENNReal.ofReal a ∧ ENNReal.ofReal a < y})
    {J : Set ℝ} (hJ : ∀ u ∈ J, u ∈ clock P.lam s ∧ mass P.lam s x < ENNReal.ofReal u ∧
      ENNReal.ofReal u < mass P.lam s y) : AntitoneOn (Hfun P s) J := by
  intro u hu v hv huv
  obtain ⟨hu1, hu2, hu3⟩ := hJ u hu
  obtain ⟨hv1, hv2, hv3⟩ := hJ v hv
  rw [Hfun_of_mem hu1, Hfun_of_mem hv1]
  exact hm ⟨(ageAt_spec hs P.lam_pos hu1).1, ageAt_between hs P.lam_pos hu1 hu2 hu3⟩
    ⟨(ageAt_spec hs P.lam_pos hv1).1, ageAt_between hs P.lam_pos hv1 hv2 hv3⟩
    ((ageAt_strictMono hs P.lam_pos).monotoneOn hu1 hv1 huv)

lemma up_clock {astar : ℝ≥0∞} (hu : UnimodalAt P astar) {u : ℝ} (h0 : 0 < u)
    (h1 : ENNReal.ofReal u < mass P.lam s astar) :
    u ∈ clock P.lam s ∧ mass P.lam s 0 < ENNReal.ofReal u ∧
      ENNReal.ofReal u < mass P.lam s astar :=
  ⟨⟨h0, lt_of_lt_of_le h1 (mass_mono hu.le_lam)⟩, by
    rw [mass_zero]; exact ENNReal.ofReal_pos.mpr h0, h1⟩

lemma up_block {astar : ℝ≥0∞} (hu : UnimodalAt P astar) :
    MonotoneOn (biomass P)
      {a | a ∈ ages P.lam ∧ 0 < ENNReal.ofReal a ∧ ENNReal.ofReal a < astar} :=
  hu.up.mono fun _ ha => ⟨ha.1, ha.2.2⟩

lemma down_block {astar : ℝ≥0∞} (hu : UnimodalAt P astar) :
    AntitoneOn (biomass P)
      {a | a ∈ ages P.lam ∧ astar < ENNReal.ofReal a ∧ ENNReal.ofReal a < P.lam} :=
  hu.down.mono fun _ ha => ⟨ha.1, ha.2.1⟩

/-- The cumulative selectivity up to the critical age is finite. -/
theorem mass_ne_top (h : Standing P s) {astar : ℝ≥0∞} (hu : UnimodalAt P astar) :
    mass P.lam s astar ≠ ⊤ := by
  intro htop
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  have hmono : MonotoneOn (Hfun P s) (Ioi 0) :=
    Hfun_monotoneOn h.sel (up_block hu) fun u hu0 =>
      up_clock hu hu0 (by rw [htop]; exact ENNReal.ofReal_lt_top)
  have hz := eq_zero_of_monotone_tail hH.nonneg hmono (integrableOn_Hfun h)
  have : ∫ u in Ioi (0:ℝ), Hfun P s u = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu0 => hz u hu0
  have := Hfun_integral_pos h
  linarith

lemma peak_Hfun (hs : IsSelectivity P.lam s) {astar : ℝ≥0∞} (hu : UnimodalAt P astar)
    (hfin : mass P.lam s astar ≠ ⊤) : Peak (Hfun P s) (critMass P s astar) := by
  refine ⟨ENNReal.toReal_nonneg, ?_, ?_⟩
  · refine Hfun_monotoneOn hs (up_block hu) fun u hu0 => up_clock hu hu0.1 ?_
    exact (ENNReal.ofReal_lt_iff_lt_toReal hu0.1.le hfin).mpr hu0.2
  · intro u hu1 v hv1 huv
    by_cases hv : v ∈ clock P.lam s
    · have key : ∀ w, critMass P s astar < w → w ≤ v → w ∈ clock P.lam s ∧
          mass P.lam s astar < ENNReal.ofReal w ∧ ENNReal.ofReal w < mass P.lam s P.lam := by
        intro w hw hwv
        have hw0 : 0 < w := lt_of_le_of_lt ENNReal.toReal_nonneg hw
        have hwU : ENNReal.ofReal w < mass P.lam s P.lam :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hwv) hv.2
        refine ⟨⟨hw0, hwU⟩, ?_, hwU⟩
        exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hw
      have han : AntitoneOn (Hfun P s) (Ioc (critMass P s astar) v) :=
        Hfun_antitoneOn hs (down_block hu) fun w hw => key w hw.1 hw.2
      exact han ⟨hu1, huv⟩ ⟨hv1, le_rfl⟩ huv
    · rw [Hfun_of_notMem hv]; exact Hfun_nonneg hs u

end Reduction

/-! ## The theorems -/

section Main

variable {P : Stock} {s : ℝ → ℝ} {astar : ℝ≥0∞}

/-- `Y` is twice differentiable at every `F > 0`. -/
theorem hasDerivAt_ypr (hs : IsSelectivity P.lam s) (hb : BddAbove (biomass P '' ages P.lam))
    {F : ℝ} (hF : 0 < F) :
    HasDerivAt (ypr P s) (deriv (ypr P s) F) F ∧
      HasDerivAt (deriv (ypr P s)) (deriv (deriv (ypr P s)) F) F := by
  obtain ⟨B, hH⟩ := exists_boundedWeight hs hb
  constructor
  · rw [deriv_ypr hs hH hF, ypr_eq_lapY hs]; exact hasDerivAt_lapY hH hF
  · have e : deriv (ypr P s) =ᶠ[𝓝 F] tker (Hfun P s) X := by
      filter_upwards [Ioi_mem_nhds hF] with G hG using deriv_ypr hs hH hG
    rw [deriv2_ypr hs hH hF]
    exact (hasDerivAt_tker_X hH hF).congr_of_eventuallyEq e

/-- `Y'(0+) = ∫ s g`. -/
theorem tendsto_deriv_ypr_zero (h : Standing P s) :
    Tendsto (deriv (ypr P s)) (𝓝[>] 0) (𝓝 (slope0 P s)) := by
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  rw [slope0_eq h]
  refine (tendsto_tker_X_zero hH (integrableOn_Hfun h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F hF using (deriv_ypr h.sel hH hF).symm

/-- **(1)** `Y'' + m Y' ≤ 0`, where `m` is the cumulative selectivity up to the critical age. -/
theorem second_order_inequality (h : Standing P s) (hu : UnimodalAt P astar) {F : ℝ}
    (hF : 0 < F) :
    deriv (deriv (ypr P s)) F + critMass P s astar * deriv (ypr P s) F ≤ 0 := by
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  rw [deriv2_ypr h.sel hH hF, deriv_ypr h.sel hH hF]
  exact lap_ineq hH (peak_Hfun h.sel hu (mass_ne_top h hu)) hF

/-- **(2)** `Y'` changes sign at most once, from `+` to `-`. -/
theorem deriv_sign_changes_once (h : Standing P s) (hu : UnimodalAt P astar) {F₁ F₂ : ℝ}
    (h1 : 0 < F₁) (h12 : F₁ ≤ F₂) :
    (deriv (ypr P s) F₁ ≤ 0 → deriv (ypr P s) F₂ ≤ 0) ∧
      (deriv (ypr P s) F₁ < 0 → deriv (ypr P s) F₂ < 0) := by
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  rw [deriv_ypr h.sel hH h1, deriv_ypr h.sel hH (lt_of_lt_of_le h1 h12)]
  exact sign_once hH (peak_Hfun h.sel hu (mass_ne_top h hu)) h1 h12

/-- **(2)** `Y'' ≤ 0` wherever `Y' ≥ 0`. -/
theorem concave_where_increasing (h : Standing P s) (hu : UnimodalAt P astar) {F : ℝ}
    (hF : 0 < F) (hY : 0 ≤ deriv (ypr P s) F) : deriv (deriv (ypr P s)) F ≤ 0 := by
  have h1 := second_order_inequality h hu hF
  have h2 : 0 ≤ critMass P s astar * deriv (ypr P s) F := mul_nonneg ENNReal.toReal_nonneg hY
  linarith

/-- **(3)** For `0 < x < 1` there is exactly one `F > 0` with `Y'(F) = x Y'(0+)`, and
`m F ≤ ln (1/x)`. -/
theorem reference_point (h : Standing P s) (hu : UnimodalAt P astar) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    (∃! F, 0 < F ∧ deriv (ypr P s) F = x * slope0 P s) ∧
      ∀ F, 0 < F → deriv (ypr P s) F = x * slope0 P s →
        critMass P s astar * F ≤ Real.log (1 / x) := by
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  have key := lap_Fx hH (integrableOn_Hfun h) (Hfun_integral_pos h)
    (peak_Hfun h.sel hu (mass_ne_top h hu)) hx0 hx1
  rw [← slope0_eq h] at key
  have e : ∀ F, (0 < F ∧ deriv (ypr P s) F = x * slope0 P s) ↔
      (0 < F ∧ tker (Hfun P s) X F = x * slope0 P s) := fun F =>
    and_congr_right fun hF => by rw [deriv_ypr h.sel hH hF]
  refine ⟨(existsUnique_congr e).mpr key.1, fun F hF hd => ?_⟩
  rw [deriv_ypr h.sel hH hF] at hd
  exact key.2 F hF hd

/-- **(3)** for `x = 1/10`: the reference point `F_{0.1}` satisfies `m F_{0.1} ≤ ln 10`. -/
theorem F01_bound (h : Standing P s) (hu : UnimodalAt P astar) :
    (∃! F, 0 < F ∧ deriv (ypr P s) F = (1 / 10) * slope0 P s) ∧
      ∀ F, 0 < F → deriv (ypr P s) F = (1 / 10) * slope0 P s →
        critMass P s astar * F ≤ Real.log 10 := by
  have key := reference_point h hu (x := 1 / 10) (by norm_num) (by norm_num)
  rwa [show (1:ℝ) / (1 / 10) = 10 by norm_num] at key

/-- **(4)** `Y` has a maximiser in `(0, ∞)` iff `h(u) = g(inf {a : S(a) > u})` is not almost
everywhere equal to a nonincreasing function on `(0, S(lam-))`; the maximiser is unique. -/
theorem maximiser_iff (h : Standing P s) (hu : UnimodalAt P astar) :
    ((∃ F, 0 < F ∧ IsMaxOn (ypr P s) (Ioi 0) F) ↔
        ¬ ∃ k : ℝ → ℝ, AntitoneOn k (clock P.lam s) ∧
          hclock P s =ᵐ[volume.restrict (clock P.lam s)] k) ∧
      ∀ F₁ F₂, 0 < F₁ → 0 < F₂ → IsMaxOn (ypr P s) (Ioi 0) F₁ → IsMaxOn (ypr P s) (Ioi 0) F₂ →
        F₁ = F₂ := by
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  have key := lap_max hH (integrableOn_Hfun h) (Hfun_integral_pos h)
    (peak_Hfun h.sel hu (mass_ne_top h hu))
  rw [ypr_eq_lapY h.sel]
  refine ⟨key.1.trans (not_congr ⟨?_, ?_⟩), key.2⟩
  · rintro ⟨k, hk, hke⟩
    refine ⟨k, hk.mono clock_subset_Ioi, ?_⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset (clock_subset_Ioi (P := P) (s := s)) hke
    filter_upwards [h1, ae_restrict_mem measurableSet_clock] with u hu1 hu2
    rw [← hu1, Hfun_of_mem hu2]; rfl
  · rintro ⟨k, hk, hke⟩
    classical
    refine ⟨(clock P.lam s).indicator fun u => max (k u) 0, ?_, ?_⟩
    · intro u hu0 v _ huv
      by_cases hv : v ∈ clock P.lam s
      · have hu' : u ∈ clock P.lam s :=
          ⟨hu0, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal huv) hv.2⟩
        rw [indicator_of_mem hv, indicator_of_mem hu']
        exact max_le_max (hk hu' hv huv) le_rfl
      · rw [indicator_of_notMem hv]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) u
    · have h1 := (ae_restrict_iff' measurableSet_clock).mp hke
      filter_upwards [ae_restrict_of_ae h1] with u hu1
      by_cases hu2 : u ∈ clock P.lam s
      · have h2 : 0 ≤ hclock P s u := biomass_nonneg (ageAt_spec h.sel P.lam_pos hu2).1
        rw [indicator_of_mem hu2, Hfun_of_mem hu2, ← hu1 hu2, max_eq_left h2]; rfl
      · rw [indicator_of_notMem hu2, Hfun_of_notMem hu2]

/-- **(4)**, last sentence: if `g` is strictly increasing before `astar`, a maximiser exists iff
`m > 0`. -/
theorem maximiser_iff_of_strictMono (h : Standing P s) (hu : UnimodalAt P astar)
    (hstr : StrictMonoOn (biomass P) {a | a ∈ ages P.lam ∧ ENNReal.ofReal a < astar}) :
    (∃ F, 0 < F ∧ IsMaxOn (ypr P s) (Ioi 0) F) ↔ 0 < critMass P s astar := by
  have hfin := mass_ne_top h hu
  have hpk := peak_Hfun h.sel hu hfin
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  have key := (lap_max hH (integrableOn_Hfun h) (Hfun_integral_pos h) hpk).1
  rw [ypr_eq_lapY h.sel, key]
  set m := critMass P s astar with hm
  constructor
  · intro hna
    refine lt_of_le_of_ne hpk.nonneg fun h0 => hna ⟨Hfun P s, ?_, Filter.EventuallyEq.rfl⟩
    rw [h0]; exact hpk.down
  · rintro hm0 ⟨k, hk, hke⟩
    have hsm : StrictMonoOn (Hfun P s) (Ioo 0 m) := by
      intro u hu0 v hv0 huv
      have cu := up_clock hu hu0.1
        ((ENNReal.ofReal_lt_iff_lt_toReal hu0.1.le hfin).mpr hu0.2)
      have cv := up_clock hu hv0.1
        ((ENNReal.ofReal_lt_iff_lt_toReal hv0.1.le hfin).mpr hv0.2)
      rw [Hfun_of_mem cu.1, Hfun_of_mem cv.1]
      exact hstr
        ⟨(ageAt_spec h.sel P.lam_pos cu.1).1,
          (ageAt_between h.sel P.lam_pos cu.1 cu.2.1 cu.2.2).2⟩
        ⟨(ageAt_spec h.sel P.lam_pos cv.1).1,
          (ageAt_between h.sel P.lam_pos cv.1 cv.2.1 cv.2.2).2⟩
        (ageAt_strictMono h.sel P.lam_pos cu.1 cv.1 huv)
    have hae := (ae_restrict_iff' measurableSet_Ioi).mp hke
    have pick : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ u ∈ Ioo a b, Hfun P s u = k u := by
      intro a b ha hab
      by_contra hc
      push Not at hc
      have hnull : volume (Ioo a b) = 0 := by
        refine measure_mono_null (fun u hu1 => ?_) (ae_iff.mp hae)
        exact fun himp => hc u hu1 (himp (lt_of_le_of_lt ha hu1.1))
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
      linarith
    obtain ⟨u, hu1, hue⟩ := pick 0 (m / 2) le_rfl (by linarith)
    obtain ⟨v, hv1, hve⟩ := pick (m / 2) m (by linarith) (by linarith)
    have huv : u < v := lt_trans hu1.2 hv1.1
    have hu0 : 0 < u := hu1.1
    have hv0 : 0 < v := hu0.trans huv
    have h1 := hsm ⟨hu0, by linarith [hu1.2]⟩ ⟨hv0, hv1.2⟩ huv
    have h2 := hk (mem_Ioi.mpr hu0) (mem_Ioi.mpr hv0) huv.le
    rw [hue, hve] at h1
    linarith

/-- **(5)** Ages split at `0 = c 0 ≤ c 1 ≤ ... ≤ c (2n) = lam`, with `g` nondecreasing on
`(c (2i), c (2i+1))` and nonincreasing on `(c (2i+1), c (2i+2))`: at most `n` local maxima. -/
theorem local_maxima_le (h : Standing P s) {n : ℕ} {c : ℕ → ℝ≥0∞} (hc : Monotone c)
    (hc0 : c 0 = 0) (hcn : c (2 * n) = P.lam)
    (hup : ∀ i < n, MonotoneOn (biomass P) {a | a ∈ ages P.lam ∧
      c (2 * i) < ENNReal.ofReal a ∧ ENNReal.ofReal a < c (2 * i + 1)})
    (hdown : ∀ i < n, AntitoneOn (biomass P) {a | a ∈ ages P.lam ∧
      c (2 * i + 1) < ENNReal.ofReal a ∧ ENNReal.ofReal a < c (2 * i + 2)})
    (T : Finset ℝ) (hT : ∀ F ∈ T, 0 < F ∧ IsLocalMax (ypr P s) F) : T.card ≤ n := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [mul_zero, hc0] at hcn
      exact absurd hcn P.lam_pos.ne
    · exact hn
  obtain ⟨B, hH⟩ := exists_boundedWeight h.sel h.bounded
  set N := 2 * n - 1 with hN
  set fin : ℕ → Prop := fun k => mass P.lam s (c k) ≠ ⊤ with hfin
  set j := Nat.findGreatest fin N with hj
  have fin0 : fin 0 := by simp only [hfin, hc0, mass_zero]; exact ENNReal.zero_ne_top
  have hjfin : mass P.lam s (c j) ≠ ⊤ := Nat.findGreatest_spec (P := fin) (Nat.zero_le N) fin0
  have hjN : j ≤ N := Nat.findGreatest_le N
  have hfinle : ∀ k ≤ j, mass P.lam s (c k) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hjfin (mass_mono (hc hk))
  set d : ℕ → ℝ := fun k => (mass P.lam s (c (min k j))).toReal with hd
  have hU : mass P.lam s (c (2 * n)) = mass P.lam s P.lam := by rw [hcn]
  have hleU : ∀ k ≤ 2 * n, mass P.lam s (c k) ≤ mass P.lam s P.lam := fun k hk =>
    hU ▸ mass_mono (hc hk)
  have hnext : mass P.lam s (c (j + 1)) = mass P.lam s P.lam := by
    rcases hjN.lt_or_eq with hlt | heq
    · have htop : mass P.lam s (c (j + 1)) = ⊤ := by
        by_contra hne
        exact Nat.findGreatest_is_greatest (P := fin) (n := N) (Nat.lt_succ_self j) hlt hne
      have := hleU (j + 1) (by omega)
      rw [htop] at this ⊢
      exact (top_le_iff.mp this).symm
    · rw [show j + 1 = 2 * n by omega]; exact hU
  have inside : ∀ k < 2 * n, ∀ u, 0 < u → (mass P.lam s (c k)).toReal < u →
      mass P.lam s (c k) ≠ ⊤ → ENNReal.ofReal u < mass P.lam s (c (k + 1)) →
      u ∈ clock P.lam s ∧ mass P.lam s (c k) < ENNReal.ofReal u ∧
        ENNReal.ofReal u < mass P.lam s (c (k + 1)) := by
    intro k hk u hu0 hu1 hu2 hu3
    exact ⟨⟨hu0, lt_of_lt_of_le hu3 (hleU (k + 1) hk)⟩,
      (ENNReal.lt_ofReal_iff_toReal_lt hu2).mpr hu1, hu3⟩
  have hpat : Pattern (Hfun P s) d N := by
    have dlt : ∀ k < N, k < j → ∀ u ∈ Ioo (d k) (d (k + 1)), u ∈ clock P.lam s ∧
        mass P.lam s (c k) < ENNReal.ofReal u ∧ ENNReal.ofReal u < mass P.lam s (c (k + 1)) := by
      intro k hk hkj u hu
      have e1 : d k = (mass P.lam s (c k)).toReal := by simp only [hd, min_eq_left hkj.le]
      have e2 : d (k + 1) = (mass P.lam s (c (k + 1))).toReal := by
        simp only [hd, min_eq_left (Nat.succ_le_of_lt hkj)]
      rw [e1, e2] at hu
      have hu0 : 0 < u := lt_of_le_of_lt ENNReal.toReal_nonneg hu.1
      exact inside k (by omega) u hu0 hu.1 (hfinle k hkj.le)
        ((ENNReal.ofReal_lt_iff_lt_toReal hu0.le (hfinle (k + 1) hkj)).mpr hu.2)
    have dge : ∀ k, j ≤ k → Ioo (d k) (d (k + 1)) = ∅ := by
      intro k hk
      have : d k = d (k + 1) := by
        simp only [hd, min_eq_right hk, min_eq_right (le_trans hk (Nat.le_succ k))]
      rw [this, Ioo_self]
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact ENNReal.toReal_mono (hfinle _ (min_le_right _ _))
        (mass_mono (hc (min_le_min hab le_rfl)))
    · simp only [hd, Nat.zero_min, hc0, mass_zero, ENNReal.toReal_zero]
    · intro k hk he
      rcases lt_or_ge k j with hkj | hkj
      · obtain ⟨i, hi⟩ := he
        have hk2 : k = 2 * i := by omega
        have hin : i < n := by omega
        have hm := hup i hin
        rw [← hk2] at hm
        exact Hfun_monotoneOn h.sel hm (dlt k hk hkj)
      · rw [dge k hkj]; exact fun a ha => ha.elim
    · intro k hk ho
      rcases lt_or_ge k j with hkj | hkj
      · obtain ⟨i, hi⟩ := ho
        have hin : i < n := by omega
        have hm := hdown i hin
        rw [← hi, show 2 * i + 2 = k + 1 by omega] at hm
        exact Hfun_antitoneOn h.sel hm (dlt k hk hkj)
      · rw [dge k hkj]; exact fun a ha => ha.elim
    · have edN : d N = (mass P.lam s (c j)).toReal := by simp only [hd, min_eq_right hjN]
      rw [edN]
      have tail : ∀ u, (mass P.lam s (c j)).toReal < u → ENNReal.ofReal u < mass P.lam s P.lam →
          u ∈ clock P.lam s ∧ mass P.lam s (c j) < ENNReal.ofReal u ∧
            ENNReal.ofReal u < mass P.lam s (c (j + 1)) := by
        intro u hu1 hu2
        have hu0 : 0 < u := lt_of_le_of_lt ENNReal.toReal_nonneg hu1
        exact inside j (by omega) u hu0 hu1 hjfin (hnext ▸ hu2)
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hji : j = 2 * i := by omega
        have hjlt : j < N := by omega
        have hUtop : mass P.lam s P.lam = ⊤ := by
          rw [← hnext]
          by_contra hne
          exact Nat.findGreatest_is_greatest (P := fin) (n := N) (Nat.lt_succ_self j) hjlt hne
        have hm := hup i (by omega)
        rw [← hji] at hm
        have hmono : MonotoneOn (Hfun P s) (Ioi (mass P.lam s (c j)).toReal) :=
          Hfun_monotoneOn h.sel hm fun u hu =>
            tail u hu (by rw [hUtop]; exact ENNReal.ofReal_lt_top)
        have hz := eq_zero_of_monotone_tail hH.nonneg hmono
          ((integrableOn_Hfun h).mono_set (Ioi_subset_Ioi ENNReal.toReal_nonneg))
        intro u hu v hv _
        rw [hz u hu, hz v hv]
      · have hm := hdown i (by omega)
        rw [← hi, show 2 * i + 2 = j + 1 by omega] at hm
        intro u hu v hv huv
        by_cases hvc : v ∈ clock P.lam s
        · have han : AntitoneOn (Hfun P s) (Ioc (mass P.lam s (c j)).toReal v) :=
            Hfun_antitoneOn h.sel hm fun w hw =>
              tail w hw.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hw.2) hvc.2)
          exact han ⟨hu, huv⟩ ⟨hv, le_rfl⟩ huv
        · rw [Hfun_of_notMem hvc]; exact Hfun_nonneg h.sel u
  rw [ypr_eq_lapY h.sel] at hT
  exact lap_count hH (integrableOn_Hfun h) (Hfun_integral_pos h) hn hpat T hT

end Main

/-! ## Sharpness of `m F_x ≤ ln (1/x)` -/

/-- For every `m > 0`: `s = 1`, `M = 0`, weight `1` up to age `m` and `0` afterwards gives
`m F_x = ln (1/x)`, so the bound in (3) cannot be improved. -/
theorem reference_point_sharp {m : ℝ} (hm : 0 < m) :
    ∃ (P : Stock) (s : ℝ → ℝ) (astar : ℝ≥0∞), Standing P s ∧ UnimodalAt P astar ∧
      critMass P s astar = m ∧ ∀ x F : ℝ, 0 < F → deriv (ypr P s) F = x * slope0 P s →
        m * F = Real.log (1 / x) := by
  classical
  set P : Stock :=
    { lam := ⊤
      M := fun _ => 0
      w := (Iic m).indicator fun _ => 1
      lam_pos := ENNReal.zero_lt_top
      M_nonneg := fun _ _ => le_rfl
      M_int := (integrable_zero ℝ ℝ volume).locallyIntegrable.locallyIntegrableOn _
      w_nonneg := fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
      w_meas := measurable_const.indicator measurableSet_Iic } with hP
  set s : ℝ → ℝ := fun _ => 1 with hsdef
  have hg : ∀ a, biomass P a = (Iic m).indicator (fun _ => (1:ℝ)) a := by
    intro a; simp [biomass, hP]
  have hages : ages P.lam = Ici 0 := by
    ext a; simp [ages, hP]
  have hsel : IsSelectivity P.lam s :=
    ⟨fun _ _ => zero_le_one, continuousOn_const.locallyIntegrableOn measurableSet_ages⟩
  have hS : ∀ a, cumSel s a = a := by
    intro a; simp [cumSel, hsdef]
  have hInter : Ici (0:ℝ) ∩ Iic m = Icc 0 m := Ici_inter_Iic
  have hmem : ∀ a, 0 ≤ a → a ∈ ages P.lam := fun a ha => by rw [hages]; exact ha
  have hslope : slope0 P s = m := by
    unfold slope0
    have e : (fun a => s a * biomass P a) = (Iic m).indicator (fun _ => (1:ℝ)) := by
      funext a; rw [hg, hsdef, one_mul]
    rw [hages, e, setIntegral_indicator measurableSet_Iic, hInter, setIntegral_const,
      Real.volume_real_Icc_of_le hm.le, sub_zero, smul_eq_mul, mul_one]
  have hStanding : Standing P s := by
    refine ⟨hsel, ⟨1, ?_⟩, ?_, by rw [hslope]; exact hm⟩
    · rintro y ⟨a, _, rfl⟩
      rw [hg]; exact indicator_le_self' (fun _ _ => zero_le_one) a
    · have e : (fun a => s a * biomass P a) = (Iic m).indicator (fun _ => (1:ℝ)) := by
        funext a; rw [hg, hsdef, one_mul]
      rw [hages, e]
      unfold IntegrableOn
      rw [integrable_indicator_iff measurableSet_Iic]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, hInter]
      exact (continuous_const (y := (1:ℝ))).integrableOn_Icc
  have huni : UnimodalAt P (ENNReal.ofReal m) := by
    refine ⟨le_top, ?_, ?_⟩
    · intro a ha b hb _
      have h1 : a ≤ m := ((ENNReal.ofReal_lt_ofReal_iff hm).mp ha.2).le
      have h2 : b ≤ m := ((ENNReal.ofReal_lt_ofReal_iff hm).mp hb.2).le
      rw [hg, hg, indicator_of_mem (show a ∈ Iic m from h1),
        indicator_of_mem (show b ∈ Iic m from h2)]
    · intro a ha b hb _
      have h1 : ¬ a ≤ m := not_le.mpr (ENNReal.ofReal_lt_ofReal_iff'.mp ha.2).1
      have h2 : ¬ b ≤ m := not_le.mpr (ENNReal.ofReal_lt_ofReal_iff'.mp hb.2).1
      rw [hg, hg, indicator_of_notMem (show a ∉ Iic m from h1),
        indicator_of_notMem (show b ∉ Iic m from h2)]
  have hcrit : critMass P s (ENNReal.ofReal m) = m := by
    unfold critMass
    rw [mass_ofReal hsel (hmem m hm.le), hS, ENNReal.toReal_ofReal hm.le]
  have hY : ypr P s = fun F => 1 - Real.exp (-(F * m)) := by
    funext F
    have e : (fun a => F * s a * biomass P a * Real.exp (-(F * cumSel s a)))
        = (Iic m).indicator (fun a => F * Real.exp (-(F * a))) := by
      funext a
      rw [hg, hS, hsdef]
      by_cases ha : a ∈ Iic m <;> simp [ha]
    unfold ypr
    rw [hages, e, setIntegral_indicator measurableSet_Iic, hInter,
      integral_Icc_eq_integral_Ioo, integral_exp_neg_mul hm.le, mul_zero, neg_zero,
      Real.exp_zero]
  refine ⟨P, s, ENNReal.ofReal m, hStanding, huni, hcrit, fun x F _ hd => ?_⟩
  have hD : HasDerivAt (ypr P s) (m * Real.exp (-(F * m))) F := by
    rw [hY]
    have h1 : HasDerivAt (fun F : ℝ => -(F * m)) (-m) F :=
      (((hasDerivAt_id F).mul_const m).neg).congr_deriv (by ring)
    exact ((h1.exp).const_sub 1).congr_deriv (by ring)
  rw [hD.deriv, hslope, mul_comm x] at hd
  have hx : x = Real.exp (-(F * m)) := (mul_left_cancel₀ hm.ne' hd).symm
  rw [hx, one_div, Real.log_inv, Real.log_exp]; ring

/-! ## Quasi-concavity -/

lemma quasiconcaveOn_of_three {t : Set ℝ} (ht : t.OrdConnected) {f : ℝ → ℝ}
    (h : ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x < y → y < z → min (f x) (f z) ≤ f y) :
    QuasiconcaveOn ℝ t f := by
  intro r
  refine OrdConnected.convex ⟨fun x hx z hz y hy => ?_⟩
  have hyt : y ∈ t := ht.out hx.1 hz.1 hy
  refine ⟨hyt, ?_⟩
  rcases hy.1.lt_or_eq with h1 | h1
  · rcases hy.2.lt_or_eq with h2 | h2
    · exact le_trans (le_min hx.2 hz.2) (h x hx.1 y hyt z hz.1 h1 h2)
    · rw [h2]; exact hz.2
  · rw [← h1]; exact hx.2

lemma three_of_quasiconcaveOn {t : Set ℝ} {f : ℝ → ℝ} (h : QuasiconcaveOn ℝ t f) {x y z : ℝ}
    (hx : x ∈ t) (hz : z ∈ t) (hxy : x ≤ y) (hyz : y ≤ z) : min (f x) (f z) ≤ f y :=
  (((h (min (f x) (f z))).ordConnected).out ⟨hx, min_le_left _ _⟩ ⟨hz, min_le_right _ _⟩
    ⟨hxy, hyz⟩).2

/-- A quasi-concave cohort biomass is nondecreasing and then nonincreasing. -/
theorem exists_unimodalAt_of_quasiconcaveOn {P : Stock}
    (hq : QuasiconcaveOn ℝ (ages P.lam) (biomass P)) : ∃ astar, UnimodalAt P astar := by
  set D := {y | y ∈ ages P.lam ∧ ∃ x ∈ ages P.lam, x < y ∧ biomass P y < biomass P x} with hD
  refine ⟨sInf (insert P.lam (ENNReal.ofReal '' D)), sInf_le (mem_insert _ _), ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hn
    push Not at hn
    have hlt : x < y := lt_of_le_of_ne hxy fun e => by rw [e] at hn; exact lt_irrefl _ hn
    have hyD : y ∈ D := ⟨hy.1, x, hx.1, hlt, hn⟩
    exact absurd hy.2 (not_lt.mpr
      (sInf_le (mem_insert_of_mem _ (mem_image_of_mem _ hyD))))
  · intro x hx y hy hxy
    obtain ⟨d, hd, hdx⟩ := sInf_lt_iff.mp hx.2
    rcases hd with rfl | ⟨y0, ⟨hy0, x0, hx0, h01, hdrop⟩, rfl⟩
    · exact absurd hx.1.2 (not_lt.mpr hdx.le)
    have hy0x : y0 < x := (ENNReal.ofReal_lt_ofReal_iff'.mp hdx).1
    by_contra hn
    push Not at hn
    have hlt : x < y := lt_of_le_of_ne hxy fun e => by rw [e] at hn; exact lt_irrefl _ hn
    have h1 := three_of_quasiconcaveOn hq hx0 hx.1 h01.le hy0x.le
    have h2 := three_of_quasiconcaveOn hq hy0 hy.1 hy0x.le hlt.le
    have h3 := three_of_quasiconcaveOn hq hx0 hy.1 h01.le (hy0x.trans hlt).le
    have e1 : biomass P x ≤ biomass P y0 := by
      rcases min_le_iff.mp h1 with h | h
      · exact absurd h (not_le.mpr hdrop)
      · exact h
    have e2 : biomass P y0 ≤ biomass P x := by
      rcases min_le_iff.mp h2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hn)
    rcases min_le_iff.mp h3 with h | h
    · exact absurd h (not_le.mpr hdrop)
    · exact absurd (lt_of_le_of_lt (h.trans e2) hn) (lt_irrefl _)

/-- With a bounded, quasi-concave cohort biomass, `Y` is quasi-concave for every selectivity, also
when `∫ s g` is zero or infinite. -/
theorem quasiconcaveOn_ypr {P : Stock} {s : ℝ → ℝ} (hs : IsSelectivity P.lam s)
    (hb : BddAbove (biomass P '' ages P.lam))
    (hq : QuasiconcaveOn ℝ (ages P.lam) (biomass P)) : QuasiconcaveOn ℝ (Ioi 0) (ypr P s) := by
  obtain ⟨astar, hu⟩ := exists_unimodalAt_of_quasiconcaveOn hq
  obtain ⟨B, hH⟩ := exists_boundedWeight hs hb
  rw [ypr_eq_lapY hs]
  refine quasiconcaveOn_of_three ordConnected_Ioi fun x hx y hy z _ hxy hyz => ?_
  have hx0 : (0:ℝ) < x := hx
  have hy0 : (0:ℝ) < y := hy
  have hc : ∀ t ⊆ Ioi (0:ℝ), ContinuousOn (lapY (Hfun P s)) t := fun t ht F hF =>
    (hasDerivAt_lapY hH (ht hF)).continuousAt.continuousWithinAt
  by_cases hfin : mass P.lam s astar = ⊤
  · have hmono : MonotoneOn (Hfun P s) (Ioi 0) :=
      Hfun_monotoneOn hs (up_block hu) fun u hu0 =>
        up_clock hu hu0 (by rw [hfin]; exact ENNReal.ofReal_lt_top)
    have rescale : ∀ F : ℝ, 0 < F → lapY (Hfun P s) F
        = ∫ t in Ioi (0:ℝ), Real.exp (-t) * Hfun P s (F⁻¹ * t) := by
      intro F hF
      have h := integral_comp_mul_left_Ioi
        (fun u => Real.exp (-(F * u)) * Hfun P s u) 0 (inv_pos.mpr hF)
      rw [mul_zero, inv_inv, smul_eq_mul] at h
      simp only [mul_inv_cancel_left₀ hF.ne'] at h
      rw [h, lapY_eq_integral, ← integral_const_mul]
      congr 1; funext u; ring
    have hint : ∀ F : ℝ, IntegrableOn
        (fun t => Real.exp (-t) * Hfun P s (F⁻¹ * t)) (Ioi 0) := by
      intro F
      refine Integrable.mul_bdd (c := B) (integrableOn_exp_neg_Ioi 0)
        (hH.meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (hH.nonneg _)]; exact hH.le _
    have key : lapY (Hfun P s) y ≤ lapY (Hfun P s) x := by
      rw [rescale y hy0, rescale x hx0]
      refine setIntegral_mono_on (hint y) (hint x) measurableSet_Ioi fun t ht => ?_
      have ht0 : (0:ℝ) < t := ht
      refine mul_le_mul_of_nonneg_left (hmono ?_ ?_ ?_) (Real.exp_pos _).le
      · exact mul_pos (inv_pos.mpr hy0) ht0
      · exact mul_pos (inv_pos.mpr hx0) ht0
      · exact mul_le_mul_of_nonneg_right (inv_anti₀ hx0 hxy.le) ht0.le
    have key2 : lapY (Hfun P s) z ≤ lapY (Hfun P s) y := by
      have hz0 : (0:ℝ) < z := hy0.trans hyz
      rw [rescale z hz0, rescale y hy0]
      refine setIntegral_mono_on (hint z) (hint y) measurableSet_Ioi fun t ht => ?_
      have ht0 : (0:ℝ) < t := ht
      refine mul_le_mul_of_nonneg_left (hmono ?_ ?_ ?_) (Real.exp_pos _).le
      · exact mul_pos (inv_pos.mpr hz0) ht0
      · exact mul_pos (inv_pos.mpr hy0) ht0
      · exact mul_le_mul_of_nonneg_right (inv_anti₀ hy0 hyz.le) ht0.le
    exact le_trans (min_le_right _ _) key2
  · have hpk := peak_Hfun hs hu hfin
    by_cases hd : 0 ≤ tker (Hfun P s) X y
    · have hsub : Icc x y ⊆ Ioi 0 := fun F hF => lt_of_lt_of_le hx0 hF.1
      have hmon : MonotoneOn (lapY (Hfun P s)) (Icc x y) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc _ hsub)
          (f' := tker (Hfun P s) X) (fun F hF => ?_) fun F hF => ?_
        · exact (hasDerivAt_lapY hH (hsub (interior_subset hF))).hasDerivWithinAt
        · rw [interior_Icc] at hF
          by_contra hn
          push Not at hn
          exact absurd ((sign_once hH hpk (hx0.trans hF.1) hF.2.le).2 hn) (not_lt.mpr hd)
      exact le_trans (min_le_left _ _)
        (hmon (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy.le)
    · push Not at hd
      have hsub : Icc y z ⊆ Ioi 0 := fun F hF => lt_of_lt_of_le hy0 hF.1
      have hanti : AntitoneOn (lapY (Hfun P s)) (Icc y z) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc _ hsub)
          (f' := tker (Hfun P s) X) (fun F hF => ?_) fun F hF => ?_
        · exact (hasDerivAt_lapY hH (hsub (interior_subset hF))).hasDerivWithinAt
        · rw [interior_Icc] at hF
          exact (sign_once hH hpk hy0 hF.1.le).1 hd.le
      exact le_trans (min_le_right _ _)
        (hanti (left_mem_Icc.mpr hyz.le) (right_mem_Icc.mpr hyz.le) hyz.le)

/-! ## (6) The converse: three age blocks -/

/-- Selectivity `ε²`, `ε`, `1` on the age blocks of width `d` starting at `x₁`, `x₂`, `x₃`, and
zero elsewhere. -/
noncomputable def threeBlocks (x₁ x₂ x₃ d ε : ℝ) (a : ℝ) : ℝ :=
  (Icc x₁ (x₁ + d)).indicator (fun _ => ε ^ 2) a + (Icc x₂ (x₂ + d)).indicator (fun _ => ε) a
    + (Icc x₃ (x₃ + d)).indicator (fun _ => (1:ℝ)) a

lemma intervalIntegrable_block (x d c a b : ℝ) :
    IntervalIntegrable ((Icc x (x + d)).indicator fun _ => c) volume a b :=
  have h : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  ⟨h.1.indicator measurableSet_Icc, h.2.indicator measurableSet_Icc⟩

lemma integral_block {x d c a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    ∫ t in (0:ℝ)..a, (Icc x (x + d)).indicator (fun _ => c) t
      = c * max (min a (x + d) - x) 0 := by
  rw [intervalIntegral.integral_of_le ha, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  have h : (Ioc 0 a ∩ Icc x (x + d) : Set ℝ) =ᵐ[volume] (Ioc x (min a (x + d)) : Set ℝ) := by
    have h1 : (Ioc 0 a ∩ Icc x (x + d) : Set ℝ) =ᵐ[volume] (Ioc 0 a ∩ Ioc x (x + d) : Set ℝ) :=
      ae_eq_set_inter (ae_eq_refl _) (Ioc_ae_eq_Icc (μ := volume)).symm
    rwa [Ioc_inter_Ioc, max_eq_right hx] at h1
  rw [measureReal_congr h, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']

lemma cumSel_threeBlocks {x₁ x₂ x₃ d ε a : ℝ} (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃)
    (ha : 0 ≤ a) : cumSel (threeBlocks x₁ x₂ x₃ d ε) a
      = ε ^ 2 * max (min a (x₁ + d) - x₁) 0 + ε * max (min a (x₂ + d) - x₂) 0
        + 1 * max (min a (x₃ + d) - x₃) 0 := by
  unfold cumSel threeBlocks
  rw [intervalIntegral.integral_add ((intervalIntegrable_block _ _ _ _ _).add
    (intervalIntegrable_block _ _ _ _ _)) (intervalIntegrable_block _ _ _ _ _),
    intervalIntegral.integral_add (intervalIntegrable_block _ _ _ _ _)
      (intervalIntegrable_block _ _ _ _ _),
    integral_block h1 ha, integral_block h2 ha, integral_block h3 ha]

/-- Bounds for the contribution of one block. -/
lemma block_bounds {g : ℝ → ℝ} {x d c Q F lo hi : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hg : ContinuousOn g (Icc x (x + d))) (hb : ∀ a ∈ Icc x (x + d), lo ≤ g a ∧ g a ≤ hi) :
    lo * (Real.exp (-(F * Q)) - Real.exp (-(F * (Q + c * d))))
        ≤ ∫ a in Icc x (x + d), F * c * g a * Real.exp (-(F * (Q + c * (a - x)))) ∧
      ∫ a in Icc x (x + d), F * c * g a * Real.exp (-(F * (Q + c * (a - x))))
        ≤ hi * (Real.exp (-(F * Q)) - Real.exp (-(F * (Q + c * d)))) := by
  set e : ℝ → ℝ := fun a => F * c * Real.exp (-(F * (Q + c * (a - x)))) with he
  have hec : Continuous e := by
    rw [he]; fun_prop
  have htot : ∫ a in Icc x (x + d), e a
      = Real.exp (-(F * Q)) - Real.exp (-(F * (Q + c * d))) := by
    have hD : ∀ a, HasDerivAt (fun a => -Real.exp (-(F * (Q + c * (a - x))))) (e a) a := by
      intro a
      have h1 : HasDerivAt (fun a : ℝ => -(F * (Q + c * (a - x)))) (-(F * c)) a :=
        ((((((hasDerivAt_id a).sub_const x).const_mul c).const_add Q).const_mul F).neg).congr_deriv
          (by ring)
      exact (h1.exp.neg).congr_deriv (by simp only [he]; ring)
    rw [integral_Icc_eq_integral_Ioo, integral_Ioo_deriv hD hec (le_add_of_nonneg_right hd),
      sub_self, mul_zero, add_zero, add_sub_cancel_left]
    ring
  have e1 : (fun a => F * c * g a * Real.exp (-(F * (Q + c * (a - x)))))
      = fun a => g a * e a := by
    funext a; simp only [he]; ring
  have hint : IntegrableOn (fun a => g a * e a) (Icc x (x + d)) :=
    (hg.mul hec.continuousOn).integrableOn_Icc
  have henn : ∀ a, 0 ≤ e a := fun a => mul_nonneg (mul_nonneg hF hc) (Real.exp_pos _).le
  rw [e1, ← htot, ← integral_const_mul, ← integral_const_mul]
  constructor
  · exact setIntegral_mono_on (hec.integrableOn_Icc.const_mul lo) hint measurableSet_Icc
      fun a ha => mul_le_mul_of_nonneg_right (hb a ha).1 (henn a)
  · exact setIntegral_mono_on hint (hec.integrableOn_Icc.const_mul hi) measurableSet_Icc
      fun a ha => mul_le_mul_of_nonneg_right (hb a ha).2 (henn a)

/-- **(6)** If `g` is continuous and bounded but not quasi-concave, then some selectivity with
`0 ≤ s ≤ 1`, supported on three age blocks, gives a yield per recruit which is not
quasi-concave. -/
theorem converse_three_blocks (P : Stock) (hg : ContinuousOn (biomass P) (ages P.lam))
    (hb : BddAbove (biomass P '' ages P.lam))
    (hnq : ¬ QuasiconcaveOn ℝ (ages P.lam) (biomass P)) :
    ∃ x₁ x₂ x₃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ε < 1 ∧ 0 ≤ x₁ ∧ x₁ + d < x₂ ∧ x₂ + d < x₃ ∧
      x₃ + d ∈ ages P.lam ∧ Measurable (threeBlocks x₁ x₂ x₃ d ε) ∧
      (∀ a, 0 ≤ threeBlocks x₁ x₂ x₃ d ε a ∧ threeBlocks x₁ x₂ x₃ d ε a ≤ 1) ∧
      Standing P (threeBlocks x₁ x₂ x₃ d ε) ∧
      ¬ QuasiconcaveOn ℝ (Ioi 0) (ypr P (threeBlocks x₁ x₂ x₃ d ε)) := by
  classical
  obtain ⟨a₁, ha1, a₂, ha2, a₃, ha3, h12, h23, hdip⟩ :
      ∃ a₁ ∈ ages P.lam, ∃ a₂ ∈ ages P.lam, ∃ a₃ ∈ ages P.lam, a₁ < a₂ ∧ a₂ < a₃ ∧
        biomass P a₂ < min (biomass P a₁) (biomass P a₃) := by
    by_contra hc
    push Not at hc
    exact hnq (quasiconcaveOn_of_three ordConnected_ages
      fun x hx y hy z hz hxy hyz => hc x hx y hy z hz hxy hyz)
  set g₁ := biomass P a₁ with hg1
  set g₂ := biomass P a₂ with hg2
  set g₃ := biomass P a₃ with hg3
  have hg20 : 0 ≤ g₂ := biomass_nonneg ha2
  set η := (min g₁ g₃ - g₂) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : g₂ + 4 * η ≤ g₁ := by have := min_le_left g₁ g₃; rw [hη]; linarith
  have hη3 : g₂ + 4 * η ≤ g₃ := by have := min_le_right g₁ g₃; rw [hη]; linarith
  have near : ∀ x ∈ ages P.lam, ∃ δ > 0, ∀ a ∈ ages P.lam, dist a x < δ →
      dist (biomass P a) (biomass P x) < η := fun x hx =>
    Metric.continuousOn_iff.mp hg x hx η hη0
  obtain ⟨δ1, hδ1, n1⟩ := near a₁ ha1
  obtain ⟨δ2, hδ2, n2⟩ := near a₂ ha2
  obtain ⟨δ3, hδ3, n3⟩ := near a₃ ha3
  obtain ⟨b, hbm, h3b⟩ := exists_gt_mem_ages ha3
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, d < δ1 ∧ d < δ2 ∧ d < δ3 ∧ d < a₂ - a₁ ∧ d < a₃ - a₂ ∧
      d < b - a₃ := by
    have small : ∀ r : ℝ, 0 < r → ∀ᶠ d in 𝓝[>] (0:ℝ), d < r := fun r hr =>
      nhdsWithin_le_nhds (eventually_lt_nhds hr)
    have := (small δ1 hδ1).and ((small δ2 hδ2).and ((small δ3 hδ3).and
      ((small _ (sub_pos.mpr h12)).and ((small _ (sub_pos.mpr h23)).and
        (small _ (sub_pos.mpr h3b))))))
    obtain ⟨d, h, h0⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h0, h⟩
  obtain ⟨d1, d2, d3, d12, d23, d3b⟩ := hd
  have h1d : a₁ + d < a₂ := by linarith
  have h2d : a₂ + d < a₃ := by linarith
  have h3d : a₃ + d ∈ ages P.lam := mem_ages_of_le hbm (by linarith [ha3.1]) (by linarith)
  have h1dm : a₁ + d ∈ ages P.lam := mem_ages_of_le ha2 (by linarith [ha1.1]) h1d.le
  have h2dm : a₂ + d ∈ ages P.lam := mem_ages_of_le ha3 (by linarith [ha2.1]) h2d.le
  have sub1 : Icc a₁ (a₁ + d) ⊆ ages P.lam := fun a ha =>
    mem_ages_of_le h1dm (le_trans ha1.1 ha.1) ha.2
  have sub2 : Icc a₂ (a₂ + d) ⊆ ages P.lam := fun a ha =>
    mem_ages_of_le h2dm (le_trans ha2.1 ha.1) ha.2
  have sub3 : Icc a₃ (a₃ + d) ⊆ ages P.lam := fun a ha =>
    mem_ages_of_le h3d (le_trans ha3.1 ha.1) ha.2
  have bounds : ∀ x δ : ℝ, d < δ → Icc x (x + d) ⊆ ages P.lam →
      (∀ a ∈ ages P.lam, dist a x < δ → dist (biomass P a) (biomass P x) < η) →
      ∀ a ∈ Icc x (x + d), biomass P x - η ≤ biomass P a ∧ biomass P a ≤ biomass P x + η := by
    intro x δ hdδ hsub hn a ha
    have h1 : dist a x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha.1)]; linarith [ha.2]
    have h2 := hn a (hsub ha) h1
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have b1 := bounds a₁ δ1 d1 sub1 n1
  have b2 := bounds a₂ δ2 d2 sub2 n2
  have b3 := bounds a₃ δ3 d3 sub3 n3
  rw [← hg1] at b1
  rw [← hg2] at b2
  rw [← hg3] at b3
  -- the large parameter `K`, with `ε = 1 / K ^ 2`
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K : ℝ, 1 < K ∧
      (g₁ + η) * K⁻¹ + (g₂ + η) + (g₃ + η) * Real.exp (-K) < (g₁ - η) * (1 - Real.exp (-K)) ∧
      (g₁ + η) * K⁻¹ + (g₂ + η) + (g₃ + η) * Real.exp (-K)
        < (g₃ - η) * (Real.exp (-(K⁻¹ + K⁻¹ ^ 3)) - Real.exp (-K)) := by
    have e1 : Tendsto (fun K : ℝ => Real.exp (-K)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have e2 : Tendsto (fun K : ℝ => K⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have e3 : Tendsto (fun K : ℝ => Real.exp (-(K⁻¹ + K⁻¹ ^ 3))) atTop (𝓝 1) := by
      have := ((e2.add (e2.pow 3)).neg).rexp
      simpa using this
    have lhs := ((e2.const_mul (g₁ + η)).add_const (g₂ + η)).add (e1.const_mul (g₃ + η))
    have r1 := (e1.const_sub 1).const_mul (g₁ - η)
    have r3 := (e3.sub e1).const_mul (g₃ - η)
    have l1 := lhs.eventually_lt r1 (by linarith)
    have l3 := lhs.eventually_lt r3 (by linarith)
    obtain ⟨K, ⟨h1, h3⟩, h0⟩ := ((l1.and l3).and (eventually_gt_atTop 1)).exists
    exact ⟨K, h0, h1, h3⟩
  have hK0 : 0 < K := lt_trans zero_lt_one hK1
  set ε := K⁻¹ ^ 2 with hε
  have hKi : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK1
  have hε0 : 0 < ε := pow_pos (inv_pos.mpr hK0) 2
  have hε1 : ε < 1 := pow_lt_one₀ (inv_pos.mpr hK0).le hKi two_ne_zero
  set s := threeBlocks a₁ a₂ a₃ d ε with hsdef
  have hsm : Measurable s :=
    (((measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Icc)).add
        (measurable_const.indicator measurableSet_Icc))
  have dis : ∀ a x y : ℝ, x + d < y → a ∈ Icc x (x + d) → a ∉ Icc y (y + d) :=
    fun a x y hxy ha ha' => absurd (lt_of_le_of_lt ha.2 hxy) (not_lt.mpr ha'.1)
  have h13 : a₁ + d < a₃ := by linarith
  have hs01 : ∀ a, 0 ≤ s a ∧ s a ≤ 1 := by
    intro a
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    simp only [hsdef, threeBlocks]
    by_cases m1 : a ∈ Icc a₁ (a₁ + d)
    · rw [indicator_of_mem m1, indicator_of_notMem (dis a _ _ h1d m1),
        indicator_of_notMem (dis a _ _ h13 m1), add_zero, add_zero]
      exact ⟨sq_nonneg _, hε2⟩
    by_cases m2 : a ∈ Icc a₂ (a₂ + d)
    · rw [indicator_of_notMem m1, indicator_of_mem m2,
        indicator_of_notMem (dis a _ _ h2d m2), zero_add, add_zero]
      exact ⟨hε0.le, hε1.le⟩
    by_cases m3 : a ∈ Icc a₃ (a₃ + d)
    · rw [indicator_of_notMem m1, indicator_of_notMem m2, indicator_of_mem m3, zero_add,
        zero_add]
      exact ⟨zero_le_one, le_rfl⟩
    rw [indicator_of_notMem m1, indicator_of_notMem m2, indicator_of_notMem m3]
    norm_num
  have hsint : Integrable s := by
    have one : ∀ x c : ℝ, Integrable ((Icc x (x + d)).indicator fun _ => c) := fun x c =>
      (integrable_indicator_iff measurableSet_Icc).mpr
        (continuous_const (y := c)).integrableOn_Icc
    exact ((one a₁ (ε ^ 2)).add (one a₂ ε)).add (one a₃ 1)
  have hsel : IsSelectivity P.lam s :=
    ⟨fun a _ => (hs01 a).1, hsint.locallyIntegrable.locallyIntegrableOn _⟩
  -- a function integrated against `s` splits into the three blocks
  have split : ∀ f : ℝ → ℝ, ContinuousOn f (ages P.lam) →
      IntegrableOn (fun a => s a * f a) (ages P.lam) ∧
      ∫ a in ages P.lam, s a * f a = (∫ a in Icc a₁ (a₁ + d), ε ^ 2 * f a)
        + (∫ a in Icc a₂ (a₂ + d), ε * f a) + ∫ a in Icc a₃ (a₃ + d), 1 * f a := by
    intro f hf
    have e : (fun a => s a * f a) = fun a =>
        (Icc a₁ (a₁ + d)).indicator (fun a => ε ^ 2 * f a) a
        + (Icc a₂ (a₂ + d)).indicator (fun a => ε * f a) a
        + (Icc a₃ (a₃ + d)).indicator (fun a => 1 * f a) a := by
      funext a
      simp only [hsdef, threeBlocks, add_mul, indicator_mul_left]
    have one : ∀ x c : ℝ, Icc x (x + d) ⊆ ages P.lam →
        IntegrableOn ((Icc x (x + d)).indicator fun a => c * f a) (ages P.lam) := by
      intro x c hsub
      refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Icc).mpr ?_)
      exact (continuousOn_const.mul (hf.mono hsub)).integrableOn_Icc
    have val : ∀ x c : ℝ, Icc x (x + d) ⊆ ages P.lam →
        ∫ a in ages P.lam, (Icc x (x + d)).indicator (fun a => c * f a) a
          = ∫ a in Icc x (x + d), c * f a := by
      intro x c hsub
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
    have i1 := one a₁ (ε ^ 2) sub1
    have i2 := one a₂ ε sub2
    have i3 := one a₃ 1 sub3
    constructor
    · rw [e]; exact (i1.add i2).add i3
    · have i12 : IntegrableOn (fun a => (Icc a₁ (a₁ + d)).indicator (fun a => ε ^ 2 * f a) a
          + (Icc a₂ (a₂ + d)).indicator (fun a => ε * f a) a) (ages P.lam) := i1.add i2
      rw [e, integral_add i12 i3, integral_add i1 i2, val _ _ sub1, val _ _ sub2,
        val _ _ sub3]
  have hslope : 0 < slope0 P s := by
    unfold slope0
    rw [(split _ hg).2]
    have nn : ∀ x c : ℝ, 0 ≤ c → Icc x (x + d) ⊆ ages P.lam →
        0 ≤ ∫ a in Icc x (x + d), c * biomass P a := fun x c hc hsub =>
      setIntegral_nonneg measurableSet_Icc fun a ha => mul_nonneg hc (biomass_nonneg (hsub ha))
    have pos : (g₃ - η) * d ≤ ∫ a in Icc a₃ (a₃ + d), 1 * biomass P a := by
      have h1 : ∫ _ in Icc a₃ (a₃ + d), (g₃ - η) = (g₃ - η) * d := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hd0.le),
          add_sub_cancel_left, smul_eq_mul, mul_comm]
      rw [← h1]
      refine setIntegral_mono_on (continuous_const.integrableOn_Icc)
        (continuousOn_const.mul (hg.mono sub3)).integrableOn_Icc measurableSet_Icc fun a ha => ?_
      rw [one_mul]; exact (b3 a ha).1
    have : 0 < (g₃ - η) * d := mul_pos (by linarith) hd0
    have n1' := nn a₁ (ε ^ 2) (sq_nonneg _) sub1
    have n2' := nn a₂ ε hε0.le sub2
    linarith
  have hStanding : Standing P s := ⟨hsel, hb, (split _ hg).1, hslope⟩
  refine ⟨a₁, a₂, a₃, d, ε, hd0, hε0, hε1, ha1.1, h1d, h2d, h3d, hsm, hs01, hStanding, ?_⟩
  -- the value of `Y` block by block
  have hScont : ContinuousOn (cumSel s) (ages P.lam) := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := exists_gt_mem_ages ha
    refine (continuousOn_cumSel hsel hc a ⟨ha.1, hac.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hac, fun x hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩
  have hY : ∀ F, ypr P s F =
      (∫ a in Icc a₁ (a₁ + d), F * ε ^ 2 * biomass P a
          * Real.exp (-(F * (0 + ε ^ 2 * (a - a₁)))))
      + (∫ a in Icc a₂ (a₂ + d), F * ε * biomass P a
          * Real.exp (-(F * (ε ^ 2 * d + ε * (a - a₂)))))
      + ∫ a in Icc a₃ (a₃ + d), F * 1 * biomass P a
          * Real.exp (-(F * (ε ^ 2 * d + ε * d + 1 * (a - a₃)))) := by
    intro F
    set f : ℝ → ℝ := fun a => F * biomass P a * Real.exp (-(F * cumSel s a)) with hf
    have hfc : ContinuousOn f (ages P.lam) :=
      (continuousOn_const.mul hg).mul (continuousOn_const.mul hScont).neg.rexp
    have e0 : ypr P s F = ∫ a in ages P.lam, s a * f a := by
      unfold ypr
      congr 1; funext a; simp only [hf]; ring
    have S : ∀ a, 0 ≤ a → cumSel s a = ε ^ 2 * max (min a (a₁ + d) - a₁) 0
        + ε * max (min a (a₂ + d) - a₂) 0 + 1 * max (min a (a₃ + d) - a₃) 0 := fun a ha =>
      cumSel_threeBlocks ha1.1 ha2.1 ha3.1 ha
    have S1 : ∀ a ∈ Icc a₁ (a₁ + d), cumSel s a = 0 + ε ^ 2 * (a - a₁) := by
      intro a ha
      rw [S a (le_trans ha1.1 ha.1), min_eq_left ha.2, min_eq_left (by linarith [ha.2]),
        min_eq_left (by linarith [ha.2]), max_eq_left (sub_nonneg.mpr ha.1),
        max_eq_right (by linarith [ha.2]), max_eq_right (by linarith [ha.2])]
      ring
    have S2 : ∀ a ∈ Icc a₂ (a₂ + d), cumSel s a = ε ^ 2 * d + ε * (a - a₂) := by
      intro a ha
      rw [S a (le_trans ha2.1 ha.1), min_eq_right (by linarith [ha.1]), min_eq_left ha.2,
        min_eq_left (by linarith [ha.2]), add_sub_cancel_left, max_eq_left hd0.le,
        max_eq_left (sub_nonneg.mpr ha.1), max_eq_right (by linarith [ha.2])]
      ring
    have S3 : ∀ a ∈ Icc a₃ (a₃ + d), cumSel s a = ε ^ 2 * d + ε * d + 1 * (a - a₃) := by
      intro a ha
      rw [S a (le_trans ha3.1 ha.1), min_eq_right (by linarith [ha.1]),
        min_eq_right (by linarith [ha.1]), min_eq_left ha.2, add_sub_cancel_left,
        add_sub_cancel_left, max_eq_left hd0.le, max_eq_left (sub_nonneg.mpr ha.1)]
    rw [e0, (split f hfc).2]
    congr 1
    · congr 1
      · refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
        simp only [hf, S1 a ha]; ring
      · refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
        simp only [hf, S2 a ha]; ring
    · refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
      simp only [hf, S3 a ha]; ring
  have bb : ∀ F : ℝ, 0 ≤ F → _ := fun F hF =>
    And.intro (block_bounds (g := biomass P) (x := a₁) (d := d) (c := ε ^ 2) (Q := 0) (F := F)
        hd0.le (sq_nonneg _) hF (hg.mono sub1) b1)
      (And.intro (block_bounds (g := biomass P) (x := a₂) (d := d) (c := ε) (Q := ε ^ 2 * d)
          (F := F) hd0.le hε0.le hF (hg.mono sub2) b2)
        (block_bounds (g := biomass P) (x := a₃) (d := d) (c := 1) (Q := ε ^ 2 * d + ε * d)
          (F := F) hd0.le zero_le_one hF (hg.mono sub3) b3))
  set F₁ := K / (ε ^ 2 * d) with hF1
  set F₂ := K / (ε * d) with hF2
  set F₃ := K / d with hF3
  have hd' : d ≠ 0 := hd0.ne'
  have hε' : ε ≠ 0 := hε0.ne'
  have hF10 : 0 < F₁ := div_pos hK0 (mul_pos (pow_pos hε0 2) hd0)
  have hF20 : 0 < F₂ := div_pos hK0 (mul_pos hε0 hd0)
  have hF30 : 0 < F₃ := div_pos hK0 hd0
  have h32 : F₃ < F₂ :=
    div_lt_div_of_pos_left hK0 (mul_pos hε0 hd0) (mul_lt_of_lt_one_left hd0 hε1)
  have h21 : F₂ < F₁ := by
    refine div_lt_div_of_pos_left hK0 (mul_pos (pow_pos hε0 2) hd0)
      (mul_lt_mul_of_pos_right ?_ hd0)
    rw [sq]; exact mul_lt_of_lt_one_left hε0 hε1
  have hi1 : 0 ≤ g₁ + η := by linarith
  have hi2 : 0 ≤ g₂ + η := by linarith
  have hi3 : 0 ≤ g₃ + η := by linarith
  -- block `1` dominates at `F₁`
  have low1 : (g₁ - η) * (1 - Real.exp (-K)) ≤ ypr P s F₁ := by
    obtain ⟨⟨l1, _⟩, ⟨l2, _⟩, ⟨l3, _⟩⟩ := bb F₁ hF10.le
    have t1 : F₁ * (0 + ε ^ 2 * d) = K := by rw [hF1, zero_add]; field_simp
    rw [mul_zero, neg_zero, Real.exp_zero, t1] at l1
    have pos2 : 0 ≤ ∫ a in Icc a₂ (a₂ + d), F₁ * ε * biomass P a
        * Real.exp (-(F₁ * (ε ^ 2 * d + ε * (a - a₂)))) :=
      setIntegral_nonneg measurableSet_Icc fun a ha =>
        mul_nonneg (mul_nonneg (mul_nonneg hF10.le hε0.le) (biomass_nonneg (sub2 ha)))
          (Real.exp_pos _).le
    have pos3 : 0 ≤ ∫ a in Icc a₃ (a₃ + d), F₁ * 1 * biomass P a
        * Real.exp (-(F₁ * (ε ^ 2 * d + ε * d + 1 * (a - a₃)))) :=
      setIntegral_nonneg measurableSet_Icc fun a ha =>
        mul_nonneg (mul_nonneg (mul_nonneg hF10.le zero_le_one) (biomass_nonneg (sub3 ha)))
          (Real.exp_pos _).le
    rw [hY]
    linarith
  -- block `3` dominates at `F₃`
  have low3 : (g₃ - η) * (Real.exp (-(K⁻¹ + K⁻¹ ^ 3)) - Real.exp (-K)) ≤ ypr P s F₃ := by
    obtain ⟨_, _, ⟨l3, _⟩⟩ := bb F₃ hF30.le
    have t0 : F₃ * (ε ^ 2 * d + ε * d) = K⁻¹ + K⁻¹ ^ 3 := by
      rw [hF3, hε]; field_simp
      try ring
    have t1 : F₃ * (ε ^ 2 * d + ε * d + 1 * d) = K⁻¹ + K⁻¹ ^ 3 + K := by
      rw [mul_add, t0, hF3]; field_simp
    rw [t0, t1] at l3
    have hexp : Real.exp (-(K⁻¹ + K⁻¹ ^ 3 + K)) ≤ Real.exp (-K) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h1 : 0 ≤ K⁻¹ := (inv_pos.mpr hK0).le
      have h2 : 0 ≤ K⁻¹ ^ 3 := pow_nonneg h1 3
      linarith
    have pos1 : 0 ≤ ∫ a in Icc a₁ (a₁ + d), F₃ * ε ^ 2 * biomass P a
        * Real.exp (-(F₃ * (0 + ε ^ 2 * (a - a₁)))) :=
      setIntegral_nonneg measurableSet_Icc fun a ha =>
        mul_nonneg (mul_nonneg (mul_nonneg hF30.le (sq_nonneg _)) (biomass_nonneg (sub1 ha)))
          (Real.exp_pos _).le
    have pos2 : 0 ≤ ∫ a in Icc a₂ (a₂ + d), F₃ * ε * biomass P a
        * Real.exp (-(F₃ * (ε ^ 2 * d + ε * (a - a₂)))) :=
      setIntegral_nonneg measurableSet_Icc fun a ha =>
        mul_nonneg (mul_nonneg (mul_nonneg hF30.le hε0.le) (biomass_nonneg (sub2 ha)))
          (Real.exp_pos _).le
    have mono : (g₃ - η) * (Real.exp (-(K⁻¹ + K⁻¹ ^ 3)) - Real.exp (-K))
        ≤ (g₃ - η) * (Real.exp (-(K⁻¹ + K⁻¹ ^ 3)) - Real.exp (-(K⁻¹ + K⁻¹ ^ 3 + K))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hY]
    linarith
  -- block `2` dominates at `F₂`
  have up2 : ypr P s F₂ ≤ (g₁ + η) * K⁻¹ + (g₂ + η) + (g₃ + η) * Real.exp (-K) := by
    obtain ⟨⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩⟩ := bb F₂ hF20.le
    have t1 : F₂ * (0 + ε ^ 2 * d) = K⁻¹ := by
      rw [hF2, zero_add, hε]; field_simp
    have t2 : F₂ * (ε ^ 2 * d) = K⁻¹ := by rwa [zero_add] at t1
    have t3 : F₂ * (ε ^ 2 * d + ε * d) = K⁻¹ + K := by
      rw [mul_add, t2, hF2]; field_simp
    have v1 : 1 - Real.exp (-K⁻¹) ≤ K⁻¹ := by
      have := Real.add_one_le_exp (-K⁻¹); linarith
    have v2 : Real.exp (-K⁻¹) - Real.exp (-(K⁻¹ + K)) ≤ 1 := by
      have h1 : Real.exp (-K⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := (inv_pos.mpr hK0).le; linarith)
      linarith [Real.exp_pos (-(K⁻¹ + K))]
    have v3 : Real.exp (-(K⁻¹ + K)) - Real.exp (-(F₂ * (ε ^ 2 * d + ε * d + 1 * d)))
        ≤ Real.exp (-K) := by
      have h1 : Real.exp (-(K⁻¹ + K)) ≤ Real.exp (-K) :=
        Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left (inv_pos.mpr hK0).le))
      linarith [Real.exp_pos (-(F₂ * (ε ^ 2 * d + ε * d + 1 * d)))]
    rw [mul_zero, neg_zero, Real.exp_zero, t1] at u1
    rw [t2, t3] at u2
    rw [t3] at u3
    have w1 := mul_le_mul_of_nonneg_left v1 hi1
    have w2 := mul_le_mul_of_nonneg_left v2 hi2
    have w3 := mul_le_mul_of_nonneg_left v3 hi3
    rw [hY]
    linarith
  intro hq
  have key := three_of_quasiconcaveOn hq (mem_Ioi.mpr hF30) (mem_Ioi.mpr hF10) h32.le h21.le
  rcases min_le_iff.mp key with h | h
  · linarith
  · linarith

/-- For a continuous bounded cohort biomass, `Y` is quasi-concave for every selectivity iff `g`
is quasi-concave. -/
theorem quasiconcave_for_every_selectivity_iff (P : Stock)
    (hg : ContinuousOn (biomass P) (ages P.lam)) (hb : BddAbove (biomass P '' ages P.lam)) :
    (∀ s, IsSelectivity P.lam s → QuasiconcaveOn ℝ (Ioi 0) (ypr P s)) ↔
      QuasiconcaveOn ℝ (ages P.lam) (biomass P) := by
  constructor
  · intro h
    by_contra hnq
    obtain ⟨x₁, x₂, x₃, d, ε, _, _, _, _, _, _, _, _, _, hS, hn⟩ :=
      converse_three_blocks P hg hb hnq
    exact hn (h _ hS.sel)
  · exact fun hq s hs => quasiconcaveOn_ypr hs hb hq

/-! ## Corollary: von Bertalanffy growth -/

/-- Relative length `x(a) = 1 - exp(-K (a - t₀))`. -/
noncomputable def vbLength (K t₀ a : ℝ) : ℝ := 1 - Real.exp (-(K * (a - t₀)))

lemma vbLength_pos {K t₀ a : ℝ} (hK : 0 < K) (ht : t₀ < 0) (ha : 0 ≤ a) : 0 < vbLength K t₀ a := by
  have : 0 < K * (a - t₀) := mul_pos hK (by linarith)
  have := Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr this)
  unfold vbLength; linarith

lemma continuous_vbLength (K t₀ : ℝ) : Continuous (vbLength K t₀) := by
  unfold vbLength; fun_prop

/-- Weight `W x^b`, natural mortality `c x^(-γ) + μ(a)`. Age `0` is the age of recruitment, so
`t₀ < 0`. -/
noncomputable def vbStock (lam : ℝ≥0∞) (hlam : 0 < lam) (K t₀ b W c γ : ℝ) (μ : ℝ → ℝ)
    (hK : 0 < K) (ht : t₀ < 0) (hW : 0 ≤ W) (hc : 0 ≤ c) (hμ0 : ∀ a ∈ ages lam, 0 ≤ μ a)
    (hμ : MonotoneOn μ (ages lam)) : Stock where
  lam := lam
  M a := c * vbLength K t₀ a ^ (-γ) + μ a
  w a := W * vbLength K t₀ a ^ b
  lam_pos := hlam
  M_nonneg a ha :=
    add_nonneg (mul_nonneg hc (Real.rpow_nonneg (vbLength_pos hK ht ha.1).le _)) (hμ0 a ha)
  M_int := by
    have h1 : LocallyIntegrableOn (fun a => c * vbLength K t₀ a ^ (-γ)) (ages lam) := by
      refine ContinuousOn.locallyIntegrableOn (fun a ha => ?_) measurableSet_ages
      exact (continuousAt_const.mul ((continuous_vbLength K t₀).continuousAt.rpow_const
        (Or.inl (vbLength_pos hK ht ha.1).ne'))).continuousWithinAt
    have h2 : LocallyIntegrableOn μ (ages lam) := by
      intro a ha
      obtain ⟨b', hb', hab⟩ := exists_gt_mem_ages ha
      refine ⟨Icc 0 b', ?_, ?_⟩
      · exact mem_nhdsWithin.mpr ⟨Iio b', isOpen_Iio, hab, fun x hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩
      · exact (hμ.mono (Icc_subset_ages hb')).integrableOn_isCompact isCompact_Icc
    exact h1.add h2
  w_nonneg a ha := mul_nonneg hW (Real.rpow_nonneg (vbLength_pos hK ht ha.1).le _)
  w_meas := measurable_const.mul ((continuous_vbLength K t₀).measurable.pow_const b)

/-- **Corollary.** With `b > 0`, `γ ≤ 1` and `μ ≥ 0` nondecreasing, the cohort biomass is bounded
and has the shape needed in (1)-(4). -/
theorem vonBertalanffy_unimodal (lam : ℝ≥0∞) (hlam : 0 < lam) (K t₀ b W c γ : ℝ) (μ : ℝ → ℝ)
    (hK : 0 < K) (ht : t₀ < 0) (hb : 0 < b) (hW : 0 ≤ W) (hc : 0 ≤ c) (hγ : γ ≤ 1)
    (hμ0 : ∀ a ∈ ages lam, 0 ≤ μ a) (hμ : MonotoneOn μ (ages lam)) :
    BddAbove (biomass (vbStock lam hlam K t₀ b W c γ μ hK ht hW hc hμ0 hμ) '' ages lam) ∧
      ∃ astar, UnimodalAt (vbStock lam hlam K t₀ b W c γ μ hK ht hW hc hμ0 hμ) astar := by
  set P := vbStock lam hlam K t₀ b W c γ μ hK ht hW hc hμ0 hμ with hP
  have hPlam : P.lam = lam := rfl
  have hM : ∀ a, P.M a = c * vbLength K t₀ a ^ (-γ) + μ a := fun _ => rfl
  have hx0 : ∀ a, 0 ≤ a → 0 < vbLength K t₀ a := fun a ha => vbLength_pos hK ht ha
  have hx1 : ∀ a, vbLength K t₀ a ≤ 1 := fun a => by
    unfold vbLength; linarith [Real.exp_pos (-(K * (a - t₀)))]
  have hxm : ∀ a a', a ≤ a' → vbLength K t₀ a ≤ vbLength K t₀ a' := by
    intro a a' h
    unfold vbLength
    have : Real.exp (-(K * (a' - t₀))) ≤ Real.exp (-(K * (a - t₀))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hK.le))
    linarith
  constructor
  · refine ⟨W, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    have h1 : 0 ≤ ∫ t in (0:ℝ)..a, P.M t :=
      intervalIntegral.integral_nonneg ha.1 fun t ht' =>
        P.M_nonneg t (Icc_subset_ages (lam := P.lam) ha ht')
    have h2 : vbLength K t₀ a ^ b ≤ 1 := Real.rpow_le_one (hx0 a ha.1).le (hx1 a) hb.le
    have h3 : Real.exp (-∫ t in (0:ℝ)..a, P.M t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    change W * vbLength K t₀ a ^ b * Real.exp (-∫ t in (0:ℝ)..a, P.M t) ≤ W
    calc _ ≤ W * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hW) h3 (Real.exp_pos _).le ?_
          rw [mul_one]; exact hW
      _ = W := by ring
  · set r : ℝ → ℝ := fun a => b * K * (1 - vbLength K t₀ a) / vbLength K t₀ a - P.M a with hr
    -- `r`, the logarithmic derivative of `g`, changes sign at most once, from `+` to `-`
    have hsign : ∀ t₁ ∈ ages lam, ∀ t₂ ∈ ages lam, t₁ ≤ t₂ → r t₁ ≤ 0 → r t₂ ≤ 0 := by
      intro t₁ h1 t₂ h2 h12 hn
      set e := max γ 0 with he
      have he0 : 0 ≤ e := le_max_right _ _
      have he1 : e ≤ 1 := max_le hγ zero_le_one
      have hid : ∀ a ∈ ages lam, vbLength K t₀ a ^ e * r a
          = b * K * (1 - vbLength K t₀ a) * vbLength K t₀ a ^ (e - 1)
            - c * vbLength K t₀ a ^ (e - γ) - vbLength K t₀ a ^ e * μ a := by
        intro a ha
        have hx := hx0 a ha.1
        have e1 : vbLength K t₀ a ^ (e - 1) = vbLength K t₀ a ^ e / vbLength K t₀ a := by
          rw [Real.rpow_sub hx, Real.rpow_one]
        have e2 : vbLength K t₀ a ^ (e - γ)
            = vbLength K t₀ a ^ e * vbLength K t₀ a ^ (-γ) := by
          rw [sub_eq_add_neg, Real.rpow_add hx]
        rw [e1, e2, hr]; simp only [hM]; ring
      have hx12 := hxm _ _ h12
      have hxa := hx0 t₁ h1.1
      have hxb := hx0 t₂ h2.1
      have m1 : b * K * (1 - vbLength K t₀ t₂) * vbLength K t₀ t₂ ^ (e - 1)
          ≤ b * K * (1 - vbLength K t₀ t₁) * vbLength K t₀ t₁ ^ (e - 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hb hK).le)
          (Real.rpow_le_rpow_of_nonpos hxa hx12 (by linarith)) (Real.rpow_nonneg hxb.le _) ?_
        exact mul_nonneg (mul_pos hb hK).le (sub_nonneg.mpr (hx1 _))
      have m2 : c * vbLength K t₀ t₁ ^ (e - γ) ≤ c * vbLength K t₀ t₂ ^ (e - γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxa.le hx12
          (sub_nonneg.mpr (le_max_left _ _))) hc
      have m3 : vbLength K t₀ t₁ ^ e * μ t₁ ≤ vbLength K t₀ t₂ ^ e * μ t₂ :=
        mul_le_mul (Real.rpow_le_rpow hxa.le hx12 he0) (hμ h1 h2 h12) (hμ0 _ h1)
          (Real.rpow_nonneg hxb.le _)
      have h3 : vbLength K t₀ t₁ ^ e * r t₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hxa.le _) hn
      have h4 : vbLength K t₀ t₂ ^ e * r t₂ ≤ 0 := by
        rw [hid t₂ h2]
        rw [hid t₁ h1] at h3
        linarith
      exact nonpos_of_mul_nonpos_right h4 (Real.rpow_pos_of_pos hxb _)
    set d : ℝ → ℝ := fun a => b * Real.log (vbLength K t₀ a) - ∫ t in (0:ℝ)..a, P.M t with hd
    have hg : ∀ a ∈ ages lam, biomass P a = W * Real.exp (d a) := by
      intro a ha
      change W * vbLength K t₀ a ^ b * Real.exp (-∫ t in (0:ℝ)..a, P.M t) = W * Real.exp (d a)
      rw [Real.rpow_def_of_pos (hx0 a ha.1), mul_assoc, ← Real.exp_add, hd]
      congr 2; ring
    have hMI : ∀ a ∈ ages lam, IntervalIntegrable P.M volume 0 a := by
      intro a ha
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha.1]
      exact P.M_int.integrableOn_compact_subset (Icc_subset_ages (lam := P.lam) ha) isCompact_Icc
    have hdiff : ∀ a₁ ∈ ages lam, ∀ a₂ ∈ ages lam, a₁ ≤ a₂ → d a₂ - d a₁ = ∫ t in a₁..a₂, r t := by
      intro a₁ h1 a₂ h2 h12
      have hD : ∀ t ∈ uIcc a₁ a₂, HasDerivAt (fun a => b * Real.log (vbLength K t₀ a))
          (b * K * (1 - vbLength K t₀ t) / vbLength K t₀ t) t := by
        intro t ht'
        rw [uIcc_of_le h12] at ht'
        have hx := hx0 t (le_trans h1.1 ht'.1)
        have h3 : HasDerivAt (fun a : ℝ => -(K * (a - t₀))) (-K) t :=
          ((((hasDerivAt_id t).sub_const t₀).const_mul K).neg).congr_deriv (by ring)
        have h4 : HasDerivAt (vbLength K t₀) (K * (1 - vbLength K t₀ t)) t :=
          ((h3.exp).const_sub 1).congr_deriv (by unfold vbLength; ring)
        exact ((h4.log hx.ne').const_mul b).congr_deriv (by ring)
      have hc1 : ContinuousOn (fun t => b * K * (1 - vbLength K t₀ t) / vbLength K t₀ t)
          (uIcc a₁ a₂) := by
        rw [uIcc_of_le h12]
        refine ContinuousOn.div ?_ (continuous_vbLength K t₀).continuousOn
          fun t ht' => (hx0 t (le_trans h1.1 ht'.1)).ne'
        exact (continuous_const.mul (continuous_const.sub (continuous_vbLength K t₀))).continuousOn
      have i1 := hc1.intervalIntegrable (μ := volume)
      have i2 : IntervalIntegrable P.M volume a₁ a₂ := (hMI a₁ h1).symm.trans (hMI a₂ h2)
      have f1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hD i1
      have f2 := intervalIntegral.integral_interval_sub_left (hMI a₂ h2) (hMI a₁ h1)
      rw [hr, intervalIntegral.integral_sub i1 i2, f1, ← f2, hd]; ring
    set E := {t | t ∈ ages lam ∧ r t ≤ 0} with hE
    refine ⟨sInf (insert lam (ENNReal.ofReal '' E)), sInf_le (mem_insert _ _), ?_, ?_⟩
    · intro a₁ h1 a₂ h2 h12
      rw [hg _ h1.1, hg _ h2.1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hW
      have hnn : 0 ≤ ∫ t in a₁..a₂, r t := by
        refine intervalIntegral.integral_nonneg h12 fun t ht' => ?_
        by_contra hn
        push Not at hn
        have htm : t ∈ ages lam := mem_ages_of_le h2.1 (le_trans h1.1.1 ht'.1) ht'.2
        have htE : t ∈ E := ⟨htm, hn.le⟩
        exact absurd h2.2 (not_lt.mpr (le_trans
          (sInf_le (mem_insert_of_mem _ (mem_image_of_mem _ htE)))
          (ENNReal.ofReal_le_ofReal ht'.2)))
      have := hdiff a₁ h1.1 a₂ h2.1 h12
      linarith
    · intro a₁ h1 a₂ h2 h12
      rw [hg _ h1.1, hg _ h2.1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hW
      have hnp : 0 ≤ ∫ t in a₁..a₂, -r t := by
        refine intervalIntegral.integral_nonneg h12 fun t ht' => ?_
        obtain ⟨q, hq, hqa⟩ := sInf_lt_iff.mp h1.2
        rcases hq with rfl | ⟨t', ht'E, rfl⟩
        · exact absurd h1.1.2 (not_lt.mpr (hPlam ▸ hqa.le))
        have htm : t ∈ ages lam := mem_ages_of_le h2.1 (le_trans h1.1.1 ht'.1) ht'.2
        have hlt : t' ≤ t := le_trans (ENNReal.ofReal_lt_ofReal_iff'.mp hqa).1.le ht'.1
        have := hsign t' ht'E.1 t htm hlt ht'E.2
        linarith
      rw [intervalIntegral.integral_neg] at hnp
      have := hdiff a₁ h1.1 a₂ h2.1 h12
      linarith

end AppliedTheorems.YieldPerRecruitUnimodal
