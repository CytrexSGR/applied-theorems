import Mathlib

/-!
# New edges in stream networks: the conjectures of Nguyen, Tang, Veprauskas, Wu and Zhou

Source: arXiv:2503.13747v1, Section 6 (three conjectures in words) and Table 1 (fourteen scenarios).

## The model

Patches `i` carry a population `u i > 0` with `r i * u i * (1 - u i / K)` as growth. Patches have
levels, level `0` is the most upstream one, and edges join consecutive levels. The movement rate is
`d + q` downstream and `d` upstream (`StreamNetwork.rate`). A new edge with rate `k` is added between
two patches of the same level. How do the total biomass at equilibrium and the growth rate of the
linearised system (the largest real part of an eigenvalue of `diag r + L`) react to `k`?

## What is proved

* All fourteen scenarios of Table 1, for all parameters allowed there: `table_G1` to `table_G6` (the growth
  rate strictly decreases in `k`), `table_B1` to `table_B4` (two-way edge: the biomass never rises, or never
  falls, as `k` grows), `table_B5` to `table_B8` (one-way edge: for all small `k > 0` the biomass is strictly
  below, or above, its value at `k = 0`). The paper tested them on 1,000 samples each. The numbering here
  starts from `0`. `G.3` and `G.4` are proved for the two networks drawn in Figure 5.
* The same on connected networks of any size, if the joined patches have the same neighbours. Growth rate:
  `string_strictAnti`, on every level. Biomass: `Setting.downstream_antitone` and
  `Setting.downstream_one_way` for two patches of the lowest level, `Setting.upstream_monotone` and
  `Setting.upstream_one_way` for two patches of level `0`. Upstream the condition is
  `(d / (d + q)) ^ n ≥ 1 / 2` with `n` the maximal level, the condition the paper guessed.
* With a two-way edge, or none, the equilibrium exists and is unique (`Pair.existsUnique`) and satisfies
  `K (d / (d + q)) ^ (n - level) ≤ u ≤ K ((d + q) / d) ^ level` (`Pair.bounds`).

## What is refuted

The sentences in words do not ask for the same neighbours. Read for networks in general, the first two fail:

* Growth rate, one-way edge from the faster to the slower patch: `not_generalGrowthClaim`, on four patches,
  although the patches flowing into the level have equal growth rates, and so do those it flows into. It
  also fails for scenario G.3 if exactly the edge 2-5 is added to the drawn network
  (`g3_fails_with_extra_edge`). If both 2-5 and 3-4 are added, patches 4 and 5 have the same neighbours and
  `string_strictAnti` applies.
* Biomass, two-way edge between two sinks: `not_generalSinkClaim`, on four patches. It also fails for slow
  flow and equal growth rates on the other level (`sink_counterexample`).
* Biomass, two-way edge between two sources, under the paper's condition on `d` and `q`:
  `not_generalSourceClaim`, and with equal growth rates on the other level `source_counterexample`.

The third sentence (one-way edges and biomass) is proved here for the same neighbours only. Without them it
fails numerically; this is not formalised.

## Proof idea

Growth is quadratic, so the difference of two equilibria solves a linear system exactly. The matrix is
minus an M-matrix, and for a two-way edge the solution `w > 0` of its adjoint system turns the change of
biomass into `(change of k) * (u b - u a) * (w a - w b)` (`biomass_change`, `two_way_change`). For a
one-way edge from `a` to `b` it is `k * u a * (w b - w a)`. For patches with the same
neighbours both factors can be read off from the two equations of `a` and `b`. The bounds on `u` come from
comparison with the two profiles that movement alone leaves unchanged. For the growth rate, left and
right Perron vectors play the same role (`growth_change`); this is standard perturbation theory.

## Known before

* The paper proves the case of three patches: growth rate in Theorems 3.2, 3.6 and 3.7, biomass in Theorems
  4.7, 4.9, 4.10 and 4.11. Theorem 5.4 says that two-way edges between patches of one level do not raise the
  growth rate of any network of this type. The numbers are those of version 1. The published version (J. Math.
  Biol. 92, 47, 2026, doi:10.1007/s00285-026-02366-6) was not available to us in full.
* K. P. Hadeler and H. R. Thieme (J. Math. Biol. 57, 2008, doi:10.1007/s00285-008-0185-z): the growth rate is
  strictly monotone or constant in the rate of a single one-way transfer. New for single edges is only the sign.
* The growth rate part for patches with the same neighbours is a short extension of these results.
* Theorems 4.10 and 4.11 of version 1 state that the derivative of the biomass is zero also if the patch
  that is not joined has growth rate `0`. Numerically it is not (tributary, `d = 2`, `q = 1`, `K = 5`,
  `r = (3, 1, 0)`: about `1.94`), and `Setting.upstream_one_way` needs no such exception.
-/
open Finset

namespace StreamEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ℓ i j` is the movement rate from patch `j` to patch `i`. Net growth at patch `i`. -/
noncomputable def field (ℓ : V → V → ℝ) (r : V → ℝ) (K : ℝ) (u : V → ℝ) (i : V) : ℝ :=
  r i * u i * (1 - u i / K) + ∑ j, (ℓ i j * u j - ℓ j i * u i)

/-- A positive equilibrium. -/
structure IsEquilibrium (ℓ : V → V → ℝ) (r : V → ℝ) (K : ℝ) (u : V → ℝ) : Prop where
  pos : ∀ i, 0 < u i
  eq : ∀ i, field ℓ r K u i = 0

/-- Every patch can be reached from every other one. -/
def Irreducible (ℓ : V → V → ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun i j => 0 < ℓ i j) i j

omit [Fintype V] [DecidableEq V] in
/-- A nonempty set closed under "has an inflow from" is everything. -/
lemma closed_eq_univ {ℓ : V → V → ℝ} (hirr : Irreducible ℓ) {T : V → Prop} {i₀ : V} (h0 : T i₀)
    (hT : ∀ i, T i → ∀ j, 0 < ℓ i j → T j) (i : V) : T i := by
  induction hirr i₀ i with
  | refl => exact h0
  | tail _ h ih => exact hT _ ih _ h

omit [DecidableEq V] in
/-- **Comparison**: a subsolution lies below every positive supersolution. -/
theorem sub_le_super {ℓ : V → V → ℝ} {r : V → ℝ} {K : ℝ} (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j)
    (hirr : Irreducible ℓ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) {z y : V → ℝ}
    (hz : ∀ i, 0 ≤ field ℓ r K z i) (hy0 : ∀ i, 0 < y i) (hy : ∀ i, field ℓ r K y i ≤ 0) (i : V) :
    z i ≤ y i := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset V) (fun i => z i / y i) ⟨i, mem_univ i⟩
  set t := z i₀ / y i₀ with ht
  have hle : ∀ j, z j ≤ t * y j := fun j => (div_le_iff₀ (hy0 j)).1 (hmax j (mem_univ j))
  by_cases ht1 : t ≤ 1
  · nlinarith [hle i, hy0 i]
  push Not at ht1
  exfalso
  have key : ∀ i, z i = t * y i → r i = 0 ∧ ∀ j, 0 < ℓ i j → z j = t * y j := by
    intro i hi
    have e : field ℓ r K z i - t * field ℓ r K y i
        = -(r i * t * y i ^ 2 * (t - 1) / K) + ∑ j, ℓ i j * (z j - t * y j) := by
      have : ∑ j, (ℓ i j * z j - ℓ j i * z i) - t * ∑ j, (ℓ i j * y j - ℓ j i * y i)
          = ∑ j, ℓ i j * (z j - t * y j) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [hi]; ring
      unfold field
      rw [← this, hi]
      field_simp
      ring
    have h1 : 0 ≤ field ℓ r K z i - t * field ℓ r K y i := by nlinarith [hz i, hy i]
    have h2 : 0 ≤ r i * t * y i ^ 2 * (t - 1) / K := by
      have := hr i; have := hy0 i
      have : 0 ≤ t - 1 := by linarith
      positivity
    have h3 : ∀ j ∈ (univ : Finset V), ℓ i j * (z j - t * y j) ≤ 0 := fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hℓ i j) (by linarith [hle j])
    have h4 := sum_nonpos h3
    have h5 : r i * t * y i ^ 2 * (t - 1) / K = 0 := by linarith
    have h6 : ∑ j, ℓ i j * (z j - t * y j) = 0 := by linarith
    constructor
    · have hyi := hy0 i
      have hp : 0 < t * y i ^ 2 * (t - 1) / K := by
        have : 0 < t - 1 := by linarith
        positivity
      have : r i * (t * y i ^ 2 * (t - 1) / K) = 0 := by rw [← h5]; ring
      exact (mul_eq_zero.1 this).resolve_right hp.ne'
    · intro j hj
      have := (sum_eq_zero_iff_of_nonpos h3).1 h6 j (mem_univ j)
      linarith [(mul_eq_zero.1 this).resolve_left hj.ne']
  have h0 : z i₀ = t * y i₀ := by rw [ht]; field_simp [(hy0 i₀).ne']
  obtain ⟨m, hm⟩ := hr1
  exact hm.ne' (key m (closed_eq_univ hirr h0 (fun i hi => (key i hi).2) m)).1

omit [DecidableEq V] in
theorem equilibrium_unique {ℓ : V → V → ℝ} {r : V → ℝ} {K : ℝ} (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j)
    (hirr : Irreducible ℓ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) {u v : V → ℝ}
    (hu : IsEquilibrium ℓ r K u) (hv : IsEquilibrium ℓ r K v) : u = v :=
  funext fun i => le_antisymm
    (sub_le_super hK hℓ hirr hr hr1 (fun i => (hu.eq i).ge) hv.pos (fun i => (hv.eq i).le) i)
    (sub_le_super hK hℓ hirr hr hr1 (fun i => (hv.eq i).ge) hu.pos (fun i => (hu.eq i).le) i)

/-- The matrix `x ↦ -s x + (movement of x)`. -/
def mat (ℓ : V → V → ℝ) (s : V → ℝ) : Matrix V V ℝ :=
  fun i j => ℓ i j - if i = j then s i + ∑ m, ℓ m i else 0

lemma mat_mulVec (ℓ : V → V → ℝ) (s x : V → ℝ) (i : V) :
    (mat ℓ s).mulVec x i = -(s i * x i) + ∑ j, (ℓ i j * x j - ℓ j i * x i) := by
  simp only [Matrix.mulVec, dotProduct, mat, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, ← sum_mul]
  ring

lemma mat_transpose_mulVec (ℓ : V → V → ℝ) (s w : V → ℝ) (i : V) :
    (mat ℓ s).transpose.mulVec w i = -(s i * w i) + ∑ j, ℓ j i * (w j - w i) := by
  simp only [Matrix.mulVec, dotProduct, mat, Matrix.transpose_apply, sub_mul, sum_sub_distrib,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_sub, ← sum_mul]
  ring

/-- If a positive vector `p` is mapped to `-c p` with `c ≥ 0`, `c ≠ 0`, the matrix is injective. -/
lemma mat_injective {ℓ : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) {s p c : V → ℝ}
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 ≤ c i) (hc1 : ∃ i, 0 < c i)
    (h : ∀ i, (mat ℓ s).mulVec p i = -(c i * p i)) :
    Function.Injective (mat ℓ s).mulVec := by
  -- no vector in the kernel has a positive entry
  have main : ∀ x : V → ℝ, (∀ i, (mat ℓ s).mulVec x i = 0) → ∀ i, x i ≤ 0 := by
    intro x hx i
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset V) (fun i => x i / p i) ⟨i, mem_univ i⟩
    set t := x i₀ / p i₀ with ht
    have hle : ∀ j, x j ≤ t * p j := fun j => (div_le_iff₀ (hp j)).1 (hmax j (mem_univ j))
    by_cases ht1 : t ≤ 0
    · nlinarith [hle i, hp i]
    push Not at ht1
    exfalso
    have key : ∀ i, x i = t * p i → c i = 0 ∧ ∀ j, 0 < ℓ i j → x j = t * p j := by
      intro i hi
      have h1 := hx i
      have h2 := h i
      rw [mat_mulVec] at h1 h2
      have e : ∑ j, ℓ i j * (x j - t * p j) = t * c i * p i := by
        have : ∑ j, (ℓ i j * x j - ℓ j i * x i) - t * ∑ j, (ℓ i j * p j - ℓ j i * p i)
            = ∑ j, ℓ i j * (x j - t * p j) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by rw [hi]; ring
        rw [← this]
        have h1' : ∑ j, (ℓ i j * x j - ℓ j i * x i) = s i * (t * p i) := by rw [← hi]; linarith
        have h2' : ∑ j, (ℓ i j * p j - ℓ j i * p i) = s i * p i - c i * p i := by linarith
        rw [h1', h2']; ring
      have h3 : ∀ j ∈ (univ : Finset V), ℓ i j * (x j - t * p j) ≤ 0 := fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hℓ i j) (by linarith [hle j])
      have h4 := sum_nonpos h3
      have h5 : 0 ≤ t * c i * p i := by have := hc i; have := hp i; positivity
      have h6 : t * c i * p i = 0 := by linarith
      constructor
      · have := (hp i).ne'
        have := ht1.ne'
        simp_all
      · intro j hj
        have := (sum_eq_zero_iff_of_nonpos h3).1 (by linarith) j (mem_univ j)
        linarith [(mul_eq_zero.1 this).resolve_left hj.ne']
    have h0 : x i₀ = t * p i₀ := by rw [ht]; field_simp [(hp i₀).ne']
    obtain ⟨m, hm⟩ := hc1
    exact hm.ne' (key m (closed_eq_univ hirr h0 (fun i hi => (key i hi).2) m)).1
  intro x y hxy
  have h1 : ∀ i, (mat ℓ s).mulVec (x - y) i = 0 := by
    intro i; rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply]
  have h2 : ∀ i, (mat ℓ s).mulVec (y - x) i = 0 := by
    intro i; rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply]
  funext i
  have a := main _ h1 i
  have b := main _ h2 i
  simp only [Pi.sub_apply] at a b
  linarith

/-- Then the adjoint equation `Aᵀ w = -1` has a solution, and it is positive. -/
lemma exists_adjoint {ℓ : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) {s p c : V → ℝ}
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 ≤ c i) (hc1 : ∃ i, 0 < c i)
    (h : ∀ i, (mat ℓ s).mulVec p i = -(c i * p i)) :
    ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (mat ℓ s).transpose.mulVec w i = -1 := by
  have hU : IsUnit (mat ℓ s) := Matrix.mulVec_injective_iff_isUnit.1 (mat_injective hℓ hirr hp hc hc1 h)
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 hU) (fun _ => -1)
  have hw' : ∀ i, (mat ℓ s).transpose.mulVec w i = -1 := fun i => congrFun hw i
  have hnn : ∀ i, 0 ≤ w i := by
    by_contra hneg
    push Not at hneg
    obtain ⟨m, hm⟩ := hneg
    let N : Finset V := univ.filter fun i => w i < 0
    have hmN : m ∈ N := by simp [N, hm]
    have e1 : ∑ i ∈ N, p i * (mat ℓ s).transpose.mulVec w i = -∑ i ∈ N, p i := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [hw' i]; ring
    have e2 : ∑ i ∈ N, p i * (mat ℓ s).transpose.mulVec w i
        = ∑ j, w j * ∑ i ∈ N, mat ℓ s j i * p i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have off : ∀ j i, j ≠ i → 0 ≤ mat ℓ s j i * p i := fun j i hji => by
      have : mat ℓ s j i = ℓ j i := by simp [mat, hji]
      rw [this]; exact mul_nonneg (hℓ _ _) (hp _).le
    have e3 : ∀ j, 0 ≤ w j * ∑ i ∈ N, mat ℓ s j i * p i := by
      intro j
      by_cases hj : w j < 0
      · refine mul_nonneg_of_nonpos_of_nonpos hj.le ?_
        have hjN : j ∈ N := by simp [N, hj]
        have : ∑ i ∈ N, mat ℓ s j i * p i ≤ ∑ i, mat ℓ s j i * p i := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ hi => off j i ?_
          rintro rfl; exact hi hjN
        have h7 : ∑ i, mat ℓ s j i * p i = -(c j * p j) := h j
        nlinarith [mul_nonneg (hc j) (hp j).le]
      · push Not at hj
        refine mul_nonneg hj (sum_nonneg fun i hi => off j i ?_)
        rintro rfl
        simp only [N, mem_filter] at hi
        linarith [hi.2]
    have e4 := sum_nonneg fun j (_ : j ∈ (univ : Finset V)) => e3 j
    have e5 : 0 < ∑ i ∈ N, p i := sum_pos (fun i _ => hp i) ⟨m, hmN⟩
    linarith
  refine ⟨w, fun i => lt_of_le_of_ne (hnn i) fun h0 => ?_, hw'⟩
  have := hw' i
  rw [mat_transpose_mulVec, ← h0] at this
  have : 0 ≤ ∑ j, ℓ j i * (w j - 0) := sum_nonneg fun j _ => mul_nonneg (hℓ _ _) (by linarith [hnn j])
  linarith

/-- **Exact change of biomass.** If `u` is the equilibrium for the rates `ℓ` and `u'` for the rates
`ℓ'`, there is a positive weight `w` with `∑ u' - ∑ u = ∑ᵢⱼ (ℓ' - ℓ) i j * u j * (w i - w j)`. -/
theorem biomass_change {ℓ ℓ' : V → V → ℝ} {r : V → ℝ} {K : ℝ} (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ' i j)
    (hirr : Irreducible ℓ') (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) {u u' : V → ℝ}
    (hu : IsEquilibrium ℓ r K u) (hu' : IsEquilibrium ℓ' r K u') :
    ∃ w : V → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, r i * ((u i + u' i) / K - 1) * w i = 1 + ∑ j, ℓ' j i * (w j - w i)) ∧
      ∑ i, u' i - ∑ i, u i = ∑ i, ∑ j, (ℓ' i j - ℓ i j) * u j * (w i - w j) := by
  set s : V → ℝ := fun i => r i * ((u i + u' i) / K - 1) with hs
  obtain ⟨w, hw0, hw⟩ := exists_adjoint (s := s) (p := u') (c := fun i => r i * u i / K) hℓ hirr hu'.pos
    (fun i => by have := hr i; have := hu.pos i; positivity)
    (by obtain ⟨i, hi⟩ := hr1; exact ⟨i, by have := hu.pos i; positivity⟩)
    (fun i => by
      rw [mat_mulVec]
      have := hu'.eq i
      unfold field at this
      have e : ∑ j, (ℓ' i j * u' j - ℓ' j i * u' i) = -(r i * u' i * (1 - u' i / K)) := by linarith
      rw [e, hs]; field_simp; ring)
  refine ⟨w, hw0, fun i => ?_, ?_⟩
  · have := hw i
    rw [mat_transpose_mulVec] at this
    simp only [hs] at this ⊢
    linarith
  have h1 : ∀ i, (mat ℓ' s).mulVec (u' - u) i = -∑ j, ((ℓ' i j - ℓ i j) * u j - (ℓ' j i - ℓ j i) * u i) := by
    intro i
    rw [mat_mulVec]
    have a := hu'.eq i
    have b := hu.eq i
    unfold field at a b
    have e1 : ∑ j, (ℓ' i j * (u' - u) j - ℓ' j i * (u' - u) i)
        = ∑ j, (ℓ' i j * u' j - ℓ' j i * u' i) - ∑ j, (ℓ i j * u j - ℓ j i * u i)
          - ∑ j, ((ℓ' i j - ℓ i j) * u j - (ℓ' j i - ℓ j i) * u i) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
    rw [e1]
    have e2 : ∑ j, (ℓ' i j * u' j - ℓ' j i * u' i) = -(r i * u' i * (1 - u' i / K)) := by linarith
    have e3 : ∑ j, (ℓ i j * u j - ℓ j i * u i) = -(r i * u i * (1 - u i / K)) := by linarith
    rw [e2, e3]
    simp only [hs, Pi.sub_apply]
    field_simp
    ring
  have h2 : ∑ i, w i * (mat ℓ' s).mulVec (u' - u) i = -(∑ i, u' i - ∑ i, u i) := by
    have : w ⬝ᵥ (mat ℓ' s).mulVec (u' - u) = (mat ℓ' s).transpose.mulVec w ⬝ᵥ (u' - u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have h3 : (mat ℓ' s).transpose.mulVec w ⬝ᵥ (u' - u) = -(∑ i, u' i - ∑ i, u i) := by
      simp only [dotProduct, hw, Pi.sub_apply, neg_mul, one_mul, sum_neg_distrib, sum_sub_distrib]
    rw [← h3, ← this]; rfl
  have h4 : ∑ i, u' i - ∑ i, u i
      = ∑ i, w i * ∑ j, ((ℓ' i j - ℓ i j) * u j - (ℓ' j i - ℓ j i) * u i) := by
    have : ∑ i, w i * (mat ℓ' s).mulVec (u' - u) i
        = -∑ i, w i * ∑ j, ((ℓ' i j - ℓ i j) * u j - (ℓ' j i - ℓ j i) * u i) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [h1 i]; ring
    linarith
  rw [h4]
  simp only [mul_sum, mul_sub, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


/-! ### Existence -/

omit [DecidableEq V] in
/-- Between an ordered sub- and supersolution there is an equilibrium. -/
theorem exists_between {ℓ : V → V → ℝ} {r : V → ℝ} {K : ℝ} (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j)
    (hr : ∀ i, 0 ≤ r i) {z y : V → ℝ} (hz0 : ∀ i, 0 < z i) (hzy : z ≤ y)
    (hz : ∀ i, 0 ≤ field ℓ r K z i) (hy : ∀ i, field ℓ r K y i ≤ 0) :
    ∃ u, IsEquilibrium ℓ r K u ∧ z ≤ u ∧ u ≤ y := by
  have hy0 : ∀ i, 0 < y i := fun i => (hz0 i).trans_le (hzy i)
  set c : V → ℝ := fun i => r i * (2 * y i / K) + ∑ j, ℓ j i with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    have := hr i; have := hy0 i
    have : 0 ≤ ∑ j, ℓ j i := sum_nonneg fun j _ => hℓ j i
    simp only [hc]; positivity
  set ε : ℝ := 1 / (1 + ∑ i, c i) with hε
  have hS : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc0 i
  have hε0 : 0 < ε := by positivity
  have hεc : ∀ i, ε * c i ≤ 1 := fun i => by
    have : c i ≤ ∑ i, c i := single_le_sum (fun i _ => hc0 i) (mem_univ i)
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  let Φ : (V → ℝ) → V → ℝ := fun x i => x i + ε * field ℓ r K x i
  have mono : ∀ x x' : V → ℝ, z ≤ x → x ≤ x' → x' ≤ y → Φ x ≤ Φ x' := by
    intro x x' h1 h2 h3 i
    have e : Φ x' i - Φ x i = (x' i - x i) * (1 + ε * (r i * (1 - (x i + x' i) / K) - ∑ j, ℓ j i))
        + ε * ∑ j, ℓ i j * (x' j - x j) := by
      simp only [Φ, field, sum_sub_distrib, mul_sub, ← sum_mul]
      ring
    have a1 : 0 ≤ ∑ j, ℓ i j * (x' j - x j) :=
      sum_nonneg fun j _ => mul_nonneg (hℓ i j) (by linarith [h2 j])
    have a2 : 0 ≤ 1 + ε * (r i * (1 - (x i + x' i) / K) - ∑ j, ℓ j i) := by
      have b1 : r i * ((x i + x' i) / K) ≤ r i * (2 * y i / K) := by
        refine mul_le_mul_of_nonneg_left ?_ (hr i)
        have := h2 i; have := h3 i
        gcongr; linarith
      have b2 : -c i ≤ r i * (1 - (x i + x' i) / K) - ∑ j, ℓ j i := by
        simp only [hc]; nlinarith [hr i]
      nlinarith [hεc i, mul_le_mul_of_nonneg_left b2 hε0.le]
    have a3 : 0 ≤ x' i - x i := by linarith [h2 i]
    have : 0 ≤ Φ x' i - Φ x i := by rw [e]; positivity
    linarith
  have hΦz : z ≤ Φ z := fun i => by simp only [Φ]; nlinarith [hz i]
  have hΦy : Φ y ≤ y := fun i => by simp only [Φ]; nlinarith [hy i]
  have maps : ∀ x ∈ Set.Icc z y, Φ x ∈ Set.Icc z y := fun x hx =>
    ⟨hΦz.trans (mono z x le_rfl hx.1 hx.2), (mono x y hx.1 hx.2 le_rfl).trans hΦy⟩
  -- the supremum of all `x` in the interval with `x ≤ Φ x` is a fixed point
  let S : Set (V → ℝ) := {x | x ∈ Set.Icc z y ∧ x ≤ Φ x}
  have hSne : S.Nonempty := ⟨z, ⟨le_rfl, hzy⟩, hΦz⟩
  have hSb : BddAbove S := ⟨y, fun x hx => hx.1.2⟩
  set u := sSup S with hu
  have huI : u ∈ Set.Icc z y :=
    ⟨le_csSup hSb ⟨⟨le_rfl, hzy⟩, hΦz⟩, csSup_le hSne fun x hx => hx.1.2⟩
  have h1 : u ≤ Φ u := csSup_le hSne fun x hx =>
    hx.2.trans (mono x u hx.1.1 (le_csSup hSb hx) huI.2)
  have h2 : Φ u ≤ u := le_csSup hSb ⟨maps u huI, mono u (Φ u) huI.1 h1 (maps u huI).2⟩
  refine ⟨u, ⟨fun i => (hz0 i).trans_le (huI.1 i), fun i => ?_⟩, huI.1, huI.2⟩
  have := le_antisymm (h2 i) (h1 i)
  simp only [Φ] at this
  have : ε * field ℓ r K u i = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hε0.ne'

/-- Detailed balance: movement alone leaves the profile `p` unchanged along every edge. -/
def Balanced (ℓ : V → V → ℝ) (p : V → ℝ) : Prop := ∀ i j, ℓ i j * p j = ℓ j i * p i

omit [DecidableEq V] in
lemma Balanced.field_eq {ℓ : V → V → ℝ} {p : V → ℝ} (h : Balanced ℓ p) (r : V → ℝ) {K : ℝ}
    (hK : 0 < K) (i : V) : field ℓ r K (fun i => K * p i) i = r i * K * p i * (1 - p i) := by
  have : ∑ j, (ℓ i j * (K * p j) - ℓ j i * (K * p i)) = 0 :=
    sum_eq_zero fun j _ => by linear_combination K * h i j
  simp only [field]
  rw [this]; field_simp; ring

/-! ### Two patches with the same neighbours -/

/-- `a` and `b` have the same movement rates to and from every other patch, and movement between
them (if any) is symmetric. -/
structure Twins (ℓ : V → V → ℝ) (a b : V) : Prop where
  ne : a ≠ b
  inn : ∀ j, j ≠ a → j ≠ b → ℓ a j = ℓ b j
  out : ∀ j, j ≠ a → j ≠ b → ℓ j a = ℓ j b
  sym : ℓ a b = ℓ b a

/-- One new edge, from `a` to `b`, with rate `k`. -/
def addEdge (ℓ : V → V → ℝ) (a b : V) (k : ℝ) : V → V → ℝ :=
  fun i j => ℓ i j + if i = b ∧ j = a then k else 0

/-- One new edge between `a` and `b`, with rate `k` in both directions. -/
def addBoth (ℓ : V → V → ℝ) (a b : V) (k : ℝ) : V → V → ℝ :=
  addEdge (addEdge ℓ a b k) b a k

lemma sum_split {a b : V} (h : a ≠ b) (f : V → ℝ) :
    ∑ j, f j = f a + f b + ∑ j ∈ (univ.erase a).erase b, f j := by
  rw [← add_sum_erase univ f (mem_univ a),
    ← add_sum_erase (univ.erase a) f (mem_erase.2 ⟨h.symm, mem_univ b⟩)]
  ring

lemma mem_rest {a b j : V} (h : j ∈ (univ.erase a).erase b) : j ≠ a ∧ j ≠ b := by
  simp only [mem_erase, mem_univ, and_true] at h
  exact ⟨h.2, h.1⟩

/-- Total rate at which twins lose their difference. -/
def kap (ℓ : V → V → ℝ) (a b : V) : ℝ := ∑ j ∈ (univ.erase a).erase b, ℓ j a + 2 * ℓ a b

omit [Fintype V] [DecidableEq V] in
lemma Twins.symm {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) : Twins ℓ b a :=
  ⟨h.ne.symm, fun j h1 h2 => (h.inn j h2 h1).symm, fun j h1 h2 => (h.out j h2 h1).symm, h.sym.symm⟩

lemma Twins.kap_symm {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) : kap ℓ b a = kap ℓ a b := by
  unfold kap
  rw [erase_right_comm, h.sym]
  congr 1
  exact sum_congr rfl fun j hj => (h.out j (mem_rest hj).1 (mem_rest hj).2).symm

lemma Twins.kap_pos {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) (hℓ : ∀ i j, 0 ≤ ℓ i j)
    (hirr : Irreducible ℓ) : 0 < kap ℓ a b := by
  by_contra hneg
  have h0 : ∀ j ∈ (univ.erase a).erase b, 0 ≤ ℓ j a := fun j _ => hℓ j a
  have h1 := sum_nonneg h0
  have h2 := hℓ a b
  unfold kap at hneg
  have h3 : ∑ j ∈ (univ.erase a).erase b, ℓ j a = 0 := by linarith
  have h4 : ℓ b a = 0 := by rw [← h.sym]; linarith
  have h5 := (sum_eq_zero_iff_of_nonneg h0).1 h3
  refine closed_eq_univ (T := fun i => i ≠ a) hirr (i₀ := b) h.ne.symm (fun i hi j hj hja => ?_) a rfl
  subst hja
  by_cases hib : i = b
  · subst hib; linarith
  · have := h5 i (by simp [hi, hib]); linarith

lemma Twins.eq_diff {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) {r : V → ℝ} {K : ℝ} {u : V → ℝ}
    (hu : IsEquilibrium ℓ r K u) :
    r a * u a * (1 - u a / K) - r b * u b * (1 - u b / K) = kap ℓ a b * (u a - u b) := by
  have h1 := hu.eq a
  have h2 := hu.eq b
  unfold field at h1 h2
  rw [sum_split h.ne] at h1 h2
  have e : ∑ j ∈ (univ.erase a).erase b, (ℓ a j * u j - ℓ j a * u a)
      - ∑ j ∈ (univ.erase a).erase b, (ℓ b j * u j - ℓ j b * u b)
      = -(∑ j ∈ (univ.erase a).erase b, ℓ j a) * (u a - u b) := by
    rw [← sum_sub_distrib, neg_mul, sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by
      rw [h.inn j (mem_rest hj).1 (mem_rest hj).2, h.out j (mem_rest hj).1 (mem_rest hj).2]; ring
  unfold kap
  have := h.sym
  rw [← this] at h1 h2
  linear_combination h1 - h2 - e

/-- The adjoint weights of twins, when an extra edge `a → b` with rate `k` is present. -/
lemma Twins.adj_diff {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) {k : ℝ} {s w : V → ℝ}
    (hw : ∀ i, s i * w i = 1 + ∑ j, addEdge ℓ a b k j i * (w j - w i)) :
    (s a + kap ℓ a b + k) * w a = (s b + kap ℓ a b + k) * w b := by
  have h1 := hw a
  have h2 := hw b
  rw [sum_split h.ne] at h1 h2
  have ea : ∑ j ∈ (univ.erase a).erase b, addEdge ℓ a b k j a * (w j - w a)
      = ∑ j ∈ (univ.erase a).erase b, ℓ j a * (w j - w a) :=
    sum_congr rfl fun j hj => by simp [addEdge, (mem_rest hj).2]
  have eb : ∑ j ∈ (univ.erase a).erase b, addEdge ℓ a b k j b * (w j - w b)
      = ∑ j ∈ (univ.erase a).erase b, ℓ j a * (w j - w b) :=
    sum_congr rfl fun j hj => by
      simp [addEdge, (mem_rest hj).2, h.out j (mem_rest hj).1 (mem_rest hj).2]
  rw [ea] at h1
  rw [eb] at h2
  have e : ∑ j ∈ (univ.erase a).erase b, ℓ j a * (w j - w a)
      - ∑ j ∈ (univ.erase a).erase b, ℓ j a * (w j - w b)
      = -(∑ j ∈ (univ.erase a).erase b, ℓ j a) * (w a - w b) := by
    rw [← sum_sub_distrib, neg_mul, sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hba := h.ne.symm
  simp only [addEdge, h.ne, hba, and_true, and_false, ite_true, ite_false,
    add_zero, sub_self, mul_zero, zero_add] at h1 h2
  unfold kap
  rw [← h.sym] at h1
  linear_combination h1 - h2 + e

lemma sum_addEdge {ℓ : V → V → ℝ} (a b : V) (k k' : ℝ) (g : V → V → ℝ) :
    ∑ i, ∑ j, (addEdge ℓ a b k' i j - addEdge ℓ a b k i j) * g i j = (k' - k) * g b a := by
  have : ∀ i j, (addEdge ℓ a b k' i j - addEdge ℓ a b k i j) * g i j
      = if i = b then (if j = a then (k' - k) * g i j else 0) else 0 := by
    intro i j
    unfold addEdge
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]
  simp [this]

lemma sum_addBoth {ℓ : V → V → ℝ} (a b : V) (k k' : ℝ) (g : V → V → ℝ) :
    ∑ i, ∑ j, (addBoth ℓ a b k' i j - addBoth ℓ a b k i j) * g i j
      = (k' - k) * (g b a + g a b) := by
  have e : ∀ i j, (addBoth ℓ a b k' i j - addBoth ℓ a b k i j) * g i j
      = (addEdge ℓ a b k' i j - addEdge ℓ a b k i j) * g i j
        + (addEdge ℓ b a k' i j - addEdge ℓ b a k i j) * g i j := by
    intro i j; simp only [addBoth, addEdge]; ring
  simp only [e, sum_add_distrib, sum_addEdge]
  ring

omit [Fintype V] in
lemma addBoth_comm (ℓ : V → V → ℝ) (a b : V) (k : ℝ) : addBoth ℓ a b k = addBoth ℓ b a k := by
  funext i j; simp only [addBoth, addEdge]; ring

omit [Fintype V] in
lemma Twins.addBoth {ℓ : V → V → ℝ} {a b : V} (h : Twins ℓ a b) (k : ℝ) :
    Twins (addBoth ℓ a b k) a b := by
  have := h.ne
  have h' := h.ne.symm
  refine ⟨h.ne, fun j h1 h2 => ?_, fun j h1 h2 => ?_, ?_⟩
  · simp [StreamEdges.addBoth, addEdge, h1, h2, h.inn j h1 h2]
  · simp [StreamEdges.addBoth, addEdge, h1, h2, h.out j h1 h2]
  · simp [StreamEdges.addBoth, addEdge, this, h', h.sym]

omit [Fintype V] in
lemma addEdge_nonneg {ℓ : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (a b : V) {k : ℝ} (hk : 0 ≤ k) (i j : V) :
    0 ≤ addEdge ℓ a b k i j := by
  unfold addEdge; split_ifs <;> linarith [hℓ i j]

omit [Fintype V] in
lemma Irreducible.addEdge {ℓ : V → V → ℝ} (h : Irreducible ℓ) (a b : V) {k : ℝ} (hk : 0 ≤ k) :
    Irreducible (addEdge ℓ a b k) := fun i j =>
  Relation.ReflTransGen.mono (r := fun i j => 0 < ℓ i j)
    (p := fun i j => 0 < StreamEdges.addEdge ℓ a b k i j) (fun i j hij => by
      show 0 < StreamEdges.addEdge ℓ a b k i j
      have : 0 < ℓ i j := hij
      unfold StreamEdges.addEdge; split_ifs <;> linarith) i j (h i j)

omit [Fintype V] in
lemma addEdge_zero (ℓ : V → V → ℝ) (a b : V) : addEdge ℓ a b 0 = ℓ := by
  funext i j; simp [addEdge]

omit [Fintype V] in
lemma addBoth_zero (ℓ : V → V → ℝ) (a b : V) : addBoth ℓ a b 0 = ℓ := by
  rw [addBoth, addEdge_zero, addEdge_zero]

/-! ### The two inequalities -/

lemma sinks_ineq {x y p q κ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hq : 0 ≤ q) (hpq : q ≤ p) (hκ : 0 < κ)
    (h : p * x * (1 - x) - q * y * (1 - y) = κ * (x - y)) :
    x ≤ y ∧ q * (2 * y - 1) ≤ p * (2 * x - 1) ∧ (q < p → q * (2 * y - 1) < p * (2 * x - 1)) := by
  have hp : 0 ≤ p := hq.trans hpq
  have hxy : x ≤ y := by
    by_contra hlt
    push Not at hlt
    have h1 : y * (y - 1) ≤ x * (x - 1) := by nlinarith
    have h2 : q * (y * (y - 1)) ≤ p * (x * (x - 1)) :=
      mul_le_mul hpq h1 (by nlinarith) hp
    nlinarith [mul_pos hκ (sub_pos.2 hlt)]
  have h3 : q * (y * (y - 1)) ≤ p * (x * (x - 1)) := by
    nlinarith [mul_nonneg hκ.le (sub_nonneg.2 hxy)]
  have strict : q < p → q * (2 * y - 1) < p * (2 * x - 1) := by
    intro hlt
    rcases hq.eq_or_lt with h0 | hq0
    · rw [← h0]; nlinarith
    rcases hx.eq_or_lt with h1 | hx1
    · have : y * (y - 1) ≤ 0 := by
        rw [← h1] at h3
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y) (sub_nonneg.2 hy)]
      have : y = 1 := by nlinarith
      rw [this, ← h1]; linarith
    · have hX : 0 < x * (x - 1) := mul_pos (by linarith) (by linarith)
      have h4 : x * (x - 1) * (2 * y - 1) ≤ y * (y - 1) * (2 * x - 1) := by nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by nlinarith : (0:ℝ) ≤ 2 * x * y - x - y + 1)]
      by_contra hge
      push Not at hge
      rcases hxy.eq_or_lt with he | hl
      · subst he; nlinarith
      · have h5 : x * (x - 1) * (2 * y - 1) < y * (y - 1) * (2 * x - 1) := by
          nlinarith [mul_pos (sub_pos.2 hl) (by nlinarith : (0:ℝ) < 2 * x * y - x - y + 1)]
        have h6 := mul_lt_mul_of_pos_left h5 hq0
        have h7 := mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ 2 * x - 1)
        have h8 := mul_le_mul_of_nonneg_right hge hX.le
        nlinarith
  refine ⟨hxy, ?_, strict⟩
  rcases hpq.eq_or_lt with he | hl
  · subst he
    rcases hq.eq_or_lt with h0 | hq0
    · rw [← h0]; simp
    · have : y * (y - 1) ≤ x * (x - 1) := le_of_mul_le_mul_left h3 hq0
      have : x = y := by nlinarith
      rw [this]
  · exact (strict hl).le

lemma sources_ineq {x y p q κ : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    (hq : 0 ≤ q) (hpq : q ≤ p) (hκ : 0 < κ)
    (h : p * x * (1 - x) - q * y * (1 - y) = κ * (x - y)) :
    y ≤ x ∧ q * (2 * y - 1) ≤ p * (2 * x - 1) ∧ (q < p → q * (2 * y - 1) < p * (2 * x - 1)) := by
  have hp : 0 ≤ p := hq.trans hpq
  have hyx : y ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : y * (1 - y) ≤ x * (1 - x) := by nlinarith
    have h2 : q * (y * (1 - y)) ≤ p * (x * (1 - x)) :=
      mul_le_mul hpq h1 (by nlinarith) hp
    nlinarith [mul_pos hκ (sub_pos.2 hlt)]
  refine ⟨hyx, mul_le_mul hpq (by linarith) (by linarith) hp, fun hlt => ?_⟩
  rcases hx.eq_or_lt with h0 | h0
  · have : y = 1 / 2 := by linarith
    subst this; rw [← h0] at h; nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * y - 1 ≤ 2 * x - 1) hq]

/-! ### Two-way edges -/

section TwoWay

variable {ℓ : V → V → ℝ} {r : V → ℝ} {K : ℝ} {a b : V}

lemma scaled (hK : 0 < K) (h : Twins ℓ a b) {u : V → ℝ} (hu : IsEquilibrium ℓ r K u) :
    r a * (u a / K) * (1 - u a / K) - r b * (u b / K) * (1 - u b / K)
      = kap ℓ a b * (u a / K - u b / K) := by
  have := h.eq_diff hu
  field_simp at this ⊢
  linarith

/-- The sign of the change of biomass for a two-way edge between twins. -/
lemma two_way_change (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) (h : Twins ℓ a b) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k')
    {u u' : V → ℝ} (hu : IsEquilibrium (addBoth ℓ a b k) r K u)
    (hu' : IsEquilibrium (addBoth ℓ a b k') r K u')
    (hs0 : 0 ≤ r b * ((u b + u' b) / K - 1))
    (hs : r b * ((u b + u' b) / K - 1) ≤ r a * ((u a + u' a) / K - 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∑ i, u' i - ∑ i, u i = c * (u a - u b) := by
  have hk' := hk.trans hkk
  have hℓ' : ∀ i j, 0 ≤ addBoth ℓ a b k' i j := addEdge_nonneg (addEdge_nonneg hℓ a b hk') b a hk'
  have hirr' : Irreducible (addBoth ℓ a b k') := (hirr.addEdge a b hk').addEdge b a hk'
  obtain ⟨w, hw0, hw, hc⟩ := biomass_change hK hℓ' hirr' hr hr1 hu hu'
  have hT := h.addBoth k'
  have hκ := hT.kap_pos hℓ' hirr'
  have e := hT.adj_diff (k := 0) (s := fun i => r i * ((u i + u' i) / K - 1)) (w := w)
    (fun i => by rw [addEdge_zero]; exact hw i)
  simp only [add_zero] at e
  have hwab : w a ≤ w b := by
    by_contra hlt
    push Not at hlt
    have h1 : (r b * ((u b + u' b) / K - 1) + kap (addBoth ℓ a b k') a b) * w b
        < (r b * ((u b + u' b) / K - 1) + kap (addBoth ℓ a b k') a b) * w a :=
      mul_lt_mul_of_pos_left hlt (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hs (hw0 a).le
    nlinarith
  refine ⟨(k' - k) * (w b - w a), mul_nonneg (by linarith) (by linarith), ?_⟩
  rw [hc]
  have := sum_addBoth (ℓ := ℓ) a b k k' (fun i j => u j * (w i - w j))
  simp only [← mul_assoc] at this
  rw [this]; ring

/-- **Two sinks with the same neighbours**: a stronger two-way edge never raises the biomass. -/
theorem two_way_sinks (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) (h : Twins ℓ a b) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k')
    {u u' : V → ℝ} (hu : IsEquilibrium (addBoth ℓ a b k) r K u)
    (hu' : IsEquilibrium (addBoth ℓ a b k') r K u')
    (ha : K ≤ u a) (hb : K ≤ u b) (ha' : K ≤ u' a) (hb' : K ≤ u' b) :
    ∑ i, u' i ≤ ∑ i, u i := by
  wlog hab : r b ≤ r a generalizing a b
  · rw [addBoth_comm] at hu hu'
    exact this h.symm hu hu' hb ha hb' ha' (le_of_not_ge hab)
  have hk' := hk.trans hkk
  have pos : ∀ {k}, 0 ≤ k → 0 < kap (addBoth ℓ a b k) a b := fun hk =>
    (h.addBoth _).kap_pos (addEdge_nonneg (addEdge_nonneg hℓ a b hk) b a hk)
      ((hirr.addEdge a b hk).addEdge b a hk)
  have one : ∀ {x}, K ≤ x → 1 ≤ x / K := fun hx => (one_le_div hK).2 hx
  obtain ⟨x1, x2, -⟩ := sinks_ineq (one ha) (one hb) (hr b) hab (pos hk) (scaled hK (h.addBoth k) hu)
  obtain ⟨y1, y2, -⟩ := sinks_ineq (one ha') (one hb') (hr b) hab (pos hk') (scaled hK (h.addBoth k') hu')
  obtain ⟨c, hc, e⟩ := two_way_change hK hℓ hirr hr hr1 h hk hkk hu hu'
    (mul_nonneg (hr b) (by rw [add_div]; linarith [one hb, one hb']))
    (by rw [add_div, add_div]; linarith)
  have : u a ≤ u b := (div_le_div_iff_of_pos_right hK).1 x1
  nlinarith

/-- **Two sources with the same neighbours**, both at least half full: a stronger two-way edge never
lowers the biomass. -/
theorem two_way_sources (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) (h : Twins ℓ a b) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k')
    {u u' : V → ℝ} (hu : IsEquilibrium (addBoth ℓ a b k) r K u)
    (hu' : IsEquilibrium (addBoth ℓ a b k') r K u')
    (ha : u a ∈ Set.Icc (K / 2) K) (hb : u b ∈ Set.Icc (K / 2) K)
    (ha' : u' a ∈ Set.Icc (K / 2) K) (hb' : u' b ∈ Set.Icc (K / 2) K) :
    ∑ i, u i ≤ ∑ i, u' i := by
  wlog hab : r b ≤ r a generalizing a b
  · rw [addBoth_comm] at hu hu'
    exact this h.symm hu hu' hb ha hb' ha' (le_of_not_ge hab)
  have hk' := hk.trans hkk
  have pos : ∀ {k}, 0 ≤ k → 0 < kap (addBoth ℓ a b k) a b := fun hk =>
    (h.addBoth _).kap_pos (addEdge_nonneg (addEdge_nonneg hℓ a b hk) b a hk)
      ((hirr.addEdge a b hk).addEdge b a hk)
  have lo : ∀ {x}, x ∈ Set.Icc (K / 2) K → 1 / 2 ≤ x / K := fun hx => by
    rw [le_div_iff₀ hK]; linarith [hx.1]
  have hi : ∀ {x}, x ∈ Set.Icc (K / 2) K → x / K ≤ 1 := fun hx => (div_le_one hK).2 hx.2
  obtain ⟨x1, x2, -⟩ := sources_ineq (lo ha) (lo hb) (hi hb) (hr b) hab (pos hk)
    (scaled hK (h.addBoth k) hu)
  obtain ⟨y1, y2, -⟩ := sources_ineq (lo ha') (lo hb') (hi hb') (hr b) hab (pos hk')
    (scaled hK (h.addBoth k') hu')
  obtain ⟨c, hc, e⟩ := two_way_change hK hℓ hirr hr hr1 h hk hkk hu hu'
    (mul_nonneg (hr b) (by rw [add_div]; linarith [lo hb, lo hb']))
    (by rw [add_div, add_div]; linarith)
  have : u b ≤ u a := (div_le_div_iff_of_pos_right hK).1 x1
  nlinarith

end TwoWay

/-! ### One-way edges with a small rate -/

section OneWay

open Filter Topology

lemma field_addEdge {ℓ : V → V → ℝ} {a b : V} (hab : a ≠ b) (r : V → ℝ) (K k : ℝ) (x : V → ℝ) (i : V) :
    field (addEdge ℓ a b k) r K x i
      = field ℓ r K x i + (if i = b then k * x a else 0) - (if i = a then k * x a else 0) := by
  have e : ∑ j, (addEdge ℓ a b k i j * x j - addEdge ℓ a b k j i * x i)
      = ∑ j, (ℓ i j * x j - ℓ j i * x i) + (if i = b then k * x a else 0)
        - (if i = a then k * x a else 0) := by
    have : ∀ j, addEdge ℓ a b k i j * x j - addEdge ℓ a b k j i * x i
        = (ℓ i j * x j - ℓ j i * x i) + (if j = a then (if i = b then k * x a else 0) else 0)
          - (if j = b then (if i = a then k * x a else 0) else 0) := by
      intro j
      unfold addEdge
      by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : j = a <;> by_cases h4 : j = b <;>
        simp_all <;> ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  unfold field
  rw [e]; ring

variable {ℓ : V → V → ℝ} {r : V → ℝ} {K : ℝ} {a b : V}

/-- `A v = -1` has a positive solution under the assumptions of `mat_injective`. -/
lemma exists_pos_solution (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) {s p c : V → ℝ}
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 ≤ c i) (hc1 : ∃ i, 0 < c i)
    (h : ∀ i, (mat ℓ s).mulVec p i = -(c i * p i)) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (mat ℓ s).mulVec v i = -1 := by
  have hU : IsUnit (mat ℓ s) :=
    Matrix.mulVec_injective_iff_isUnit.1 (mat_injective hℓ hirr hp hc hc1 h)
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hU (fun _ => -1)
  have hv' : ∀ i, (mat ℓ s).mulVec v i = -1 := fun i => congrFun hv i
  refine ⟨v, fun i => ?_, hv'⟩
  obtain ⟨m, -, hmin⟩ := Finset.exists_min_image (univ : Finset V) (fun i => v i / p i) ⟨i, mem_univ i⟩
  set t := v m / p m with ht
  have hge : ∀ j, t * p j ≤ v j := fun j => (le_div_iff₀ (hp j)).1 (hmin j (mem_univ j))
  have htp : 0 < t := by
    by_contra hneg
    push Not at hneg
    have hm : v m = t * p m := by rw [ht]; field_simp [(hp m).ne']
    have e1 := hv' m
    have e2 := h m
    rw [mat_mulVec] at e1 e2
    have e3 : ∑ j, (ℓ m j * v j - ℓ j m * v m) - t * ∑ j, (ℓ m j * p j - ℓ j m * p m)
        = ∑ j, ℓ m j * (v j - t * p j) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hm]; ring
    have e4 : 0 ≤ ∑ j, ℓ m j * (v j - t * p j) :=
      sum_nonneg fun j _ => mul_nonneg (hℓ m j) (by linarith [hge j])
    have e5 : 0 ≤ (-t) * (c m * p m) := mul_nonneg (by linarith) (mul_nonneg (hc m) (hp m).le)
    rw [hm] at e1 e3
    nlinarith
  nlinarith [hge i, mul_pos htp (hp i)]

/-- For a small rate of the new edge there is an equilibrium, close to the old one. -/
theorem one_way_near (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) (hab : a ≠ b) {u : V → ℝ} (hu : IsEquilibrium ℓ r K u)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ k, 0 ≤ k → k < ε →
      ∃ u', IsEquilibrium (addEdge ℓ a b k) r K u' ∧ ∀ i, |u' i - u i| ≤ η := by
  set s : V → ℝ := fun i => r i * (2 * u i / K - 1) with hs
  have hp : ∀ i, (mat ℓ s).mulVec u i = -(r i * u i / K * u i) := by
    intro i
    rw [mat_mulVec]
    have := hu.eq i
    unfold field at this
    have e : ∑ j, (ℓ i j * u j - ℓ j i * u i) = -(r i * u i * (1 - u i / K)) := by linarith
    rw [e, hs]; field_simp; ring
  have hc0 : ∀ i, 0 ≤ r i * u i / K := fun i => by have := hr i; have := hu.pos i; positivity
  have hc1 : ∃ i, 0 < r i * u i / K := by
    obtain ⟨i, hi⟩ := hr1; exact ⟨i, by have := hu.pos i; positivity⟩
  obtain ⟨v, hv0, hv⟩ := exists_pos_solution hℓ hirr hu.pos hc0 hc1 hp
  have hv' : ∀ i, -(s i * v i) + ∑ j, (ℓ i j * v j - ℓ j i * v i) = -1 := fun i => by
    rw [← mat_mulVec]; exact hv i
  have hq : ∀ t i, field ℓ r K (fun j => u j + t * v j) i = -t - t ^ 2 * (r i * v i ^ 2 / K) := by
    intro t i
    have h1 := hu.eq i
    have h2 := hv' i
    unfold field at h1 ⊢
    have e : ∑ j, (ℓ i j * (u j + t * v j) - ℓ j i * (u i + t * v i))
        = ∑ j, (ℓ i j * u j - ℓ j i * u i) + t * ∑ j, (ℓ i j * v j - ℓ j i * v i) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    have e1 : ∑ j, (ℓ i j * u j - ℓ j i * u i) = -(r i * u i * (1 - u i / K)) := by linarith
    have e2 : ∑ j, (ℓ i j * v j - ℓ j i * v i) = -1 + s i * v i := by linarith
    rw [e, e1, e2, hs]; field_simp; ring
  -- a small step size
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t * v i < η ∧ t * v i < u i ∧ t * (r i * v i ^ 2 / K) < 1 / 2 := by
    refine eventually_all.2 fun i => ?_
    have lim : ∀ c : ℝ, Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := fun c => by
      simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t * c)
    exact ((lim _).eventually_lt_const hη).and
      (((lim _).eventually_lt_const (hu.pos i)).and ((lim _).eventually_lt_const (by norm_num)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 small
  set t := δ / 2 with htdef
  have ht : 0 < t := by positivity
  have hts := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
  have hX : 0 < 2 * (u a + t * v a) := by have := hu.pos a; have := hv0 a; positivity
  refine ⟨t / (2 * (u a + t * v a)), by positivity, fun k hk hkε => ?_⟩
  have hkt : k * (u a + t * v a) < t / 2 := by
    rw [lt_div_iff₀ hX] at hkε; linarith
  have hka : 0 ≤ k * (t * v a) := mul_nonneg hk (mul_nonneg ht.le (hv0 a).le)
  have hz0 : ∀ i, 0 < u i + -t * v i := fun i => by linarith [(hts i).2.1]
  have hz : ∀ i, 0 ≤ field (addEdge ℓ a b k) r K (fun j => u j + -t * v j) i := by
    intro i
    rw [field_addEdge hab, hq]
    have h1 := (hts i).2.2
    have h2 : t * (t * (r i * v i ^ 2 / K)) ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left h1.le ht.le
    have h3 := mul_nonneg hk (hz0 a).le
    split_ifs <;> nlinarith
  have hy : ∀ i, field (addEdge ℓ a b k) r K (fun j => u j + t * v j) i ≤ 0 := by
    intro i
    rw [field_addEdge hab, hq]
    have h2 : 0 ≤ t ^ 2 * (r i * v i ^ 2 / K) := by have := hr i; positivity
    have h3 : 0 ≤ k * (u a + t * v a) := mul_nonneg hk (by linarith)
    split_ifs <;> linarith
  obtain ⟨u', hu', h1, h2⟩ := exists_between hK (addEdge_nonneg hℓ a b hk) hr hz0
    (fun i => by have := mul_pos ht (hv0 i); simp only; linarith) hz hy
  refine ⟨u', hu', fun i => abs_le.2 ⟨?_, ?_⟩⟩
  · have := h1 i; simp only at this; linarith [(hts i).1]
  · have := h2 i; simp only at this; linarith [(hts i).1]

/-- For a small new one-way edge between twins with `r (2u/K - 1) ≥ 0` at both, the change of
biomass has the sign of the difference of the `r (2u/K - 1)`. -/
theorem one_way_sign (hK : 0 < K) (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∃ i, 0 < r i) (h : Twins ℓ a b) {u : V → ℝ} (hu : IsEquilibrium ℓ r K u)
    (ha : 0 ≤ r a * (2 * (u a / K) - 1)) (hb : 0 ≤ r b * (2 * (u b / K) - 1)) :
    ∃ ε > 0, ∀ k, 0 < k → k < ε → ∃ u', IsEquilibrium (addEdge ℓ a b k) r K u' ∧
      (∀ v, IsEquilibrium (addEdge ℓ a b k) r K v → v = u') ∧
      (r b * (2 * (u b / K) - 1) < r a * (2 * (u a / K) - 1) → ∑ i, u i < ∑ i, u' i) ∧
      (r a * (2 * (u a / K) - 1) < r b * (2 * (u b / K) - 1) → ∑ i, u' i < ∑ i, u i) := by
  have hκ := h.kap_pos hℓ hirr
  set A := r a * (2 * (u a / K) - 1) with hA
  set B := r b * (2 * (u b / K) - 1) with hB
  -- tolerance
  obtain ⟨g, hg, hg1, hg2⟩ : ∃ g > 0, g ≤ kap ℓ a b ∧ (A ≠ B → g ≤ |A - B|) := by
    by_cases hAB : A = B
    · exact ⟨_, hκ, le_rfl, fun h => (h hAB).elim⟩
    · exact ⟨min (kap ℓ a b) |A - B|, lt_min hκ (abs_pos.2 (sub_ne_zero.2 hAB)), min_le_left _ _,
        fun _ => min_le_right _ _⟩
  set R := r a + r b + 1 with hR
  have hR0 : 0 < R := by have := hr a; have := hr b; positivity
  obtain ⟨ε, hε, H⟩ := one_way_near (a := a) (b := b) hK hℓ hirr hr hr1 h.ne hu
    (η := g * K / (3 * R)) (by positivity)
  refine ⟨ε, hε, fun k hk hkε => ?_⟩
  obtain ⟨u', hu', hclose⟩ := H k hk.le hkε
  have hℓ' : ∀ i j, 0 ≤ addEdge ℓ a b k i j := addEdge_nonneg hℓ a b hk.le
  have hirr' := hirr.addEdge a b hk.le
  refine ⟨u', hu', fun v hv => equilibrium_unique hK hℓ' hirr' hr hr1 hv hu', ?_⟩
  obtain ⟨w, hw0, hw, hc⟩ := biomass_change hK hℓ' hirr' hr hr1 hu hu'
  have e := h.adj_diff (k := k) (s := fun i => r i * ((u i + u' i) / K - 1)) (w := w) hw
  have hsum : ∑ i, u' i - ∑ i, u i = k * u a * (w b - w a) := by
    rw [hc]
    have := sum_addEdge (ℓ := ℓ) a b 0 k (fun i j => u j * (w i - w j))
    rw [addEdge_zero] at this
    simp only [← mul_assoc, sub_zero] at this
    exact this
  -- the two coefficients are close to `A` and `B`
  have close : ∀ i, r i ≤ R → |r i * ((u i + u' i) / K - 1) - r i * (2 * (u i / K) - 1)| ≤ g / 3 := by
    intro i hi
    have e1 : r i * ((u i + u' i) / K - 1) - r i * (2 * (u i / K) - 1) = r i / K * (u' i - u i) := by
      field_simp; ring
    have h0 : 0 ≤ r i / K := div_nonneg (hr i) hK.le
    rw [e1, abs_mul, abs_of_nonneg h0]
    calc r i / K * |u' i - u i| ≤ R / K * (g * K / (3 * R)) :=
          mul_le_mul (by gcongr) (hclose i) (abs_nonneg _) (by positivity)
      _ = g / 3 := by field_simp
  have ca := abs_le.1 (close a (by have := hr b; linarith))
  have cb := abs_le.1 (close b (by have := hr a; linarith))
  rw [← hA] at ca
  rw [← hB] at cb
  set sa := r a * ((u a + u' a) / K - 1)
  set sb := r b * ((u b + u' b) / K - 1)
  have hua := hu.pos a
  constructor
  · intro hlt
    have h1 : g ≤ A - B := by have := hg2 hlt.ne'; rwa [abs_of_pos (sub_pos.2 hlt)] at this
    have h2 : sb < sa := by linarith [ca.1, cb.2]
    have h3 : 0 < sb + kap ℓ a b + k := by linarith [cb.1]
    have h4 : w a < w b := by
      by_contra hle
      push Not at hle
      nlinarith [mul_le_mul_of_nonneg_left hle h3.le, mul_pos (sub_pos.2 h2) (hw0 a)]
    have : 0 < k * u a * (w b - w a) := mul_pos (mul_pos hk hua) (sub_pos.2 h4)
    linarith
  · intro hlt
    have h1 : g ≤ B - A := by
      have := hg2 hlt.ne; rw [abs_of_neg (sub_neg.2 hlt)] at this; linarith
    have h2 : sa < sb := by linarith [cb.1, ca.2]
    have h3 : 0 < sa + kap ℓ a b + k := by linarith [ca.1]
    have h4 : w b < w a := by
      by_contra hle
      push Not at hle
      nlinarith [mul_le_mul_of_nonneg_left hle h3.le, mul_pos (sub_pos.2 h2) (hw0 b)]
    have : 0 < k * u a * (w a - w b) := mul_pos (mul_pos hk hua) (sub_pos.2 h4)
    nlinarith

end OneWay

/-! ### The growth rate: a Perron vector on each side -/

section Growth

open Filter Topology

variable {ℓ : V → V → ℝ}

lemma mat_shift (ℓ : V → V → ℝ) (s x : V → ℝ) (t : ℝ) (i : V) :
    (mat ℓ (fun i => s i + t)).mulVec x i = (mat ℓ s).mulVec x i - t * x i := by
  rw [mat_mulVec, mat_mulVec]; ring

/-- **Perron vector**: an irreducible movement matrix with any diagonal has a positive eigenvector. -/
theorem exists_perron [Nonempty V] (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) (s : V → ℝ) :
    ∃ (lam : ℝ) (φ : V → ℝ), (∀ i, 0 < φ i) ∧ ∀ i, (mat ℓ s).mulVec φ i = lam * φ i := by
  -- pairs `(t, p)` with `p` in the simplex and `A p ≤ t p`
  let D : Set (V → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hDc : IsCompact D := by
    refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter (s₁ := {p : V → ℝ | ∀ i, 0 ≤ p i}) (s₂ := {p | ∑ i, p i = 1}) ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (by fun_prop) continuous_const
    · intro p hp i _
      exact ⟨hp.1 i, by rw [← hp.2]; exact single_le_sum (fun i _ => hp.1 i) (mem_univ i)⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, |s i| ≤ C := ⟨∑ i, |s i|, fun i =>
    single_le_sum (f := fun i => |s i|) (fun i _ => abs_nonneg _) (mem_univ i)⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary V))
  let M : ℝ := C + ∑ i, ∑ j, ℓ i j
  let S : Set (ℝ × (V → ℝ)) := {x | x ∈ Set.Icc (-C) M ×ˢ D ∧ ∀ i, (mat ℓ s).mulVec x.2 i ≤ x.1 * x.2 i}
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod hDc).inter_right (t := {x | ∀ i, (mat ℓ s).mulVec x.2 i ≤ x.1 * x.2 i}) ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]; fun_prop
    · fun_prop
  -- summing over all patches: `t ≥ -C` is automatic
  have lower : ∀ (t : ℝ) (p : V → ℝ), p ∈ D → (∀ i, (mat ℓ s).mulVec p i ≤ t * p i) → -C ≤ t := by
    intro t p hp h
    have h1 : ∑ i, (mat ℓ s).mulVec p i = -∑ i, s i * p i := by
      simp only [mat_mulVec, sum_add_distrib, sum_neg_distrib, sum_sub_distrib]
      rw [sum_comm (f := fun i j => ℓ j i * p i)]; ring
    have h2 : ∑ i, (mat ℓ s).mulVec p i ≤ t := by
      calc _ ≤ ∑ i, t * p i := sum_le_sum fun i _ => h i
        _ = t := by rw [← mul_sum, hp.2, mul_one]
    have h3 : ∑ i, s i * p i ≤ C := by
      calc _ ≤ ∑ i, C * p i := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC i)) (hp.1 i)
        _ = C := by rw [← mul_sum, hp.2, mul_one]
    linarith
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hSne : S.Nonempty := by
    let p : V → ℝ := fun _ => 1 / Fintype.card V
    have hpD : p ∈ D := ⟨fun i => by positivity, by simp [p]⟩
    have hle : ∀ i, (mat ℓ s).mulVec p i ≤ M * p i := by
      intro i
      rw [mat_mulVec]
      have h1 : ∑ j, (ℓ i j * p j - ℓ j i * p i) ≤ (∑ i, ∑ j, ℓ i j) * p i := by
        have a1 : ∑ j, (ℓ i j * p j - ℓ j i * p i) ≤ ∑ j, ℓ i j * p i :=
          sum_le_sum fun j _ => by
            have := mul_nonneg (hℓ j i) (hpD.1 i)
            show ℓ i j * p i - ℓ j i * p i ≤ _
            linarith
        rw [← sum_mul] at a1
        have a2 : ∑ j, ℓ i j ≤ ∑ i, ∑ j, ℓ i j :=
          single_le_sum (f := fun i => ∑ j, ℓ i j) (fun i _ => sum_nonneg fun j _ => hℓ i j) (mem_univ i)
        exact a1.trans (mul_le_mul_of_nonneg_right a2 (hpD.1 i))
      have h2 : -(s i * p i) ≤ C * p i := by
        have := mul_le_mul_of_nonneg_right ((neg_abs_le (s i)).trans' (neg_le_neg (hC i))) (hpD.1 i)
        linarith
      simp only [M]; linarith
    exact ⟨(M, p), ⟨⟨lower _ _ hpD hle, le_rfl⟩, hpD⟩, hle⟩
  obtain ⟨⟨lam, p⟩, ⟨⟨hlam, hpD⟩, hp⟩, hmin⟩ := hSc.exists_isMinOn hSne continuous_fst.continuousOn
  simp only at hlam hpD hp
  -- `p` is positive
  have hp0 : ∀ i, 0 < p i := by
    by_contra hneg
    push Not at hneg
    obtain ⟨i₀, hi₀⟩ := hneg
    have h0 : p i₀ = 0 := le_antisymm hi₀ (hpD.1 i₀)
    have all : ∀ i, p i = 0 := closed_eq_univ (T := fun i => p i = 0) hirr h0 fun i hi j hj => by
      have h1 := hp i
      rw [mat_mulVec, hi] at h1
      simp only [mul_zero, sub_zero, neg_zero, zero_add] at h1
      have h2 : ∀ j ∈ (univ : Finset V), 0 ≤ ℓ i j * p j := fun j _ => mul_nonneg (hℓ i j) (hpD.1 j)
      have h3 := (sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm h1 (sum_nonneg h2)) j (mem_univ j)
      exact (mul_eq_zero.1 h3).resolve_left hj.ne'
    have := hpD.2
    simp [all] at this
  refine ⟨lam, p, hp0, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  -- otherwise `lam` could be lowered
  let c : V → ℝ := fun i => lam - (mat ℓ s).mulVec p i / p i
  have hc : ∀ i, 0 ≤ c i := fun i => sub_nonneg.2 ((div_le_iff₀ (hp0 i)).2 (hp i))
  have hc1 : ∃ i, 0 < c i := ⟨i₁, sub_pos.2 ((div_lt_iff₀ (hp0 i₁)).2 (lt_of_le_of_ne (hp i₁) hi₁))⟩
  obtain ⟨v, hv0, hv⟩ := exists_pos_solution (s := fun i => s i + lam) (p := p) (c := c) hℓ hirr hp0 hc hc1
    (fun i => by
      rw [mat_shift]
      have h1 : (mat ℓ s).mulVec p i / p i * p i = (mat ℓ s).mulVec p i := div_mul_cancel₀ _ (hp0 i).ne'
      simp only [c]; linear_combination -h1)
  set N := ∑ i, v i with hNdef
  have hN0 : 0 < N := sum_pos (fun i _ => hv0 i) univ_nonempty
  let p' : V → ℝ := fun i => v i / N
  have hp'D : p' ∈ D := ⟨fun i => (div_pos (hv0 i) hN0).le, by simp only [p', ← sum_div]; exact div_self hN0.ne'⟩
  have hle : ∀ i, (mat ℓ s).mulVec p' i ≤ (lam - 1 / N) * p' i := by
    intro i
    have h1 := hv i
    rw [mat_shift] at h1
    have h2 : (mat ℓ s).mulVec p' i = (mat ℓ s).mulVec v i / N := by
      have : p' = (1 / N) • v := by funext i; simp only [p', Pi.smul_apply, smul_eq_mul]; ring
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : v i ≤ N := single_le_sum (f := v) (fun i _ => (hv0 i).le) (mem_univ i)
    have h4 : (mat ℓ s).mulVec v i = lam * v i - 1 := by linarith
    have h5 : v i / N ≤ 1 := (div_le_one hN0).2 h3
    rw [h2, h4]
    have h6 : (lam - 1 / N) * p' i = (lam * v i - v i / N) / N := by simp only [p']; field_simp
    rw [h6]
    gcongr
  have hmem : (lam - 1 / N, p') ∈ S :=
    ⟨⟨⟨lower _ _ hp'D hle, by have := hlam.2; have : 0 < 1 / N := by positivity
                              linarith⟩, hp'D⟩, hle⟩
  have := hmin hmem
  simp only [Set.mem_ofPred_eq] at this
  have : 0 < 1 / N := by positivity
  linarith

/-- The largest real part of an eigenvalue. -/
noncomputable def spectralBound (A : Matrix V V ℝ) : ℝ :=
  sSup {x | ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re = x}

/-- The metapopulation growth rate: the spectral bound of `diag r + L`. -/
noncomputable def growthRate (ℓ : V → V → ℝ) (r : V → ℝ) : ℝ := spectralBound (mat ℓ fun i => -r i)

/-- A positive right and a positive left eigenvector for the same eigenvalue identify the spectral
bound. -/
lemma spectralBound_eq [Nonempty V] (hℓ : ∀ i j, 0 ≤ ℓ i j) {s : V → ℝ} {lam : ℝ} {φ ψ : V → ℝ}
    (hφ : ∀ i, 0 < φ i) (hφ1 : ∀ i, (mat ℓ s).mulVec φ i = lam * φ i)
    (hψ : ∀ i, 0 < ψ i) (hψ1 : ∀ i, (mat ℓ s).transpose.mulVec ψ i = lam * ψ i) :
    spectralBound (mat ℓ s) = lam := by
  set A := mat ℓ s with hA
  set B := A.map (algebraMap ℝ ℂ) with hB
  have eig : ∀ μ : ℂ, μ ∈ spectrum ℂ B ↔ ∃ x : V → ℂ, x ≠ 0 ∧ B.mulVec x = μ • x := by
    intro μ
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := h.exists_hasEigenvector
      exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩
    · rintro ⟨x, hx0, hx⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (x := x) ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hx), hx0⟩
  have hmem : ((lam : ℝ) : ℂ) ∈ spectrum ℂ B := by
    refine (eig _).2 ⟨fun i => (φ i : ℂ), ?_, ?_⟩
    · intro h
      have := congrFun h (Classical.arbitrary V)
      simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
      exact (hφ _).ne' this
    · funext i
      have := hφ1 i
      simp only [Matrix.mulVec, dotProduct, hB, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this
  -- a shift that makes all entries nonnegative
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, 0 ≤ A i i + c := ⟨∑ i, |A i i|, fun i => by
    have := single_le_sum (f := fun i => |A i i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (A i i)
    linarith⟩
  have hoff : ∀ i j, i ≠ j → 0 ≤ A i j := fun i j hij => by simp [hA, mat, hij, hℓ i j]
  have upper : ∀ μ ∈ spectrum ℂ B, μ.re ≤ lam := by
    intro μ hμ
    obtain ⟨x, hx0, hx⟩ := (eig μ).1 hμ
    have h1 : ∀ i, ‖μ + c‖ * ‖x i‖ ≤ ∑ j, (A i j + if i = j then c else 0) * ‖x j‖ := by
      intro i
      have e : (μ + c) * x i = ∑ j, ((A i j + if i = j then c else 0 : ℝ) : ℂ) * x j := by
        have := congrFun hx i
        simp only [Matrix.mulVec, dotProduct, hB, Matrix.map_apply, Complex.coe_algebraMap,
          Pi.smul_apply, smul_eq_mul] at this
        rw [add_mul, ← this]
        have e2 : ∀ j, ((A i j + if i = j then c else 0 : ℝ) : ℂ) * x j
            = (A i j : ℂ) * x j + if i = j then (c : ℂ) * x j else 0 := by
          intro j; by_cases hij : i = j <;> simp [hij, add_mul]
        simp only [e2, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [← norm_mul, e]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
      by_cases hij : i = j
      · subst hij; simpa using hc i
      · simpa [hij] using hoff i j hij
    have h2 : ‖μ + c‖ * ∑ i, ψ i * ‖x i‖ ≤ (lam + c) * ∑ i, ψ i * ‖x i‖ := by
      calc ‖μ + c‖ * ∑ i, ψ i * ‖x i‖ = ∑ i, ψ i * (‖μ + c‖ * ‖x i‖) := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i, ψ i * ∑ j, (A i j + if i = j then c else 0) * ‖x j‖ :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hψ i).le
        _ = ∑ j, (A.transpose.mulVec ψ j + c * ψ j) * ‖x j‖ := by
            simp only [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            have : ∀ i, ψ i * ((A i j + if i = j then c else 0) * ‖x j‖)
                = (A i j * ψ i) * ‖x j‖ + if i = j then c * ψ i * ‖x j‖ else 0 := by
              intro i; by_cases hij : i = j <;> simp [hij] <;> ring
            simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring
        _ = (lam + c) * ∑ i, ψ i * ‖x i‖ := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hψ1 j]; ring
    have h3 : 0 < ∑ i, ψ i * ‖x i‖ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
      exact sum_pos' (fun i _ => mul_nonneg (hψ i).le (norm_nonneg _))
        ⟨i, mem_univ i, mul_pos (hψ i) (norm_pos_iff.2 hi)⟩
    have h4 := le_of_mul_le_mul_right h2 h3
    have h5 := (Complex.re_le_norm (μ + c)).trans h4
    simp only [Complex.add_re, Complex.ofReal_re] at h5
    linarith
  exact IsGreatest.csSup_eq ⟨⟨_, hmem, Complex.ofReal_re _⟩, by rintro _ ⟨μ, hμ, rfl⟩; exact upper μ hμ⟩

/-- Positive eigenvectors of `diag r + L` on both sides, for the growth rate. -/
theorem perron_pair [Nonempty V] (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) (r : V → ℝ) :
    ∃ φ ψ : V → ℝ, (∀ i, 0 < φ i) ∧ (∀ i, 0 < ψ i) ∧
      (∀ i, r i * φ i + ∑ j, (ℓ i j * φ j - ℓ j i * φ i) = growthRate ℓ r * φ i) ∧
      (∀ i, r i * ψ i + ∑ j, ℓ j i * (ψ j - ψ i) = growthRate ℓ r * ψ i) := by
  obtain ⟨lam, φ, hφ, hφ1⟩ := exists_perron hℓ hirr fun i => -r i
  -- the transpose is a movement matrix with another diagonal
  let s' : V → ℝ := fun i => -r i + ∑ m, ℓ m i - ∑ m, ℓ i m
  have hT : (mat ℓ fun i => -r i).transpose = mat (fun i j => ℓ j i) s' := by
    funext i j
    simp only [Matrix.transpose_apply, mat, s']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hirr' : Irreducible fun i j => ℓ j i := fun i j => (Relation.reflTransGen_swap).2 (hirr j i)
  obtain ⟨lam', ψ, hψ, hψ1⟩ := exists_perron (ℓ := fun i j => ℓ j i) (fun i j => hℓ j i) hirr' s'
  rw [← hT] at hψ1
  have hS : 0 < ∑ i, ψ i * φ i := sum_pos (fun i _ => mul_pos (hψ i) (hφ i)) univ_nonempty
  have e : lam * ∑ i, ψ i * φ i = lam' * ∑ i, ψ i * φ i := by
    have : ψ ⬝ᵥ (mat ℓ fun i => -r i).mulVec φ = (mat ℓ fun i => -r i).transpose.mulVec ψ ⬝ᵥ φ := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp only [dotProduct, hφ1, hψ1] at this
    rw [mul_sum, mul_sum]
    calc _ = ∑ i, ψ i * (lam * φ i) := sum_congr rfl fun i _ => by ring
      _ = _ := this
      _ = _ := sum_congr rfl fun i _ => by ring
  have hll := mul_right_cancel₀ hS.ne' e
  subst hll
  have hg : growthRate ℓ r = lam := spectralBound_eq hℓ hφ hφ1 hψ hψ1
  refine ⟨φ, ψ, hφ, hψ, fun i => ?_, fun i => ?_⟩
  · have := hφ1 i; rw [mat_mulVec] at this; rw [hg]; linarith
  · have := hψ1 i; rw [mat_transpose_mulVec] at this; rw [hg]; linarith

/-- **Exact change of the growth rate.** -/
theorem growth_change [Nonempty V] {ℓ' : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    (hℓ' : ∀ i j, 0 ≤ ℓ' i j) (hirr' : Irreducible ℓ') (r : V → ℝ) :
    ∃ φ ψ : V → ℝ, (∀ i, 0 < φ i) ∧ (∀ i, 0 < ψ i) ∧
      (∀ i, r i * ψ i + ∑ j, ℓ j i * (ψ j - ψ i) = growthRate ℓ r * ψ i) ∧
      (growthRate ℓ' r - growthRate ℓ r) * ∑ i, ψ i * φ i
        = ∑ i, ∑ j, (ℓ' i j - ℓ i j) * φ j * (ψ i - ψ j) := by
  obtain ⟨-, ψ, -, hψ, -, h1⟩ := perron_pair hℓ hirr r
  obtain ⟨φ, -, hφ, -, h2, -⟩ := perron_pair hℓ' hirr' r
  refine ⟨φ, ψ, hφ, hψ, h1, ?_⟩
  have key : ∀ m : V → V → ℝ, ∑ i, ψ i * ∑ j, (m i j * φ j - m j i * φ i)
      = ∑ i, ∑ j, m i j * φ j * (ψ i - ψ j) := by
    intro m
    simp only [mul_sum, mul_sub, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have key2 : ∑ i, φ i * ∑ j, ℓ j i * (ψ j - ψ i) = ∑ i, ∑ j, ℓ i j * φ j * (ψ i - ψ j) := by
    simp only [mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have a1 : growthRate ℓ' r * ∑ i, ψ i * φ i
      = ∑ i, r i * ψ i * φ i + ∑ i, ∑ j, ℓ' i j * φ j * (ψ i - ψ j) := by
    rw [← key, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination -ψ i * h2 i
  have a2 : growthRate ℓ r * ∑ i, ψ i * φ i
      = ∑ i, r i * ψ i * φ i + ∑ i, ∑ j, ℓ i j * φ j * (ψ i - ψ j) := by
    rw [← key2, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination -φ i * h1 i
  rw [sub_mul, a1, a2, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

end Growth

/-! ### A string of one-way edges along a level -/

section Strings

variable {ℓ : V → V → ℝ}

lemma pos_left {x y : ℝ} (h : 0 < x * y) (hy : 0 < y) : 0 < x := (mul_pos_iff_of_pos_right hy).1 h

lemma neg_left {x y : ℝ} (h : x * y < 0) (hy : 0 < y) : x < 0 := by
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hge hy.le]

/-- New one-way edges `c 0 → c 1 → … → c m`, all with rate `k`. -/
def addString {m : ℕ} (ℓ : V → V → ℝ) (c : Fin (m + 1) → V) (k : ℝ) : V → V → ℝ :=
  fun i j => ℓ i j + ∑ t : Fin m, if i = c t.succ ∧ j = c t.castSucc then k else 0

omit [Fintype V] in
lemma addString_nonneg {m : ℕ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (c : Fin (m + 1) → V) {k : ℝ} (hk : 0 ≤ k)
    (i j : V) : 0 ≤ addString ℓ c k i j :=
  add_nonneg (hℓ i j) (sum_nonneg fun t _ => by split_ifs <;> simp [hk])

omit [Fintype V] in
lemma addString_irreducible {m : ℕ} (h : Irreducible ℓ) (c : Fin (m + 1) → V) {k : ℝ} (hk : 0 ≤ k) :
    Irreducible (addString ℓ c k) := fun i j =>
  Relation.ReflTransGen.mono (r := fun i j => 0 < ℓ i j) (p := fun i j => 0 < addString ℓ c k i j)
    (fun i j hij => add_pos_of_pos_of_nonneg hij
      (sum_nonneg fun t _ => by split_ifs <;> simp [hk])) i j (h i j)

lemma sum_ite_pair (a b : V) (k : ℝ) (g : V → V → ℝ) :
    ∑ i, ∑ j, (if i = b ∧ j = a then k else 0) * g i j = k * g b a := by
  have : ∀ i j, (if i = b ∧ j = a then k else 0) * g i j
      = if i = b then (if j = a then k * g i j else 0) else 0 := by
    intro i j; by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]
  simp [this]

/-- **The growth rate falls** along a string of patches with the same outflow whose intrinsic growth
rates decrease in the direction of the string. -/
theorem string_growth {m : ℕ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) {r : V → ℝ}
    {c : Fin (m + 2) → V} (hc : Function.Injective c) (hout : ∀ t j, ℓ j (c t) = ℓ j (c 0))
    (hr : ∀ t : Fin (m + 1), r (c t.succ) < r (c t.castSucc)) :
    StrictAntiOn (fun k => growthRate (addString ℓ c k) r) (Set.Ici 0) := by
  intro k hk k' hk' hkk
  have hk : (0:ℝ) ≤ k := hk
  have hk' : (0:ℝ) ≤ k' := hk'
  have : Nonempty V := ⟨c 0⟩
  obtain ⟨φ, ψ, hφ, hψ, h1, h2⟩ := growth_change (addString_nonneg hℓ c hk) (addString_irreducible hirr c hk)
    (addString_nonneg hℓ c hk') (addString_irreducible hirr c hk') r
  set lam := growthRate (addString ℓ c k) r with hlam
  set R := ∑ j, ℓ j (c 0) * ψ j with hR
  set O := ∑ j, ℓ j (c 0) with hO
  -- the equation of the left eigenvector at `c t`
  have eqn : ∀ t : Fin (m + 2), (lam - r (c t) + O) * ψ (c t)
      = R + ∑ u : Fin (m + 1), if c t = c u.castSucc then k * (ψ (c u.succ) - ψ (c t)) else 0 := by
    intro t
    have e := h1 (c t)
    have e1 : ∑ j, addString ℓ c k j (c t) * (ψ j - ψ (c t)) = R - O * ψ (c t)
        + ∑ u : Fin (m + 1), if c t = c u.castSucc then k * (ψ (c u.succ) - ψ (c t)) else 0 := by
      simp only [addString, add_mul, sum_add_distrib, hout t, sum_mul]
      congr 1
      · rw [hR, hO, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      · rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        by_cases hu : c t = c u.castSucc <;> simp [hu]
    rw [e1] at e
    linarith
  have hlast : (lam - r (c (Fin.last _)) + O) * ψ (c (Fin.last _)) = R := by
    rw [eqn, add_eq_left]
    refine sum_eq_zero fun u _ => ite_eq_right fun h => ?_
    exact (Fin.castSucc_lt_last u).ne (hc h).symm
  have hstep : ∀ u : Fin (m + 1), (lam - r (c u.castSucc) + O) * ψ (c u.castSucc)
      = R + k * (ψ (c u.succ) - ψ (c u.castSucc)) := by
    intro u
    rw [eqn, sum_eq_single u]
    · simp
    · intro v _ hv
      exact ite_eq_right fun h => hv (Fin.castSucc_injective _ (hc h)).symm
    · simp
  have hRpos : 0 < R := by
    have h0 : ∀ j ∈ (univ : Finset V), 0 ≤ ℓ j (c 0) * ψ j := fun j _ => mul_nonneg (hℓ _ _) (hψ j).le
    refine lt_of_le_of_ne (sum_nonneg h0) fun h => ?_
    have h3 := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
    refine closed_eq_univ (T := fun i => i ≠ c 0) hirr (i₀ := c 1)
      (fun h => by have := hc h; simp at this) (fun i _ j hj hja => ?_) (c 0) rfl
    subst hja
    have := h3 i (mem_univ i)
    exact (mul_pos hj (hψ i)).ne' this
  -- strict decrease of the weights along the string, from the end backwards
  have step : ∀ u : Fin (m + 1), (lam - r (c u.succ) + O) * ψ (c u.succ) ≤ R →
      ψ (c u.succ) < ψ (c u.castSucc) := by
    intro u hu
    by_contra hge
    push Not at hge
    have a1 := hstep u
    have a2 : R ≤ (lam - r (c u.castSucc) + O) * ψ (c u.castSucc) := by
      rw [a1]; nlinarith [mul_nonneg hk (sub_nonneg.2 hge)]
    have a3 : 0 < lam - r (c u.castSucc) + O :=
      pos_left (hRpos.trans_le a2) (hψ _)
    have a4 := mul_le_mul_of_nonneg_left hge a3.le
    nlinarith [mul_pos (sub_pos.2 (hr u)) (hψ (c u.succ))]
  have inv : ∀ t : Fin (m + 2), (lam - r (c t) + O) * ψ (c t) ≤ R := by
    intro t
    induction t using Fin.reverseInduction with
    | last => exact hlast.le
    | cast u ih =>
      rw [hstep u]
      nlinarith [mul_nonneg hk (sub_nonneg.2 (step u ih).le)]
  have dec : ∀ u : Fin (m + 1), ψ (c u.succ) < ψ (c u.castSucc) := fun u => step u (inv _)
  have hsum : ∑ i, ∑ j, (addString ℓ c k' i j - addString ℓ c k i j) * φ j * (ψ i - ψ j)
      = (k' - k) * ∑ u : Fin (m + 1), φ (c u.castSucc) * (ψ (c u.succ) - ψ (c u.castSucc)) := by
    have : ∀ i j, (addString ℓ c k' i j - addString ℓ c k i j) * φ j * (ψ i - ψ j)
        = ∑ u : Fin (m + 1), (if i = c u.succ ∧ j = c u.castSucc then k' - k else 0)
            * (φ j * (ψ i - ψ j)) := by
      intro i j
      rw [← sum_mul]
      have : addString ℓ c k' i j - addString ℓ c k i j
          = ∑ u : Fin (m + 1), if i = c u.succ ∧ j = c u.castSucc then k' - k else 0 := by
        unfold addString
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [this]; ring
    simp only [this]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm, mul_sum]
    exact sum_congr rfl fun u _ => sum_ite_pair _ _ _ fun i j => φ j * (ψ i - ψ j)
  have hneg : ∑ u : Fin (m + 1), φ (c u.castSucc) * (ψ (c u.succ) - ψ (c u.castSucc)) < 0 :=
    sum_neg (fun u _ => mul_neg_of_pos_of_neg (hφ _) (sub_neg.2 (dec u))) univ_nonempty
  have hS : 0 < ∑ i, ψ i * φ i := sum_pos (fun i _ => mul_pos (hψ i) (hφ i)) univ_nonempty
  rw [hsum] at h2
  have : (growthRate (addString ℓ c k') r - lam) * ∑ i, ψ i * φ i < 0 := by
    rw [h2]; exact mul_neg_of_pos_of_neg (sub_pos.2 hkk) hneg
  have := neg_left this hS
  show growthRate (addString ℓ c k') r < lam
  linarith

omit [Fintype V] in
lemma addString_two (ℓ : V → V → ℝ) (a b : V) (k : ℝ) : addString ℓ ![a, b] k = addEdge ℓ a b k := by
  funext i j; simp [addString, addEdge]; congr

omit [Fintype V] in
lemma addString_three (ℓ : V → V → ℝ) (a b c : V) (k : ℝ) :
    addString ℓ ![a, b, c] k = addEdge (addEdge ℓ a b k) b c k := by
  funext i j; simp [addString, addEdge, Fin.sum_univ_two, add_assoc]; congr

/-- One edge: it is enough that the left eigenvector is larger at the start than at the end. -/
theorem edge_growth (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ) {r : V → ℝ} {a b : V}
    (H : ∀ k ≥ 0, ∀ (lam : ℝ) (ψ : V → ℝ), (∀ i, 0 < ψ i) →
      (∀ i, r i * ψ i + ∑ j, addEdge ℓ a b k j i * (ψ j - ψ i) = lam * ψ i) → ψ b < ψ a) :
    StrictAntiOn (fun k => growthRate (addEdge ℓ a b k) r) (Set.Ici 0) := by
  intro k hk k' hk' hkk
  have hk : (0:ℝ) ≤ k := hk
  have hk' : (0:ℝ) ≤ k' := hk'
  have : Nonempty V := ⟨a⟩
  obtain ⟨φ, ψ, hφ, hψ, h1, h2⟩ := growth_change (addEdge_nonneg hℓ a b hk) (hirr.addEdge a b hk)
    (addEdge_nonneg hℓ a b hk') (hirr.addEdge a b hk') r
  have h3 := H k hk _ ψ hψ h1
  have h4 := sum_addEdge (ℓ := ℓ) a b k k' (fun i j => φ j * (ψ i - ψ j))
  simp only [← mul_assoc] at h4
  rw [h4] at h2
  have hS : 0 < ∑ i, ψ i * φ i := sum_pos (fun i _ => mul_pos (hψ i) (hφ i)) univ_nonempty
  have : (growthRate (addEdge ℓ a b k') r - growthRate (addEdge ℓ a b k) r) * ∑ i, ψ i * φ i < 0 := by
    rw [h2]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hkk) (hφ a)) (sub_neg.2 h3)
  have := neg_left this hS
  show growthRate (addEdge ℓ a b k') r < growthRate (addEdge ℓ a b k) r
  linarith

/-- Two branches `p - a` and `q - b` hanging on one patch `t`, with equal inner patches. -/
lemma branches {lam ρ ra rb A B C k t p q a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hk : 0 ≤ k)
    (ht : 0 < t) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hr : rb < ra)
    (h1 : ρ * p + (A * (t - p) + B * (a - p)) = lam * p)
    (h2 : ρ * q + (A * (t - q) + B * (b - q)) = lam * q)
    (h3 : ra * a + (C * (p - a) + k * (b - a)) = lam * a)
    (h4 : rb * b + C * (q - b) = lam * b) : b < a := by
  by_contra hle
  push Not at hle
  set α := lam - ρ + A + B with hα
  set D := lam - ra + C + k with hD
  have e1 : α * p = A * t + B * a := by rw [hα]; linarith
  have e2 : α * (p - q) = B * (a - b) := by rw [hα]; linarith
  have e3 : D * a = C * p + k * b := by rw [hD]; linarith
  have e4 : D * (a - b) = C * (p - q) + (ra - rb) * b := by rw [hD]; linarith
  have α0 : 0 < α := by
    have : 0 < α * p := by rw [e1]; positivity
    exact pos_left this hp
  have D0 : 0 < D := by
    have : 0 < D * a := by rw [e3]; positivity
    exact pos_left this ha
  have f1 : C * B ≤ D * α := by
    have g1 : C * p ≤ D * a := by rw [e3]; nlinarith [mul_nonneg hk hb.le]
    have g2 : B * a ≤ α * p := by rw [e1]; nlinarith [mul_pos hA ht]
    have g3 : (C * p) * (B * a) ≤ (D * a) * (α * p) :=
      mul_le_mul g1 g2 (by positivity) (by positivity)
    have g4 : (C * B) * (a * p) ≤ (D * α) * (a * p) := by nlinarith
    exact le_of_mul_le_mul_right g4 (by positivity)
  have f2 : (D * α - C * B) * (a - b) = α * ((ra - rb) * b) := by
    linear_combination α * e4 + C * e2
  have f3 : 0 < α * ((ra - rb) * b) := mul_pos α0 (mul_pos (sub_pos.2 hr) hb)
  nlinarith [mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 hle)]

end Strings

/-! ### Homogeneous flow stream networks -/

/-- A levelled graph: level `0` is upstream, and edges join consecutive levels. -/
structure StreamNetwork (V : Type*) where
  G : SimpleGraph V
  lev : V → ℕ
  adj_lev : ∀ i j, G.Adj i j → lev j = lev i + 1 ∨ lev i = lev j + 1

namespace StreamNetwork

open Classical in
/-- Movement rates: `d + q` downstream, `d` upstream. -/
noncomputable def rate (S : StreamNetwork V) (d q : ℝ) (i j : V) : ℝ :=
  if S.G.Adj i j then (if S.lev j < S.lev i then d + q else d) else 0

variable (S : StreamNetwork V) {d q : ℝ}

omit [Fintype V] [DecidableEq V] in
lemma rate_nonneg (hd : 0 < d) (hq : 0 ≤ q) (i j : V) : 0 ≤ S.rate d q i j := by
  unfold rate; split_ifs <;> linarith

omit [Fintype V] [DecidableEq V] in
lemma rate_irreducible (hd : 0 < d) (hq : 0 ≤ q) (hG : S.G.Connected) :
    Irreducible (S.rate d q) := by
  intro i j
  have := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hG.preconnected i j)
  refine Relation.ReflTransGen.mono (r := S.G.Adj) (p := fun i j => 0 < S.rate d q i j)
    (fun i j h => ?_) i j this
  show 0 < S.rate d q i j
  have h : S.G.Adj i j := h
  unfold rate; rw [ite_eq_left h]; split_ifs <;> linarith

/-- The two profiles that movement leaves unchanged, normalised at the bottom and at the top. -/
noncomputable def low (n : ℕ) (d q : ℝ) (i : V) : ℝ := (d / (d + q)) ^ (n - S.lev i)

noncomputable def high (d q : ℝ) (i : V) : ℝ := ((d + q) / d) ^ S.lev i

omit [Fintype V] [DecidableEq V] in
lemma balanced_low (hd : 0 < d) (hq : 0 ≤ q) {n : ℕ} (hn : ∀ i, S.lev i ≤ n) :
    Balanced (S.rate d q) (S.low n d q) := by
  have hdq : d + q ≠ 0 := by positivity
  intro i j
  unfold rate low
  by_cases h : S.G.Adj i j
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases S.adj_lev i j h with e | e
    · have h1 : n - S.lev i = (n - S.lev j) + 1 := by have := hn j; omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), h1, pow_succ]; field_simp
    · have h1 : n - S.lev j = (n - S.lev i) + 1 := by have := hn i; omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), h1, pow_succ]; field_simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; simp

omit [Fintype V] [DecidableEq V] in
lemma balanced_high (hd : 0 < d) (hq : 0 ≤ q) : Balanced (S.rate d q) (S.high d q) := by
  have hdq : d + q ≠ 0 := by positivity
  intro i j
  unfold rate high
  by_cases h : S.G.Adj i j
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases S.adj_lev i j h with e | e
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), e, pow_succ]; field_simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), e, pow_succ]; field_simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; simp

omit [Fintype V] in
lemma _root_.StreamEdges.Balanced.addBoth {ℓ : V → V → ℝ} {p : V → ℝ} (h : Balanced ℓ p) {a b : V}
    (hab : p a = p b) (k : ℝ) : Balanced (addBoth ℓ a b k) p := by
  intro i j
  have := h i j
  unfold StreamEdges.addBoth addEdge
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : j = a <;> by_cases h4 : j = b <;>
    simp_all [add_mul]

omit [Fintype V] [DecidableEq V] in
lemma low_pos (hd : 0 < d) (hq : 0 ≤ q) (n : ℕ) (i : V) : 0 < S.low n d q i := by
  unfold low; positivity

omit [Fintype V] [DecidableEq V] in
lemma low_le_one (hd : 0 < d) (hq : 0 ≤ q) (n : ℕ) (i : V) : S.low n d q i ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))

omit [Fintype V] [DecidableEq V] in
lemma one_le_high (hd : 0 < d) (hq : 0 ≤ q) (i : V) : 1 ≤ S.high d q i :=
  one_le_pow₀ ((one_le_div hd).2 (by linarith))

/-- The standing assumptions of the paper, and two patches `a`, `b` on one level; no level exceeds
`n`. -/
structure Pair (n : ℕ) (d q K : ℝ) (r : V → ℝ) (a b : V) : Prop where
  conn : S.G.Connected
  top : ∀ i, S.lev i ≤ n
  hd : 0 < d
  hq : 0 ≤ q
  hK : 0 < K
  hr : ∀ i, 0 ≤ r i
  hr1 : ∃ i, 0 < r i
  ne : a ≠ b
  lev_eq : S.lev a = S.lev b

/-- In addition, `a` and `b` have the same neighbours. -/
structure Setting (n : ℕ) (d q K : ℝ) (r : V → ℝ) (a b : V) : Prop extends S.Pair n d q K r a b where
  nbr : ∀ j, S.G.Adj a j ↔ S.G.Adj b j

variable {S} {n : ℕ} {K : ℝ} {r : V → ℝ} {a b : V}

omit [Fintype V] [DecidableEq V] in
lemma Setting.twins (h : S.Setting n d q K r a b) : Twins (S.rate d q) a b := by
  have hab : ¬S.G.Adj a b := fun h' => by have := S.adj_lev a b h'; have := h.lev_eq; omega
  refine ⟨h.ne, fun j _ _ => ?_, fun j _ _ => ?_, ?_⟩
  · unfold rate; rw [h.lev_eq]
    by_cases hj : S.G.Adj a j
    · simp [hj, (h.nbr j).1 hj]
    · have h1 : ¬S.G.Adj b j := fun h' => hj ((h.nbr j).2 h')
      simp [hj, h1]
  · unfold rate; rw [h.lev_eq]
    by_cases hj : S.G.Adj a j
    · simp [hj.symm, ((h.nbr j).1 hj).symm]
    · have h1 : ¬S.G.Adj j a := fun h' => hj h'.symm
      have h2 : ¬S.G.Adj j b := fun h' => hj ((h.nbr j).2 h'.symm)
      simp [h1, h2]
  · unfold rate; rw [ite_eq_right hab, ite_eq_right fun h' => hab h'.symm]

omit [Fintype V] in
lemma Pair.irr (h : S.Pair n d q K r a b) {k : ℝ} (hk : 0 ≤ k) :
    Irreducible (addBoth (S.rate d q) a b k) :=
  ((S.rate_irreducible h.hd h.hq h.conn).addEdge a b hk).addEdge b a hk

omit [Fintype V] in
lemma Pair.nonneg (h : S.Pair n d q K r a b) {k : ℝ} (hk : 0 ≤ k) (i j : V) :
    0 ≤ addBoth (S.rate d q) a b k i j :=
  addEdge_nonneg (addEdge_nonneg (S.rate_nonneg h.hd h.hq) a b hk) b a hk i j

/-- **Bounds** for the equilibrium, whatever the rate of the new edge:
`K (d/(d+q))^(n - level) ≤ u ≤ K ((d+q)/d)^level`. -/
theorem Pair.bounds (h : S.Pair n d q K r a b) {k : ℝ} (hk : 0 ≤ k) {u : V → ℝ}
    (hu : IsEquilibrium (addBoth (S.rate d q) a b k) r K u) (i : V) :
    K * (d / (d + q)) ^ (n - S.lev i) ≤ u i ∧ u i ≤ K * ((d + q) / d) ^ S.lev i := by
  have b1 := (S.balanced_low h.hd h.hq h.top).addBoth (a := a) (b := b)
    (by unfold low; rw [h.lev_eq]) k
  have b2 := (S.balanced_high h.hd h.hq).addBoth (a := a) (b := b) (by unfold high; rw [h.lev_eq]) k
  constructor
  · refine sub_le_super (z := fun i => K * S.low n d q i) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1
      (fun i => ?_) hu.pos (fun i => (hu.eq i).le) i
    rw [b1.field_eq r h.hK]
    have := h.hr i; have := h.hK; have := S.low_pos h.hd h.hq n i
    have : 0 ≤ 1 - S.low n d q i := by linarith [S.low_le_one h.hd h.hq n i]
    positivity
  · refine sub_le_super (y := fun i => K * S.high d q i) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1
      (fun i => (hu.eq i).ge) (fun i => ?_) (fun i => ?_) i
    · have := h.hK; have := S.one_le_high h.hd h.hq i; positivity
    · rw [b2.field_eq r h.hK]
      have h1 := S.one_le_high h.hd h.hq i
      have := h.hr i; have := h.hK
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- For every rate `k ≥ 0` of the new edge there is exactly one positive equilibrium. -/
theorem Pair.existsUnique (h : S.Pair n d q K r a b) {k : ℝ} (hk : 0 ≤ k) :
    ∃! u, IsEquilibrium (addBoth (S.rate d q) a b k) r K u := by
  have b1 := (S.balanced_low h.hd h.hq h.top).addBoth (a := a) (b := b)
    (by unfold low; rw [h.lev_eq]) k
  have b2 := (S.balanced_high h.hd h.hq).addBoth (a := a) (b := b) (by unfold high; rw [h.lev_eq]) k
  have hK := h.hK
  obtain ⟨u, hu, -, -⟩ := exists_between (z := fun i => K * S.low n d q i)
    (y := fun i => K * S.high d q i) h.hK (h.nonneg hk) h.hr
    (fun i => mul_pos hK (S.low_pos h.hd h.hq n i))
    (fun i => mul_le_mul_of_nonneg_left
      ((S.low_le_one h.hd h.hq n i).trans (S.one_le_high h.hd h.hq i)) hK.le)
    (fun i => by
      rw [b1.field_eq r h.hK]
      have := h.hr i; have := S.low_pos h.hd h.hq n i
      have : 0 ≤ 1 - S.low n d q i := by linarith [S.low_le_one h.hd h.hq n i]
      positivity)
    (fun i => by
      rw [b2.field_eq r h.hK]
      have h1 := S.one_le_high h.hd h.hq i
      have := h.hr i
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  exact ⟨u, hu, fun v hv => equilibrium_unique hK (h.nonneg hk) (h.irr hk) h.hr h.hr1 hv hu⟩

open Classical in
/-- The equilibrium when the two-way edge between `a` and `b` has rate `k` (zero if there is none). -/
noncomputable def equil (S : StreamNetwork V) (d q K : ℝ) (r : V → ℝ) (a b : V) (k : ℝ) : V → ℝ :=
  if h : ∃ u, IsEquilibrium (addBoth (S.rate d q) a b k) r K u then h.choose else 0

/-- Total biomass at equilibrium when the two-way edge between `a` and `b` has rate `k`. -/
noncomputable def biomass (S : StreamNetwork V) (d q K : ℝ) (r : V → ℝ) (a b : V) (k : ℝ) : ℝ :=
  ∑ i, S.equil d q K r a b k i

lemma Pair.equil_spec (h : S.Pair n d q K r a b) {k : ℝ} (hk : 0 ≤ k) :
    IsEquilibrium (addBoth (S.rate d q) a b k) r K (S.equil d q K r a b k) := by
  have := (h.existsUnique hk).exists
  unfold equil; rw [dite_eq_left this]; exact this.choose_spec

/-- **Scenarios B.1 and B.2, on every network.** Join two patches of the lowest level that have the
same neighbours. The biomass never rises as the edge gets stronger. No condition on `d` and `q`. -/
theorem Setting.downstream_antitone (h : S.Setting n d q K r a b) (ha : S.lev a = n) :
    AntitoneOn (S.biomass d q K r a b) (Set.Ici 0) := by
  intro k hk k' hk' hkk
  have hk : (0:ℝ) ≤ k := hk
  have hk' : (0:ℝ) ≤ k' := hk'
  have hb : S.lev b = n := h.lev_eq ▸ ha
  have low : ∀ {k}, 0 ≤ k → ∀ i, S.lev i = n → K ≤ S.equil d q K r a b k i := fun hk i hi => by
    simpa [hi] using (h.bounds hk (h.equil_spec hk) i).1
  exact two_way_sinks h.hK (S.rate_nonneg h.hd h.hq) (S.rate_irreducible h.hd h.hq h.conn) h.hr h.hr1
    h.twins hk hkk (h.equil_spec hk) (h.equil_spec hk') (low hk a ha) (low hk b hb) (low hk' a ha)
    (low hk' b hb)

/-- **Scenarios B.3 and B.4, on every network.** Join two patches of the highest level that have the
same neighbours. If `(d/(d+q))^n ≥ 1/2`, the biomass never falls as the edge gets stronger. -/
theorem Setting.upstream_monotone (h : S.Setting n d q K r a b) (ha : S.lev a = 0)
    (hdq : 1 / 2 ≤ (d / (d + q)) ^ n) : MonotoneOn (S.biomass d q K r a b) (Set.Ici 0) := by
  intro k hk k' hk' hkk
  have hk : (0:ℝ) ≤ k := hk
  have hk' : (0:ℝ) ≤ k' := hk'
  have hb : S.lev b = 0 := h.lev_eq ▸ ha
  have mem : ∀ {k}, 0 ≤ k → ∀ i, S.lev i = 0 → S.equil d q K r a b k i ∈ Set.Icc (K / 2) K :=
    fun hk i hi => by
      have := h.bounds hk (h.equil_spec hk) i
      rw [hi, Nat.sub_zero, pow_zero, mul_one] at this
      have hK := h.hK
      exact ⟨by nlinarith [this.1], this.2⟩
  exact two_way_sources h.hK (S.rate_nonneg h.hd h.hq) (S.rate_irreducible h.hd h.hq h.conn) h.hr
    h.hr1 h.twins hk hkk (h.equil_spec hk) (h.equil_spec hk') (mem hk a ha) (mem hk b hb)
    (mem hk' a ha) (mem hk' b hb)

/-- The outcome for a one-way edge from `a` to `b` of small rate: the equilibrium exists, is unique,
and its biomass compares with the old one as `P` says. -/
def SmallEdge (S : StreamNetwork V) (d q K : ℝ) (r : V → ℝ) (a b : V) (P : ℝ → ℝ → Prop) : Prop :=
  ∃ u, IsEquilibrium (S.rate d q) r K u ∧ ∃ ε > 0, ∀ k, 0 < k → k < ε →
    ∃ u', IsEquilibrium (addEdge (S.rate d q) a b k) r K u' ∧
      (∀ v, IsEquilibrium (addEdge (S.rate d q) a b k) r K v → v = u') ∧ P (∑ i, u i) (∑ i, u' i)

lemma Setting.base (h : S.Setting n d q K r a b) :
    ∃ u, IsEquilibrium (S.rate d q) r K u ∧
      (∀ i, K * (d / (d + q)) ^ (n - S.lev i) ≤ u i ∧ u i ≤ K * ((d + q) / d) ^ S.lev i) ∧
      r a * (u a / K) * (1 - u a / K) - r b * (u b / K) * (1 - u b / K)
        = kap (S.rate d q) a b * (u a / K - u b / K) := by
  have h0 := h.equil_spec le_rfl
  have hb := h.bounds le_rfl h0
  rw [addBoth_zero] at h0
  exact ⟨_, h0, hb, scaled h.hK h.twins h0⟩

/-- **Scenarios B.5 and B.7, on every network.** A one-way edge between two patches of the lowest
level with the same neighbours: from the faster growing to the slower growing patch it raises the
biomass, in the other direction it lowers it, for all small rates. -/
theorem Setting.downstream_one_way (h : S.Setting n d q K r a b) (ha : S.lev a = n) :
    (r b < r a → S.SmallEdge d q K r a b (· < ·)) ∧ (r a < r b → S.SmallEdge d q K r a b (· > ·)) := by
  obtain ⟨u, hu, hb, e⟩ := h.base
  have hK := h.hK
  have hlb : S.lev b = n := h.lev_eq ▸ ha
  have xa : 1 ≤ u a / K := (one_le_div hK).2 (by simpa [ha] using (hb a).1)
  have xb : 1 ≤ u b / K := (one_le_div hK).2 (by simpa [hlb] using (hb b).1)
  have hirr := S.rate_irreducible h.hd h.hq h.conn
  have hnn := S.rate_nonneg h.hd h.hq
  have hκ := h.twins.kap_pos hnn hirr
  obtain ⟨ε, hε, H⟩ := one_way_sign hK hnn hirr h.hr h.hr1 h.twins hu
    (mul_nonneg (h.hr a) (by linarith)) (mul_nonneg (h.hr b) (by linarith))
  constructor
  · intro hlt
    have := (sinks_ineq xa xb (h.hr b) hlt.le hκ e).2.2 hlt
    exact ⟨u, hu, ε, hε, fun k h1 h2 => by
      obtain ⟨u', p1, p2, p3, -⟩ := H k h1 h2; exact ⟨u', p1, p2, p3 this⟩⟩
  · intro hlt
    have := (sinks_ineq xb xa (h.hr a) hlt.le hκ (by linarith)).2.2 hlt
    exact ⟨u, hu, ε, hε, fun k h1 h2 => by
      obtain ⟨u', p1, p2, -, p3⟩ := H k h1 h2; exact ⟨u', p1, p2, p3 this⟩⟩

/-- **Scenarios B.6 and B.8, on every network.** The same for two patches of the highest level, if
`(d/(d+q))^n ≥ 1/2`. -/
theorem Setting.upstream_one_way (h : S.Setting n d q K r a b) (ha : S.lev a = 0)
    (hdq : 1 / 2 ≤ (d / (d + q)) ^ n) :
    (r b < r a → S.SmallEdge d q K r a b (· < ·)) ∧ (r a < r b → S.SmallEdge d q K r a b (· > ·)) := by
  obtain ⟨u, hu, hb, e⟩ := h.base
  have hK := h.hK
  have hlb : S.lev b = 0 := h.lev_eq ▸ ha
  have mem : ∀ i, S.lev i = 0 → 1 / 2 ≤ u i / K ∧ u i / K ≤ 1 := fun i hi => by
    have := hb i
    rw [hi, Nat.sub_zero, pow_zero, mul_one] at this
    exact ⟨(le_div_iff₀ hK).2 (by nlinarith [this.1]), (div_le_one hK).2 this.2⟩
  obtain ⟨xa, ya⟩ := mem a ha
  obtain ⟨xb, yb⟩ := mem b hlb
  have hirr := S.rate_irreducible h.hd h.hq h.conn
  have hnn := S.rate_nonneg h.hd h.hq
  have hκ := h.twins.kap_pos hnn hirr
  obtain ⟨ε, hε, H⟩ := one_way_sign hK hnn hirr h.hr h.hr1 h.twins hu
    (mul_nonneg (h.hr a) (by linarith)) (mul_nonneg (h.hr b) (by linarith))
  constructor
  · intro hlt
    have := (sources_ineq xa xb yb (h.hr b) hlt.le hκ e).2.2 hlt
    exact ⟨u, hu, ε, hε, fun k h1 h2 => by
      obtain ⟨u', p1, p2, p3, -⟩ := H k h1 h2; exact ⟨u', p1, p2, p3 this⟩⟩
  · intro hlt
    have := (sources_ineq xb xa ya (h.hr a) hlt.le hκ (by linarith)).2.2 hlt
    exact ⟨u, hu, ε, hε, fun k h1 h2 => by
      obtain ⟨u', p1, p2, -, p3⟩ := H k h1 h2; exact ⟨u', p1, p2, p3 this⟩⟩

/-! ### The networks of Table 1 -/

/-- The network with all edges between consecutive levels. -/
def layers {N : ℕ} (f : Fin N → ℕ) : StreamNetwork (Fin N) where
  G := { Adj := fun i j => f j = f i + 1 ∨ f i = f j + 1
         symm := ⟨fun _ _ h => h.symm⟩
         loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩ }
  lev := f
  adj_lev := fun _ _ h => h

lemma connected_of_root {N : ℕ} {G : SimpleGraph (Fin N)} (c : Fin N) (h : ∀ i, G.Reachable c i) :
    G.Connected :=
  { preconnected := fun i j => (h i).symm.trans (h j), nonempty := ⟨c⟩ }

/-- The assumptions on the parameters in Table 1. -/
structure Params {N : ℕ} (d q K : ℝ) (r : Fin N → ℝ) : Prop where
  hd : 0 < d
  hq : 0 ≤ q
  hK : 0 < K
  hr : ∀ i, 0 ≤ r i
  hr1 : ∃ i, 0 < r i

lemma sqrt_condition {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (h : q / (√2 - 1) < d) :
    1 / 2 ≤ (d / (d + q)) ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have h3 : q < d * (√2 - 1) := (div_lt_iff₀ (by linarith)).1 h
  have h4 : d + q < d * √2 := by linarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ d + q) h4.le]

variable {d q K : ℝ}

lemma conn_1_1_2 : (layers ![0, 1, 2, 2]).G.Connected := by
  refine connected_of_root 1 fun i => ?_
  fin_cases i
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by simp [layers])

lemma conn_2_1_2 : (layers ![0, 0, 1, 2, 2]).G.Connected := by
  refine connected_of_root 2 fun i => ?_
  fin_cases i
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by simp [layers])

lemma conn_2_1_1 : (layers ![0, 0, 1, 2]).G.Connected := by
  refine connected_of_root 2 fun i => ?_
  fin_cases i
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by simp [layers])

lemma set_1_1_2 {r : Fin 4 → ℝ} (h : Params d q K r) :
    (layers ![0, 1, 2, 2]).Setting 2 d q K r 2 3 where
  conn := conn_1_1_2
  top := by intro i; fin_cases i <;> simp [layers]
  hd := h.hd
  hq := h.hq
  hK := h.hK
  hr := h.hr
  hr1 := h.hr1
  ne := by decide
  lev_eq := rfl
  nbr := fun j => Iff.rfl

lemma set_2_1_2 {r : Fin 5 → ℝ} (h : Params d q K r) :
    (layers ![0, 0, 1, 2, 2]).Setting 2 d q K r 3 4 where
  conn := conn_2_1_2
  top := by intro i; fin_cases i <;> simp [layers]
  hd := h.hd
  hq := h.hq
  hK := h.hK
  hr := h.hr
  hr1 := h.hr1
  ne := by decide
  lev_eq := rfl
  nbr := fun j => Iff.rfl

lemma set_2_1_2' {r : Fin 5 → ℝ} (h : Params d q K r) :
    (layers ![0, 0, 1, 2, 2]).Setting 2 d q K r 0 1 where
  conn := conn_2_1_2
  top := by intro i; fin_cases i <;> simp [layers]
  hd := h.hd
  hq := h.hq
  hK := h.hK
  hr := h.hr
  hr1 := h.hr1
  ne := by decide
  lev_eq := rfl
  nbr := fun j => Iff.rfl

lemma set_2_1_1 {r : Fin 4 → ℝ} (h : Params d q K r) :
    (layers ![0, 0, 1, 2]).Setting 2 d q K r 0 1 where
  conn := conn_2_1_1
  top := by intro i; fin_cases i <;> simp [layers]
  hd := h.hd
  hq := h.hq
  hK := h.hK
  hr := h.hr
  hr1 := h.hr1
  ne := by decide
  lev_eq := rfl
  nbr := fun j => Iff.rfl

/-- **B.1**: structure 1-1-2, new edge 3 ↔ 4 (here numbered from 0). -/
theorem table_B1 {r : Fin 4 → ℝ} (h : Params d q K r) :
    AntitoneOn ((layers ![0, 1, 2, 2]).biomass d q K r 2 3) (Set.Ici 0) :=
  (set_1_1_2 h).downstream_antitone rfl

/-- **B.2**: structure 2-1-2, new edge 4 ↔ 5. -/
theorem table_B2 {r : Fin 5 → ℝ} (h : Params d q K r) :
    AntitoneOn ((layers ![0, 0, 1, 2, 2]).biomass d q K r 3 4) (Set.Ici 0) :=
  (set_2_1_2 h).downstream_antitone rfl

/-- **B.3**: structure 2-1-1, new edge 1 ↔ 2, with the condition of the paper. -/
theorem table_B3 {r : Fin 4 → ℝ} (h : Params d q K r) (hdq : q / (√2 - 1) < d) :
    MonotoneOn ((layers ![0, 0, 1, 2]).biomass d q K r 0 1) (Set.Ici 0) :=
  (set_2_1_1 h).upstream_monotone rfl (sqrt_condition h.hd h.hq hdq)

/-- **B.4**: structure 2-1-2, new edge 1 ↔ 2, with the condition of the paper. -/
theorem table_B4 {r : Fin 5 → ℝ} (h : Params d q K r) (hdq : q / (√2 - 1) < d) :
    MonotoneOn ((layers ![0, 0, 1, 2, 2]).biomass d q K r 0 1) (Set.Ici 0) :=
  (set_2_1_2' h).upstream_monotone rfl (sqrt_condition h.hd h.hq hdq)

/-- **B.5**: structure 1-1-2, new edge 3 → 4, `r₃ > r₄`: the biomass initially increases. -/
theorem table_B5 {r : Fin 4 → ℝ} (h : Params d q K r) (hr : r 3 < r 2) :
    (layers ![0, 1, 2, 2]).SmallEdge d q K r 2 3 (· < ·) :=
  ((set_1_1_2 h).downstream_one_way rfl).1 hr

/-- **B.6**: structure 2-1-1, new edge 1 → 2, `r₁ > r₂`: the biomass initially increases. -/
theorem table_B6 {r : Fin 4 → ℝ} (h : Params d q K r) (hdq : q / (√2 - 1) < d) (hr : r 1 < r 0) :
    (layers ![0, 0, 1, 2]).SmallEdge d q K r 0 1 (· < ·) :=
  ((set_2_1_1 h).upstream_one_way rfl (sqrt_condition h.hd h.hq hdq)).1 hr

/-- **B.7**: structure 1-1-2, new edge 3 → 4, `r₃ < r₄`: the biomass initially decreases. -/
theorem table_B7 {r : Fin 4 → ℝ} (h : Params d q K r) (hr : r 2 < r 3) :
    (layers ![0, 1, 2, 2]).SmallEdge d q K r 2 3 (· > ·) :=
  ((set_1_1_2 h).downstream_one_way rfl).2 hr

/-- **B.8**: structure 2-1-1, new edge 1 → 2, `r₁ < r₂`: the biomass initially decreases. -/
theorem table_B8 {r : Fin 4 → ℝ} (h : Params d q K r) (hdq : q / (√2 - 1) < d) (hr : r 0 < r 1) :
    (layers ![0, 0, 1, 2]).SmallEdge d q K r 0 1 (· > ·) :=
  ((set_2_1_1 h).upstream_one_way rfl (sqrt_condition h.hd h.hq hdq)).2 hr

/-! ### Without the same neighbours the general sentence fails -/

/-- Four patches: 1 → 3, 2 → 3, 2 → 4 (here numbered from 0). Patches 1, 2 lie upstream. -/
def zigzag : StreamNetwork (Fin 4) where
  G := { Adj := fun i j => (i, j) ∈ ({(0, 2), (2, 0), (1, 2), (2, 1), (1, 3), (3, 1)} : Finset _)
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  lev := ![0, 0, 1, 1]
  adj_lev := by decide

lemma zigzag_connected : zigzag.G.Connected := by
  have h02 : zigzag.G.Adj 2 0 := by simp [zigzag]
  have h12 : zigzag.G.Adj 2 1 := by simp [zigzag]
  have h13 : zigzag.G.Adj 1 3 := by simp [zigzag]
  refine connected_of_root 2 fun i => ?_
  fin_cases i
  · exact h02.reachable
  · exact h12.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable.trans h13.reachable

/-- The sentence "adding a bi-directional edge between two sinks (`u > K`) decreases the total
biomass", read for any two patches of one level in any network, even with `≤` in place of `<`. -/
def GeneralSinkClaim : Prop :=
  ∀ (N n : ℕ) (S : StreamNetwork (Fin N)) (d q K : ℝ) (r : Fin N → ℝ) (a b : Fin N),
    S.Pair n d q K r a b → K < S.equil d q K r a b 0 a → K < S.equil d q K r a b 0 b →
    ∀ k > 0, S.biomass d q K r a b k ≤ S.biomass d q K r a b 0

/-- The sentence "adding edges between two sources (`u < K`) increases the total biomass", under the
condition `(d/(d+q))^(n - level) > 1/2` of the paper, even with `≤` in place of `<`. -/
def GeneralSourceClaim : Prop :=
  ∀ (N n : ℕ) (S : StreamNetwork (Fin N)) (d q K : ℝ) (r : Fin N → ℝ) (a b : Fin N),
    S.Pair n d q K r a b → 1 / 2 < (d / (d + q)) ^ (n - S.lev a) →
    S.equil d q K r a b 0 a < K → S.equil d q K r a b 0 b < K →
    ∀ k > 0, S.biomass d q K r a b 0 ≤ S.biomass d q K r a b k

lemma zigzag_pair {a b : Fin 4} (hab : a ≠ b) (hl : zigzag.lev a = zigzag.lev b) {d q K : ℝ}
    {r : Fin 4 → ℝ} (h : Params d q K r) : zigzag.Pair 1 d q K r a b where
  conn := zigzag_connected
  top := by intro i; fin_cases i <;> simp [zigzag]
  hd := h.hd
  hq := h.hq
  hK := h.hK
  hr := h.hr
  hr1 := h.hr1
  ne := hab
  lev_eq := hl

lemma equil_zero_eq {V : Type*} [Fintype V] [DecidableEq V] {S : StreamNetwork V} {n : ℕ}
    {d q K : ℝ} {r : V → ℝ} {a b : V} (h : S.Pair n d q K r a b) {u : V → ℝ}
    (hu : IsEquilibrium (S.rate d q) r K u) : S.equil d q K r a b 0 = u := by
  have h0 := h.equil_spec le_rfl
  rw [addBoth_zero] at h0
  exact equilibrium_unique h.hK (S.rate_nonneg h.hd h.hq) (S.rate_irreducible h.hd h.hq h.conn) h.hr
    h.hr1 h0 hu

/-- Here `K = 5`, `d = 1`, `q = 5`, `r = (9, 9/4, 1, 2/3)`, `k = 5`: inside the range that the paper
sampled. The two downstream patches hold `10` and `15/2`, the biomass is `22.5` without the edge and
more than `23.1` with it. -/
theorem not_generalSinkClaim : ¬GeneralSinkClaim := by
  intro H
  have hP : Params 1 5 5 ![9, 9 / 4, 1, 2 / 3] := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, ⟨0, by simp⟩⟩
    fin_cases i <;> simp <;> norm_num
  have h := zigzag_pair (a := 2) (b := 3) (by decide) rfl hP
  have h0 : zigzag.equil 1 5 5 ![9, 9 / 4, 1, 2 / 3] 2 3 0 = ![10 / 3, 5 / 3, 10, 15 / 2] := by
    refine equil_zero_eq h ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp [field, rate, zigzag, Fin.sum_univ_four] <;> norm_num
  have h1 := H 4 1 zigzag 1 5 5 ![9, 9 / 4, 1, 2 / 3] 2 3 h (by rw [h0]; simp; norm_num)
    (by rw [h0]; simp; norm_num) 5 (by norm_num)
  have h2 := h.equil_spec (k := 5) (by norm_num)
  have h3 := sub_le_super (z := ![755 / 232, 50 / 29, 75 / 8, 255 / 29]) h.hK (h.nonneg (by norm_num))
    (h.irr (by norm_num)) h.hr h.hr1 (fun i => by
      fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num)
    h2.pos (fun i => (h2.eq i).le)
  unfold biomass at h1
  rw [h0] at h1
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have a3 := h3 3
  simp [Fin.sum_univ_four] at h1 a0 a1 a2 a3
  linarith

/-- Here `K = 5`, `d = 3`, `q = 2`, `r = (10/3, 25/8, 5/28, 70/11)`, `k = 1`. The two upstream patches
hold `9/2` and `4`; the edge lowers the biomass below its old value `21`. -/
theorem not_generalSourceClaim : ¬GeneralSourceClaim := by
  intro H
  have hP : Params 3 2 5 ![10 / 3, 25 / 8, 5 / 28, 70 / 11] := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, ⟨0, by simp⟩⟩
    fin_cases i <;> simp <;> norm_num
  have h := zigzag_pair (a := 0) (b := 1) (by decide) rfl hP
  have h0 : zigzag.equil 3 2 5 ![10 / 3, 25 / 8, 5 / 28, 70 / 11] 0 1 0 = ![9 / 2, 4, 7, 11 / 2] := by
    refine equil_zero_eq h ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp [field, rate, zigzag, Fin.sum_univ_four] <;> norm_num
  have h1 := H 4 1 zigzag 3 2 5 ![10 / 3, 25 / 8, 5 / 28, 70 / 11] 0 1 h (by simp [zigzag]; norm_num)
    (by rw [h0]; simp; norm_num) (by rw [h0]; simp; norm_num) 1 (by norm_num)
  have h2 := h.equil_spec (k := 1) (by norm_num)
  have h3 := sub_le_super (y := ![351 / 79, 319 / 79, 552 / 79, 436 / 79]) h.hK (h.nonneg (by norm_num))
    (h.irr (by norm_num)) h.hr h.hr1 (fun i => (h2.eq i).ge)
    (fun i => by fin_cases i <;> simp) (fun i => by
      fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num)
  unfold biomass at h1
  rw [h0] at h1
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have a3 := h3 3
  simp [Fin.sum_univ_four] at h1 a0 a1 a2 a3
  linarith

/-! ### Table 1, scenarios G.1 to G.6 -/

omit [DecidableEq V] [Fintype V] in
lemma rate_out_eq {S : StreamNetwork V} {d q : ℝ} {a b : V} (hl : S.lev a = S.lev b)
    (hn : ∀ j, S.G.Adj a j ↔ S.G.Adj b j) (j : V) : S.rate d q j a = S.rate d q j b := by
  unfold rate; rw [hl]
  by_cases hj : S.G.Adj a j
  · simp [hj.symm, ((hn j).1 hj).symm]
  · have h1 : ¬S.G.Adj j a := fun h' => hj h'.symm
    have h2 : ¬S.G.Adj j b := fun h' => hj ((hn j).2 h'.symm)
    simp [h1, h2]

/-- **A string of one-way edges along one level of any connected network**, through patches with the
same
neighbours: if the intrinsic growth rates decrease along the string, the growth rate strictly
decreases with the rate `k` of the new edges. -/
theorem string_strictAnti {S : StreamNetwork V} {m : ℕ} {d q : ℝ} {r : V → ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    (hG : S.G.Connected) {c : Fin (m + 2) → V} (hc : Function.Injective c)
    (hl : ∀ t, S.lev (c t) = S.lev (c 0)) (hn : ∀ t j, S.G.Adj (c t) j ↔ S.G.Adj (c 0) j)
    (hr : ∀ t : Fin (m + 1), r (c t.succ) < r (c t.castSucc)) :
    StrictAntiOn (fun k => growthRate (addString (S.rate d q) c k) r) (Set.Ici 0) :=
  string_growth (S.rate_nonneg hd hq) (S.rate_irreducible hd hq hG) hc
    (fun t j => rate_out_eq (hl t) (hn t) j) hr

lemma conn_3_1 : (layers ![0, 0, 0, 1]).G.Connected := by
  refine connected_of_root 3 fun i => ?_
  fin_cases i
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by simp [layers])

lemma conn_1_3 : (layers ![0, 1, 1, 1]).G.Connected := by
  refine connected_of_root 0 fun i => ?_
  fin_cases i
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by simp [layers])

/-- **G.1**: structure 3-1, new edges 1 → 2 → 3, `r₁ > r₂ > r₃`. -/
theorem table_G1 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 4 → ℝ} (h1 : r 1 < r 0) (h2 : r 2 < r 1) :
    StrictAntiOn (fun k => growthRate
      (addEdge (addEdge ((layers ![0, 0, 0, 1]).rate d q) 0 1 k) 1 2 k) r) (Set.Ici 0) := by
  have := string_strictAnti (S := layers ![0, 0, 0, 1]) (m := 1) (r := r) (c := ![0, 1, 2]) hd hq conn_3_1
    (by decide) (fun t => by fin_cases t <;> rfl)
    (fun t j => by fin_cases t <;> exact Iff.rfl) (fun t => by fin_cases t; exacts [h1, h2])
  simpa only [addString_three] using this

/-- **G.2**: structure 1-3, new edges 2 → 3 → 4, `r₂ > r₃ > r₄`. -/
theorem table_G2 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 4 → ℝ} (h1 : r 2 < r 1) (h2 : r 3 < r 2) :
    StrictAntiOn (fun k => growthRate
      (addEdge (addEdge ((layers ![0, 1, 1, 1]).rate d q) 1 2 k) 2 3 k) r) (Set.Ici 0) := by
  have := string_strictAnti (S := layers ![0, 1, 1, 1]) (m := 1) (r := r) (c := ![1, 2, 3]) hd hq conn_1_3
    (by decide) (fun t => by fin_cases t <;> rfl)
    (fun t j => by fin_cases t <;> exact Iff.rfl) (fun t => by fin_cases t; exacts [h1, h2])
  simpa only [addString_three] using this

/-- **G.5**: structure 2-1-2, new edge 1 → 2, `r₁ > r₂`. -/
theorem table_G5 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 5 → ℝ} (h1 : r 1 < r 0) :
    StrictAntiOn (fun k => growthRate (addEdge ((layers ![0, 0, 1, 2, 2]).rate d q) 0 1 k) r)
      (Set.Ici 0) := by
  have := string_strictAnti (S := layers ![0, 0, 1, 2, 2]) (m := 0) (r := r) (c := ![0, 1]) hd hq conn_2_1_2
    (by decide) (fun t => by fin_cases t <;> rfl)
    (fun t j => by fin_cases t <;> exact Iff.rfl) (fun t => by fin_cases t; exact h1)
  simpa only [addString_two] using this

/-- **G.6**: structure 2-1-2, new edge 4 → 5, `r₄ > r₅`. -/
theorem table_G6 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 5 → ℝ} (h1 : r 4 < r 3) :
    StrictAntiOn (fun k => growthRate (addEdge ((layers ![0, 0, 1, 2, 2]).rate d q) 3 4 k) r)
      (Set.Ici 0) := by
  have := string_strictAnti (S := layers ![0, 0, 1, 2, 2]) (m := 0) (r := r) (c := ![3, 4]) hd hq conn_2_1_2
    (by decide) (fun t => by fin_cases t <;> rfl)
    (fun t j => by fin_cases t <;> exact Iff.rfl) (fun t => by fin_cases t; exact h1)
  simpa only [addString_two] using this

/-- The left network of Figure 5: 1 → 2 → 4 and 1 → 3 → 5 (here numbered from 0). -/
def fork : StreamNetwork (Fin 5) where
  G := { Adj := fun i j => (i, j) ∈
           ({(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1), (2, 4), (4, 2)} : Finset _)
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  lev := ![0, 1, 1, 2, 2]
  adj_lev := by decide

/-- The right network of Figure 5: 1 → 3 → 5 and 2 → 4 → 5 (here numbered from 0). -/
def join : StreamNetwork (Fin 5) where
  G := { Adj := fun i j => (i, j) ∈
           ({(0, 2), (2, 0), (1, 3), (3, 1), (2, 4), (4, 2), (3, 4), (4, 3)} : Finset _)
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  lev := ![0, 0, 1, 1, 2]
  adj_lev := by decide

lemma fork_connected : fork.G.Connected := by
  have h1 : fork.G.Adj 0 1 := by simp [fork]
  have h2 : fork.G.Adj 0 2 := by simp [fork]
  have h3 : fork.G.Adj 1 3 := by simp [fork]
  have h4 : fork.G.Adj 2 4 := by simp [fork]
  refine connected_of_root 0 fun i => ?_
  fin_cases i
  exacts [SimpleGraph.Reachable.refl _, h1.reachable, h2.reachable, h1.reachable.trans h3.reachable,
    h2.reachable.trans h4.reachable]

lemma join_connected : join.G.Connected := by
  have h1 : join.G.Adj 4 2 := by simp [join]
  have h2 : join.G.Adj 4 3 := by simp [join]
  have h3 : join.G.Adj 2 0 := by simp [join]
  have h4 : join.G.Adj 3 1 := by simp [join]
  refine connected_of_root 4 fun i => ?_
  fin_cases i
  exacts [h1.reachable.trans h3.reachable, h2.reachable.trans h4.reachable, h1.reachable, h2.reachable,
    SimpleGraph.Reachable.refl _]

/-- **G.3**: structure 1-2-2 of Figure 5, new edge 4 → 5, `r₄ > r₅`, `r₂ = r₃`. -/
theorem table_G3 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 5 → ℝ} (h1 : r 4 < r 3) (h2 : r 1 = r 2) :
    StrictAntiOn (fun k => growthRate (addEdge (fork.rate d q) 3 4 k) r) (Set.Ici 0) := by
  refine edge_growth (fork.rate_nonneg hd hq) (fork.rate_irreducible hd hq fork_connected) ?_
  intro k hk lam ψ hψ H
  have e1 := H 1
  have e2 := H 2
  have e3 := H 3
  have e4 := H 4
  simp [addEdge, rate, fork, Fin.sum_univ_five] at e1 e2 e3 e4
  exact branches (lam := lam) (k := k) (A := d) (B := d + q) (C := d) (t := ψ 0) (p := ψ 1) (q := ψ 2) (ρ := r 1) hd
    (by linarith) hd hk (hψ 0) (hψ 1) (hψ 3) (hψ 4) h1 (by linarith) (by rw [h2]; linarith)
    (by linarith) (by linarith)

/-- **G.4**: structure 2-2-1 of Figure 5, new edge 1 → 2, `r₁ > r₂`, `r₃ = r₄`. -/
theorem table_G4 {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) {r : Fin 5 → ℝ} (h1 : r 1 < r 0) (h2 : r 2 = r 3) :
    StrictAntiOn (fun k => growthRate (addEdge (join.rate d q) 0 1 k) r) (Set.Ici 0) := by
  refine edge_growth (join.rate_nonneg hd hq) (join.rate_irreducible hd hq join_connected) ?_
  intro k hk lam ψ hψ H
  have e1 := H 2
  have e2 := H 3
  have e3 := H 0
  have e4 := H 1
  simp [addEdge, rate, join, Fin.sum_univ_five] at e1 e2 e3 e4
  exact branches (lam := lam) (k := k) (A := d + q) (B := d) (C := d + q) (t := ψ 4) (p := ψ 2) (q := ψ 3) (ρ := r 2)
    (by linarith) hd (by linarith) hk (hψ 4) (hψ 2) (hψ 0) (hψ 1) h1 (by linarith)
    (by rw [h2]; linarith) (by linarith) (by linarith)



/-! ### The sentence on the growth rate fails without the same neighbours, too -/

/-- A test vector bounds the growth rate from above. -/
lemma growthRate_le [Nonempty V] {ℓ : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    {r x : V → ℝ} {c : ℝ} (hx : ∀ i, 0 < x i)
    (h : ∀ i, r i * x i + ∑ j, (ℓ i j * x j - ℓ j i * x i) ≤ c * x i) : growthRate ℓ r ≤ c := by
  obtain ⟨φ, ψ, -, hψ, -, h1⟩ := perron_pair hℓ hirr r
  have key : ∑ i, ψ i * (r i * x i + ∑ j, (ℓ i j * x j - ℓ j i * x i))
      = growthRate ℓ r * ∑ i, ψ i * x i := by
    have e : ∑ i, ψ i * ∑ j, (ℓ i j * x j - ℓ j i * x i) = ∑ i, x i * ∑ j, ℓ j i * (ψ j - ψ i) := by
      simp only [mul_sum, mul_sub, sum_sub_distrib]
      congr 1
      · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [mul_add, sum_add_distrib]
    rw [e, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination x i * h1 i
  have hS : 0 < ∑ i, ψ i * x i := sum_pos (fun i _ => mul_pos (hψ i) (hx i)) univ_nonempty
  have : growthRate ℓ r * ∑ i, ψ i * x i ≤ c * ∑ i, ψ i * x i := by
    rw [← key, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (h i) (hψ i).le]
  exact le_of_mul_le_mul_right this hS

/-- A test vector bounds the growth rate from below. -/
lemma le_growthRate [Nonempty V] {ℓ : V → V → ℝ} (hℓ : ∀ i j, 0 ≤ ℓ i j) (hirr : Irreducible ℓ)
    {r x : V → ℝ} {c : ℝ} (hx : ∀ i, 0 < x i)
    (h : ∀ i, c * x i ≤ r i * x i + ∑ j, (ℓ i j * x j - ℓ j i * x i)) : c ≤ growthRate ℓ r := by
  obtain ⟨φ, ψ, -, hψ, -, h1⟩ := perron_pair hℓ hirr r
  have key : ∑ i, ψ i * (r i * x i + ∑ j, (ℓ i j * x j - ℓ j i * x i))
      = growthRate ℓ r * ∑ i, ψ i * x i := by
    have e : ∑ i, ψ i * ∑ j, (ℓ i j * x j - ℓ j i * x i) = ∑ i, x i * ∑ j, ℓ j i * (ψ j - ψ i) := by
      simp only [mul_sum, mul_sub, sum_sub_distrib]
      congr 1
      · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [mul_add, sum_add_distrib]
    rw [e, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination x i * h1 i
  have hS : 0 < ∑ i, ψ i * x i := sum_pos (fun i _ => mul_pos (hψ i) (hx i)) univ_nonempty
  have : c * ∑ i, ψ i * x i ≤ growthRate ℓ r * ∑ i, ψ i * x i := by
    rw [← key, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (h i) (hψ i).le]
  exact le_of_mul_le_mul_right this hS

/-- The sentence "adding string of one-directional edges to a single level decreases the
metapopulation growth rate if the intrinsic growth rates are decreasing in the direction of flow",
with the caveat that all patches flowing into the level have the same growth rate and all patches
that it flows into have the same growth rate, read for one edge in any network, with `≤`. -/
def GeneralGrowthClaim : Prop :=
  ∀ (N : ℕ) (S : StreamNetwork (Fin N)) (d q : ℝ) (r : Fin N → ℝ) (a b : Fin N),
    S.G.Connected → 0 < d → 0 ≤ q → (∀ i, 0 ≤ r i) → a ≠ b → S.lev a = S.lev b → r b < r a →
    (∀ i j, S.lev i + 1 = S.lev a → S.lev j + 1 = S.lev a → r i = r j) →
    (∀ i j, S.lev i = S.lev a + 1 → S.lev j = S.lev a + 1 → r i = r j) →
    ∀ k > 0, growthRate (addEdge (S.rate d q) a b k) r ≤ growthRate (S.rate d q) r

/-- Four patches: 1 → 2, 1 → 3 → 4 (here numbered from 0). -/
def branch : StreamNetwork (Fin 4) where
  G := { Adj := fun i j => (i, j) ∈ ({(0, 1), (1, 0), (0, 2), (2, 0), (2, 3), (3, 2)} : Finset _)
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  lev := ![0, 1, 1, 2]
  adj_lev := by decide

lemma branch_connected : branch.G.Connected := by
  have h1 : branch.G.Adj 0 1 := by simp [branch]
  have h2 : branch.G.Adj 0 2 := by simp [branch]
  have h3 : branch.G.Adj 2 3 := by simp [branch]
  refine connected_of_root 0 fun i => ?_
  fin_cases i
  exacts [SimpleGraph.Reachable.refl _, h1.reachable, h2.reachable, h2.reachable.trans h3.reachable]

/-- Here `d = q = 1` and `r = (4, 2, 1, 4)`; the edge 2 → 3 with rate `1` leads from growth rate `2`
to growth rate `1` and raises the growth rate of the whole from below `3.433` to above `3.436`. -/
theorem not_generalGrowthClaim : ¬GeneralGrowthClaim := by
  intro H
  have hnn := branch.rate_nonneg (d := 1) (q := 1) one_pos zero_le_one
  have hirr := branch.rate_irreducible (d := 1) (q := 1) one_pos zero_le_one branch_connected
  have h := H 4 branch 1 1 ![4, 2, 1, 4] 1 2 branch_connected one_pos zero_le_one
    (fun i => by fin_cases i <;> simp) (by decide) rfl (by simp)
    (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp_all [branch])
    (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp_all [branch]) 1 one_pos
  have up : growthRate (branch.rate 1 1) ![4, 2, 1, 4] ≤ 3433 / 1000 :=
    growthRate_le (x := ![12, 10, 31, 144]) hnn hirr (fun i => by fin_cases i <;> simp) (fun i => by
      fin_cases i <;> simp [rate, branch, Fin.sum_univ_four] <;> norm_num)
  have lo : 3436 / 1000 ≤ growthRate (addEdge (branch.rate 1 1) 1 2 1) ![4, 2, 1, 4] :=
    le_growthRate (x := ![9, 5, 26, 119]) (addEdge_nonneg hnn 1 2 zero_le_one)
      (hirr.addEdge 1 2 zero_le_one) (fun i => by fin_cases i <;> simp) (fun i => by
      fin_cases i <;> simp [rate, addEdge, branch, Fin.sum_univ_four] <;> norm_num)
  linarith

/-! ### Sharper counterexamples (found by the review) -/

/-- Figure 5 left plus the edge 2-5 (the paper's numbering), here from 0. -/
def fork14 : StreamNetwork (Fin 5) where
  G := { Adj := fun i j => (i, j) ∈
           ({(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1), (1, 4), (4, 1), (2, 4), (4, 2)} : Finset _)
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  lev := ![0, 1, 1, 2, 2]
  adj_lev := by decide

lemma fork14_connected : fork14.G.Connected := by
  have h1 : fork14.G.Adj 0 1 := by simp [fork14]
  have h2 : fork14.G.Adj 0 2 := by simp [fork14]
  have h3 : fork14.G.Adj 1 3 := by simp [fork14]
  have h4 : fork14.G.Adj 2 4 := by simp [fork14]
  refine connected_of_root 0 fun i => ?_
  fin_cases i
  exacts [SimpleGraph.Reachable.refl _, h1.reachable, h2.reachable, h1.reachable.trans h3.reachable,
    h2.reachable.trans h4.reachable]

/-- With exactly one additional edge (2-5) in the left network of Figure 5, scenario G.3 fails: `r₄ > r₅` and
`r₂ = r₃` hold, and the new edge 4 → 5 raises the growth rate from below `2.23` to above `2.25`. -/
theorem g3_fails_with_extra_edge :
    growthRate (fork14.rate 1 1) ![0, 4, 4, 1, 0]
      < growthRate (addEdge (fork14.rate 1 1) 3 4 10) ![0, 4, 4, 1, 0] := by
  have hnn := fork14.rate_nonneg (d := 1) (q := 1) one_pos zero_le_one
  have hirr := fork14.rate_irreducible (d := 1) (q := 1) one_pos zero_le_one fork14_connected
  have up : growthRate (fork14.rate 1 1) ![0, 4, 4, 1, 0] ≤ 223 / 100 :=
    growthRate_le (x := ![74, 158, 300, 142, 217]) hnn hirr (fun i => by fin_cases i <;> simp) (fun i => by
      fin_cases i <;> simp [rate, fork14, Fin.sum_univ_five] <;> norm_num)
  have lo : 225 / 100 ≤ growthRate (addEdge (fork14.rate 1 1) 3 4 10) ![0, 4, 4, 1, 0] :=
    le_growthRate (x := ![2247, 4079, 10000, 665, 8161]) (addEdge_nonneg hnn 3 4 (by norm_num))
      (hirr.addEdge 3 4 (by norm_num)) (fun i => by fin_cases i <;> simp) (fun i => by
      fin_cases i <;> simp [rate, addEdge, fork14, Fin.sum_univ_five] <;> norm_num)
  linarith

/-- Two sinks, both above `K`, with the condition of the sentence for sources (`d > q / (√2 - 1)`) and with
equal growth rates on the other level: the biomass still rises. -/
theorem sink_counterexample : ∃ (h : zigzag.Pair 1 1 (1/4) 5 ![10, 10, 0, 1/4] 2 3),
    (1/4 : ℝ) / (√2 - 1) < 1 ∧
    5 < zigzag.equil 1 (1/4) 5 ![10, 10, 0, 1/4] 2 3 0 2 ∧ 5 < zigzag.equil 1 (1/4) 5 ![10, 10, 0, 1/4] 2 3 0 3 ∧
    zigzag.biomass 1 (1/4) 5 ![10, 10, 0, 1/4] 2 3 0 < zigzag.biomass 1 (1/4) 5 ![10, 10, 0, 1/4] 2 3 3 := by
  have hP : Params 1 (1/4) 5 ![10, 10, 0, 1/4] := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, ⟨0, by norm_num⟩⟩
    fin_cases i <;> simp <;> norm_num
  have h := zigzag_pair (a := 2) (b := 3) (by decide) rfl hP
  refine ⟨h, ?_, ?_⟩
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : 5/4 < √2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [div_lt_iff₀ (by linarith)]; linarith
  have e0 := h.equil_spec (k := 0) le_rfl
  have e3 := h.equil_spec (k := 3) (by norm_num)
  have sub : ∀ (k : ℝ), 0 ≤ k → ∀ z u : Fin 4 → ℝ,
      (∀ i, 0 ≤ field (addBoth (zigzag.rate 1 (1/4)) 2 3 k) ![10, 10, 0, 1/4] 5 z i) →
      IsEquilibrium (addBoth (zigzag.rate 1 (1/4)) 2 3 k) ![10, 10, 0, 1/4] 5 u → ∀ i, z i ≤ u i :=
    fun k hk z u hz hu i => sub_le_super (z := z) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1 hz hu.pos
      (fun i => (hu.eq i).le) i
  have sup : ∀ (k : ℝ), 0 ≤ k → ∀ y u : Fin 4 → ℝ, (∀ i, 0 < y i) →
      (∀ i, field (addBoth (zigzag.rate 1 (1/4)) 2 3 k) ![10, 10, 0, 1/4] 5 y i ≤ 0) →
      IsEquilibrium (addBoth (zigzag.rate 1 (1/4)) 2 3 k) ![10, 10, 0, 1/4] 5 u → ∀ i, u i ≤ y i :=
    fun k hk y u hy0 hy hu i => sub_le_super (y := y) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1
      (fun i => (hu.eq i).ge) hy0 hy i
  have hlo := sub 3 (by norm_num) ![49899/10000, 49769/10000, 15343/2500, 30381/5000] _ (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e3
  have hhi := sup 0 (by norm_num) ![24993/5000, 24869/5000, 15583/2500, 59393/10000] _ (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e0
  have hs := sub 0 le_rfl ![49983/10000, 49733/10000, 31159/5000, 29687/5000] _ (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e0
  refine ⟨lt_of_lt_of_le ?_ (hs 2), lt_of_lt_of_le ?_ (hs 3), ?_⟩
  · simp <;> norm_num
  · simp <;> norm_num
  unfold biomass
  have a0 := hlo 0
  have a1 := hlo 1
  have a2 := hlo 2
  have a3 := hlo 3
  have b0 := hhi 0
  have b1 := hhi 1
  have b2 := hhi 2
  have b3 := hhi 3
  simp [Fin.sum_univ_four] at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
  linarith

/-- Two sources, both below `K`, with `d > q / (√2 - 1)` and equal growth rates on the other level: the
biomass still falls. -/
theorem source_counterexample : ∃ (h : zigzag.Pair 1 1 (1/4) 5 ![1/2, 0, 10, 10] 0 1),
    (1/4 : ℝ) / (√2 - 1) < 1 ∧
    zigzag.equil 1 (1/4) 5 ![1/2, 0, 10, 10] 0 1 0 0 < 5 ∧ zigzag.equil 1 (1/4) 5 ![1/2, 0, 10, 10] 0 1 0 1 < 5 ∧
    zigzag.biomass 1 (1/4) 5 ![1/2, 0, 10, 10] 0 1 3 < zigzag.biomass 1 (1/4) 5 ![1/2, 0, 10, 10] 0 1 0 := by
  have hP : Params 1 (1/4) 5 ![1/2, 0, 10, 10] := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, ⟨0, by norm_num⟩⟩
    fin_cases i <;> simp <;> norm_num
  have h := zigzag_pair (a := 0) (b := 1) (by decide) rfl hP
  refine ⟨h, ?_, ?_⟩
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : 5/4 < √2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [div_lt_iff₀ (by linarith)]; linarith
  have e0 := h.equil_spec (k := 0) le_rfl
  have e3 := h.equil_spec (k := 3) (by norm_num)
  have sub : ∀ (k : ℝ), 0 ≤ k → ∀ z u : Fin 4 → ℝ,
      (∀ i, 0 ≤ field (addBoth (zigzag.rate 1 (1/4)) 0 1 k) ![1/2, 0, 10, 10] 5 z i) →
      IsEquilibrium (addBoth (zigzag.rate 1 (1/4)) 0 1 k) ![1/2, 0, 10, 10] 5 u → ∀ i, z i ≤ u i :=
    fun k hk z u hz hu i => sub_le_super (z := z) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1 hz hu.pos
      (fun i => (hu.eq i).le) i
  have sup : ∀ (k : ℝ), 0 ≤ k → ∀ y u : Fin 4 → ℝ, (∀ i, 0 < y i) →
      (∀ i, field (addBoth (zigzag.rate 1 (1/4)) 0 1 k) ![1/2, 0, 10, 10] 5 y i ≤ 0) →
      IsEquilibrium (addBoth (zigzag.rate 1 (1/4)) 0 1 k) ![1/2, 0, 10, 10] 5 u → ∀ i, u i ≤ y i :=
    fun k hk y u hy0 hy hu i => sub_le_super (y := y) h.hK (h.nonneg hk) (h.irr hk) h.hr h.hr1
      (fun i => (hu.eq i).ge) hy0 hy i
  have hlo := sub 0 (by norm_num) ![534/125, 1003/250, 5029/1000, 5001/1000] _ (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e0
  have hhi := sup 3 (by norm_num) ![41523/10000, 40897/10000, 12563/2500, 50103/10000] _ (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e3
  have hs := sup 0 le_rfl ![4273/1000, 4013/1000, 503/100, 2501/500] _ (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by
    fin_cases i <;> simp [field, rate, zigzag, addBoth, addEdge, Fin.sum_univ_four] <;> norm_num) e0
  refine ⟨lt_of_le_of_lt (hs 0) ?_, lt_of_le_of_lt (hs 1) ?_, ?_⟩
  · simp <;> norm_num
  · simp <;> norm_num
  unfold biomass
  have a0 := hlo 0
  have a1 := hlo 1
  have a2 := hlo 2
  have a3 := hlo 3
  have b0 := hhi 0
  have b1 := hhi 1
  have b2 := hhi 2
  have b3 := hhi 3
  simp [Fin.sum_univ_four] at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
  linarith

end StreamNetwork

end StreamEdges
