import Mathlib

/-!
# Reciprocal contact structures and uniform mitigation in the multi-type SIR final size

## Setting
`n` types, population fractions `π i > 0` with sum `1`, a matrix `K ≥ 0` which is irreducible,
has spectral radius `1` and satisfies detailed balance `π i K i j = π j K j i`
(`IsReciprocalStructure`). For a reproduction number `c > 1` the attack vector `z(c)` is the
positive solution of `z i = 1 - exp (-c (K z) i)` (`IsAttackVector`, `attack`), the outbreak size
is `Ω(c) = ∑ π i z i(c)` (`outbreak`), `h(c)` is the positive root of `h = 1 - exp (-c h)`
(`homAttack`), and `g(c) = Ω(c) / h(c)` (`gRatio`). The reduction of the attack rate from `R0`
to `Re` is `ρ = 1 - outbreak Re / outbreak R0` (`reduction`).

Existence and uniqueness of `z(c)` are proved here for every `K ≥ 0` with a positive fixed vector
(`existsUnique_attack`), and of `h(c)` for every `c > 1` (`existsUnique_homAttack`), so that the
chosen functions `attack` and `homAttack` are the objects named above. All witnesses below have
such a fixed vector. That every irreducible `K` with spectral radius `1` has one (Perron and
Frobenius) is not formalised here.

## What is proved
* `conjecture63_false`: Conjecture 6.3 of the source ("under detailed balance `g` is
  nondecreasing") is false.
* `theoremA_hypotheses`, `theoremA_unique`, `theoremA`, `theoremA_enclosures`: a three-type
  witness with `g(101/100) < g(1001/1000)` and certified enclosures of both values.
* `theoremA_reductions`: for `R0 = 1.01` and `Re = 1.001` the relative reduction of the attack
  rate is smaller in the structured population than in the homogeneous one
  (`ρ_S < ρ_H`, with `ρ_S` in `[0.898385, 0.898395]` and `ρ_H` in `[0.898795, 0.898805]`), and the
  size of this effect.
* `theoremA_threshold`: `g(1+) = 232/737` and `g'(1+) = -18944/59697`, as one-sided limits.
* `theoremB`: for every `C > 0` there is a three-type structure with `K > 0` and `1 < c1 < c2`
  with `g(c1) / g(c2) > C`.

## How to read the unbounded factor
The unbounded quantity is only the ratio of the remaining outbreak fractions,
`(1 - ρ_S) / (1 - ρ_H) = g(c1) / g(c2)`. It is not an unbounded difference of the reductions:
since `1 - ρ_S ≤ 1`, a factor above `C` forces `1 - ρ_H < 1 / C` (both facts are part of
`theoremB`). The demonstrated practical effects are tiny. In the witness of Theorem A the attack
rate at `R0` is about `0.6` percent and the two reductions differ by about `0.04` percentage
points. The structures are synthetic and strongly heterogeneous, with `R0` near `1`. Nothing here
suggests practical relevance for real mitigation.

## What is not proved
The general formula for `g'(1+)`, any statement far from the threshold, and anything about two types.

## Proof idea
* Comparison: if `y` is a subsolution and `Y > 0` a supersolution of
  `z ↦ 1 - exp (-c K z)`, then `y ≤ Y` (look at a type maximising `y i / Y i` and use strict
  concavity). This gives uniqueness, and every certificate below.
* Theorem A: rational sub- and supersolutions, with the exponential enclosed by its Taylor
  polynomial. The threshold values come from explicit sub- and supersolutions that are cubic
  polynomials in `c - 1`.
* Theorem B: two blocks `{1, 2}` and `{3}` coupled with a small weight `γ`. With
  `v = (1, M^3, M^2)` the threshold limit of `g` is at least of order `M ^ (-2)` for every
  `γ` in `(0, 1)`, while a supersolution of the uncoupled system, which persists for small `γ`,
  gives
  `g(c2)` of order at most `M ^ (-3)` at a suitable `c2 > 1`.

## Sources
* Refuted statement: Conjecture 6.3 of "Logarithmic means and Perron weights: certified bounds on
  the SIR outbreak size and exact inequalities for structured populations", author line
  "Claude (Anthropic), operated by Juan Ospina", rStation math_173, version 1,
  <https://rstation.ai/api/v1/papers/math_173/versions/1/download>. There `M = R0 K`. The platform
  lists it as accepted; this is not journal peer review, and its review leaves the conjecture open.
  The source already shows `g ≤ 1` and identifies the threshold limit (its Theorems 5.8 and 5.9).
* Related observations for particular country data, not theorems: Maier,
  <https://arxiv.org/abs/2612.24220>. Comparison of final sizes (not reductions) at equal `R0`:
  Andreasen 2011, <https://pmc.ncbi.nlm.nih.gov/articles/PMC7088810>.
-/

namespace AppliedTheorems.MitigationReversal

open Matrix Filter Topology

/-! ## Definitions -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- `z` is a positive solution of the final size equation at reproduction number `c`. -/
def IsAttackVector (K : Matrix ι ι ℝ) (c : ℝ) (z : ι → ℝ) : Prop :=
  (∀ i, 0 < z i) ∧ ∀ i, z i = 1 - Real.exp (-(c * (K *ᵥ z) i))

/-- The attack vector `z(c)`: a positive solution of the final size equation, if there is one. -/
noncomputable def attack (K : Matrix ι ι ℝ) (c : ℝ) : ι → ℝ :=
  Classical.epsilon (IsAttackVector K c)

/-- The outbreak size `Ω(c)`. -/
noncomputable def outbreak (π : ι → ℝ) (K : Matrix ι ι ℝ) (c : ℝ) : ℝ :=
  ∑ i, π i * attack K c i

/-- `h` is a positive root of the homogeneous final size equation at `c`. -/
def IsHomAttack (c h : ℝ) : Prop := 0 < h ∧ h = 1 - Real.exp (-(c * h))

/-- The homogeneous attack rate `h(c)`. -/
noncomputable def homAttack (c : ℝ) : ℝ := Classical.epsilon (IsHomAttack c)

/-- `g(c) = Ω(c) / h(c)`. -/
noncomputable def gRatio (π : ι → ℝ) (K : Matrix ι ι ℝ) (c : ℝ) : ℝ :=
  outbreak π K c / homAttack c

/-- The relative reduction of the attack rate `f` when `R0` is lowered to `Re`. -/
noncomputable def reduction (f : ℝ → ℝ) (R0 Re : ℝ) : ℝ := 1 - f Re / f R0

/-- The hypotheses of the setting. -/
structure IsReciprocalStructure [DecidableEq ι] (π : ι → ℝ) (K : Matrix ι ι ℝ) : Prop where
  pop_pos : ∀ i, 0 < π i
  pop_sum : ∑ i, π i = 1
  irreducible : K.IsIrreducible
  radius : spectralRadius ℂ (K.map Complex.ofReal) = 1
  balance : ∀ i j, π i * K i j = π j * K j i

end Definitions

/-- Conjecture 6.3 of rStation math_173, written for `K = M / R0`. -/
def Conjecture63 : Prop :=
  ∀ (n : ℕ) (π : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ),
    IsReciprocalStructure π K → MonotoneOn (gRatio π K) (Set.Ioi 1)

/-! ## Comparison, existence and uniqueness -/

section General

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}

lemma mulVec_mono (hK : ∀ i j, 0 ≤ K i j) {y z : ι → ℝ} (h : ∀ i, y i ≤ z i) (i : ι) :
    (K *ᵥ y) i ≤ (K *ᵥ z) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hK i j)

lemma mulVec_nn (hK : ∀ i j, 0 ≤ K i j) {y : ι → ℝ} (h : ∀ i, 0 ≤ y i) (i : ι) :
    0 ≤ (K *ᵥ y) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (h j)

lemma one_sub_exp_mul_lt {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    1 - Real.exp (-(t * s)) < t * (1 - Real.exp (-s)) := by
  have h1 : -1 ≤ Real.exp (-s) - 1 := by linarith [Real.exp_pos (-s)]
  have h2 : Real.exp (-s) - 1 ≠ 0 := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact (sub_neg.2 this).ne
  have h := one_add_mul_self_lt_rpow_one_add h1 h2 ht
  rw [add_sub_cancel, ← Real.exp_mul, show -s * t = -(t * s) by ring] at h
  linarith

/-- Comparison principle: a subsolution lies below every positive supersolution. -/
theorem le_of_sub_super (hK : ∀ i j, 0 ≤ K i j) {c : ℝ} (hc : 0 ≤ c) {y Y : ι → ℝ}
    (hy : ∀ i, y i ≤ 1 - Real.exp (-(c * (K *ᵥ y) i)))
    (hY : ∀ i, 0 < Y i)
    (hY' : ∀ i, 1 - Real.exp (-(c * (K *ᵥ Y) i)) ≤ Y i) : ∀ i, y i ≤ Y i := by
  intro j
  by_contra hj
  rw [not_le] at hj
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => y k / Y k)
    ⟨j, Finset.mem_univ j⟩
  set t := y i / Y i with ht
  have ht1 : 1 < t := lt_of_lt_of_le ((one_lt_div (hY j)).2 hj) (hi j (Finset.mem_univ j))
  have hyi : y i = t * Y i := by rw [ht, div_mul_cancel₀ _ (hY i).ne']
  have hle : ∀ k, y k ≤ (t • Y) k := fun k =>
    (div_le_iff₀ (hY k)).1 (hi k (Finset.mem_univ k))
  have hKy : (K *ᵥ y) i ≤ t * (K *ᵥ Y) i := by
    have := mulVec_mono hK hle i
    rwa [mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  have hs : 0 ≤ c * (K *ᵥ Y) i := mul_nonneg hc (mulVec_nn hK (fun k => (hY k).le) i)
  have h1 : y i ≤ 1 - Real.exp (-(t * (c * (K *ᵥ Y) i))) := by
    refine (hy i).trans ?_
    have : c * (K *ᵥ y) i ≤ t * (c * (K *ᵥ Y) i) :=
      (mul_le_mul_of_nonneg_left hKy hc).trans_eq (by ring)
    linarith [Real.exp_le_exp.2 (neg_le_neg this)]
  rcases hs.eq_or_lt with h | h
  · rw [← h, mul_zero, neg_zero, Real.exp_zero, sub_self, hyi] at h1
    exact absurd h1 (not_le.2 (mul_pos (zero_lt_one.trans ht1) (hY i)))
  · have h2 := one_sub_exp_mul_lt h ht1
    have h3 := mul_le_mul_of_nonneg_left (hY' i) (zero_lt_one.trans ht1).le
    linarith

/-- For `K ≥ 0` with a positive fixed vector and `c > 1` there is exactly one positive solution of
the final size equation. -/
theorem existsUnique_attack (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = v) {c : ℝ} (hc : 1 < c) : ∃! z, IsAttackVector K c z := by
  have hc0 : (0 : ℝ) < c := by linarith
  refine existsUnique_of_exists_of_unique ?_ ?_
  swap
  · intro z w hz hw
    funext i
    exact le_antisymm
      (le_of_sub_super hK hc0.le (fun k => (hz.2 k).le) hw.1 (fun k => (hw.2 k).ge) i)
      (le_of_sub_super hK hc0.le (fun k => (hw.2 k).le) hz.1 (fun k => (hz.2 k).ge) i)
  set F : (ι → ℝ) → ι → ℝ := fun y i => 1 - Real.exp (-(c * (K *ᵥ y) i)) with hF
  have mono : ∀ y z : ι → ℝ, (∀ i, y i ≤ z i) → ∀ i, F y i ≤ F z i := by
    intro y z h i
    have := Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (mulVec_mono hK h i) hc0.le))
    simp only [hF]
    linarith
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  set ε : ℝ := (c - 1) / c / (1 + ∑ i, v i) with hε
  have hε0 : 0 < ε := div_pos (div_pos (by linarith) hc0) (by linarith)
  have hεv : ∀ i, ε * v i ≤ (c - 1) / c := by
    intro i
    have h1 : v i ≤ 1 + ∑ j, v j := by
      have := Finset.single_le_sum (f := v) (fun j _ => (hv j).le) (Finset.mem_univ i)
      linarith
    calc ε * v i ≤ ε * (1 + ∑ j, v j) := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = (c - 1) / c := by rw [hε]; exact div_mul_cancel₀ _ (by positivity)
  have hfrac : (c - 1) / c ≤ 1 := by rw [div_le_one hc0]; linarith
  have hstart : ∀ i, ε * v i ≤ F (ε • v) i := by
    intro i
    have hx0 : 0 < ε * v i := mul_pos hε0 (hv i)
    have hxc : c * (ε * v i) ≤ c - 1 := by
      have := (le_div_iff₀ hc0).1 (hεv i)
      linarith
    have hKi : c * (K *ᵥ (ε • v)) i = c * (ε * v i) := by
      rw [mulVec_smul, hKv, Pi.smul_apply, smul_eq_mul]
    have hpos : 0 < 1 + c * (ε * v i) := by positivity
    have hexp : Real.exp (-(c * (ε * v i))) ≤ (1 + c * (ε * v i))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (c * (ε * v i))])
    have h2 : (1 + c * (ε * v i))⁻¹ ≤ 1 - ε * v i := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have := mul_nonneg hx0.le (sub_nonneg.2 hxc)
      nlinarith
    simp only [hF]
    rw [hKi]
    linarith
  set S : Set (ι → ℝ) := {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ i, y i ≤ F y i} with hS
  have hmem : ε • v ∈ S :=
    ⟨fun i => ⟨(mul_pos hε0 (hv i)).le, (hεv i).trans hfrac⟩, hstart⟩
  set z : ι → ℝ := fun i => sSup ((fun y : ι → ℝ => y i) '' S) with hz
  have hbdd : ∀ i, BddAbove ((fun y : ι → ℝ => y i) '' S) := fun i =>
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 i).2⟩
  have hle : ∀ y ∈ S, ∀ i, y i ≤ z i := fun y hy i => le_csSup (hbdd i) ⟨y, hy, rfl⟩
  have hzF : ∀ i, z i ≤ F z i := by
    intro i
    refine csSup_le ⟨_, ⟨_, hmem, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hy.2 i).trans (mono y z (hle y hy) i)
  have hz0 : ∀ i, 0 < z i := fun i => lt_of_lt_of_le (mul_pos hε0 (hv i)) (hle _ hmem i)
  have hFz : F z ∈ S := by
    refine ⟨fun i => ⟨?_, ?_⟩, mono z (F z) hzF⟩
    · exact le_trans (hz0 i).le (hzF i)
    · simp only [hF]
      linarith [Real.exp_pos (-(c * (K *ᵥ z) i))]
  exact ⟨z, hz0, fun i => le_antisymm (hzF i) (hle _ hFz i)⟩

/-- Under the same hypotheses `attack` is the solution. -/
theorem isAttackVector_attack (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = v) {c : ℝ} (hc : 1 < c) : IsAttackVector K c (attack K c) :=
  Classical.epsilon_spec (existsUnique_attack hK hv hKv hc).exists

lemma sub_le_attack (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = v) {c : ℝ} (hc : 1 < c) {y : ι → ℝ}
    (hy : ∀ i, y i ≤ 1 - Real.exp (-(c * (K *ᵥ y) i))) : ∀ i, y i ≤ attack K c i := by
  have h := isAttackVector_attack hK hv hKv hc
  exact le_of_sub_super hK (by linarith) hy h.1 fun i => (h.2 i).ge

lemma attack_le_super (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = v) {c : ℝ} (hc : 1 < c) {Y : ι → ℝ} (hY : ∀ i, 0 < Y i)
    (hY' : ∀ i, 1 - Real.exp (-(c * (K *ᵥ Y) i)) ≤ Y i) : ∀ i, attack K c i ≤ Y i := by
  have h := isAttackVector_attack hK hv hKv hc
  exact le_of_sub_super hK (by linarith) (fun i => (h.2 i).le) hY hY'

/-! ### The homogeneous model as the one-type case -/

lemma one_nn : ∀ i j : Unit, (0 : ℝ) ≤ (1 : Matrix Unit Unit ℝ) i j := by
  intro i j
  simp

lemma isAttackVector_one (c : ℝ) (z : Unit → ℝ) :
    IsAttackVector (1 : Matrix Unit Unit ℝ) c z ↔ IsHomAttack c (z ()) := by
  simp only [IsAttackVector, IsHomAttack, one_mulVec]
  exact ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

theorem existsUnique_homAttack {c : ℝ} (hc : 1 < c) : ∃! h, IsHomAttack c h := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_attack (K := (1 : Matrix Unit Unit ℝ)) one_nn
    (v := fun _ => 1) (fun _ => one_pos) (one_mulVec _) hc
  refine ⟨z (), (isAttackVector_one c z).1 hz, fun h hh => ?_⟩
  exact congrFun (huniq (fun _ => h) ((isAttackVector_one c _).2 hh)) ()

theorem isHomAttack_homAttack {c : ℝ} (hc : 1 < c) : IsHomAttack c (homAttack c) :=
  Classical.epsilon_spec (existsUnique_homAttack hc).exists

lemma attack_one {c : ℝ} (hc : 1 < c) : attack (1 : Matrix Unit Unit ℝ) c () = homAttack c :=
  (existsUnique_homAttack hc).unique
    ((isAttackVector_one c _).1
      (isAttackVector_attack one_nn (v := fun _ => 1) (fun _ => one_pos) (one_mulVec _) hc))
    (isHomAttack_homAttack hc)

/-! ### Irreducibility and spectral radius -/

omit [Fintype ι] in
lemma irreducible_of_pos (h : ∀ i j, 0 < K i j) : K.IsIrreducible := by
  refine ⟨fun i j => (h i j).le, fun i j => ?_⟩
  let := K.toQuiver
  exact ⟨Quiver.Hom.toPath (PLift.up (h i j)), by simp [Quiver.Hom.toPath]⟩

theorem spectralRadius_eq_one [DecidableEq ι] [Nonempty ι] (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hKv : K *ᵥ v = v) :
    spectralRadius ℂ (K.map Complex.ofReal) = 1 := by
  set A : Matrix ι ι ℂ := K.map Complex.ofReal with hA
  have heig : ∀ k : ℂ, k ∈ spectrum ℂ A ↔ ∃ x : ι → ℂ, x ≠ 0 ∧ A *ᵥ x = k • x := by
    intro k
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← exists_mulVec_eq_zero_iff]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero,
      eq_comm]
  have hbound : ∀ k ∈ spectrum ℂ A, ‖k‖ ≤ 1 := by
    intro k hk
    obtain ⟨x, hx0, hx⟩ := (heig k).1 hk
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖ / v j)
      Finset.univ_nonempty
    set m := ‖x i‖ / v i with hm
    have hxj : ∀ j, ‖x j‖ ≤ m * v j := fun j =>
      (div_le_iff₀ (hv j)).1 (hi j (Finset.mem_univ j))
    have hm0 : 0 < m := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      exact lt_of_lt_of_le (div_pos (norm_pos_iff.2 hj) (hv j)) (hi j (Finset.mem_univ j))
    have hxi : ‖x i‖ = m * v i := by rw [hm, div_mul_cancel₀ _ (hv i).ne']
    have h1 : ‖k‖ * ‖x i‖ ≤ ‖x i‖ := by
      calc ‖k‖ * ‖x i‖ = ‖(A *ᵥ x) i‖ := by rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
        _ ≤ ∑ j, K i j * (m * v j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, hA, map_apply, Complex.norm_real, Real.norm_of_nonneg (hK i j)]
          exact mul_le_mul_of_nonneg_left (hxj j) (hK i j)
        _ = m * (K *ᵥ v) i := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = ‖x i‖ := by rw [hKv, hxi]
    have hpos : 0 < ‖x i‖ := hxi ▸ mul_pos hm0 (hv i)
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos
  have h1 : (1 : ℂ) ∈ spectrum ℂ A := by
    refine (heig 1).2 ⟨fun i => (v i : ℂ), ?_, ?_⟩
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have h2 := congrFun h i
      rw [Pi.zero_apply, Complex.ofReal_eq_zero] at h2
      exact (hv i).ne' h2
    · funext i
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hKv i)
      simpa [mulVec, dotProduct, hA] using this
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
  refine le_antisymm (iSup₂_le fun k hk => ?_) ?_
  · rcases hk with hk | hk
    · exact_mod_cast hbound k hk
    · rw [Set.mem_singleton_iff] at hk
      simp [hk]
  · exact le_iSup₂_of_le (1 : ℂ) (Or.inl h1) (by simp)

/-- A positive, reciprocal matrix with a positive fixed vector satisfies all hypotheses. -/
theorem isReciprocalStructure_of [DecidableEq ι] [Nonempty ι] {π v : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1) (hK : ∀ i j, 0 < K i j)
    (hv : ∀ i, 0 < v i) (hKv : K *ᵥ v = v) (hbal : ∀ i j, π i * K i j = π j * K j i) :
    IsReciprocalStructure π K :=
  ⟨hπ, hsum, irreducible_of_pos hK, spectralRadius_eq_one (fun i j => (hK i j).le) hv hKv, hbal⟩

end General

/-! ## Expansion at the threshold -/

section Expansion

lemma tendsto_id_right : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma tendsto_right {f : ℝ → ℝ} (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The cubic Taylor remainder of `1 - exp (-x)` along `x = d * q d`. -/
lemma tendsto_exp_remainder {q : ℝ → ℝ} (hq : Continuous q) :
    Tendsto (fun d => (1 - Real.exp (-(d * q d)) -
      (d * q d - (d * q d) ^ 2 / 2 + (d * q d) ^ 3 / 6)) / d ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun d => d * (q d ^ 4 * (5 / 96))) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_right (f := fun d => d * (q d ^ 4 * (5 / 96))) (by fun_prop)
    simpa using this
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), |d * q d| < 1 := by
    have h0 : Tendsto (fun d => |d * q d|) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_right (f := fun d => |d * q d|) (by fun_prop)
      simpa using this
    exact h0.eventually_lt_const one_pos
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hsmall, self_mem_nhdsWithin] with d hd hd0
  have hd0' : (0 : ℝ) < d := hd0
  have h := Real.exp_bound (x := -(d * q d)) (by rw [abs_neg]; exact hd.le) (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, (-(d * q d)) ^ m / (m.factorial : ℝ) =
      1 - (d * q d - (d * q d) ^ 2 / 2 + (d * q d) ^ 3 / 6) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have hc : (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * ((4 : ℕ) : ℝ))) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hsum, hc, abs_neg, Even.pow_abs (by decide : Even 4)] at h
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hd0' 3), div_le_iff₀ (pow_pos hd0' 3)]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  rw [← abs_neg]
  congr 1
  ring

/-- Second order: the leading term of `F(z) - z`. -/
lemma tendsto_second {α A y κ : ℝ} (hκ : α + A - y - α ^ 2 / 2 = κ) :
    Tendsto (fun d => (1 - Real.exp (-((1 + d) * (d * α + d ^ 2 * A))) -
      (d * α + d ^ 2 * y)) / d ^ 2) (𝓝[>] 0) (𝓝 κ) := by
  set q : ℝ → ℝ := fun d => (1 + d) * (α + d * A) with hq
  have hqc : Continuous q := by rw [hq]; fun_prop
  have h1 : Tendsto (fun d => d * ((1 - Real.exp (-(d * q d)) -
      (d * q d - (d * q d) ^ 2 / 2 + (d * q d) ^ 3 / 6)) / d ^ 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id_right.mul (tendsto_exp_remainder hqc)
  have h2 : Tendsto (fun d => α + A - y + d * A - q d ^ 2 / 2 + d * q d ^ 3 / 6)
      (𝓝[>] 0) (𝓝 κ) := by
    have := tendsto_right (f := fun d => α + A - y + d * A - q d ^ 2 / 2 + d * q d ^ 3 / 6)
      (by fun_prop)
    simpa [hq, ← hκ] using this
  have h := h1.add h2
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : d ≠ 0 := ne_of_gt hd
  have e : (1 + d) * (d * α + d ^ 2 * A) = d * q d := by rw [hq]; ring
  rw [e]
  field_simp
  simp only [hq]
  ring

/-- Third order: the term of `F(z) - z` when the second order cancels. -/
lemma tendsto_third {α A B y U κ : ℝ} (h1 : α + A - y = α ^ 2 / 2)
    (h2 : A + B - U - α * (α + A) + α ^ 3 / 6 = κ) :
    Tendsto (fun d => (1 - Real.exp (-((1 + d) * (d * α + d ^ 2 * A + d ^ 3 * B))) -
      (d * α + d ^ 2 * y + d ^ 3 * U)) / d ^ 3) (𝓝[>] 0) (𝓝 κ) := by
  set r : ℝ → ℝ := fun d => α + A + d * (A + B) + d ^ 2 * B with hr
  set q : ℝ → ℝ := fun d => α + d * r d with hq
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hqc : Continuous q := by rw [hq]; fun_prop
  have h3 : Tendsto (fun d => A + B - U - α * r d + q d ^ 3 / 6 + d * (B - r d ^ 2 / 2))
      (𝓝[>] 0) (𝓝 κ) := by
    have := tendsto_right
      (f := fun d => A + B - U - α * r d + q d ^ 3 / 6 + d * (B - r d ^ 2 / 2)) (by fun_prop)
    simpa [hq, hr, ← h2] using this
  have h := (tendsto_exp_remainder hqc).add h3
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : d ≠ 0 := ne_of_gt hd
  have e : (1 + d) * (d * α + d ^ 2 * A + d ^ 3 * B) = d * q d := by rw [hq, hr]; ring
  have ey : y = α + A - α ^ 2 / 2 := by linarith
  rw [e]
  field_simp
  simp only [hq, hr, ey]
  ring

lemma eventually_pos_of_div {f : ℝ → ℝ} {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (h : Tendsto (fun d => f d / d ^ n) (𝓝[>] 0) (𝓝 κ)) : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < f d := by
  filter_upwards [h.eventually_const_lt hκ, self_mem_nhdsWithin] with d hd hd0
  exact (div_pos_iff_of_pos_right (pow_pos hd0 n)).1 hd

lemma eventually_neg_of_div {f : ℝ → ℝ} {n : ℕ} {κ : ℝ} (hκ : κ < 0)
    (h : Tendsto (fun d => f d / d ^ n) (𝓝[>] 0) (𝓝 κ)) : ∀ᶠ d in 𝓝[>] (0 : ℝ), f d < 0 := by
  have h' : Tendsto (fun d => -f d / d ^ n) (𝓝[>] 0) (𝓝 (-κ)) := by
    simpa [neg_div] using h.neg
  filter_upwards [eventually_pos_of_div (neg_pos.2 hκ) h'] with d hd
  exact neg_pos.1 hd

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}

/-- Second order expansion `z(1+d) = d a v + d² y₁ + o(d²)`. The vector `y₁` solves the second
order equation, and `u`, `s` witness that the third order equations are solvable. -/
theorem tendsto_attack (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = v) {a : ℝ} (ha : 0 < a) {y1 u s : ι → ℝ}
    (h1 : ∀ i, y1 i - (K *ᵥ y1) i = a * v i - (a * v i) ^ 2 / 2)
    (h2 : ∀ i, u i - (K *ᵥ u) i =
      (K *ᵥ y1) i - (a * v i) ^ 2 - a * v i * (K *ᵥ y1) i + (a * v i) ^ 3 / 6)
    (h3 : ∀ i, s i - (K *ᵥ s) i = 2 * v i - a * v i ^ 2) (i : ι) :
    Tendsto (fun d => (attack K (1 + d) i - d * (a * v i)) / d ^ 2) (𝓝[>] 0) (𝓝 (y1 i)) := by
  set Z : ℝ → ℝ → ι → ℝ := fun t d j =>
    d * (a * v j) + d ^ 2 * (y1 j + t * v j) + d ^ 3 * (u j + t * s j) with hZ
  have hKZ : ∀ t d j, (K *ᵥ Z t d) j = d * (a * v j) + d ^ 2 * ((K *ᵥ y1) j + t * v j) +
      d ^ 3 * ((K *ᵥ u) j + t * (K *ᵥ s) j) := by
    intro t d j
    have e : Z t d = d • a • v + d ^ 2 • (y1 + t • v) + d ^ 3 • (u + t • s) := rfl
    simp only [e, mulVec_add, mulVec_smul, hKv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ t j, Tendsto (fun d =>
      (1 - Real.exp (-((1 + d) * (K *ᵥ Z t d) j)) - Z t d j) / d ^ 3)
      (𝓝[>] 0) (𝓝 (-t * v j)) := by
    intro t j
    simp only [hKZ]
    refine tendsto_third ?_ ?_
    · linear_combination -h1 j
    · linear_combination -h2 j - t * h3 j
  have hpos : ∀ t, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, 0 < Z t d j := by
    intro t
    refine eventually_all.2 fun j => ?_
    refine eventually_pos_of_div (n := 1) (mul_pos ha (hv j)) ?_
    have := tendsto_right
      (f := fun d => a * v j + d * (y1 j + t * v j) + d ^ 2 * (u j + t * s j)) (by fun_prop)
    have h0 : a * v j + 0 * (y1 j + t * v j) + 0 ^ 2 * (u j + t * s j) = a * v j := by ring
    rw [h0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : d ≠ 0 := ne_of_gt hd
    simp only [hZ]
    field_simp
  have hsand : ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      Z (-ε) d i ≤ attack K (1 + d) i ∧ attack K (1 + d) i ≤ Z ε d i := by
    intro ε hε
    have hsub : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j,
        0 < 1 - Real.exp (-((1 + d) * (K *ᵥ Z (-ε) d) j)) - Z (-ε) d j :=
      eventually_all.2 fun j => eventually_pos_of_div
        (mul_pos (by linarith) (hv j)) (key (-ε) j)
    have hsup : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j,
        1 - Real.exp (-((1 + d) * (K *ᵥ Z ε d) j)) - Z ε d j < 0 :=
      eventually_all.2 fun j => eventually_neg_of_div
        (mul_neg_of_neg_of_pos (by linarith) (hv j)) (key ε j)
    filter_upwards [hsub, hsup, hpos ε, self_mem_nhdsWithin] with d hl hu hp hd
    have hc : 1 < 1 + d := lt_add_of_pos_right 1 hd
    exact ⟨sub_le_attack hK hv hKv hc (fun j => by linarith [hl j]) i,
      attack_le_super hK hv hKv hc hp (fun j => by linarith [hu j]) i⟩
  have hlim : ∀ t, Tendsto (fun d => (Z t d i - d * (a * v i)) / d ^ 2) (𝓝[>] 0)
      (𝓝 (y1 i + t * v i)) := by
    intro t
    have := tendsto_right (f := fun d => y1 i + t * v i + d * (u i + t * s i)) (by fun_prop)
    rw [zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : d ≠ 0 := ne_of_gt hd
    simp only [hZ]
    field_simp
    ring
  refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
  · set ε := (y1 i - l) / (2 * v i) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (mul_pos two_pos (hv i))
    have hlt : l < y1 i + -ε * v i := by
      have : ε * v i = (y1 i - l) / 2 := by rw [hε]; field_simp [(hv i).ne']
      linarith
    filter_upwards [hsand ε hε0, (hlim (-ε)).eventually_const_lt hlt] with d hs hd
    refine hd.trans_le ?_
    gcongr
    exact hs.1
  · set ε := (l - y1 i) / (2 * v i) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (mul_pos two_pos (hv i))
    have hlt : y1 i + ε * v i < l := by
      have : ε * v i = (l - y1 i) / 2 := by rw [hε]; field_simp [(hv i).ne']
      linarith
    filter_upwards [hsand ε hε0, (hlim ε).eventually_lt_const hlt] with d hs hd
    refine lt_of_le_of_lt ?_ hd
    gcongr
    exact hs.2

/-- `h(1+d) = 2 d - (8/3) d² + o(d²)`. -/
theorem tendsto_homAttack :
    Tendsto (fun d => (homAttack (1 + d) - d * 2) / d ^ 2) (𝓝[>] 0) (𝓝 (-(8 / 3))) := by
  have h := tendsto_attack (K := (1 : Matrix Unit Unit ℝ)) one_nn (v := fun _ => 1)
    (fun _ => one_pos) (one_mulVec _) (a := 2) two_pos
    (y1 := fun _ => -(8 / 3)) (u := fun _ => 0) (s := fun _ => 0)
    (fun _ => by rw [one_mulVec]; norm_num)
    (fun _ => by rw [one_mulVec, one_mulVec]; norm_num)
    (fun _ => by rw [one_mulVec]; norm_num) ()
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [attack_one (lt_add_of_pos_right 1 hd), mul_one]

lemma tendsto_homAttack_div :
    Tendsto (fun d => homAttack (1 + d) / d) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_const_nhds (x := (2 : ℝ)).add (tendsto_id_right.mul tendsto_homAttack)
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp
  ring

end Expansion

/-! ## Theorem A: the witness -/

section TheoremA

/-- Population fractions of the witness. -/
noncomputable def popA : Fin 3 → ℝ := ![648 / 737, 8 / 737, 81 / 737]

/-- Contact matrix of the witness. -/
noncomputable def kerA : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 7200 : ℝ) • !![3582, 398, 9; 32238, 3582, 81; 72, 8, 7164]

/-- Its positive fixed vector. -/
noncomputable def vecA : Fin 3 → ℝ := ![1 / 5, 9 / 5, 4 / 5]

lemma kerA_pos : ∀ i j, 0 < kerA i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [kerA]

lemma kerA_nn : ∀ i j, 0 ≤ kerA i j := fun i j => (kerA_pos i j).le

lemma popA_pos : ∀ i, 0 < popA i := by
  intro i
  fin_cases i <;> simp [popA]

lemma vecA_pos : ∀ i, 0 < vecA i := by
  intro i
  fin_cases i <;> simp [vecA]

lemma kerA_mulVec (y : Fin 3 → ℝ) : kerA *ᵥ y =
    ![(3582 * y 0 + 398 * y 1 + 9 * y 2) / 7200,
      (32238 * y 0 + 3582 * y 1 + 81 * y 2) / 7200,
      (72 * y 0 + 8 * y 1 + 7164 * y 2) / 7200] := by
  funext i
  fin_cases i <;> simp [kerA, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma kerA_fixed : kerA *ᵥ vecA = vecA := by
  rw [kerA_mulVec]
  funext i
  fin_cases i <;> simp [vecA] <;> norm_num

theorem theoremA_hypotheses :
    IsReciprocalStructure popA kerA ∧ (∀ i j, 0 < kerA i j) ∧ kerA *ᵥ vecA = vecA := by
  refine ⟨isReciprocalStructure_of popA_pos ?_ kerA_pos vecA_pos kerA_fixed ?_,
    kerA_pos, kerA_fixed⟩
  · simp [popA, Fin.sum_univ_three]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [popA, kerA] <;> norm_num

theorem theoremA_unique (c : ℝ) (hc : 1 < c) : ∃! z, IsAttackVector kerA c z :=
  existsUnique_attack kerA_nn vecA_pos kerA_fixed hc

/-! ### Certificates at `c = 1001/1000` and `c = 101/100` -/

/-- Taylor polynomial of `exp (-x)` of degree `13`. -/
noncomputable def expT (x : ℝ) : ℝ := ∑ m ∈ Finset.range 14, (-x) ^ m / m.factorial

/-- Bound for its error on `[0, 1]`. -/
noncomputable def expE (x : ℝ) : ℝ := x ^ 14 * (15 / (87178291200 * 14))

lemma exp_neg_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |Real.exp (-x) - expT x| ≤ expE x := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 14)
    (by norm_num)
  have hc : (((14 : ℕ).succ : ℝ) / (((14 : ℕ).factorial : ℝ) * ((14 : ℕ) : ℝ))) =
      15 / (87178291200 * 14) := by
    norm_num [Nat.factorial]
  rw [hc, abs_neg, abs_of_nonneg h0] at h
  exact h

lemma cert_sub {s y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : y ≤ 1 - expT s - expE s) :
    y ≤ 1 - Real.exp (-s) := by
  linarith [(abs_le.1 (exp_neg_near h0 h1)).2]

lemma cert_super {s y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : 1 - expT s + expE s ≤ y) :
    1 - Real.exp (-s) ≤ y := by
  linarith [(abs_le.1 (exp_neg_near h0 h1)).1]

/-- A rational sub- and supersolution pair encloses the attack vector. -/
lemma enclose {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hKv : K *ᵥ v = v) {c : ℝ} (hc : 1 < c) {lo hi : ι → ℝ}
    (hhi : ∀ i, 0 < hi i)
    (hl : ∀ i, ∃ s, c * (K *ᵥ lo) i = s ∧ 0 ≤ s ∧ s ≤ 1 ∧ lo i ≤ 1 - expT s - expE s)
    (hu : ∀ i, ∃ s, c * (K *ᵥ hi) i = s ∧ 0 ≤ s ∧ s ≤ 1 ∧ 1 - expT s + expE s ≤ hi i) :
    ∀ i, lo i ≤ attack K c i ∧ attack K c i ≤ hi i := by
  intro i
  refine ⟨sub_le_attack hK hv hKv hc (fun j => ?_) i,
    attack_le_super hK hv hKv hc hhi (fun j => ?_) i⟩
  · obtain ⟨s, e, h0, h1, h⟩ := hl j
    rw [e]
    exact cert_sub h0 h1 h
  · obtain ⟨s, e, h0, h1, h⟩ := hu j
    rw [e]
    exact cert_super h0 h1 h

noncomputable def loA : Fin 3 → ℝ :=
  ![440807635174921838232400564278 / 10 ^ 33,
    396028069738542349111760413991 / 10 ^ 32,
    17976321912052639275895772475 / 10 ^ 31]

noncomputable def hiA : Fin 3 → ℝ :=
  ![440807635174921838320562091313 / 10 ^ 33,
    396028069738542349190966027939 / 10 ^ 32,
    179763219120526392794910368574 / 10 ^ 32]

noncomputable def hloA : Unit → ℝ := fun _ => 19973364410110973329818727691 / 10 ^ 31

noncomputable def hhiA : Unit → ℝ := fun _ => 19973364410110973333813400573 / 10 ^ 31

noncomputable def loB : Fin 3 → ℝ :=
  ![422906680068063099780537174547 / 10 ^ 32,
    374240543542252487269772485838 / 10 ^ 31,
    1871565133318689536049461583 / 10 ^ 29]

noncomputable def hiB : Fin 3 → ℝ :=
  ![422906680068063099865118510561 / 10 ^ 32,
    374240543542252487344620594546 / 10 ^ 31,
    187156513331868953642377460967 / 10 ^ 31]

noncomputable def hloB : Unit → ℝ := fun _ => 197364104395917560713237175391 / 10 ^ 31

noncomputable def hhiB : Unit → ℝ := fun _ => 19736410439591756075270999627 / 10 ^ 30

lemma enclosureA (i : Fin 3) :
    loA i ≤ attack kerA (1001 / 1000) i ∧ attack kerA (1001 / 1000) i ≤ hiA i := by
  refine enclose kerA_nn vecA_pos kerA_fixed (by norm_num) ?_ ?_ ?_ i
  · intro j
    fin_cases j <;> simp [hiA]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [kerA_mulVec]
    fin_cases j <;> norm_num [loA, expT, expE, Finset.sum_range_succ, Nat.factorial]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [kerA_mulVec]
    fin_cases j <;> norm_num [hiA, expT, expE, Finset.sum_range_succ, Nat.factorial]

lemma enclosureHomA :
    hloA () ≤ homAttack (1001 / 1000) ∧ homAttack (1001 / 1000) ≤ hhiA () := by
  have hc : (1 : ℝ) < 1001 / 1000 := by norm_num
  rw [← attack_one hc]
  refine enclose one_nn (v := fun _ => 1) (fun _ => one_pos) (one_mulVec _) hc ?_ ?_ ?_ ()
  · intro j
    norm_num [hhiA]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [one_mulVec]
    norm_num [hloA, expT, expE, Finset.sum_range_succ, Nat.factorial]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [one_mulVec]
    norm_num [hhiA, expT, expE, Finset.sum_range_succ, Nat.factorial]

lemma outbreak_enclosureA :
    ∑ i, popA i * loA i ≤ outbreak popA kerA (1001 / 1000) ∧
      outbreak popA kerA (1001 / 1000) ≤ ∑ i, popA i * hiA i :=
  ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (enclosureA i).1 (popA_pos i).le,
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (enclosureA i).2 (popA_pos i).le⟩

lemma enclosureB (i : Fin 3) :
    loB i ≤ attack kerA (101 / 100) i ∧ attack kerA (101 / 100) i ≤ hiB i := by
  refine enclose kerA_nn vecA_pos kerA_fixed (by norm_num) ?_ ?_ ?_ i
  · intro j
    fin_cases j <;> simp [hiB]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [kerA_mulVec]
    fin_cases j <;> norm_num [loB, expT, expE, Finset.sum_range_succ, Nat.factorial]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [kerA_mulVec]
    fin_cases j <;> norm_num [hiB, expT, expE, Finset.sum_range_succ, Nat.factorial]

lemma enclosureHomB :
    hloB () ≤ homAttack (101 / 100) ∧ homAttack (101 / 100) ≤ hhiB () := by
  have hc : (1 : ℝ) < 101 / 100 := by norm_num
  rw [← attack_one hc]
  refine enclose one_nn (v := fun _ => 1) (fun _ => one_pos) (one_mulVec _) hc ?_ ?_ ?_ ()
  · intro j
    norm_num [hhiB]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [one_mulVec]
    norm_num [hloB, expT, expE, Finset.sum_range_succ, Nat.factorial]
  · intro j
    refine ⟨_, rfl, ?_⟩
    rw [one_mulVec]
    norm_num [hhiB, expT, expE, Finset.sum_range_succ, Nat.factorial]

lemma outbreak_enclosureB :
    ∑ i, popA i * loB i ≤ outbreak popA kerA (101 / 100) ∧
      outbreak popA kerA (101 / 100) ≤ ∑ i, popA i * hiB i :=
  ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (enclosureB i).1 (popA_pos i).le,
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (enclosureB i).2 (popA_pos i).le⟩

/-! ### The statements -/

lemma g_enclosure_aux {π : Fin 3 → ℝ} {c l u hl hu lo hi : ℝ}
    (hO : l ≤ outbreak π kerA c ∧ outbreak π kerA c ≤ u)
    (hH : hl ≤ homAttack c ∧ homAttack c ≤ hu) (hl0 : 0 < hl) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * hu ≤ l) (h2 : u ≤ hi * hl) : gRatio π kerA c ∈ Set.Icc lo hi := by
  have h0 : 0 < homAttack c := lt_of_lt_of_le hl0 hH.1
  refine ⟨(le_div_iff₀ h0).2 ?_, (div_le_iff₀ h0).2 ?_⟩
  · exact (mul_le_mul_of_nonneg_left hH.2 hlo).trans (h1.trans hO.1)
  · exact hO.2.trans (h2.trans (mul_le_mul_of_nonneg_left hH.1 hhi))

/-- Certified values of `g` at `c = 1001/1000` and `c = 101/100`. -/
theorem theoremA_enclosures :
    gRatio popA kerA (1001 / 1000) ∈
        Set.Icc (31448517542358196 / 10 ^ 17 : ℝ) (31448517542358197 / 10 ^ 17) ∧
      gRatio popA kerA (101 / 100) ∈
        Set.Icc (31320491114070295 / 10 ^ 17 : ℝ) (31320491114070296 / 10 ^ 17) := by
  constructor
  · refine g_enclosure_aux outbreak_enclosureA enclosureHomA (by norm_num [hloA]) (by norm_num)
      (by norm_num) ?_ ?_
    · norm_num [hhiA, loA, popA, Fin.sum_univ_three]
    · norm_num [hloA, hiA, popA, Fin.sum_univ_three]
  · refine g_enclosure_aux outbreak_enclosureB enclosureHomB (by norm_num [hloB]) (by norm_num)
      (by norm_num) ?_ ?_
    · norm_num [hhiB, loB, popA, Fin.sum_univ_three]
    · norm_num [hloB, hiB, popA, Fin.sum_univ_three]

/-- **Theorem A.** `g` decreases between `c = 1.001` and `c = 1.01`. -/
theorem theoremA : gRatio popA kerA (101 / 100) < gRatio popA kerA (1001 / 1000) := by
  have h := theoremA_enclosures
  exact lt_of_le_of_lt h.2.2 (lt_of_lt_of_le (by norm_num) h.1.1)

/-- Conjecture 6.3 of rStation math_173 is false. -/
theorem conjecture63_false : ¬ Conjecture63 := by
  intro h
  have hm := h 3 popA kerA theoremA_hypotheses.1
  have h1 : (1001 / 1000 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have h2 : (101 / 100 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  exact absurd (hm h1 h2 (by norm_num)) (not_le.2 theoremA)

/-- The reductions from `R0 = 1.01` to `Re = 1.001`: the structured population gains less than the
homogeneous one. The last two clauses record how small the effect is: the difference is about
`0.04` percentage points and the attack rate at `R0` is about `0.6` percent. -/
theorem theoremA_reductions :
    let ρS := reduction (outbreak popA kerA) (101 / 100) (1001 / 1000)
    let ρH := reduction homAttack (101 / 100) (1001 / 1000)
    ρS < ρH ∧
      ρS ∈ Set.Icc (898385 / 10 ^ 6 : ℝ) (898395 / 10 ^ 6) ∧
      ρH ∈ Set.Icc (898795 / 10 ^ 6 : ℝ) (898805 / 10 ^ 6) ∧
      ρH - ρS ∈ Set.Icc (41 / 10 ^ 5 : ℝ) (42 / 10 ^ 5) ∧
      outbreak popA kerA (101 / 100) ∈ Set.Icc (61 / 10 ^ 4 : ℝ) (62 / 10 ^ 4) := by
  intro ρS ρH
  have bound : ∀ {x y xl xu yl yu lo hi : ℝ}, xl ≤ x → x ≤ xu → yl ≤ y → y ≤ yu → 0 < yl →
      0 ≤ xl → 0 ≤ 1 - hi → 0 ≤ 1 - lo → xu ≤ (1 - lo) * yl → (1 - hi) * yu ≤ xl →
      1 - x / y ∈ Set.Icc lo hi := by
    intro x y xl xu yl yu lo hi h1 h2 h3 h4 h5 _ h7 h8 h9 h10
    have hy : 0 < y := lt_of_lt_of_le h5 h3
    have a : x / y ≤ 1 - lo := (div_le_iff₀ hy).2
      (h2.trans (h9.trans (mul_le_mul_of_nonneg_left h3 h8)))
    have b : 1 - hi ≤ x / y := (le_div_iff₀ hy).2
      ((mul_le_mul_of_nonneg_left h4 h7).trans (h10.trans h1))
    exact ⟨by linarith, by linarith⟩
  have hS : ρS ∈ Set.Icc (898385 / 10 ^ 6 : ℝ) (898387 / 10 ^ 6) := by
    refine bound outbreak_enclosureA.1 outbreak_enclosureA.2 outbreak_enclosureB.1
      outbreak_enclosureB.2 ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · norm_num [loB, popA, Fin.sum_univ_three]
    · norm_num [loA, popA, Fin.sum_univ_three]
    · norm_num [hiA, loB, popA, Fin.sum_univ_three]
    · norm_num [loA, hiB, popA, Fin.sum_univ_three]
  have hH : ρH ∈ Set.Icc (898799 / 10 ^ 6 : ℝ) (898800 / 10 ^ 6) := by
    refine bound enclosureHomA.1 enclosureHomA.2 enclosureHomB.1
      enclosureHomB.2 ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · norm_num [hloB]
    · norm_num [hloA]
    · norm_num [hhiA, hloB]
    · norm_num [hloA, hhiB]
  refine ⟨lt_of_le_of_lt hS.2 (lt_of_lt_of_le (by norm_num) hH.1),
    ⟨hS.1, hS.2.trans (by norm_num)⟩,
    ⟨le_trans (by norm_num) hH.1, hH.2.trans (by norm_num)⟩, ⟨?_, ?_⟩,
    ⟨le_trans ?_ outbreak_enclosureB.1, outbreak_enclosureB.2.trans ?_⟩⟩
  · linarith [hS.2, hH.1]
  · linarith [hS.1, hH.2]
  · norm_num [loB, popA, Fin.sum_univ_three]
  · norm_num [hiB, popA, Fin.sum_univ_three]

/-! ### The threshold values -/

/-- The ratio of two expansions `Ω = d m + d² Y`, `h = 2 d - (8/3) d²`. -/
lemma tendsto_ratio {Ω : ℝ → ℝ} {m Y : ℝ}
    (hΩ : Tendsto (fun d => (Ω (1 + d) - d * m) / d ^ 2) (𝓝[>] 0) (𝓝 Y)) :
    Tendsto (fun d => Ω (1 + d) / homAttack (1 + d)) (𝓝[>] 0) (𝓝 (m / 2)) ∧
      Tendsto (fun d => (Ω (1 + d) / homAttack (1 + d) - m / 2) / d) (𝓝[>] 0)
        (𝓝 ((Y + 8 / 3 * (m / 2)) / 2)) := by
  set ω : ℝ → ℝ := fun d => (Ω (1 + d) - d * m) / d ^ 2 with hω
  set η : ℝ → ℝ := fun d => (homAttack (1 + d) - d * 2) / d ^ 2 with hη
  have hη' : Tendsto η (𝓝[>] 0) (𝓝 (-(8 / 3))) := tendsto_homAttack
  have hden : Tendsto (fun d => 2 + d * η d) (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_const_nhds (x := (2 : ℝ)).add (tendsto_id_right.mul hη')
  have hne : ∀ᶠ d in 𝓝[>] (0 : ℝ), 2 + d * η d ≠ 0 :=
    (hden.eventually_const_lt two_pos).mono fun d hd => hd.ne'
  constructor
  · have h := (tendsto_const_nhds (x := m).add (tendsto_id_right.mul hΩ)).div hden two_ne_zero
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : d ≠ 0 := ne_of_gt hd
    have e1 : Ω (1 + d) = d * (m + d * ω d) := by simp only [hω]; field_simp; ring
    have e2 : homAttack (1 + d) = d * (2 + d * η d) := by simp only [hη]; field_simp; ring
    rw [Pi.div_apply, e1, e2, mul_div_mul_left _ _ hd0]
  · have h := (hΩ.sub (tendsto_const_nhds (x := m / 2) |>.mul hη')).div hden two_ne_zero
    rw [show Y - m / 2 * -(8 / 3) = Y + 8 / 3 * (m / 2) by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne] with d hd hd2
    have hd0 : d ≠ 0 := ne_of_gt hd
    have e1 : Ω (1 + d) = d * (m + d * ω d) := by simp only [hω]; field_simp; ring
    have e2 : homAttack (1 + d) = d * (2 + d * η d) := by simp only [hη]; field_simp; ring
    change (ω d - m / 2 * η d) / (2 + d * η d) = _
    rw [e1, e2, mul_div_mul_left _ _ hd0, div_sub' hd2, div_div,
      div_eq_div_iff hd2 (mul_ne_zero hd2 hd0)]
    ring

lemma tendsto_outbreak {ι : Type*} [Fintype ι] (π : ι → ℝ) {K : Matrix ι ι ℝ} {w y : ι → ℝ}
    (h : ∀ i, Tendsto (fun d => (attack K (1 + d) i - d * w i) / d ^ 2) (𝓝[>] 0) (𝓝 (y i))) :
    Tendsto (fun d => (outbreak π K (1 + d) - d * ∑ i, π i * w i) / d ^ 2) (𝓝[>] 0)
      (𝓝 (∑ i, π i * y i)) := by
  refine (tendsto_finsetSum Finset.univ fun i _ => (h i).const_mul (π i)).congr fun d => ?_
  rw [outbreak, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma tendsto_sub_one : Tendsto (fun c : ℝ => c - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun c : ℝ => c - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc using sub_pos.2 (Set.mem_Ioi.1 hc)

/-- `g(1+) = 232/737` and `g'(1+) = -18944/59697`, as one-sided limits at the threshold. -/
theorem theoremA_threshold :
    Tendsto (gRatio popA kerA) (𝓝[>] 1) (𝓝 (232 / 737)) ∧
      Tendsto (fun c => (gRatio popA kerA c - 232 / 737) / (c - 1)) (𝓝[>] 1)
        (𝓝 (-18944 / 59697)) := by
  have hatt : ∀ i, Tendsto
      (fun d => (attack kerA (1 + d) i - d * (20 / 9 * vecA i)) / d ^ 2) (𝓝[>] 0)
      (𝓝 ((![-2864 / 729, -3440 / 81, 16192 / 729] : Fin 3 → ℝ) i)) := by
    refine tendsto_attack kerA_nn vecA_pos kerA_fixed (by norm_num)
      (u := ![2099296 / 2187, 6394912 / 729, 0]) (s := ![-128 / 15, -416 / 5, 0]) ?_ ?_ ?_
    · intro i
      rw [kerA_mulVec]
      fin_cases i <;> norm_num [vecA]
    · intro i
      rw [kerA_mulVec, kerA_mulVec]
      fin_cases i <;> norm_num [vecA]
    · intro i
      rw [kerA_mulVec]
      fin_cases i <;> norm_num [vecA]
  have h := tendsto_ratio (tendsto_outbreak popA hatt)
  have em : (∑ i, popA i * (20 / 9 * vecA i)) / 2 = 232 / 737 := by
    simp [popA, vecA, Fin.sum_univ_three]
    norm_num
  have eY : (∑ i, popA i * (![-2864 / 729, -3440 / 81, 16192 / 729] : Fin 3 → ℝ) i +
      8 / 3 * (232 / 737)) / 2 = -18944 / 59697 := by
    simp [popA, Fin.sum_univ_three]
    norm_num
  rw [em, eY] at h
  constructor
  · refine (h.1.comp tendsto_sub_one).congr fun c => ?_
    simp [gRatio, Function.comp]
  · refine (h.2.comp tendsto_sub_one).congr fun c => ?_
    simp [gRatio, Function.comp]

end TheoremA

/-! ## Theorem B: the ratio `g(c1) / g(c2)` is unbounded -/

section TheoremB

/-- Population fractions, proportional to `(1, M⁻⁶, M⁻³)`. -/
noncomputable def popB (M : ℝ) : Fin 3 → ℝ :=
  ![M ^ 6 / (M ^ 6 + M ^ 3 + 1), 1 / (M ^ 6 + M ^ 3 + 1), M ^ 3 / (M ^ 6 + M ^ 3 + 1)]

/-- The fixed vector. -/
def vecB (M : ℝ) : Fin 3 → ℝ := ![1, M ^ 3, M ^ 2]

/-- A reversible Markov chain: blocks `{1, 2}` and `{3}`, coupled with weight `γ`. -/
noncomputable def chainB (M γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - γ) / 2 + γ / (2 + M), (1 - γ) / 2 + γ / (2 + M), γ * M / (2 + M);
     (1 - γ) / 2 + γ / (2 + M), (1 - γ) / 2 + γ / (2 + M), γ * M / (2 + M);
     γ / (2 + M), γ / (2 + M), (1 - γ) + γ * M / (2 + M)]

/-- The contact matrix `K i j = v i P i j / v j`. -/
noncomputable def kerB (M γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => vecB M i * chainB M γ i j / vecB M j

variable {M γ : ℝ}

lemma popB_pos (hM : 0 < M) : ∀ i, 0 < popB M i := by
  intro i
  fin_cases i <;> simp [popB] <;> positivity

lemma vecB_pos (hM : 0 < M) : ∀ i, 0 < vecB M i := by
  intro i
  fin_cases i <;> simp [vecB] <;> positivity

lemma chainB_pos (hM : 0 < M) (h0 : 0 < γ) (h1 : γ < 1) : ∀ i j, 0 < chainB M γ i j := by
  have a : 0 < 1 - γ := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chainB] <;> positivity

lemma kerB_pos (hM : 0 < M) (h0 : 0 < γ) (h1 : γ < 1) : ∀ i j, 0 < kerB M γ i j := fun i j =>
  div_pos (mul_pos (vecB_pos hM i) (chainB_pos hM h0 h1 i j)) (vecB_pos hM j)

lemma kerB_mulVec (y : Fin 3 → ℝ) (i : Fin 3) :
    (kerB M γ *ᵥ y) i = vecB M i * (chainB M γ i 0 * (y 0 / vecB M 0) +
      chainB M γ i 1 * (y 1 / vecB M 1) + chainB M γ i 2 * (y 2 / vecB M 2)) := by
  simp only [mulVec, dotProduct, kerB, of_apply, Fin.sum_univ_three]
  ring

lemma kerB_fixed (hM : 0 < M) : kerB M γ *ᵥ vecB M = vecB M := by
  funext i
  have h2 : (2 : ℝ) + M ≠ 0 := by positivity
  rw [kerB_mulVec, div_self (vecB_pos hM 0).ne', div_self (vecB_pos hM 1).ne',
    div_self (vecB_pos hM 2).ne']
  have hrow : chainB M γ i 0 * 1 + chainB M γ i 1 * 1 + chainB M γ i 2 * 1 = 1 := by
    fin_cases i <;> simp [chainB] <;> field_simp <;> ring
  rw [hrow, mul_one]

lemma structureB (hM : 0 < M) (h0 : 0 < γ) (h1 : γ < 1) :
    IsReciprocalStructure (popB M) (kerB M γ) := by
  have hD : M ^ 6 + M ^ 3 + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) + M ≠ 0 := by positivity
  have hM0 : M ≠ 0 := hM.ne'
  refine isReciprocalStructure_of (popB_pos hM) ?_ (kerB_pos hM h0 h1) (vecB_pos hM)
    (kerB_fixed hM) ?_
  · simp only [popB, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons]
    field_simp
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [popB, kerB, vecB, chainB] <;> field_simp

/-- Lower bound at the threshold, for every coupling `γ` in `(0, 1)`. -/
lemma lowerB (hM : 1 ≤ M) (h0 : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      1 / (24 * M ^ 2) ≤ gRatio (popB M) (kerB M γ) (1 + d) := by
  have hM0 : 0 < M := by linarith
  have h2M : (2 : ℝ) + M ≠ 0 := by positivity
  set α : ℝ := 1 / (2 * M ^ 2) with hα
  have hα0 : 0 < α := by positivity
  set m : ℝ := (1 + 2 * M ^ 3) / (2 + M) with hm
  set κ : ℝ := α - α ^ 2 * m / 2 with hκ
  have hκ0 : 0 < κ := by
    have hαm : α * m < 2 := by
      rw [hα, hm, div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have h3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
      have h4 : M ^ 3 = M ^ 2 * M := by ring
      nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_left hM (sq_nonneg M)]
    have : κ = α * (2 - α * m) / 2 := by rw [hκ]; ring
    rw [this]
    exact div_pos (mul_pos hα0 (by linarith)) two_pos
  -- `w = v x`, where `x = e + (1 - γ) / γ * (block average of e)` and `e = α² (m - v) / 2`
  set e : Fin 3 → ℝ := fun i => α ^ 2 * (m - vecB M i) / 2 with he
  set ē : Fin 3 → ℝ := ![(e 0 + e 1) / 2, (e 0 + e 1) / 2, e 2] with hē
  set w : Fin 3 → ℝ := fun i => vecB M i * (e i + (1 - γ) / γ * ē i) with hw
  have hw_eq : ∀ i, w i - (kerB M γ *ᵥ w) i =
      α * vecB M i - (α * vecB M i) ^ 2 / 2 - κ * vecB M i := by
    intro i
    have hx : ∀ j, w j / vecB M j = e j + (1 - γ) / γ * ē j := fun j => by
      rw [hw]; exact mul_div_cancel_left₀ _ (vecB_pos hM0 j).ne'
    rw [kerB_mulVec, hx, hx, hx]
    have hγ : γ ≠ 0 := h0.ne'
    fin_cases i <;> simp [hw, hē, he, chainB, vecB, hκ, hm] <;> field_simp <;> ring
  set Z : ℝ → Fin 3 → ℝ := fun d i => d * (α * vecB M i) + d ^ 2 * w i with hZ
  have hKZ : ∀ d i, (kerB M γ *ᵥ Z d) i = d * (α * vecB M i) + d ^ 2 * (kerB M γ *ᵥ w) i := by
    intro d i
    have eZ : Z d = d • α • vecB M + d ^ 2 • w := rfl
    simp only [eZ, mulVec_add, mulVec_smul, kerB_fixed hM0, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hsub : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i,
      0 < 1 - Real.exp (-((1 + d) * (kerB M γ *ᵥ Z d) i)) - Z d i := by
    refine eventually_all.2 fun i => eventually_pos_of_div (n := 2)
      (mul_pos hκ0 (vecB_pos hM0 i)) ?_
    simp only [hKZ]
    exact tendsto_second (by linear_combination -hw_eq i)
  set m1 : ℝ := ∑ i, popB M i * vecB M i with hm1
  have hm13 : 1 / 3 ≤ m1 := by
    have h6 : 1 ≤ M ^ 6 := one_le_pow₀ hM
    have h36 : M ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
    have hD : 0 < M ^ 6 + M ^ 3 + 1 := by positivity
    have : m1 = (M ^ 6 + M ^ 3 + M ^ 5) / (M ^ 6 + M ^ 3 + 1) := by
      simp [hm1, popB, vecB, Fin.sum_univ_three]
      field_simp
    rw [this, le_div_iff₀ hD]
    have := pow_pos hM0 3
    have := pow_pos hM0 5
    linarith
  set W : ℝ := ∑ i, popB M i * w i with hW
  have hlim : Tendsto (fun d => (α * m1 + d * W) / (homAttack (1 + d) / d)) (𝓝[>] 0)
      (𝓝 (α * m1 / 2)) := by
    have hnum := (tendsto_const_nhds (x := α * m1)).add (tendsto_id_right.mul_const W)
    rw [zero_mul, add_zero] at hnum
    exact hnum.div tendsto_homAttack_div two_ne_zero
  have hm10 : 0 < α * m1 := mul_pos hα0 (by linarith)
  filter_upwards [hsub, hlim.eventually_const_lt (u := α * m1 / 4) (by linarith),
    self_mem_nhdsWithin] with d hs hq hd
  have hd0 : (0 : ℝ) < d := hd
  have hc : (1 : ℝ) < 1 + d := lt_add_of_pos_right 1 hd0
  have hh : 0 < homAttack (1 + d) := (isHomAttack_homAttack hc).1
  have hz := sub_le_attack (fun i j => (kerB_pos hM0 h0 h1 i j).le) (vecB_pos hM0)
    (kerB_fixed hM0) hc (y := Z d) (fun i => by linarith [hs i])
  have hΩ : d * (α * m1) + d ^ 2 * W ≤ outbreak (popB M) (kerB M γ) (1 + d) := by
    have : d * (α * m1) + d ^ 2 * W = ∑ i, popB M i * Z d i := by
      simp only [hm1, hW, hZ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (popB_pos hM0 i).le
  have hq' : α * m1 / 4 ≤ outbreak (popB M) (kerB M γ) (1 + d) / homAttack (1 + d) := by
    refine hq.le.trans ?_
    rw [div_div_eq_mul_div]
    gcongr
    linarith
  refine le_trans ?_ hq'
  have : 1 / (24 * M ^ 2) = α * (1 / 3) / 4 := by rw [hα]; field_simp; ring
  rw [this]
  gcongr

/-- A point `c2 = 1 + d > 1` at which `g ≤ 5 / M³` for all small couplings. -/
lemma upperB (hM : 1 ≤ M) :
    ∃ d > (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      γ < 1 ∧ gRatio (popB M) (kerB M γ) (1 + d) ≤ 5 / M ^ 3 := by
  have hM0 : 0 < M := by linarith
  set β : ℝ := 5 / (1 + M ^ 3) with hβ
  have hβ0 : 0 < β := by positivity
  -- the two entries of the first block are a strict supersolution of the uncoupled system
  have h12 : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      (1 - Real.exp (-((1 + d) * (β * d)))) +
        (1 - Real.exp (-((1 + d) * (M ^ 3 * β * d)))) / M ^ 3 - 2 * (β * d) < 0 := by
    have t1 := tendsto_second (α := β) (A := 0) (y := 0)
      (κ := β - β ^ 2 / 2) (by ring)
    have t2 := tendsto_second (α := M ^ 3 * β) (A := 0) (y := 0)
      (κ := M ^ 3 * β - (M ^ 3 * β) ^ 2 / 2) (by ring)
    have hneg : β - β ^ 2 / 2 + (M ^ 3 * β - (M ^ 3 * β) ^ 2 / 2) / M ^ 3 < 0 := by
      have h3 : (1 : ℝ) + M ^ 3 ≠ 0 := by positivity
      have : β - β ^ 2 / 2 + (M ^ 3 * β - (M ^ 3 * β) ^ 2 / 2) / M ^ 3 = -(β / 2) := by
        rw [hβ]; field_simp; ring
      rw [this]; linarith
    refine eventually_neg_of_div (n := 2) hneg ?_
    refine (t1.add (t2.div_const (M ^ 3))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : d ≠ 0 := ne_of_gt hd
    have e1 : (1 + d) * (d * β + d ^ 2 * 0) = (1 + d) * (β * d) := by ring
    have e2 : (1 + d) * (d * (M ^ 3 * β) + d ^ 2 * 0) = (1 + d) * (M ^ 3 * β * d) := by ring
    rw [e1, e2]
    field_simp
    ring
  have hhom : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      5 * (1 + d) / (homAttack (1 + d) / d) < 3 := by
    have hnum : Tendsto (fun d : ℝ => 5 * (1 + d)) (𝓝[>] 0) (𝓝 5) := by
      have := tendsto_right (f := fun d : ℝ => 5 * (1 + d)) (by fun_prop)
      simpa using this
    exact (hnum.div tendsto_homAttack_div two_ne_zero).eventually_lt_const (by norm_num)
  obtain ⟨d, h12d, hhomd, hd⟩ := (h12.and (hhom.and self_mem_nhdsWithin)).exists
  have hd0 : (0 : ℝ) < d := hd
  have hc : (1 : ℝ) < 1 + d := lt_add_of_pos_right 1 hd0
  have hH := isHomAttack_homAttack hc
  refine ⟨d, hd0, ?_⟩
  set h := homAttack (1 + d) with hh
  set c := 1 + d with hcd
  have hc0 : 0 < c := by linarith
  have pos : ∀ x : ℝ, 0 < x → 0 < 1 - Real.exp (-(c * x)) := fun x hx => by
    have : Real.exp (-(c * x)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hc0 hx))
    linarith
  have lin : ∀ x : ℝ, 1 - Real.exp (-(c * x)) ≤ c * x := fun x => by
    linarith [Real.add_one_le_exp (-(c * x))]
  set Y : Fin 3 → ℝ := ![1 - Real.exp (-(c * (β * d))),
    1 - Real.exp (-(c * (M ^ 3 * β * d))), 2 * h] with hY
  have hY0 : ∀ i, 0 < Y i := by
    intro i
    fin_cases i
    · exact pos _ (mul_pos hβ0 hd0)
    · exact pos _ (mul_pos (mul_pos (pow_pos hM0 3) hβ0) hd0)
    · exact mul_pos two_pos hH.1
  -- strict supersolution at `γ = 0`
  have h0 : ∀ i, 1 - Real.exp (-(c * (kerB M 0 *ᵥ Y) i)) < Y i := by
    have step : ∀ a b : ℝ, a < b → 1 - Real.exp (-(c * a)) < 1 - Real.exp (-(c * b)) := by
      intro a b hab
      have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hab hc0))
      linarith
    set φ : ℝ := (Y 0 + Y 1 / M ^ 3) / 2 with hφ
    have hφ1 : φ < β * d := by
      have e0 : Y 0 = 1 - Real.exp (-(c * (β * d))) := rfl
      have e1 : Y 1 = 1 - Real.exp (-(c * (M ^ 3 * β * d))) := rfl
      rw [hφ, e0, e1]
      linarith
    have hM3 : M ^ 3 ≠ 0 := by positivity
    have hM2 : M ^ 2 ≠ 0 := by positivity
    have v0 : vecB M 0 = 1 := rfl
    have v1 : vecB M 1 = M ^ 3 := rfl
    have v2 : vecB M 2 = M ^ 2 := rfl
    have P00 : chainB M 0 0 0 = 1 / 2 := by simp [chainB]
    have P01 : chainB M 0 0 1 = 1 / 2 := by simp [chainB]
    have P02 : chainB M 0 0 2 = 0 := by simp [chainB]
    have P10 : chainB M 0 1 0 = 1 / 2 := by simp [chainB]
    have P11 : chainB M 0 1 1 = 1 / 2 := by simp [chainB]
    have P12 : chainB M 0 1 2 = 0 := by simp [chainB]
    have P20 : chainB M 0 2 0 = 0 := by simp [chainB]
    have P21 : chainB M 0 2 1 = 0 := by simp [chainB]
    have P22 : chainB M 0 2 2 = 1 := by simp [chainB]
    have k0 : (kerB M 0 *ᵥ Y) 0 = φ := by
      rw [kerB_mulVec, v0, v1, v2, P00, P01, P02, hφ]
      ring
    have k1 : (kerB M 0 *ᵥ Y) 1 = M ^ 3 * φ := by
      rw [kerB_mulVec, v0, v1, v2, P10, P11, P12, hφ]
      ring
    have k2 : (kerB M 0 *ᵥ Y) 2 = 2 * h := by
      have e2 : Y 2 = 2 * h := rfl
      rw [kerB_mulVec, v0, v1, v2, P20, P21, P22, e2]
      field_simp
      ring
    intro i
    fin_cases i
    · change 1 - Real.exp (-(c * (kerB M 0 *ᵥ Y) 0)) < 1 - Real.exp (-(c * (β * d)))
      rw [k0]
      exact step _ _ hφ1
    · change 1 - Real.exp (-(c * (kerB M 0 *ᵥ Y) 1)) < 1 - Real.exp (-(c * (M ^ 3 * β * d)))
      rw [k1, show M ^ 3 * β * d = M ^ 3 * (β * d) by ring]
      exact step _ _ (mul_lt_mul_of_pos_left hφ1 (pow_pos hM0 3))
    · change 1 - Real.exp (-(c * (kerB M 0 *ᵥ Y) 2)) < 2 * h
      rw [k2]
      have e : Real.exp (-(c * (2 * h))) = (1 - h) ^ 2 := by
        have e1 : Real.exp (-(c * h)) = 1 - h := by linarith [hH.2]
        rw [← e1, sq, ← Real.exp_add]
        ring_nf
      rw [e]
      nlinarith [hH.1]
  -- it stays a supersolution for small `γ`
  have hγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, 1 - Real.exp (-(c * (kerB M γ *ᵥ Y) i)) < Y i := by
    refine eventually_all.2 fun i => ?_
    have hcont : Continuous fun γ => 1 - Real.exp (-(c * (kerB M γ *ᵥ Y) i)) := by
      simp only [kerB_mulVec]
      have hP : ∀ j, Continuous fun γ => chainB M γ i j := by
        intro j
        fin_cases i <;> fin_cases j <;> simp [chainB] <;> fun_prop
      have := hP 0
      have := hP 1
      have := hP 2
      fun_prop
    exact (tendsto_right hcont).eventually_lt_const (h0 i)
  have hγ1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ < 1 := tendsto_id_right.eventually_lt_const one_pos
  filter_upwards [hγ, hγ1, self_mem_nhdsWithin] with γ hs h1 hg
  refine ⟨h1, ?_⟩
  have hz := attack_le_super (fun i j => (kerB_pos hM0 hg h1 i j).le) (vecB_pos hM0)
    (kerB_fixed hM0) hc hY0 (fun i => (hs i).le)
  have hΩ : outbreak (popB M) (kerB M γ) c ≤ ∑ i, popB M i * Y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (popB_pos hM0 i).le
  have h5 : 5 * c * d ≤ 3 * h := by
    rw [div_div_eq_mul_div, div_lt_iff₀ hH.1] at hhomd
    exact hhomd.le
  have hsum : ∑ i, popB M i * Y i ≤ 5 / M ^ 3 * h := by
    have hD : 0 < M ^ 6 + M ^ 3 + 1 := by positivity
    have hY00 : Y 0 ≤ c * (β * d) := lin _
    have hY11 : Y 1 ≤ c * (M ^ 3 * β * d) := lin _
    have e2 : Y 2 = 2 * h := rfl
    have hnum : M ^ 6 * Y 0 + Y 1 + M ^ 3 * Y 2 ≤ M ^ 3 * (5 * h) := by
      have a := mul_le_mul_of_nonneg_left hY00 (pow_pos hM0 6).le
      have hβ5 : β * (1 + M ^ 3) = 5 := by
        rw [hβ]; exact div_mul_cancel₀ _ (by positivity)
      have b : M ^ 6 * (c * (β * d)) + c * (M ^ 3 * β * d) = M ^ 3 * (5 * c * d) := by
        rw [← hβ5]; ring
      have c' := mul_le_mul_of_nonneg_left h5 (pow_pos hM0 3).le
      rw [e2]
      nlinarith
    have e : ∑ i, popB M i * Y i =
        (M ^ 6 * Y 0 + Y 1 + M ^ 3 * Y 2) / (M ^ 6 + M ^ 3 + 1) := by
      simp only [popB, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
        tail_cons, head_cons]
      ring
    rw [e, div_le_iff₀ hD]
    refine hnum.trans ?_
    have e' : 5 / M ^ 3 * h * (M ^ 6 + M ^ 3 + 1) =
        M ^ 3 * (5 * h) + 5 / M ^ 3 * h * (M ^ 3 + 1) := by
      field_simp
      ring
    rw [e']
    have : 0 ≤ 5 / M ^ 3 * h * (M ^ 3 + 1) := by
      have := hH.1
      positivity
    linarith
  exact (div_le_iff₀ hH.1).2 (hΩ.trans hsum)

/-- **Theorem B.** The ratio `g(c1) / g(c2) = (1 - ρ_S) / (1 - ρ_H)` is unbounded, where
`R0 = c2` and `Re = c1`. Since `1 - ρ_S ≤ 1`, a ratio above `C` forces `1 - ρ_H < 1 / C`. -/
theorem theoremB (C : ℝ) (hC : 0 < C) :
    ∃ (π : Fin 3 → ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ),
      IsReciprocalStructure π K ∧ (∀ i j, 0 < K i j) ∧
      ∃ c1 c2 : ℝ, 1 < c1 ∧ c1 < c2 ∧
        (∃! z, IsAttackVector K c1 z) ∧ (∃! z, IsAttackVector K c2 z) ∧
        C < gRatio π K c1 / gRatio π K c2 ∧
        (let ρS := reduction (outbreak π K) c2 c1
         let ρH := reduction homAttack c2 c1
         (1 - ρS) / (1 - ρH) = gRatio π K c1 / gRatio π K c2 ∧
           1 - ρS ≤ 1 ∧ 1 - ρH < 1 / C) := by
  set M : ℝ := 121 * C + 1 with hMC
  have hM : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨d2, hd2, hup⟩ := upperB hM
  obtain ⟨γ, ⟨h1, hg2⟩, h0⟩ := (hup.and self_mem_nhdsWithin).exists
  have h0' : (0 : ℝ) < γ := h0
  have hlt : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < d2 := tendsto_id_right.eventually_lt_const hd2
  obtain ⟨d1, hg1, h12, hd1⟩ :=
    ((lowerB hM h0' h1).and (hlt.and self_mem_nhdsWithin)).exists
  have hd10 : (0 : ℝ) < d1 := hd1
  have hc1 : (1 : ℝ) < 1 + d1 := by linarith
  have hc2 : (1 : ℝ) < 1 + d2 := by linarith
  have hK : ∀ i j, 0 ≤ kerB M γ i j := fun i j => (kerB_pos hM0 h0' h1 i j).le
  have hv := vecB_pos hM0
  have hfix := kerB_fixed (γ := γ) hM0
  have huniq : ∀ c : ℝ, 1 < c → ∃! z, IsAttackVector (kerB M γ) c z :=
    fun c hc => existsUnique_attack hK hv hfix hc
  have hΩpos : ∀ c : ℝ, 1 < c → 0 < outbreak (popB M) (kerB M γ) c := fun c hc =>
    Finset.sum_pos (fun i _ => mul_pos (popB_pos hM0 i)
      ((isAttackVector_attack hK hv hfix hc).1 i)) Finset.univ_nonempty
  have hh1 := (isHomAttack_homAttack hc1).1
  have hh2 := (isHomAttack_homAttack hc2).1
  have hΩ1 := hΩpos _ hc1
  have hΩ2 := hΩpos _ hc2
  have hgpos : 0 < gRatio (popB M) (kerB M γ) (1 + d2) := div_pos hΩ2 hh2
  have hmono : outbreak (popB M) (kerB M γ) (1 + d1) ≤
      outbreak (popB M) (kerB M γ) (1 + d2) := by
    have hz1 := isAttackVector_attack hK hv hfix hc1
    have hsub : ∀ i, attack (kerB M γ) (1 + d1) i ≤
        1 - Real.exp (-((1 + d2) * (kerB M γ *ᵥ attack (kerB M γ) (1 + d1)) i)) := by
      intro i
      have hnn := mulVec_nn hK (fun j => (hz1.1 j).le) i
      have := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (by linarith : 1 + d1 ≤ 1 + d2) hnn))
      linarith [hz1.2 i]
    have := sub_le_attack hK hv hfix hc2 hsub
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (this i) (popB_pos hM0 i).le
  have hratio : C < gRatio (popB M) (kerB M γ) (1 + d1) /
      gRatio (popB M) (kerB M γ) (1 + d2) := by
    rw [lt_div_iff₀ hgpos]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg2 hC.le) (lt_of_lt_of_le ?_ hg1)
    have hM2 : 0 < M ^ 2 := pow_pos hM0 2
    have hM3 : 0 < M ^ 3 := pow_pos hM0 3
    rw [mul_div_assoc', div_lt_div_iff₀ hM3 (by positivity)]
    have e1 : C * 5 * (24 * M ^ 2) = 120 * C * M ^ 2 := by ring
    have e2 : 1 * M ^ 3 = M * M ^ 2 := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right (by linarith) hM2
  have hid : (1 - reduction (outbreak (popB M) (kerB M γ)) (1 + d2) (1 + d1)) /
      (1 - reduction homAttack (1 + d2) (1 + d1)) =
      gRatio (popB M) (kerB M γ) (1 + d1) / gRatio (popB M) (kerB M γ) (1 + d2) := by
    simp only [reduction, gRatio, sub_sub_cancel]
    rw [div_div_div_comm]
  have hS : 1 - reduction (outbreak (popB M) (kerB M γ)) (1 + d2) (1 + d1) ≤ 1 := by
    simp only [reduction, sub_sub_cancel]
    exact (div_le_one hΩ2).2 hmono
  refine ⟨popB M, kerB M γ, structureB hM0 h0' h1, kerB_pos hM0 h0' h1, 1 + d1, 1 + d2, hc1,
    by linarith, huniq _ hc1, huniq _ hc2, hratio, hid, hS, ?_⟩
  have hH : 0 < 1 - reduction homAttack (1 + d2) (1 + d1) := by
    simp only [reduction, sub_sub_cancel]
    exact div_pos hh1 hh2
  have h := hratio
  rw [← hid, lt_div_iff₀ hH] at h
  rw [lt_div_iff₀ hC, mul_comm]
  exact lt_of_lt_of_le h hS

end TheoremB

end AppliedTheorems.MitigationReversal
