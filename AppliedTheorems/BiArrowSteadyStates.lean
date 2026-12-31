import Mathlib

/-!
# Four positive steady states with only three bi-arrow diagrams

## Source
Kexin Lin, Xiaoxian Tang and Zhishuo Zhang, "Multistationarity of reaction networks with
one-dimensional stoichiometric subspaces", arXiv:2108.09695. Journal version: X. Tang, K. Lin and
Z. Zhang, CSIAM Transactions on Applied Mathematics 3(3):564-600, 2022,
doi:10.4208/csiam-am.SO-2021-0044. This file follows the arXiv text; the full text of the journal
version was not available, so it is not checked that the question and Definition 5.1 read the
same there.

The last sentence of Section 7 reads: "Also, from Theorem 4.3 and Theorem 5.3, we want to ask if
it is true that cappos(G) >= N implies Ad(G) >= N." The answer is no.

## The model
A network has `s` species and `m` reactions `sum_k alpha_jk X_k -> sum_k beta_jk X_k`, with
natural coefficients and `alpha_j != beta_j` (equations (2.1), (2.2)). Kinetics is mass action
(2.3). The stoichiometric subspace is the real span of the vectors `beta_j - alpha_j`.
A compatibility class is `(x0 + S)` intersected with the positive orthant; a positive steady
state is a point of it with all coordinates positive where the right-hand side vanishes.
This is the class `W x = c` of the paper (2.4), written with a base point instead of a
conservation-law matrix `W`. `capPos G` is `cappos(G)`: the supremum, over all positive rate
constants and all base points, of the number of positive steady states (a natural number or
infinity). `IsScalars G lam` says that `lam` lists the scalars of (3.1) relative to some
reference reaction (the paper takes the first); it expresses that the stoichiometric subspace
is one-dimensional. `Ad G lam` is Definition 5.1 (2): the number of triples `(k, i, j)` with
`lam i > 0`, `lam j < 0` and `(alpha_ki - alpha_kj) * (beta_ki - alpha_ki) != 0`. These triples
are the bi-arrow diagrams.

The theorems of the source that lead to the question assume `cappos(G) < +infinity`. The
sentence posing the question does not repeat this; the assumption is included here. The example
satisfies it.

## What is proved
Here `G0` is the network `R1: X+Y+7Z -> 2X+6Z`, `R2: 3X+Y+7Z -> 2X+2Y+8Z`,
`R3: X+8Y -> 9Y+Z`.

* `counterexample`: the stoichiometric subspace of `G0` has dimension 1, `capPos G0 = 4`, and
  `Ad G0 lam = 3` for every `lam` with `IsScalars G0 lam`.
* `G0_four`: for the rate constants `1, 1.000022, 1.072136`, the compatibility class
  `x + y = 1`, `x + z = 1.01` contains at least 4 positive steady states.
* `G0_le_four`: for all positive rate constants and every base point, the class contains at most
  4 positive steady states of `G0`.
* `G0_capPos`: `capPos G0 = 4`.
* `G0_Ad`: `Ad G0 lam = 3` whenever `IsScalars G0 lam`.
* `witness_at_four`: `G0` has a stoichiometric subspace of dimension 1, `lam0 = (1, -1, -1)` are
  scalars for it, `capPos G0` is finite and at least 4, and `Ad G0 lam0 = 3`.
* `two_reactions_class`: for every network with two reactions and every `lam` with
  `IsScalars G lam`, every choice of positive rate constants and every base point, the number of
  positive steady states in the class is at most `Ad G lam`, or it is infinite.
* `two_reactions`: for every network with two reactions and every `lam` with `IsScalars G lam`,
  if `capPos G` is finite then `capPos G <= Ad G lam`.
* `one_reaction`: every network with one reaction has `capPos G = 0`.

So among networks with a one-dimensional stoichiometric subspace, three is the smallest number of
reactions for a counterexample. The last three statements are elementary (the two on two
reactions use Rolle's theorem) and are not presented as new.

## What is refuted
* `question_is_false`: it is not true that for all `s`, `m`, all networks `G`, all `lam` and all
  `N`, if the stoichiometric subspace has dimension 1, `IsScalars G lam` holds, `capPos G` is
  finite and `N <= capPos G`, then `N <= Ad G lam`.

The failure occurs already at `N = 4`.

## What is not proved
* Nothing is claimed for any single `N >= 5`: no network with `cappos >= N` and `Ad < N` is given
  for such `N`.
* Stability and nondegeneracy of the four steady states are not formalised.

## Proof idea
All three reactions of `G0` change `(X, Y, Z)` by plus or minus `(1, -1, -1)`, so `x + y = T1`
and `x + z = T2` are constant on a class. Put `y = T1 - x` and `z = T2 - x`. For positive
concentrations the steady-state equation is `k2 x^2 + k3 ((T1 - x) / (T2 - x))^7 = k1`. For the
chosen constants the left side minus the right side changes sign four times, which gives four
roots. For the upper bound, the derivative vanishes only where
`log x + 8 log (T2 - x) - 6 log (T1 - x)` takes a fixed value (and never if `T2 <= T1`), and by
Rolle's theorem this happens at most three times. For two reactions the steady-state equation is
`sum_k c_k log (x_k) = const` with `x_k` affine along the class, a sum of at most `Ad`
non-constant terms, and Rolle's theorem applies again.

## Known before
* The question is posed in the source, which proves the implication for `N = 2` (Corollary 5.2)
  and `N = 3` (Theorem 5.3).
* T.-Y. Li, J. M. Rojas and X. Wang, "Counting isolated roots of trinomial systems in the plane
  and beyond", arXiv:math/0008069, Remark 10, gives the function
  `1 - 1.12 x^0.5 (1-x)^0.02 - 0.71 x^(-0.05) (1-x)^1.8` with 5 roots in `(0, 1)`. Read as a
  system with two species, three reactions and non-integer kinetic orders, it has 5 steady states
  while the analogous count of bi-arrow diagrams is 4. This is a power-law analogue of the
  phenomenon shown here. It is not mass action and does not answer the question.
* Y. Liang, X. Tang and Q. Zhang, "Multistability of bi-reaction networks", arXiv:2405.05103, treats
  multistability of networks with two reactions; no answer to the question was seen in it.
* The two-reaction bound uses the same kind of logarithmic equation as Section 6 of the source
  (Lemma 6.3) and the Rolle arguments of fewnomial theory. It was not seen stated as an
  inequality between `cappos` and `Ad`, but it is elementary and novelty is not claimed.
* No earlier answer to the question, full or partial, was found. The search was not exhaustive.
  Of nine works listed by OpenAlex as citing the source, the arXiv versions of eight were searched
  for "bi-arrow" and `Ad(G)`; one thesis (doi:10.33915/etd.11607) was not read.
-/

namespace AppliedTheorems.BiArrowSteadyStates

open Finset Polynomial

/-- A mass-action network with `s` species and `m` reactions (equations (2.1), (2.2)). -/
structure Network (s m : ℕ) where
  α : Fin m → Fin s → ℕ
  β : Fin m → Fin s → ℕ
  ne : ∀ j, α j ≠ β j

variable {s m : ℕ}

/-- The `j`-th column of the stoichiometric matrix. -/
def stoich (G : Network s m) (j : Fin m) : Fin s → ℝ :=
  fun k => (G.β j k : ℝ) - (G.α j k : ℝ)

/-- The stoichiometric subspace. -/
def stoichSpace (G : Network s m) : Submodule ℝ (Fin s → ℝ) :=
  Submodule.span ℝ (Set.range (stoich G))

/-- The right-hand side of the mass-action system (2.3). -/
def rhs (G : Network s m) (κ : Fin m → ℝ) (x : Fin s → ℝ) : Fin s → ℝ :=
  fun i => ∑ j, stoich G j i * (κ j * ∏ k, x k ^ G.α j k)

/-- Positive steady states in the stoichiometric compatibility class through `x0`. -/
def posSteady (G : Network s m) (κ : Fin m → ℝ) (x0 : Fin s → ℝ) : Set (Fin s → ℝ) :=
  {x | (∀ k, 0 < x k) ∧ x - x0 ∈ stoichSpace G ∧ rhs G κ x = 0}

/-- `cappos(G)`: supremum of the number of positive steady states over all positive
rate constants and all compatibility classes. -/
noncomputable def capPos (G : Network s m) : ℕ∞ :=
  ⨆ (κ : Fin m → ℝ) (_ : ∀ j, 0 < κ j) (x0 : Fin s → ℝ), (posSteady G κ x0).encard

/-- `lam` lists the scalars of equation (3.1) relative to some reference reaction `j0`. -/
def IsScalars (G : Network s m) (lam : Fin m → ℝ) : Prop :=
  ∃ j0, lam j0 = 1 ∧ ∀ j, stoich G j = lam j • stoich G j0

open Classical in
/-- `Ad(G)` of Definition 5.1: the number of bi-arrow diagrams. -/
noncomputable def Ad (G : Network s m) (lam : Fin m → ℝ) : ℕ :=
  ((univ : Finset (Fin s × Fin m × Fin m)).filter (fun p =>
    0 < lam p.2.1 ∧ lam p.2.2 < 0 ∧
      ((G.α p.2.1 p.1 : ℝ) - G.α p.2.2 p.1) * ((G.β p.2.1 p.1 : ℝ) - G.α p.2.1 p.1) ≠ 0)).card

/-! ### The counterexample -/

/-- R1: X+Y+7Z -> 2X+6Z, R2: 3X+Y+7Z -> 2X+2Y+8Z, R3: X+8Y -> 9Y+Z. -/
def G0 : Network 3 3 where
  α := ![![1, 1, 7], ![3, 1, 7], ![1, 8, 0]]
  β := ![![2, 0, 6], ![2, 2, 8], ![0, 9, 1]]
  ne := by decide

/-- The direction `(1,-1,-1)`. -/
def v : Fin 3 → ℝ := ![1, -1, -1]

lemma stoich0 : stoich G0 0 = v := by
  funext k; fin_cases k <;> norm_num [stoich, G0, v]

lemma stoich1 : stoich G0 1 = (-1 : ℝ) • v := by
  funext k; fin_cases k <;> norm_num [stoich, G0, v]

lemma stoich2 : stoich G0 2 = (-1 : ℝ) • v := by
  funext k; fin_cases k <;> norm_num [stoich, G0, v]

lemma space_eq : stoichSpace G0 = Submodule.span ℝ {v} := by
  apply le_antisymm
  · rw [stoichSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hv : v ∈ Submodule.span ℝ {v} := Submodule.mem_span_singleton_self v
    fin_cases j
    · change stoich G0 0 ∈ _
      rw [stoich0]; exact hv
    · change stoich G0 1 ∈ _
      rw [stoich1]; exact Submodule.smul_mem _ _ hv
    · change stoich G0 2 ∈ _
      rw [stoich2]; exact Submodule.smul_mem _ _ hv
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨0, stoich0⟩

lemma v_ne : v ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [v] at this

/-- The stoichiometric subspace is one-dimensional. -/
theorem G0_dim : Module.finrank ℝ (stoichSpace G0) = 1 := by
  rw [space_eq]; exact finrank_span_singleton v_ne

/-- The compatibility class through `x0` is cut out by the two conservation laws. -/
lemma mem_class (x x0 : Fin 3 → ℝ) :
    x - x0 ∈ stoichSpace G0 ↔ x 0 + x 1 = x0 0 + x0 1 ∧ x 0 + x 2 = x0 0 + x0 2 := by
  rw [space_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp [v] at h0 h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨x 0 - x0 0, ?_⟩
    funext k
    fin_cases k <;> simp [v] <;> linarith

lemma rhs_eq (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    rhs G0 κ x i = v i * (x 0 * x 1 *
      ((κ 0 - κ 1 * x 0 ^ 2) * x 2 ^ 7 - κ 2 * x 1 ^ 7)) := by
  have h0 := congrFun stoich0 i
  have h1 := congrFun stoich1 i
  have h2 := congrFun stoich2 i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  simp only [rhs, Fin.sum_univ_three, h0, h1, h2, Fin.prod_univ_three]
  simp [G0]
  ring

/-- For positive `x` the steady-state system is one equation. -/
lemma rhs_zero_iff (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : ∀ k, 0 < x k) :
    rhs G0 κ x = 0 ↔ (κ 0 - κ 1 * x 0 ^ 2) * x 2 ^ 7 - κ 2 * x 1 ^ 7 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [rhs_eq] at h0
    have hv : v 0 = 1 := by simp [v]
    rw [hv, one_mul, Pi.zero_apply] at h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' (mul_pos (hx 0) (hx 1)).ne'
    · exact h'
  · intro h
    funext i
    rw [rhs_eq, h]
    simp

/-! ### Four positive steady states -/

/-- The rate constants of the witness. -/
noncomputable def κ0 : Fin 3 → ℝ := ![1, 1000022 / 10 ^ 6, 1072136 / 10 ^ 6]

lemma κ0_pos : ∀ j, 0 < κ0 j := by
  intro j; fin_cases j <;> norm_num [κ0]

/-- A base point of the class `x + y = 1`, `x + z = 101/100`. -/
noncomputable def base : Fin 3 → ℝ := ![0, 1, 101 / 100]

/-- The point of that class with first coordinate `t`. -/
noncomputable def pt (t : ℝ) : Fin 3 → ℝ := ![t, 1 - t, 101 / 100 - t]

noncomputable def h (t : ℝ) : ℝ :=
  (1 - 1000022 / 10 ^ 6 * t ^ 2) * (101 / 100 - t) ^ 7 - 1072136 / 10 ^ 6 * (1 - t) ^ 7

lemma h_cont : Continuous h := by unfold h; fun_prop

lemma h_a : h (1 / 10 ^ 7) < 0 := by unfold h; norm_num
lemma h_b : 0 < h (1 / 1000) := by unfold h; norm_num
lemma h_c : h (1 / 2) < 0 := by unfold h; norm_num
lemma h_d : 0 < h (999 / 1000) := by unfold h; norm_num
lemma h_e : h (9999999 / 10 ^ 7) < 0 := by unfold h; norm_num

lemma pt_mem (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (ht : h t = 0) :
    pt t ∈ posSteady G0 κ0 base := by
  have hpos : ∀ k, 0 < pt t k := by
    intro k; fin_cases k <;> simp [pt] <;> linarith
  refine ⟨hpos, ?_, ?_⟩
  · rw [mem_class]
    constructor <;> simp [pt, base]
  · rw [rhs_zero_iff _ _ hpos]
    simpa [pt, κ0, h] using ht

lemma four_roots : ∃ r1 r2 r3 r4 : ℝ, 0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧ r4 < 1 ∧
    h r1 = 0 ∧ h r2 = 0 ∧ h r3 = 0 ∧ h r4 = 0 := by
  obtain ⟨r1, hr1, e1⟩ := intermediate_value_Ioo (by norm_num : (1 / 10 ^ 7 : ℝ) ≤ 1 / 1000)
    h_cont.continuousOn ⟨h_a, h_b⟩
  obtain ⟨r2, hr2, e2⟩ := intermediate_value_Ioo' (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 2)
    h_cont.continuousOn ⟨h_c, h_b⟩
  obtain ⟨r3, hr3, e3⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 999 / 1000)
    h_cont.continuousOn ⟨h_c, h_d⟩
  obtain ⟨r4, hr4, e4⟩ := intermediate_value_Ioo' (by norm_num : (999 / 1000 : ℝ) ≤ 9999999 / 10 ^ 7)
    h_cont.continuousOn ⟨h_e, h_d⟩
  refine ⟨r1, r2, r3, r4, ?_, ?_, ?_, ?_, ?_, e1, e2, e3, e4⟩
  · exact lt_trans (by norm_num) hr1.1
  · exact hr1.2.trans hr2.1
  · exact hr2.2.trans hr3.1
  · exact hr3.2.trans hr4.1
  · exact hr4.2.trans (by norm_num)

/-- At least four positive steady states for one choice of constants. -/
theorem G0_four : 4 ≤ (posSteady G0 κ0 base).encard := by
  obtain ⟨r1, r2, r3, r4, p1, l12, l23, l34, p4, e1, e2, e3, e4⟩ := four_roots
  have inj : Function.Injective pt := by
    intro a b hab
    simpa [pt] using congrFun hab 0
  have sub : pt '' ({r1, r2, r3, r4} : Finset ℝ) ⊆ posSteady G0 κ0 base := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pt_mem _ p1 (by linarith) e1
    · exact pt_mem _ (by linarith) (by linarith) e2
    · exact pt_mem _ (by linarith) (by linarith) e3
    · exact pt_mem _ (by linarith) p4 e4
  have card : ({r1, r2, r3, r4} : Finset ℝ).card = 4 := by
    have a12 : r1 ≠ r2 := l12.ne
    have a13 : r1 ≠ r3 := (l12.trans l23).ne
    have a14 : r1 ≠ r4 := (l12.trans (l23.trans l34)).ne
    have a23 : r2 ≠ r3 := l23.ne
    have a24 : r2 ≠ r4 := (l23.trans l34).ne
    have a34 : r3 ≠ r4 := l34.ne
    simp [a12, a13, a14, a23, a24, a34]
  have := Set.encard_le_encard sub
  rw [inj.encard_image, Set.encard_coe_eq_coe_finsetCard, card] at this
  exact_mod_cast this

/-! ### Three bi-arrow diagrams -/

/-- The scalars with `R1` as reference reaction. -/
def lam0 : Fin 3 → ℝ := ![1, -1, -1]

lemma lam0_scalars : IsScalars G0 lam0 := by
  refine ⟨0, by simp [lam0], fun j => ?_⟩
  rw [stoich0]
  fin_cases j
  · change stoich G0 0 = (1 : ℝ) • v
    rw [stoich0, one_smul]
  · exact stoich1
  · exact stoich2

/-- Whatever reference reaction is used, `Ad(G0) = 3`. -/
theorem G0_Ad (lam : Fin 3 → ℝ) (hl : IsScalars G0 lam) : Ad G0 lam = 3 := by
  obtain ⟨j0, h1, h2⟩ := hl
  have key : ∀ j, lam j * lam0 j0 = lam0 j := by
    intro j
    have hs : ∀ i, stoich G0 i = lam0 i • v := by
      intro i
      obtain ⟨j1, _, _⟩ := lam0_scalars
      fin_cases i
      · change stoich G0 0 = (1 : ℝ) • v
        rw [stoich0, one_smul]
      · exact stoich1
      · exact stoich2
    have := congrFun (h2 j) 0
    rw [hs j, hs j0] at this
    simpa [v, mul_comm] using this.symm
  have hj : lam = lam0 ∨ lam = -lam0 := by
    have hsq : lam0 j0 = 1 ∨ lam0 j0 = -1 := by
      fin_cases j0 <;> simp [lam0]
    rcases hsq with h | h
    · left; funext j; simpa [h] using key j
    · right; funext j
      have := key j
      rw [h] at this
      simp only [Pi.neg_apply]; linarith
  rcases hj with rfl | rfl
  · unfold Ad
    rw [show (univ.filter _) =
      ({(0, 0, 1), (1, 0, 2), (2, 0, 2)} : Finset (Fin 3 × Fin 3 × Fin 3)) from ?_]
    · rfl
    · ext ⟨k, i, j⟩
      fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [lam0, G0, Prod.ext_iff]
  · unfold Ad
    rw [show (univ.filter _) =
      ({(0, 1, 0), (1, 2, 0), (2, 2, 0)} : Finset (Fin 3 × Fin 3 × Fin 3)) from ?_]
    · rfl
    · ext ⟨k, i, j⟩
      fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [lam0, G0, Prod.ext_iff]

/-! ### Two reactions -/

/-- A sum of weighted logarithms of affine functions takes one value at no more points
than it has terms, or at infinitely many points. -/
lemma log_sum_level (D : Finset (Fin s)) (c a u : Fin s → ℝ) (E : ℝ) (I : Set ℝ)
    (hI : ∀ τ, τ ∈ I ↔ ∀ k, 0 < a k + τ * u k)
    (T : Set ℝ) (hT : ∀ τ, τ ∈ T ↔ τ ∈ I ∧ ∑ k ∈ D, c k * Real.log (a k + τ * u k) = E) :
    T.encard ≤ D.card ∨ T.Infinite := by
  classical
  by_cases hle : T.encard ≤ D.card
  · exact Or.inl hle
  refine Or.inr ?_
  have hlt : (D.card : ℕ∞) < T.encard := not_le.mp hle
  obtain ⟨F, hF, hFc⟩ : ∃ F : Set ℝ, F ⊆ T ∧ F.encard = (D.card + 1 : ℕ) :=
    Set.exists_subset_encard_eq (by exact_mod_cast Order.add_one_le_of_lt hlt)
  have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFc
  set F' := hFfin.toFinset with hF'
  have hF'c : F'.card = D.card + 1 := by
    have := hFfin.encard_eq_coe_toFinset_card
    rw [hFc] at this
    exact_mod_cast this.symm
  set g : ℝ → ℝ := fun τ => ∑ k ∈ D, c k * Real.log (a k + τ * u k) with hg
  set g' : ℝ → ℝ := fun τ => ∑ k ∈ D, c k * (u k / (a k + τ * u k)) with hg'
  have hd : ∀ τ ∈ I, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t => a k + t * u k) (u k) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (u k)).const_add (a k)
    exact (h1.log ((hI τ).mp hτ k).ne').const_mul (c k)
  have hconv : Convex ℝ I := by
    intro x hx y hy p q hp hq hpq
    rw [hI] at hx hy ⊢
    intro k
    have := (convex_Ioi (0 : ℝ)) (hx k) (hy k) hp hq hpq
    simp only [smul_eq_mul, Set.mem_Ioi] at this ⊢
    have e : p * (a k + x * u k) + q * (a k + y * u k) = (p + q) * a k + (p * x + q * y) * u k := by
      ring
    rw [e, hpq, one_mul] at this
    exact this
  have hopen : IsOpen I := by
    have : I = ⋂ k, {τ | 0 < a k + τ * u k} := by
      ext τ; simp [hI]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  set R : ℝ[X] := ∑ k ∈ D, C (c k * u k) * ∏ l ∈ D.erase k, (C (a l) + C (u l) * X) with hR
  have hRe : ∀ τ ∈ I, R.eval τ = (∏ l ∈ D, (a l + τ * u l)) * g' τ := by
    intro τ hτ
    rw [hR, hg', eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hne : a k + τ * u k ≠ 0 := ((hI τ).mp hτ k).ne'
    rw [← mul_prod_erase D (fun l => a l + τ * u l) hk]
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [prod_congr rfl (fun l (_ : l ∈ D.erase k) => by rw [mul_comm (u l) τ])]
    field_simp
    rw [mul_comm (u k) τ, mul_div_cancel_right₀ _ hne]
  have hprod : ∀ τ ∈ I, (∏ l ∈ D, (a l + τ * u l)) ≠ 0 := fun τ hτ =>
    prod_ne_zero_iff.mpr fun l _ => ((hI τ).mp hτ l).ne'
  have hR0 : R = 0 := by
    by_contra hne
    have hD : D.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      apply hne
      rw [hR, h0, sum_empty]
    have hdeg : R.natDegree ≤ D.card - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      refine (sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans ?_
      · compute_degree
      · rw [card_erase_of_mem hk]; simp
    have hil : F'.card ≤ R.roots.toFinset.card + 1 := by
      refine card_le_of_interleaved fun x hx y hy hxy _ => ?_
      have hxT := (hT x).mp (hF (hFfin.mem_toFinset.mp hx))
      have hyT := (hT y).mp (hF (hFfin.mem_toFinset.mp hy))
      have hsub : Set.Icc x y ⊆ I := hconv.ordConnected.out hxT.1 hyT.1
      obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (f := g) (f' := g') hxy
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (by rw [hg]; simp only; rw [hxT.2, hyT.2])
        (fun t ht => hd t (hsub (Set.Ioo_subset_Icc_self ht)))
      have hzI := hsub (Set.Ioo_subset_Icc_self hz)
      refine ⟨z, ?_, hz.1, hz.2⟩
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hRe z hzI, hz0, mul_zero]
    have h1 : R.roots.toFinset.card ≤ D.card - 1 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg)
    have h2 : 0 < D.card := card_pos.mpr hD
    omega
  have hz : ∀ τ ∈ I, g' τ = 0 := by
    intro τ hτ
    have := hRe τ hτ
    rw [hR0, eval_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (hprod τ hτ)
  obtain ⟨t0, ht0⟩ : F'.Nonempty := card_pos.mp (by omega)
  have ht0T := (hT t0).mp (hF (hFfin.mem_toFinset.mp ht0))
  have hIT : I ⊆ T := by
    intro τ hτ
    refine (hT τ).mpr ⟨hτ, ?_⟩
    have : g τ = g t0 := hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t ht).deriv, hz t ht]; rfl) hτ ht0T.1
    exact this.trans ht0T.2
  exact (infinite_of_mem_nhds t0 (hopen.mem_nhds ht0T.1)).mono hIT

/-- With two reactions and a one-dimensional stoichiometric subspace, every compatibility
class has at most `Ad(G)` positive steady states, or infinitely many. -/
theorem two_reactions_class (G : Network s 2) (lam : Fin 2 → ℝ) (hl : IsScalars G lam)
    (κ : Fin 2 → ℝ) (hκ : ∀ j, 0 < κ j) (x0 : Fin s → ℝ) :
    (posSteady G κ x0).encard ≤ Ad G lam ∨ (posSteady G κ x0).Infinite := by
  classical
  obtain ⟨j0, hj0, hs⟩ := hl
  set u := stoich G j0 with hu
  have hne : ∀ j, stoich G j ≠ 0 := by
    intro j h
    apply G.ne j
    funext k
    have := congrFun h k
    simp only [stoich, Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this.symm
  have hu0 : u ≠ 0 := hne j0
  have hlam : ∀ j, lam j ≠ 0 := by
    intro j h
    apply hne j
    rw [hs j, h, zero_smul]
  have hspace : stoichSpace G = Submodule.span ℝ {u} := by
    apply le_antisymm
    · rw [stoichSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hs j]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨j0, rfl⟩
  set M : Fin 2 → (Fin s → ℝ) → ℝ := fun j x => κ j * ∏ k, x k ^ G.α j k with hM
  have hMpos : ∀ j x, (∀ k, 0 < x k) → 0 < M j x := fun j x hx =>
    mul_pos (hκ j) (prod_pos fun k _ => pow_pos (hx k) _)
  have hrhs : ∀ x, rhs G κ x = 0 ↔ lam 0 * M 0 x + lam 1 * M 1 x = 0 := by
    intro x
    have e : rhs G κ x = (lam 0 * M 0 x + lam 1 * M 1 x) • u := by
      funext i
      simp only [rhs, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hM]
      rw [hs 0, hs 1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, smul_eq_zero]
    exact ⟨fun h => h.resolve_right hu0, Or.inl⟩
  by_cases hsign : ∃ p n : Fin 2, 0 < lam p ∧ lam n < 0
  swap
  · left
    have : posSteady G κ x0 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx, _, h⟩
      rw [hrhs] at h
      have h0 := hMpos 0 x hx
      have h1 := hMpos 1 x hx
      rcases (hlam 0).lt_or_gt with a | a <;> rcases (hlam 1).lt_or_gt with b | b
      · nlinarith [mul_neg_of_neg_of_pos a h0, mul_neg_of_neg_of_pos b h1]
      · exact hsign ⟨1, 0, b, a⟩
      · exact hsign ⟨0, 1, a, b⟩
      · nlinarith [mul_pos a h0, mul_pos b h1]
    simp [this]
  obtain ⟨p, n, hp, hn⟩ := hsign
  have hpn : p ≠ n := by
    intro h; rw [h] at hp; linarith
  have htwo : ∀ i : Fin 2, i = p ∨ i = n := by
    intro i; omega
  have hrhs' : ∀ x, rhs G κ x = 0 ↔ lam p * M p x = (-lam n) * M n x := by
    intro x
    rw [hrhs]
    have : lam 0 * M 0 x + lam 1 * M 1 x = lam p * M p x + lam n * M n x := by
      rcases htwo 0 with h | h
      · have h' : n = 1 := by omega
        rw [← h, h']
      · have h' : p = 1 := by omega
        rw [← h, h']; ring
    rw [this]
    constructor <;> intro h <;> linarith
  set D : Finset (Fin s) := univ.filter (fun k => G.α p k ≠ G.α n k ∧ u k ≠ 0) with hD
  have hAd : Ad G lam = D.card := by
    have e : ∀ k, (G.β p k : ℝ) - G.α p k = lam p * u k := by
      intro k
      have := congrFun (hs p) k
      simpa [stoich] using this
    unfold Ad
    rw [show (univ.filter _) = D.image (fun k => (k, p, n)) from ?_]
    · exact card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)
    · ext ⟨k, i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, hD, Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj, h⟩
        have hip : i = p := (htwo i).resolve_right (fun h' => by rw [h'] at hi; linarith)
        have hjn : j = n := (htwo j).resolve_left (fun h' => by rw [h'] at hj; linarith)
        subst hip hjn
        rw [e, mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero] at h
        exact ⟨k, ⟨by exact_mod_cast h.1, h.2.2⟩, rfl, rfl, rfl⟩
      · rintro ⟨k', ⟨h1, h2⟩, rfl, rfl, rfl⟩
        refine ⟨hp, hn, ?_⟩
        rw [e]
        exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h1)) (mul_ne_zero hp.ne' h2)
  set I : Set ℝ := {τ | ∀ k, 0 < x0 k + τ * u k} with hI
  set c : Fin s → ℝ := fun k => (G.α p k : ℝ) - G.α n k with hc
  set E : ℝ := Real.log (-lam n * κ n) - Real.log (lam p * κ p)
    - ∑ k ∈ univ.filter (fun k => ¬ (G.α p k ≠ G.α n k ∧ u k ≠ 0)), c k * Real.log (x0 k) with hE
  set T : Set ℝ := {τ | τ ∈ I ∧ ∑ k ∈ D, c k * Real.log (x0 k + τ * u k) = E} with hT
  have hn' : 0 < -lam n := by linarith
  have key : ∀ τ ∈ I, (rhs G κ (x0 + τ • u) = 0 ↔
      ∑ k ∈ D, c k * Real.log (x0 k + τ * u k) = E) := by
    intro τ hτ
    set x := x0 + τ • u with hx
    have hxk : ∀ k, x k = x0 k + τ * u k := fun k => by simp [hx]
    have hxpos : ∀ k, 0 < x k := fun k => by rw [hxk]; exact hτ k
    have hlog : ∀ (j : Fin 2) (w : ℝ), 0 < w →
        Real.log (w * M j x) = Real.log (w * κ j) + ∑ k, (G.α j k : ℝ) * Real.log (x k) := by
      intro j w hw
      have hP : (∏ k, x k ^ G.α j k) ≠ 0 :=
        (prod_pos fun k _ => pow_pos (hxpos k) _).ne'
      simp only [hM]
      rw [← mul_assoc, Real.log_mul (mul_pos hw (hκ j)).ne' hP,
        Real.log_prod (fun k _ => (pow_pos (hxpos k) _).ne')]
      simp only [Real.log_pow]
    have hsum : ∑ k, (G.α p k : ℝ) * Real.log (x k) - ∑ k, (G.α n k : ℝ) * Real.log (x k)
        = ∑ k ∈ D, c k * Real.log (x0 k + τ * u k)
          + ∑ k ∈ univ.filter (fun k => ¬ (G.α p k ≠ G.α n k ∧ u k ≠ 0)),
              c k * Real.log (x0 k) := by
      rw [← sum_sub_distrib]
      rw [← sum_filter_add_sum_filter_not univ (fun k => G.α p k ≠ G.α n k ∧ u k ≠ 0)]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [hxk]; simp only [hc]; ring
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_filter, not_and_or, not_not, not_not] at hk
        rcases hk.2 with h | h
        · simp [hc, h]
        · rw [hxk, h, mul_zero, add_zero]; simp only [hc]; ring
    rw [hrhs', ← Real.log_injOn_pos.eq_iff (mul_pos hp (hMpos p x hxpos))
      (mul_pos hn' (hMpos n x hxpos)), hlog p _ hp, hlog n _ hn', hE]
    constructor <;> intro h <;> linarith
  have himg : posSteady G κ x0 = (fun τ : ℝ => x0 + τ • u) '' T := by
    ext x
    constructor
    · rintro ⟨hx, hcl, hss⟩
      rw [hspace, Submodule.mem_span_singleton] at hcl
      obtain ⟨τ, hτ⟩ := hcl
      have hxe : x0 + τ • u = x := by rw [hτ]; abel
      have hτI : τ ∈ I := by
        intro k
        have := hx k
        rw [← hxe] at this
        simpa using this
      exact ⟨τ, ⟨hτI, (key τ hτI).mp (hxe ▸ hss)⟩, hxe⟩
    · rintro ⟨τ, ⟨hτI, hτE⟩, rfl⟩
      refine ⟨fun k => by simpa using hτI k, ?_, (key τ hτI).mpr hτE⟩
      rw [hspace, Submodule.mem_span_singleton]
      exact ⟨τ, by simp⟩
  have inj : Function.Injective (fun τ : ℝ => x0 + τ • u) := fun a b h =>
    smul_left_injective ℝ hu0 (add_left_cancel h)
  rcases log_sum_level D c x0 u E I (fun τ => Iff.rfl) T (fun τ => Iff.rfl) with h | h
  · left
    rw [himg, inj.encard_image, hAd]
    exact h
  · right
    rw [himg]
    exact h.image inj.injOn

/-- With two reactions and a one-dimensional stoichiometric subspace, `cappos(G) < ∞`
implies `cappos(G) ≤ Ad(G)`. Hence, among networks with such a subspace, a counterexample
to the question needs at least three reactions. -/
theorem two_reactions (G : Network s 2) (lam : Fin 2 → ℝ) (hl : IsScalars G lam)
    (hfin : capPos G < ⊤) : capPos G ≤ Ad G lam := by
  refine iSup_le fun κ => iSup_le fun hκ => iSup_le fun x0 => ?_
  rcases two_reactions_class G lam hl κ hκ x0 with h | h
  · exact h
  · have h1 : (posSteady G κ x0).encard ≤ capPos G :=
      le_iSup_of_le κ (le_iSup_of_le hκ (le_iSup_of_le x0 le_rfl))
    rw [h.encard_eq] at h1
    exact absurd (lt_of_le_of_lt h1 hfin) (lt_irrefl _)

/-! ### There are never more than four -/

/-- The steady-state equation of `G0`, divided by `x * y * z ^ 7`. -/
noncomputable def F (a b c T1 T2 t : ℝ) : ℝ :=
  b * t ^ 2 + c * ((T1 - t) / (T2 - t)) ^ 7 - a

noncomputable def F' (b c T1 T2 t : ℝ) : ℝ :=
  2 * b * t + c * (7 * ((T1 - t) / (T2 - t)) ^ 6 * ((T1 - T2) / (T2 - t) ^ 2))

lemma F_deriv (a b c T1 T2 t : ℝ) (ht : T2 - t ≠ 0) :
    HasDerivAt (F a b c T1 T2) (F' b c T1 T2 t) t := by
  have h1 : HasDerivAt (fun x => (T1 - x) / (T2 - x)) ((T1 - T2) / (T2 - t) ^ 2) t := by
    have := ((hasDerivAt_id t).const_sub T1).fun_div ((hasDerivAt_id t).const_sub T2) ht
    refine this.congr_deriv ?_
    simp only [id]; ring
  have h2 := (((hasDerivAt_pow 2 t).const_mul b).add ((h1.fun_pow 7).const_mul c)).sub_const a
  refine h2.congr_deriv ?_
  unfold F'
  push_cast
  ring

/-- The derivative vanishes at most three times. -/
lemma crit_le (b c T1 T2 : ℝ) (hb : 0 < b) (hc : 0 < c) :
    {t : ℝ | 0 < t ∧ t < T1 ∧ t < T2 ∧ F' b c T1 T2 t = 0}.encard ≤ 3 := by
  set Z := {t : ℝ | 0 < t ∧ t < T1 ∧ t < T2 ∧ F' b c T1 T2 t = 0} with hZ
  by_cases h12 : T2 ≤ T1
  · have : Z = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro t ⟨h0, h1, h2, h⟩
      have p1 : 0 < T1 - t := by linarith
      have p2 : 0 < T2 - t := by linarith
      have p3 : 0 ≤ (T1 - T2) / (T2 - t) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      have : 0 < F' b c T1 T2 t := by
        unfold F'
        have q : 0 ≤ c * (7 * ((T1 - t) / (T2 - t)) ^ 6 * ((T1 - T2) / (T2 - t) ^ 2)) :=
          mul_nonneg hc.le (mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg (div_pos p1 p2).le _)) p3)
        have q' : 0 < 2 * b * t := by positivity
        linarith
      linarith
    simp [this]
  have h21 : T1 < T2 := not_le.mp h12
  have hK : 0 < 7 * c * (T2 - T1) := mul_pos (by positivity) (by linarith)
  have hB : 0 < 2 * b := by positivity
  set a : Fin 3 → ℝ := ![0, T2, T1] with ha
  set u : Fin 3 → ℝ := ![1, -1, -1] with hu
  set w : Fin 3 → ℝ := ![1, 8, -6] with hw
  set E := Real.log (7 * c * (T2 - T1)) - Real.log (2 * b) with hE
  set I : Set ℝ := {τ | ∀ k, 0 < a k + τ * u k} with hI
  set T : Set ℝ := {τ | τ ∈ I ∧ ∑ k ∈ univ, w k * Real.log (a k + τ * u k) = E} with hT
  have memI : ∀ t, t ∈ I ↔ 0 < t ∧ t < T1 ∧ t < T2 := by
    intro t
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [ha, hu] at h0 h1 h2
      exact ⟨h0, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩ k
      fin_cases k <;> simp [ha, hu] <;> linarith
  have key : ∀ t, 0 < t → t < T1 → t < T2 →
      (F' b c T1 T2 t = 0 ↔ ∑ k ∈ univ, w k * Real.log (a k + t * u k) = E) ∧
      (F' b c T1 T2 t = 0 ↔
        2 * b * (t * (T2 - t) ^ 8) - 7 * c * (T2 - T1) * (T1 - t) ^ 6 = 0) := by
    intro t h0 h1 h2
    have p1 : 0 < T1 - t := by linarith
    have p2 : 0 < T2 - t := by linarith
    have e : F' b c T1 T2 t * (T2 - t) ^ 8 =
        2 * b * (t * (T2 - t) ^ 8) - 7 * c * (T2 - T1) * (T1 - t) ^ 6 := by
      unfold F'
      rw [div_pow]
      field_simp
      ring
    have h8 : (T2 - t) ^ 8 ≠ 0 := (pow_pos p2 _).ne'
    have second : F' b c T1 T2 t = 0 ↔
        2 * b * (t * (T2 - t) ^ 8) - 7 * c * (T2 - T1) * (T1 - t) ^ 6 = 0 := by
      rw [← e, mul_eq_zero, or_iff_left h8]
    refine ⟨?_, second⟩
    have l1 : 0 < 2 * b * (t * (T2 - t) ^ 8) := mul_pos hB (mul_pos h0 (pow_pos p2 _))
    have l2 : 0 < 7 * c * (T2 - T1) * (T1 - t) ^ 6 := mul_pos hK (pow_pos p1 _)
    rw [second, sub_eq_zero, ← Real.log_injOn_pos.eq_iff l1 l2,
      Real.log_mul hB.ne' (mul_pos h0 (pow_pos p2 _)).ne',
      Real.log_mul h0.ne' (pow_pos p2 _).ne', Real.log_mul hK.ne' (pow_pos p1 _).ne',
      Real.log_pow, Real.log_pow]
    have es : ∑ k ∈ univ, w k * Real.log (a k + t * u k)
        = Real.log t + 8 * Real.log (T2 - t) - 6 * Real.log (T1 - t) := by
      simp [Fin.sum_univ_three, ha, hu, hw, ← sub_eq_add_neg]
    rw [es, hE]
    push_cast
    constructor <;> intro h <;> linarith
  have ZT : Z ⊆ T := by
    rintro t ⟨h0, h1, h2, h⟩
    exact ⟨(memI t).mpr ⟨h0, h1, h2⟩, (key t h0 h1 h2).1.mp h⟩
  set Q : ℝ[X] := C (2 * b) * (X * (C T2 - X) ^ 8) - C (7 * c * (T2 - T1)) * (C T1 - X) ^ 6
    with hQ
  have hQ0 : Q ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    simp only [hQ, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero, sub_zero,
      zero_mul, mul_zero, zero_sub, neg_eq_zero] at h0
    have hT1 : T1 = 0 := by
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' hK.ne'
      · exact eq_zero_of_pow_eq_zero h'
    have h3 := congrArg (eval T2) h
    simp only [hQ, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero, sub_self] at h3
    rw [hT1] at h3 hK h21
    have : (0 : ℝ) < (-T2) ^ 6 := (show Even 6 by decide).pow_pos (by linarith)
    have := mul_pos hK this
    simp only [zero_sub] at h3 this
    norm_num at h3 this
    rcases h3 with h3 | h3 <;> linarith
  have Tfin : T.Finite := by
    refine Set.Finite.subset Q.roots.toFinset.finite_toSet fun t ht => ?_
    obtain ⟨h0, h1, h2⟩ := (memI t).mp ht.1
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQ]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    exact (key t h0 h1 h2).2.mp ((key t h0 h1 h2).1.mpr ht.2)
  rcases log_sum_level univ w a u E I (fun τ => Iff.rfl) T (fun τ => Iff.rfl) with h | h
  · refine (Set.encard_le_encard ZT).trans (h.trans ?_)
    simp
  · exact absurd Tfin h

lemma F_zeros_le (a b c T1 T2 : ℝ) (hb : 0 < b) (hc : 0 < c) :
    {t : ℝ | 0 < t ∧ t < T1 ∧ t < T2 ∧ F a b c T1 T2 t = 0}.encard ≤ 4 := by
  classical
  set Y := {t : ℝ | 0 < t ∧ t < T1 ∧ t < T2 ∧ F a b c T1 T2 t = 0} with hY
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨S, hS, hSc⟩ : ∃ S : Set ℝ, S ⊆ Y ∧ S.encard = (5 : ℕ) :=
    Set.exists_subset_encard_eq (by exact_mod_cast Order.add_one_le_of_lt hlt)
  have hSfin : S.Finite := Set.finite_of_encard_eq_coe hSc
  have hSc' : hSfin.toFinset.card = 5 := by
    have := hSfin.encard_eq_coe_toFinset_card
    rw [hSc] at this
    exact_mod_cast this.symm
  have hZ := crit_le b c T1 T2 hb hc
  have hZfin := Set.finite_of_encard_le_coe (k := 3) hZ
  have hZc : hZfin.toFinset.card ≤ 3 := by
    have := hZfin.encard_eq_coe_toFinset_card
    rw [this] at hZ
    exact_mod_cast hZ
  have hil : hSfin.toFinset.card ≤ hZfin.toFinset.card + 1 := by
    refine card_le_of_interleaved fun x hx y hy hxy _ => ?_
    obtain ⟨x0, _, _, xz⟩ := hS (hSfin.mem_toFinset.mp hx)
    obtain ⟨_, y1, y2, yz⟩ := hS (hSfin.mem_toFinset.mp hy)
    have hd : ∀ t ∈ Set.Icc x y, HasDerivAt (F a b c T1 T2) (F' b c T1 T2 t) t := by
      intro t ht
      exact F_deriv _ _ _ _ _ _ (by have := ht.2; intro h; linarith)
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (f := F a b c T1 T2) (f' := F' b c T1 T2) hxy
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (by rw [xz, yz])
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    refine ⟨z, hZfin.mem_toFinset.mpr ?_, hz.1, hz.2⟩
    exact ⟨x0.trans hz.1, hz.2.trans y1, hz.2.trans y2, hz0⟩
  omega

theorem G0_le_four (κ : Fin 3 → ℝ) (hκ : ∀ j, 0 < κ j) (x0 : Fin 3 → ℝ) :
    (posSteady G0 κ x0).encard ≤ 4 := by
  set Y := {t : ℝ | 0 < t ∧ t < x0 0 + x0 1 ∧ t < x0 0 + x0 2 ∧
    F (κ 0) (κ 1) (κ 2) (x0 0 + x0 1) (x0 0 + x0 2) t = 0} with hY
  have maps : Set.MapsTo (fun x : Fin 3 → ℝ => x 0) (posSteady G0 κ x0) Y := by
    rintro x ⟨hpos, hcl, hss⟩
    rw [mem_class] at hcl
    rw [rhs_zero_iff _ _ hpos] at hss
    have e1 : x0 0 + x0 1 - x 0 = x 1 := by linarith [hcl.1]
    have e2 : x0 0 + x0 2 - x 0 = x 2 := by linarith [hcl.2]
    refine ⟨hpos 0, by linarith [hpos 1], by linarith [hpos 2], ?_⟩
    have h7 : x 2 ^ 7 ≠ 0 := (pow_pos (hpos 2) _).ne'
    have hq : κ 2 * (x 1 ^ 7 / x 2 ^ 7) = κ 0 - κ 1 * x 0 ^ 2 := by
      rw [← mul_div_assoc, div_eq_iff h7]; linarith
    unfold F
    rw [e1, e2, div_pow, hq]
    ring
  have inj : Set.InjOn (fun x : Fin 3 → ℝ => x 0) (posSteady G0 κ x0) := by
    rintro x ⟨_, hx, _⟩ y ⟨_, hy, _⟩ (hxy : x 0 = y 0)
    rw [mem_class] at hx hy
    funext k
    fin_cases k
    · exact hxy
    · change x 1 = y 1
      linarith [hx.1, hy.1]
    · change x 2 = y 2
      linarith [hx.2, hy.2]
  exact (Set.encard_le_encard_of_injOn maps inj).trans
    (F_zeros_le _ _ _ _ _ (hκ 1) (hκ 2))

/-- `cappos(G0) = 4`. -/
theorem G0_capPos : capPos G0 = 4 :=
  le_antisymm (iSup_le fun κ => iSup_le fun hκ => iSup_le fun x0 => G0_le_four κ hκ x0)
    (le_iSup_of_le κ0 (le_iSup_of_le κ0_pos (le_iSup_of_le base G0_four)))

/-! ### The answer -/

/-- The counterexample in one statement. -/
theorem counterexample :
    Module.finrank ℝ (stoichSpace G0) = 1 ∧ capPos G0 = 4 ∧
      (∀ lam, IsScalars G0 lam → Ad G0 lam = 3) :=
  ⟨G0_dim, G0_capPos, G0_Ad⟩

/-- The answer to the question of Section 7 is negative. -/
theorem question_is_false :
    ¬ ∀ (s m : ℕ) (G : Network s m) (lam : Fin m → ℝ) (N : ℕ),
      Module.finrank ℝ (stoichSpace G) = 1 → IsScalars G lam → capPos G < ⊤ →
      (N : ℕ∞) ≤ capPos G → N ≤ Ad G lam := by
  intro H
  have := H 3 3 G0 lam0 4 G0_dim lam0_scalars (by rw [G0_capPos]; exact WithTop.coe_lt_top 4)
    (by rw [G0_capPos]; rfl)
  rw [G0_Ad lam0 lam0_scalars] at this
  omega

/-- All hypotheses of the refuted implication hold together for `G0` at `N = 4`,
while `Ad(G0) = 3`. -/
theorem witness_at_four :
    Module.finrank ℝ (stoichSpace G0) = 1 ∧ IsScalars G0 lam0 ∧ capPos G0 < ⊤ ∧
      ((4 : ℕ) : ℕ∞) ≤ capPos G0 ∧ Ad G0 lam0 = 3 :=
  ⟨G0_dim, lam0_scalars, by rw [G0_capPos]; exact WithTop.coe_lt_top 4,
    by rw [G0_capPos]; rfl, G0_Ad lam0 lam0_scalars⟩

/-- A network with one reaction has no positive steady state. -/
theorem one_reaction (G : Network s 1) : capPos G = 0 := by
  refine le_antisymm (iSup_le fun κ => iSup_le fun hκ => iSup_le fun x0 => ?_) zero_le
  have : posSteady G κ x0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, _, h⟩
    apply G.ne 0
    funext k
    have hk := congrFun h k
    simp only [rhs, Fin.sum_univ_one, Pi.zero_apply] at hk
    have hM : κ 0 * ∏ l, x l ^ G.α 0 l ≠ 0 :=
      (mul_pos (hκ 0) (prod_pos fun l _ => pow_pos (hx l) _)).ne'
    have := (mul_eq_zero.mp hk).resolve_right hM
    simp only [stoich, sub_eq_zero] at this
    exact_mod_cast this.symm
  simp [this]

end AppliedTheorems.BiArrowSteadyStates
