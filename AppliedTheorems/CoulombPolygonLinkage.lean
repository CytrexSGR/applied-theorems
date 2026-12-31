import Mathlib

/-!
# Coulomb charged polygonal linkages: at most one convex equilibrium, for every n

## Source
G. Khimshiashvili, G. Panina, D. Siersma, V. Zolotov, "Point charges and polygonal linkages",
arXiv:1503.04463 (version 2). Journal version: J. Dyn. Control Syst. 23 (2017), 1-17,
doi:10.1007/s10883-015-9286-3. In the concluding remarks of the arXiv version the authors state as
an expectation for any number of edges: "(1) the Coulomb potential has a unique critical point
(which is the global minimum) in the domain of convex configurations". The paper proves this for
pentagons (Theorem 2).

This file proves the half "at most one, and it is the global minimum" for every `n ≥ 4`. It does
not prove that such a point exists. Mathematically the result is a short corollary of a theorem of
R. Connelly (1982); that theorem is proved inside the file.

## The model
Vertices are `p : ZMod n → ℂ` with `n ≥ 4`; the edge `i` joins `p i` and `p (i+1)`. Positive
charges `q i` sit at the vertices. The potential `E q p` is the sum of `q i * q j / ‖p i - p j‖`
over all unordered pairs of non-neighbouring vertices.
`StrictlyConvex p` says that all other vertices lie strictly on the same side of every edge, the
side being the left for all edges or the right for all edges. `WeaklyConvex p` is the same with
vertices on the edge lines allowed, so it includes flat angles. `NotCollinear p` says that for
every edge some vertex lies off the line of that edge.
`Critical q p` says that the derivative of `E` vanishes in every direction that preserves all
edge lengths to first order. `constraints_full_rank_of_strictlyConvex` shows that the edge
constraints have full rank at a strictly convex polygon, so there this is the usual notion of a
critical point on the configuration space. `E` is invariant under isometries, so passing to the
quotient by isometries changes nothing.

## What is proved
All statements are for `n ≥ 4` and positive charges.
* `coulomb_minimum`: if `p` is a strictly convex critical configuration, then every closed
  polygon `Q` with the same edge lengths, in any finite dimensional Euclidean space, and without
  collisions of non-neighbouring vertices, has potential at least that of `p`, with equality
  exactly when `Q` is congruent to `p`. (At a collision the true potential is infinite; Lean
  would give the quotient the value 0, hence the hypothesis.)
* `coulomb_unique`: two strictly convex critical configurations with equal edge lengths are
  congruent.
* `flat_not_critical`: take a counterclockwise weakly convex polygon with distinct
  non-neighbouring vertices, and a vertex `i` whose two edges lie on one line (a flat vertex),
  such that some non-neighbour of `i` lies off that line. Then the polygon is not critical.
* `strictlyConvex_of_critical`: a weakly convex critical configuration with non-zero edges,
  distinct non-neighbouring vertices and `NotCollinear` is strictly convex.
* `coulomb_unique_weak`: two such weakly convex critical configurations with equal edge lengths
  are congruent.
* `connelly`: the stress form of a strictly convex, counterclockwise polygon with a symmetric
  equilibrium stress that is positive on the edges and negative on all diagonals is nonnegative.
* `constraints_full_rank_of_strictlyConvex`: the linearised edge constraints are surjective at a
  strictly convex polygon.
* `hypotheses_can_be_met`: the regular `n`-gon with unit charges is strictly convex, critical and
  free of collisions, so the hypotheses are not empty.

## What is not proved
* Existence of a convex critical configuration for given edge lengths and charges. The word "has"
  in the expectation is covered only as "has at most one". When the longest edge is shorter than
  the sum of the others and no signed sum of the lengths vanishes, existence appears to follow on
  paper from a chord stretching theorem of G. T. Sallee (Geom. Dedicata 2, 1973, 311-315) and a
  short flat vertex argument. This is not formalised here, and the original of Sallee's paper was
  not checked.
* Collinear configurations are excluded. When the edge lengths allow one (for example 2, 1, 2, 1),
  it is a singular point of the configuration space and can satisfy `Critical` to first order
  (a hand argument, not formalised).
* The regular value theorem step that identifies `Critical` with criticality on the configuration
  manifold is standard and not formalised.
* Parts (2) and (3) of the expectation in the source (stabilising charges).

## Proof idea
Lagrange multipliers give an equilibrium stress: `-q i q j / d^3` on each diagonal (a strut)
and a multiplier on each edge, which strict convexity forces to be positive (a cable). By
`connelly` the stress energy is nonnegative on every `Q`, and zero on `p`. Hence
`∑ q i q j (D^2 - d^2) / d^3 ≤ 0` over the diagonals, where `D` is the length in `Q` and `d` in
`p`. Convexity of `x ↦ x^(-1/2)` finishes the proof.

For `connelly`: (1) an "ear" lemma shows that every height function on the vertices has three
consecutive vertices spanning a supporting plane, and then the equilibrium condition shows that
the kernel of the stress matrix consists of the affine functions only. (2) Therefore positivity
cannot be lost along a continuous family of such stresses. (3) Every convex polygon carries an
explicit stress of this kind, built from the areas of the triangles. (4) Writing the polygon in
suitable projective coordinates, it can be deformed through convex polygons into the regular
one. (5) For the regular polygon positivity is the discrete Wirtinger inequality, proved by
Fourier analysis on `ZMod n`.

At a flat vertex the two edges pull along one line, while the repulsion from the other vertices
has a non-zero component across it, so moving that vertex sideways changes `E` to first order.

## Known before
* The positivity statement `connelly` is part of Theorem 5 of R. Connelly, "Rigidity and energy",
  Invent. Math. 66 (1982); Corollary 1 there gives rigidity of such frameworks in every dimension.
  Together with the tangent line inequality for `x ↦ x^(-1/2)` this gives `coulomb_minimum` and
  `coulomb_unique` in a few lines. No novelty is claimed for the method.
* Quadrilaterals, and partial results for equilateral pentagons, are in arXiv:1304.6214.
  Pentagons are Theorem 2 of the source.
* A limited literature search found no published statement for `n ≥ 6`; among the works it looked
  at were four that cite the source (arXiv:1909.01308, 1909.04055, 2302.12955, 2501.03587). The
  full text of the journal version of the source was not available, and the search was not
  exhaustive, so the observation may well be known.
-/

namespace AppliedTheorems.CoulombPolygonLinkage
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n]

def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

def Diag (i j : ZMod n) : Prop := j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1

instance (i j : ZMod n) : Decidable (Diag i j) := by unfold Diag; infer_instance

def Convex' (p : ZMod n → ℂ) : Prop :=
  ∀ i j, j ≠ i → j ≠ i + 1 → 0 < cr (p (i+1) - p i) (p j - p i)

noncomputable def E (q : ZMod n → ℝ) (p : ZMod n → ℂ) : ℝ :=
  (∑ i, ∑ j, if Diag i j then q i * q j / ‖p i - p j‖ else 0) / 2

def Critical (q : ZMod n → ℝ) (p : ZMod n → ℂ) : Prop :=
  ∀ v : ZMod n → ℂ, (∀ i, ⟪p (i+1) - p i, v (i+1) - v i⟫ = 0) →
    HasDerivAt (fun t : ℝ => E q (fun k => p k + t • v k)) 0 0

lemma one_ne (hn : 4 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero

lemma natCast_ne (k : ℕ) (hk : 0 < k) (h : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hk hd) (by omega)

lemma two_ne (hn : 4 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := natCast_ne (n := n) 2 (by norm_num) (by omega)
  simpa using this

lemma three_ne (hn : 4 ≤ n) : (3 : ZMod n) ≠ 0 := by
  have := natCast_ne (n := n) 3 (by norm_num) (by omega)
  simpa using this

/-- Every vertex has a non-neighbour. -/
lemma exists_diag (hn : 4 ≤ n) (i : ZMod n) : Diag i (i+2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact two_ne hn (by linear_combination h)
  · intro h; exact one_ne hn (by linear_combination h)
  · intro h; exact three_ne hn (by linear_combination -h)

lemma ne_succ (hn : 4 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h; exact one_ne hn (by linear_combination h)

lemma turn_pos (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n) :
    0 < cr (p (i+1) - p i) (p (i-1) - p i) := by
  apply hp
  · intro h; exact one_ne hn (by linear_combination -h)
  · intro h; exact two_ne hn (by linear_combination -h)

lemma inj (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) {i j : ZMod n} (h : j ≠ i) :
    p j ≠ p i := by
  intro he
  by_cases h1 : j = i + 1
  · have := turn_pos hn hp i
    rw [← h1, he] at this
    simp [cr] at this
  · have := hp i j h h1
    rw [he] at this
    simp [cr] at this

/-- Signs of the two cone coordinates of a non-neighbour, seen from vertex `i`. -/
lemma cone_pos (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) {i j : ZMod n} (h : Diag i j) :
    0 < cr (p (i+1) - p i) (p j - p i) ∧ 0 < cr (p j - p i) (p (i-1) - p i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hp i j h1 h2, ?_⟩
  have := hp (i-1) j (fun e => h3 (by rw [e]; ring)) (by rw [sub_add_cancel]; exact h1)
  rw [sub_add_cancel] at this
  have e : cr (p j - p i) (p (i-1) - p i) = cr (p i - p (i-1)) (p j - p (i-1)) := by
    simp [cr]; ring
  rw [e]; exact this

/-- If `∑ c j (p j - p i) + a (p (i+1) - p i) + b (p (i-1) - p i) = 0` with `c > 0` on the
non-neighbours and `c = 0` elsewhere, then both edge coefficients are negative. -/
lemma edge_neg (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n)
    (c : ZMod n → ℝ) (hc : ∀ j, Diag i j → 0 < c j) (hc0 : ∀ j, ¬ Diag i j → c j = 0)
    (a b : ℝ) (h : (∑ j, c j • (p j - p i)) + a • (p (i+1) - p i) + b • (p (i-1) - p i) = 0) :
    a < 0 ∧ b < 0 := by
  set u := p (i+1) - p i with hu
  set w := p (i-1) - p i with hw
  have hT : 0 < cr u w := turn_pos hn hp i
  have key : ∀ f : ℂ →ₗ[ℝ] ℝ, (∑ j, c j * f (p j - p i)) + a * f u + b * f w = 0 := by
    intro f
    have := congrArg f h
    simpa only [map_add, map_sum, map_smul, smul_eq_mul, map_zero] using this
  have pos : ∀ g : ZMod n → ℝ, (∀ j, Diag i j → 0 < g j) → 0 < ∑ j, c j * g j := by
    intro g hg
    apply sum_pos'
    · intro j _
      by_cases hd : Diag i j
      · exact (mul_pos (hc j hd) (hg j hd)).le
      · simp [hc0 j hd]
    · exact ⟨i+2, mem_univ _, mul_pos (hc _ (exists_diag hn i)) (hg _ (exists_diag hn i))⟩
  let f1 : ℂ →ₗ[ℝ] ℝ := w.im • Complex.reLm - w.re • Complex.imLm
  let f2 : ℂ →ₗ[ℝ] ℝ := u.re • Complex.imLm - u.im • Complex.reLm
  have h1 : ∀ z, f1 z = cr z w := fun z => by simp [f1, cr]; ring
  have h2 : ∀ z, f2 z = cr u z := fun z => by simp [f2, cr]
  have k1 := key f1
  have k2 := key f2
  simp only [h1] at k1
  simp only [h2] at k2
  have z1 : cr w w = 0 := by simp [cr]; ring
  have z2 : cr u u = 0 := by simp [cr]; ring
  rw [z1] at k1; rw [z2] at k2
  have s1 := pos (fun j => cr (p j - p i) w) (fun j hj => (cone_pos hn hp hj).2)
  have s2 := pos (fun j => cr u (p j - p i)) (fun j hj => (cone_pos hn hp hj).1)
  constructor
  · by_contra hh
    have := mul_nonneg (not_lt.mp hh) hT.le
    linarith
  · by_contra hh
    have := mul_nonneg (not_lt.mp hh) hT.le
    linarith

lemma hasDeriv_inv_norm (a b : ℂ) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖a + t • b‖⁻¹) (-⟪a, b⟫ / ‖a‖^3) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  have h2 := h1.norm_sq
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have h3 := (h2.sqrt (by simpa using hn)).inv (by simpa using hn)
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h3
  convert h3 using 1
  field_simp

noncomputable def co (q : ZMod n → ℝ) (p : ZMod n → ℂ) (i j : ZMod n) : ℝ :=
  if Diag i j then q i * q j / ‖p i - p j‖^3 else 0

lemma Diag_comm (i j : ZMod n) : Diag i j ↔ Diag j i := by
  unfold Diag; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a.symm, c, b⟩

lemma co_comm (q : ZMod n → ℝ) (p : ZMod n → ℂ) (i j : ZMod n) : co q p i j = co q p j i := by
  unfold co
  simp only [Diag_comm i j, norm_sub_rev (p i), mul_comm (q i)]

lemma deriv_E (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (q : ZMod n → ℝ) (v : ZMod n → ℂ) :
    HasDerivAt (fun t : ℝ => E q (fun k => p k + t • v k))
      ((∑ i, ∑ j, -(co q p i j * ⟪p i - p j, v i - v j⟫)) / 2) 0 := by
  unfold E
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : Diag i j
  · simp only [ite_eq_left h, co]
    have ha : p i - p j ≠ 0 := sub_ne_zero.mpr (inj hn hp h.1.symm)
    have := (hasDeriv_inv_norm _ (v i - v j) ha).const_mul (q i * q j)
    have e : (fun t : ℝ => q i * q j / ‖(p i + t • v i) - (p j + t • v j)‖)
        = fun t => q i * q j * ‖(p i - p j) + t • (v i - v j)‖⁻¹ := by
      funext t
      rw [div_eq_mul_inv, smul_sub]; congr 3; abel
    rw [e]
    convert this using 1
    ring
  · simp only [ite_eq_right h, co, zero_mul, neg_zero]
    exact hasDerivAt_const _ _

/-- The linearised edge constraints. -/
noncomputable def A (p : ZMod n → ℂ) : (ZMod n → ℂ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun v i := ⟪p (i+1) - p i, v (i+1) - v i⟫
  map_add' v w := by
    funext i; simp only [Pi.add_apply, add_sub_add_comm, inner_add_right]
  map_smul' r v := by
    funext i; simp only [Pi.smul_apply, ← smul_sub, inner_smul_right, RingHom.id_apply, smul_eq_mul]

noncomputable def L (q : ZMod n → ℝ) (p : ZMod n → ℂ) : (ZMod n → ℂ) →ₗ[ℝ] ℝ where
  toFun v := (∑ i, ∑ j, -(co q p i j * ⟪p i - p j, v i - v j⟫)) / 2
  map_add' v w := by
    rw [← add_div, ← sum_add_distrib]; congr 1; apply sum_congr rfl; intro i _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
    simp only [Pi.add_apply, add_sub_add_comm, inner_add_right]; ring
  map_smul' r v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← mul_div_assoc, mul_sum]; congr 1; apply sum_congr rfl; intro i _
    rw [mul_sum]; apply sum_congr rfl; intro j _
    simp only [Pi.smul_apply, ← smul_sub, inner_smul_right]; ring

lemma L_single (q : ZMod n → ℝ) (p : ZMod n → ℂ) (k : ZMod n) (x : ℂ) :
    L q p (Pi.single k x) = ⟪∑ j, co q p k j • (p j - p k), x⟫ := by
  have e : ∀ i j : ZMod n, -(co q p i j * ⟪p i - p j, (Pi.single k x : ZMod n → ℂ) i - (Pi.single k x : ZMod n → ℂ) j⟫)
      = (if i = k then co q p k j * ⟪p j - p k, x⟫ else 0)
        + (if j = k then co q p k i * ⟪p i - p k, x⟫ else 0) := by
    intro i j
    simp only [Pi.single_apply]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j; simp
    · subst i
      simp only [hj, ite_true, ite_false, sub_zero, add_zero]
      rw [← neg_sub (p j), inner_neg_left]; ring
    · subst j
      simp only [hi, ite_true, ite_false, zero_sub, zero_add, inner_neg_right, co_comm q p i k]; ring
    · simp [hi, hj]
  change (∑ i, ∑ j, -(co q p i j * ⟪p i - p j, _⟫)) / 2 = _
  simp only [e, sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [sum_inner]
  simp only [real_inner_smul_left]
  ring

lemma A_single (p : ZMod n → ℂ) (lam : ZMod n → ℝ) (k : ZMod n) (x : ℂ) :
    ∑ i, lam i * A p (Pi.single k x) i
      = ⟪lam (k-1) • (p k - p (k-1)) - lam k • (p (k+1) - p k), x⟫ := by
  have e : ∀ i, lam i * A p (Pi.single k x) i
      = (if i = k - 1 then lam (k-1) * ⟪p k - p (k-1), x⟫ else 0)
        - (if i = k then lam k * ⟪p (k+1) - p k, x⟫ else 0) := by
    intro i
    change lam i * ⟪p (i+1) - p i, (Pi.single k x : ZMod n → ℂ) (i+1) - (Pi.single k x : ZMod n → ℂ) i⟫ = _
    simp only [Pi.single_apply, inner_sub_right, mul_sub, ← eq_sub_iff_add_eq]
    congr 1
    · split_ifs with h
      · subst h; rw [sub_add_cancel]
      · simp
    · split_ifs with h
      · subst h; rfl
      · simp
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  simp only [inner_sub_left, real_inner_smul_left]

/-- At a strictly convex polygon the edge constraints have full rank. Hence the configuration
space is a smooth manifold there and its tangent space is the kernel of `A p`, so `Critical`
is the usual notion of a critical point of `E` on the configuration space. -/
lemma constraints_full_rank (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) :
    LinearMap.range (A p) = ⊤ := by
  have key : (LinearMap.range (A p)).dualAnnihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    set lam : ZMod n → ℝ := fun i => φ (Pi.single i 1) with hlam
    have hφs : ∀ w : ZMod n → ℝ, φ w = ∑ i, lam i * w i := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]; apply sum_congr rfl; intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    have eq : ∀ k, lam (k-1) • (p k - p (k-1)) = lam k • (p (k+1) - p k) := by
      intro k
      rw [← sub_eq_zero]
      apply ext_inner_right ℝ
      intro x
      rw [← A_single, ← hφs, inner_zero_left]
      exact hφ _ (LinearMap.mem_range_self _ _)
    have l0 : ∀ k, lam k = 0 := by
      intro k
      have h := eq k
      have T := turn_pos hn hp k
      have : lam k * cr (p (k+1) - p k) (p (k-1) - p k) = 0 := by
        have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.im h
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re,
          Complex.sub_im] at h1 h2
        unfold cr
        simp only [Complex.sub_re, Complex.sub_im]
        linear_combination ((p k).im - (p (k-1)).im) * h1 - ((p k).re - (p (k-1)).re) * h2
      exact (mul_eq_zero.mp this).resolve_right T.ne'
    apply LinearMap.ext
    intro w
    simp [hφs, l0]
  have := congrArg Submodule.dualCoannihilator key
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.dualCoannihilator_bot] at this

/-- Lagrange multipliers and their sign: an equilibrium stress with cables on the edges. -/
lemma stress (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (q : ZMod n → ℝ)
    (hq : ∀ i, 0 < q i) (hc : Critical q p) :
    ∃ t : ZMod n → ℝ, (∀ i, 0 < t i) ∧ ∀ k, (∑ j, co q p k j • (p j - p k))
      = t k • (p (k+1) - p k) + t (k-1) • (p (k-1) - p k) := by
  have hker : L q p ∈ (LinearMap.ker (A p)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    have h0 : ∀ i, ⟪p (i+1) - p i, v (i+1) - v i⟫ = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hv) i
    exact (deriv_E hn hp q v).unique (hc v h0)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨φ, hφ⟩ := hker
  set lam : ZMod n → ℝ := fun i => φ (Pi.single i 1) with hlam
  have hφs : ∀ w : ZMod n → ℝ, φ w = ∑ i, lam i * w i := by
    intro w
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]; apply sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have eq : ∀ k, (∑ j, co q p k j • (p j - p k))
      = lam (k-1) • (p k - p (k-1)) - lam k • (p (k+1) - p k) := by
    intro k
    apply ext_inner_right ℝ
    intro x
    rw [← L_single, ← A_single, ← hφs, ← hφ, LinearMap.dualMap_apply]
  have neg : ∀ k, lam k < 0 ∧ lam (k-1) < 0 := by
    intro k
    apply edge_neg hn hp k (co q p k)
    · intro j hj
      rw [co, ite_eq_left hj]
      have : p k - p j ≠ 0 := sub_ne_zero.mpr (inj hn hp hj.1.symm)
      have := norm_pos_iff.mpr this
      have := hq k; have := hq j
      positivity
    · intro j hj; rw [co, ite_eq_right hj]
    · rw [eq k]; module
  refine ⟨fun i => -lam i, fun i => neg_pos.mpr (neg i).1, fun k => ?_⟩
  rw [eq k]; module


/-! ### All ordered triples of vertices are positively oriented -/

lemma triple (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (a : ZMod n) (j k : ℕ)
    (hj : 0 < j) (hjk : j < k) (hk : k < n) :
    0 < cr (p (a+j) - p a) (p (a+k) - p a) := by
  have ne0 : ∀ m : ℕ, 0 < m → m < n → a + (m : ZMod n) ≠ a := by
    intro m h1 h2 h
    exact natCast_ne m h1 h2 (by linear_combination h)
  set d := p (a+1) - p (a-1) with hd
  have H : ∀ v, v ≠ a → 0 < cr d (p v - p a) := by
    intro v hv
    have e : cr d (p v - p a)
        = cr (p (a+1) - p a) (p v - p a) + cr (p v - p a) (p (a-1) - p a) := by
      simp [hd, cr]; ring
    rw [e]
    have T := turn_pos hn hp a
    by_cases h1 : v = a+1
    · subst h1
      have z : cr (p (a+1) - p a) (p (a+1) - p a) = 0 := by simp [cr]; ring
      rw [z, zero_add]; exact T
    by_cases h2 : v = a-1
    · subst h2
      have z : cr (p (a-1) - p a) (p (a-1) - p a) = 0 := by simp [cr]; ring
      rw [z, add_zero]; exact T
    have hD : Diag a v := ⟨hv, h1, fun h => h2 (by rw [h]; ring)⟩
    have := cone_pos hn hp hD
    exact add_pos this.1 this.2
  have step : ∀ m : ℕ, 0 < m → m + 1 < n →
      0 < cr (p (a+m) - p a) (p (a+(m+1 : ℕ)) - p a) := by
    intro m h1 h2
    have c := hp (a+m) a (ne0 m h1 (by omega)).symm (by
      intro h
      exact ne0 (m+1) (by omega) h2 (by push_cast; linear_combination -h))
    have e : cr (p (a+m) - p a) (p (a+(m+1 : ℕ)) - p a)
        = cr (p (a+m+1) - p (a+m)) (p a - p (a+m)) := by
      push_cast; rw [← add_assoc]; simp [cr]; ring
    rw [e]; exact c
  have main : ∀ k, j+1 ≤ k → k < n → 0 < cr (p (a+j) - p a) (p (a+k) - p a) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro h; exact step j hj h
    | succ m hm ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := step m (by omega) h
      have Ha := H (a+j) (ne0 j hj (by omega))
      have Hb := H (a+m) (ne0 m (by omega) (by omega))
      have Hc := H (a+(m+1 : ℕ)) (ne0 (m+1) (by omega) h)
      have pl : ∀ d x y z : ℂ, cr d y * cr x z = cr d x * cr y z + cr d z * cr x y := by
        intros; simp [cr]; ring
      refine pos_of_mul_pos_right ?_ Hb.le
      rw [pl]
      exact add_pos (mul_pos Ha h2) (mul_pos Hc h1)
  exact main k (by omega) hk

/-! ### The kernel of a proper stress consists of the affine functions -/

structure Proper (p : ZMod n → ℂ) (w : ZMod n → ZMod n → ℝ) : Prop where
  symm : ∀ i j, w i j = w j i
  edge : ∀ i, 0 < w i (i+1)
  diag : ∀ i j, Diag i j → w i j < 0
  equil : ∀ i, ∑ j, w i j • (p j - p i) = 0

/-- A lifted convex polygon has three consecutive vertices spanning a supporting plane. -/
lemma ear (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (x : ZMod n → ℝ) :
    ∀ (len : ℕ) (a : ZMod n) (α : ℝ) (f : ℂ →ₗ[ℝ] ℝ), 2 ≤ len → len < n →
      x a = α + f (p a) → x (a+len) = α + f (p (a+len)) →
      ((∀ v, x v ≤ α + f (p v)) ∨ len = n - 1) →
      ∃ (i : ZMod n) (β : ℝ) (g : ℂ →ₗ[ℝ] ℝ), (∀ v, x v ≤ β + g (p v)) ∧
        x i = β + g (p i) ∧ x (i+1) = β + g (p (i+1)) ∧ x (i+2) = β + g (p (i+2)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro a α f h2 hlt ha hb hall
    set e := p (a+len) - p a with he
    let G : ℂ →ₗ[ℝ] ℝ := e.re • Complex.imLm - e.im • Complex.reLm
    have hG : ∀ z, G z = cr e z := fun z => by simp [G, cr]
    set g : ZMod n → ℝ := fun v => cr e (p v - p a) with hg
    have gin : ∀ m : ℕ, 0 < m → m < len → g (a+m) < 0 := by
      intro m h0 h1
      have := triple hn hp a m len h0 h1 hlt
      have s : cr e (p (a+m) - p a) = - cr (p (a+m) - p a) e := by simp [cr]; ring
      simp only [hg, s]; rw [he]; linarith
    obtain ⟨m, hm, hmin⟩ := (Finset.Ioo 0 len).exists_min_image
      (fun m : ℕ => (α + f (p (a+m)) - x (a+m)) / (-g (a+m)))
      ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
    rw [Finset.mem_Ioo] at hm
    set s := (α + f (p (a+m)) - x (a+m)) / (-g (a+m)) with hs
    set α' := α - s * G (p a) with hα'
    set f' := f + s • G with hf'
    have val : ∀ v, α' + f' (p v) = α + f (p v) + s * g v := by
      intro v
      simp only [hα', hf', hg, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← hG,
        map_sub]
      ring
    have ga : g a = 0 := by simp [hg, cr]
    have gb : g (a+len) = 0 := by simp only [hg, ← he]; simp [cr]; ring
    have gm := gin m hm.1 hm.2
    have all' : ∀ v, x v ≤ α' + f' (p v) := by
      intro v
      rw [val]
      obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < n ∧ v = a + k :=
        ⟨(v - a).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
      by_cases hk0 : k = 0
      · subst hk0; simp only [Nat.cast_zero, add_zero, ga, mul_zero]; exact ha.le
      by_cases hkl : k < len
      · have h1 := hmin k (Finset.mem_Ioo.mpr ⟨by omega, hkl⟩)
        have gk := gin k (by omega) hkl
        rw [le_div_iff₀ (by linarith)] at h1
        linarith
      by_cases hke : k = len
      · subst hke; rw [gb, mul_zero, add_zero]; exact hb.le
      have hfull : ∀ v, x v ≤ α + f (p v) := hall.resolve_right (by omega)
      have s0 : 0 ≤ s := div_nonneg (by linarith [hfull (a+m)]) (by linarith)
      have gk : 0 < g (a+k) := by
        have := triple hn hp a len k (by omega) (by omega) hk
        simpa only [hg, he] using this
      have := mul_nonneg s0 gk.le
      linarith [hfull (a+k)]
    have am : x (a+m) = α' + f' (p (a+m)) := by
      have : s * g (a+m) = -(α + f (p (a+m)) - x (a+m)) := by
        rw [hs]; field_simp [gm.ne]
      rw [val, this]; ring
    have aa : x a = α' + f' (p a) := by rw [val, ga, mul_zero, add_zero]; exact ha
    have ab : x (a+len) = α' + f' (p (a+len)) := by rw [val, gb, mul_zero, add_zero]; exact hb
    by_cases c1 : 2 ≤ m
    · exact ih m hm.2 a α' f' c1 (by omega) aa am (Or.inl all')
    by_cases c2 : 2 ≤ len - m
    · have e1 : a + (m : ZMod n) + ((len - m : ℕ) : ZMod n) = a + len := by
        rw [Nat.cast_sub hm.2.le]; ring
      exact ih (len - m) (by omega) (a+m) α' f' c2 (by omega) am (by rw [e1]; exact ab)
        (Or.inl all')
    have m1 : m = 1 := by omega
    have l2 : len = 2 := by omega
    refine ⟨a, α', f', all', aa, ?_, ?_⟩
    · simpa [m1] using am
    · simpa [l2] using ab

lemma kernel_affine (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) {w} (hw : Proper p w)
    (x : ZMod n → ℝ) (hx : ∀ i, ∑ j, w i j * (x j - x i) = 0) :
    ∃ (β : ℝ) (g : ℂ →ₗ[ℝ] ℝ), ∀ v, x v = β + g (p v) := by
  have h10 : p 0 - p 1 ≠ 0 :=
    sub_ne_zero.mpr (inj hn hp (fun h => one_ne hn h.symm))
  let f : ℂ →ₗ[ℝ] ℝ := ((x 0 - x 1) / ‖p 0 - p 1‖^2) • (innerₛₗ ℝ (p 0 - p 1))
  have f0 : f (p 0) - f (p 1) = x 0 - x 1 := by
    rw [← map_sub]
    simp only [f, LinearMap.smul_apply, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul]
    have : ‖p 0 - p 1‖ ≠ 0 := norm_ne_zero_iff.mpr h10
    field_simp
  have last : (1 : ZMod n) + ((n-1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  obtain ⟨i, β, g, hall, h0, h1, h2⟩ := ear hn hp x (n-1) 1 (x 1 - f (p 1)) f (by omega)
    (by omega) (by ring) (by rw [last]; linarith) (Or.inr rfl)
  refine ⟨β, g, fun v => ?_⟩
  set d : ZMod n → ℝ := fun v => β + g (p v) - x v with hd
  have d0 : ∀ v, 0 ≤ d v := fun v => by simp only [hd]; linarith [hall v]
  have z0 : d i = 0 := by simp only [hd]; linarith
  have z1 : d (i+1) = 0 := by simp only [hd]; linarith
  have z2 : d (i+2) = 0 := by simp only [hd]; linarith
  have sum0 : ∑ j, w (i+1) j * d j = 0 := by
    have e : ∀ j, w (i+1) j * d j
        = g (w (i+1) j • (p j - p (i+1))) - w (i+1) j * (x j - x (i+1)) := by
      intro j
      have : d j = d j - d (i+1) := by rw [z1, sub_zero]
      rw [this, map_smul, map_sub, smul_eq_mul]; simp only [hd]; ring
    simp only [e, sum_sub_distrib, ← map_sum, hw.equil, map_zero, hx, sub_zero]
  have term : ∀ j, w (i+1) j * d j ≤ 0 ∧ (Diag (i+1) j ∨ d j = 0) := by
    intro j
    by_cases hD : Diag (i+1) j
    · exact ⟨mul_nonpos_of_nonpos_of_nonneg (hw.diag _ _ hD).le (d0 j), Or.inl hD⟩
    have : d j = 0 := by
      unfold Diag at hD
      by_cases a1 : j = i+1
      · rw [a1]; exact z1
      by_cases a2 : j = i+1+1
      · rw [a2, add_assoc, one_add_one_eq_two]; exact z2
      have a3 : i+1 = j+1 := by
        by_contra a3; exact hD ⟨a1, a2, a3⟩
      rw [← add_right_cancel a3]; exact z0
    exact ⟨by rw [this, mul_zero], Or.inr this⟩
  have each := (sum_eq_zero_iff_of_nonpos (fun j _ => (term j).1)).mp sum0 v (mem_univ _)
  have : d v = 0 := by
    rcases (term v).2 with hD | h
    · exact (mul_eq_zero.mp each).resolve_left (hw.diag _ _ hD).ne
    · exact h
  simp only [hd] at this; linarith


/-! ### Positivity is carried along continuous families of proper stresses -/

noncomputable def W (w : ZMod n → ZMod n → ℝ) (x : ZMod n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (x i - x j)^2

noncomputable def lap (w : ZMod n → ZMod n → ℝ) (x : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  ∑ j, w i j * (x i - x j)

lemma sum_lap (w : ZMod n → ZMod n → ℝ) (hw : ∀ i j, w i j = w j i) (x y : ZMod n → ℝ) :
    ∑ i, ∑ j, w i j * (x i - x j) * (y i - y j) = 2 * ∑ i, y i * lap w x i := by
  have h1 : ∑ i, ∑ j, w i j * (x i - x j) * (y i - y j)
      = (∑ i, ∑ j, w i j * (x i - x j) * y i) - ∑ i, ∑ j, w i j * (x i - x j) * y j := by
    simp only [mul_sub _ (y _), sum_sub_distrib]
  have h2 : ∑ i, ∑ j, w i j * (x i - x j) * y j = - ∑ i, ∑ j, w i j * (x i - x j) * y i := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hw j i]; ring
  have h3 : ∑ i, ∑ j, w i j * (x i - x j) * y i = ∑ i, y i * lap w x i := by
    refine sum_congr rfl fun i _ => ?_
    rw [lap, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]; ring

lemma W_eq (w : ZMod n → ZMod n → ℝ) (hw : ∀ i j, w i j = w j i) (x : ZMod n → ℝ) :
    W w x = 2 * ∑ i, x i * lap w x i := by
  rw [← sum_lap w hw x x, W]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def basis3 (p : ZMod n → ℂ) (k : Fin 3) (i : ZMod n) : ℝ :=
  ![1, (p i).re, (p i).im] k

noncomputable def T (p : ZMod n → ℂ) (w : ZMod n → ZMod n → ℝ) (ε : ℝ) (x : ZMod n → ℝ)
    (i : ZMod n) : ℝ :=
  lap w x i + ε * ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j

noncomputable def form (p : ZMod n → ℂ) (w : ZMod n → ZMod n → ℝ) (ε : ℝ) (x : ZMod n → ℝ) : ℝ :=
  ∑ i, x i * T p w ε x i

lemma pair_pen (p : ZMod n → ℂ) (x y : ZMod n → ℝ) :
    ∑ i, y i * ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j
      = ∑ k, (∑ i, basis3 p k i * y i) * ∑ j, basis3 p k j * x j := by
  simp only [mul_sum (s := (univ : Finset (Fin 3)))]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma form_eq (p : ZMod n → ℂ) (w) (hw : ∀ i j, w i j = w j i) (ε : ℝ) (x : ZMod n → ℝ) :
    form p w ε x = W w x / 2 + ε * ∑ k, (∑ j, basis3 p k j * x j)^2 := by
  unfold form T
  simp only [mul_add, sum_add_distrib]
  rw [W_eq w hw]
  have : ∑ i, x i * (ε * ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j)
      = ε * ∑ i, x i * ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this, pair_pen]
  simp only [sq]; ring

lemma T_ker (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) {w} (hw : Proper p w)
    {ε : ℝ} (hε : 0 < ε) (x : ZMod n → ℝ) (hx : ∀ i, T p w ε x i = 0) : x = 0 := by
  set c : Fin 3 → ℝ := fun k => ∑ j, basis3 p k j * x j with hc
  set a : ZMod n → ℝ := fun i => ∑ k, c k * basis3 p k i with ha
  have lapa : ∀ i, lap w a i = 0 := by
    intro i
    have e : ∀ j, w i j * (a i - a j)
        = -((c 1 • Complex.reLm + c 2 • Complex.imLm : ℂ →ₗ[ℝ] ℝ) (w i j • (p j - p i))) := by
      intro j
      simp [ha, Fin.sum_univ_three, basis3]; ring
    simp only [lap, e, sum_neg_distrib, ← map_sum, hw.equil, map_zero, neg_zero]
  have pairT : ∑ i, a i * T p w ε x i = 0 := by simp [hx]
  have pairlap : ∑ i, a i * lap w x i = 0 := by
    have h1 := sum_lap w hw.symm x a
    have h2 := sum_lap w hw.symm a x
    have h3 : ∑ i, ∑ j, w i j * (x i - x j) * (a i - a j)
        = ∑ i, ∑ j, w i j * (a i - a j) * (x i - x j) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [lapa, mul_zero, sum_const_zero] at h2
    linarith
  have gram : ∑ k, (∑ i, basis3 p k i * a i) * c k = 0 := by
    have : ∑ i, a i * T p w ε x i = (∑ i, a i * lap w x i)
        + ε * ∑ i, a i * ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [T]; ring
    rw [pairT, pairlap, pair_pen, zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hε.ne'
  have a2 : ∑ i, a i * a i = 0 := by
    rw [← gram]
    have : ∑ i, a i * a i = ∑ i, ∑ k, a i * (c k * basis3 p k i) :=
      sum_congr rfl fun i _ => by rw [← mul_sum]
    rw [this, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have a0 : ∀ i, a i = 0 := fun i => by
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp a2 i (mem_univ _)
    exact mul_self_eq_zero.mp this
  have c0 : ∀ k, c k = 0 := by
    have ex : ∀ i, c 0 + c 1 * (p i).re + c 2 * (p i).im = 0 := by
      intro i; have := a0 i; simpa [ha, Fin.sum_univ_three, basis3] using this
    have T0 := turn_pos hn hp 0
    have d1 : c 1 * (p (0+1) - p 0).re + c 2 * (p (0+1) - p 0).im = 0 := by
      simp only [Complex.sub_re, Complex.sub_im]; linear_combination ex (0+1) - ex 0
    have d2 : c 1 * (p (0-1) - p 0).re + c 2 * (p (0-1) - p 0).im = 0 := by
      simp only [Complex.sub_re, Complex.sub_im]; linear_combination ex (0-1) - ex 0
    have c1 : c 1 = 0 := by
      have : c 1 * cr (p (0+1) - p 0) (p (0-1) - p 0) = 0 := by
        unfold cr
        linear_combination (p (0-1) - p 0).im * d1 - (p (0+1) - p 0).im * d2
      exact (mul_eq_zero.mp this).resolve_right T0.ne'
    have c2 : c 2 = 0 := by
      have : c 2 * cr (p (0+1) - p 0) (p (0-1) - p 0) = 0 := by
        unfold cr
        linear_combination (p (0+1) - p 0).re * d2 - (p (0-1) - p 0).re * d1
      exact (mul_eq_zero.mp this).resolve_right T0.ne'
    have c00 : c 0 = 0 := by have := ex 0; rw [c1, c2] at this; linarith
    intro k; fin_cases k <;> assumption
  have lx : ∀ i, lap w x i = 0 := by
    intro i
    have := hx i
    have z : ∑ k, basis3 p k i * ∑ j, basis3 p k j * x j = 0 :=
      sum_eq_zero fun k _ => by rw [show (∑ j, basis3 p k j * x j) = c k from rfl, c0 k, mul_zero]
    rwa [T, z, mul_zero, add_zero] at this
  obtain ⟨β, g, hg⟩ := kernel_affine hn hp hw x (fun i => by
    have := lx i
    rw [lap] at this
    rw [← neg_eq_zero, ← sum_neg_distrib, ← this]
    exact sum_congr rfl fun j _ => by ring)
  have gz : ∀ z : ℂ, g z = z.re * g 1 + z.im * g Complex.I := by
    intro z
    have e : z = z.re • (1:ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set d : Fin 3 → ℝ := ![β, g 1, g Complex.I] with hd
  have xd : ∀ i, x i = ∑ k, d k * basis3 p k i := by
    intro i; rw [hg i, gz (p i)]; simp [Fin.sum_univ_three, basis3, hd]; ring
  have x2 : ∑ i, x i * x i = 0 := by
    have : ∑ i, x i * x i = ∑ i, ∑ k, d k * (basis3 p k i * x i) := by
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => arg 1; rw [xd i]
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    rw [this, sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← mul_sum, show (∑ j, basis3 p k j * x j) = c k from rfl, c0 k, mul_zero]
  funext i
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp x2 i (mem_univ _)
  exact mul_self_eq_zero.mp this

/-- A symmetric form that is nonnegative and vanishes at `x` has `x` in its radical. -/
lemma radical (p : ZMod n → ℂ) (w) (hw : ∀ i j, w i j = w j i) (ε : ℝ) (x : ZMod n → ℝ)
    (hpos : ∀ y, 0 ≤ form p w ε y) (hx : form p w ε x = 0) : ∀ i, T p w ε x i = 0 := by
  set y := T p w ε x with hy
  have expand : ∀ t : ℝ, form p w ε (x + t • y)
      = form p w ε y * (t * t) + (2 * ∑ i, y i * y i) * t + form p w ε x := by
    intro t
    have Tadd : ∀ i, T p w ε (x + t • y) i = T p w ε x i + t * T p w ε y i := by
      intro i
      have l : lap w (x + t • y) i = lap w x i + t * lap w y i := by
        simp only [lap, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun j _ => by ring
      have m : ∀ k, ∑ j, basis3 p k j * (x + t • y) j
          = (∑ j, basis3 p k j * x j) + t * ∑ j, basis3 p k j * y j := by
        intro k
        simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun j _ => by ring
      simp only [T, l, m, Fin.sum_univ_three]; ring
    have cross : ∑ i, x i * T p w ε y i = ∑ i, y i * y i := by
      have key : ∀ u v : ZMod n → ℝ, ∑ i, u i * T p w ε v i = (∑ i, u i * lap w v i)
          + ε * ∑ k, (∑ i, basis3 p k i * u i) * ∑ j, basis3 p k j * v j := by
        intro u v
        rw [← pair_pen, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp only [T]; ring
      have l : ∑ i, x i * lap w y i = ∑ i, y i * lap w x i := by
        have h1 := sum_lap w hw x y
        have h2 := sum_lap w hw y x
        have h3 : ∑ i, ∑ j, w i j * (x i - x j) * (y i - y j)
            = ∑ i, ∑ j, w i j * (y i - y j) * (x i - x j) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        linarith
      have : ∑ i, x i * T p w ε y i = ∑ i, y i * T p w ε x i := by
        rw [key, key, l]; congr 2
        exact sum_congr rfl fun k _ => mul_comm _ _
      rw [this]
    have e : form p w ε (x + t • y) = (∑ i, x i * T p w ε x i) + t * (∑ i, x i * T p w ε y i)
        + t * (∑ i, y i * T p w ε x i) + t * t * ∑ i, y i * T p w ε y i := by
      unfold form
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Tadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, cross, ← hy]; unfold form; ring
  have disc := discrim_le_zero (a := form p w ε y) (b := 2 * ∑ i, y i * y i)
    (c := form p w ε x) (fun t => by rw [← expand]; exact hpos _)
  rw [hx, discrim] at disc
  have z : ∑ i, y i * y i = 0 := by
    have := sq_nonneg (∑ i, y i * y i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by nlinarith)
  intro i
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (y j))).mp z i (mem_univ _)
  exact mul_self_eq_zero.mp this

lemma transfer (hn : 4 ≤ n) (p : ℝ → ZMod n → ℂ) (w : ℝ → ZMod n → ZMod n → ℝ)
    (hpc : ∀ i, ContinuousOn (fun s => p s i) (Set.Icc 0 1))
    (hwc : ∀ i j, ContinuousOn (fun s => w s i j) (Set.Icc 0 1))
    (hconv : ∀ s ∈ Set.Icc (0:ℝ) 1, Convex' (p s))
    (hprop : ∀ s ∈ Set.Icc (0:ℝ) 1, Proper (p s) (w s))
    (h1 : ∀ x, 0 ≤ W (w 1) x) : ∀ x, 0 ≤ W (w 0) x := by
  have main : ∀ ε : ℝ, 0 < ε → ∀ x, 0 ≤ form (p 0) (w 0) ε x := by
    intro ε hε
    -- extend the data to all real parameters
    set cl : ℝ → ℝ := fun s => (Set.projIcc (0:ℝ) 1 zero_le_one s : ℝ) with hcl
    have clm : ∀ s, cl s ∈ Set.Icc (0:ℝ) 1 := fun s => Subtype.coe_prop _
    have clc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
    have cl0 : cl 0 = 0 := by simp [hcl]
    have cl1 : cl 1 = 1 := by simp [hcl]
    have pc : ∀ i, Continuous (fun s => p (cl s) i) := fun i => (hpc i).comp_continuous clc clm
    have wc : ∀ i j, Continuous (fun s => w (cl s) i j) :=
      fun i j => (hwc i j).comp_continuous clc clm
    set F : ℝ → (ZMod n → ℝ) → ℝ := fun s x => form (p (cl s)) (w (cl s)) ε x with hF
    set S : Set (ZMod n → ℝ) := {x | ∑ i, x i ^ 2 = 1} with hS
    have Sc : IsCompact S := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_eq (by fun_prop) continuous_const
      · apply (Metric.isBounded_closedBall (x := (0 : ZMod n → ℝ)) (r := 1)).subset
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hx]
        exact single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have Sne : S.Nonempty := ⟨Pi.single 0 1, by simp [hS, Pi.single_apply, ite_pow]⟩
    have Fc : Continuous (Function.uncurry F) := by
      have c1 : ∀ i j, Continuous (fun z : ℝ × (ZMod n → ℝ) => w (cl z.1) i j) :=
        fun i j => (wc i j).comp continuous_fst
      have c2 : ∀ k i, Continuous (fun z : ℝ × (ZMod n → ℝ) => basis3 (p (cl z.1)) k i) := by
        intro k i
        have := (pc i).comp (continuous_fst (X := ℝ) (Y := ZMod n → ℝ))
        fin_cases k
        · exact continuous_const
        · exact Complex.continuous_re.comp this
        · exact Complex.continuous_im.comp this
      have c3 : ∀ i, Continuous (fun z : ℝ × (ZMod n → ℝ) => z.2 i) :=
        fun i => (continuous_apply i).comp continuous_snd
      unfold Function.uncurry
      simp only [hF, form, T, lap]
      exact continuous_finsetSum _ fun i _ => (c3 i).mul
        ((continuous_finsetSum _ fun j _ => (c1 i j).mul ((c3 i).sub (c3 j))).add
          (continuous_const.mul (continuous_finsetSum _ fun k _ => (c2 k i).mul
            (continuous_finsetSum _ fun j _ => (c2 k j).mul (c3 j)))))
    set m : ℝ → ℝ := fun s => sInf (F s '' S) with hm
    have mc : Continuous m := Sc.continuous_sInf Fc
    have Fsc : ∀ s, Continuous (F s) := fun s => Fc.comp (Continuous.prodMk_right s)
    have att : ∀ s, ∃ x ∈ S, F s x = m s ∧ ∀ y ∈ S, m s ≤ F s y := by
      intro s
      obtain ⟨x, hx, hmin⟩ := Sc.exists_isMinOn Sne (Fsc s).continuousOn
      have : IsLeast (F s '' S) (F s x) :=
        ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
      exact ⟨x, hx, this.csInf_eq.symm, fun y hy => this.csInf_eq.le.trans (this.2 ⟨y, hy, rfl⟩)⟩
    have scale : ∀ s, 0 ≤ m s → ∀ y, 0 ≤ F s y := by
      intro s hs y
      by_cases hy : ∑ i, y i ^ 2 = 0
      · have : ∀ i, y i = 0 := fun i => by
          have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp hy i (mem_univ _)
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        simp [hF, form, this]
      have pos : 0 < ∑ i, y i ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy)
      set r := Real.sqrt (∑ i, y i ^ 2) with hr
      have r0 : 0 < r := Real.sqrt_pos.mpr pos
      have mem : r⁻¹ • y ∈ S := by
        simp only [hS, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        rw [inv_pow, hr, Real.sq_sqrt pos.le, inv_mul_cancel₀ hy]
      have hom : F s (r⁻¹ • y) = r⁻¹^2 * F s y := by
        have Th : ∀ i, T (p (cl s)) (w (cl s)) ε (r⁻¹ • y) i
            = r⁻¹ * T (p (cl s)) (w (cl s)) ε y i := by
          intro i
          have l : lap (w (cl s)) (r⁻¹ • y) i = r⁻¹ * lap (w (cl s)) y i := by
            simp only [lap, mul_sum, Pi.smul_apply, smul_eq_mul]
            exact sum_congr rfl fun j _ => by ring
          have mm : ∀ k, ∑ j, basis3 (p (cl s)) k j * (r⁻¹ • y) j
              = r⁻¹ * ∑ j, basis3 (p (cl s)) k j * y j := by
            intro k
            simp only [mul_sum, Pi.smul_apply, smul_eq_mul]
            exact sum_congr rfl fun j _ => by ring
          simp only [T, l, mm, Fin.sum_univ_three]; ring
        simp only [hF, form, mul_sum (s := (univ : Finset (ZMod n)))]
        exact sum_congr rfl fun i _ => by rw [Th, Pi.smul_apply, smul_eq_mul]; ring
      obtain ⟨_, _, _, low⟩ := att s
      have := le_trans hs (low _ mem)
      rw [hom] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have ne : ∀ s, m s ≠ 0 := by
      intro s h0
      obtain ⟨x, hx, hxm, _⟩ := att s
      have hs := clm s
      have rad := radical _ _ (hprop _ hs).symm ε x (scale s h0.ge) (hxm.trans h0)
      have := T_ker hn (hconv _ hs) (hprop _ hs) hε x rad
      simp [hS, this] at hx
    have m1 : 0 < m 1 := by
      obtain ⟨x, _, hxm, _⟩ := att 1
      refine lt_of_le_of_ne ?_ (ne 1).symm
      rw [← hxm]
      simp only [hF, cl1]
      rw [form_eq _ _ (hprop 1 (by simp)).symm]
      have := h1 x
      have : 0 ≤ ∑ k, (∑ j, basis3 (p 1) k j * x j)^2 := sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have m0 : 0 ≤ m 0 := by
      by_contra h
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) mc.continuousOn
        ⟨(not_le.mp h).le, m1.le⟩
      exact ne s hs
    intro x
    have := scale 0 m0 x
    simpa only [hF, cl0] using this
  intro x
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  by_contra hneg
  have hneg := not_le.mp hneg
  set P := ∑ k, (∑ j, basis3 (p 0) k j * x j)^2 with hP
  have P0 : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
  have h := main (-(W (w 0) x) / (4 * (P+1))) (div_pos (by linarith) (by positivity)) x
  rw [form_eq _ _ (hprop 0 h0).symm, ← hP] at h
  have : -(W (w 0) x) / (4 * (P+1)) * P ≤ -(W (w 0) x) / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith


/-! ### A canonical proper stress on every strictly convex polygon -/

noncomputable def mk (c : ZMod n → ZMod n → ℝ) (t : ZMod n → ℝ) (i j : ZMod n) : ℝ :=
  -c i j + (if j = i+1 then t i else 0) + (if i = j+1 then t j else 0)

lemma mk_symm (c : ZMod n → ZMod n → ℝ) (hc : ∀ i j, c i j = c j i) (t) (i j : ZMod n) :
    mk c t i j = mk c t j i := by
  unfold mk; rw [hc i j]; ring

lemma mk_sum (c : ZMod n → ZMod n → ℝ) (t : ZMod n → ℝ) (g : ZMod n → ℂ) (i : ZMod n) :
    ∑ j, mk c t i j • g j
      = -(∑ j, c i j • g j) + t i • g (i+1) + t (i-1) • g (i-1) := by
  have e : ∀ j, mk c t i j • g j = -(c i j • g j) + (if j = i+1 then t i • g j else 0)
      + (if j = i-1 then t (i-1) • g j else 0) := by
    intro j
    have h : (i = j+1) ↔ (j = i-1) := by
      constructor <;> intro h
      · rw [h]; ring
      · rw [h]; ring
    unfold mk
    rw [add_smul, add_smul, neg_smul, ite_smul, ite_smul, zero_smul]
    congr 1
    by_cases h' : j = i-1
    · rw [ite_eq_left (h.mpr h'), ite_eq_left h', h']
    · rw [ite_eq_right (mt h.mp h'), ite_eq_right h']
  simp only [e, sum_add_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]

lemma mk_edge (hn : 4 ≤ n) (c : ZMod n → ZMod n → ℝ) (t) (hc : ∀ i j, ¬ Diag i j → c i j = 0)
    (i : ZMod n) : mk c t i (i+1) = t i := by
  have h1 : ¬ Diag i (i+1) := fun h => h.2.1 rfl
  have h2 : i ≠ i+1+1 := fun h => two_ne hn (by linear_combination -h)
  unfold mk
  rw [hc _ _ h1, ite_eq_left rfl, ite_eq_right h2]; ring

lemma mk_diag (c : ZMod n → ZMod n → ℝ) (t) {i j : ZMod n} (h : Diag i j) :
    mk c t i j = -c i j := by
  unfold mk; rw [ite_eq_right h.2.1, ite_eq_right h.2.2]; ring

noncomputable def cen (p : ZMod n → ℂ) : ℂ := (n:ℝ)⁻¹ • ∑ i, p i
noncomputable def zc (p : ZMod n → ℂ) (i : ZMod n) : ℂ := p i - cen p
noncomputable def Ar (p : ZMod n → ℂ) (i : ZMod n) : ℝ := cr (zc p i) (zc p (i+1))
noncomputable def Tu (p : ZMod n → ℂ) (i : ZMod n) : ℝ := cr (p i - p (i-1)) (p (i+1) - p i)
noncomputable def qc (p : ZMod n → ℂ) (i : ZMod n) : ℝ := Tu p i / (Ar p (i-1) * Ar p i)
noncomputable def cc (p : ZMod n → ℂ) (i j : ZMod n) : ℝ :=
  if Diag i j then qc p i * qc p j else 0
noncomputable def tc (p : ZMod n → ℂ) (i : ZMod n) : ℝ :=
  (∑ j, qc p j) / Ar p i - qc p i * qc p (i+1)
noncomputable def wc (p : ZMod n → ℂ) : ZMod n → ZMod n → ℝ := mk (cc p) (tc p)

lemma Ar_pos (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n) : 0 < Ar p i := by
  have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have key : (n:ℝ) * Ar p i = ∑ j, cr (p (i+1) - p i) (p j - p i) := by
    have l : ∀ u a b : ℂ, ∀ f : ZMod n → ℂ, ∑ j, cr u (f j - a) = cr u (∑ j, f j - (n:ℝ) • a) := by
      intro u a _ f
      simp [cr, sum_sub_distrib, ← mul_sum]
    rw [l _ _ 0]
    have e : ∑ j, p j = (n:ℝ) • cen p := by rw [cen, smul_inv_smul₀ nn]
    rw [e, Ar]
    simp [zc, cr]; ring
  have pos : 0 < ∑ j, cr (p (i+1) - p i) (p j - p i) := by
    apply sum_pos'
    · intro j _
      by_cases h1 : j = i
      · simp [h1, cr]
      by_cases h2 : j = i+1
      · subst h2
        have : cr (p (i+1) - p i) (p (i+1) - p i) = 0 := by simp [cr]; ring
        exact this.ge
      exact (hp i j h1 h2).le
    · have := exists_diag hn i
      exact ⟨i+2, mem_univ _, hp i _ this.1 this.2.1⟩
  rw [← key] at pos
  exact pos_of_mul_pos_right pos (Nat.cast_nonneg n)

lemma Tu_pos (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n) : 0 < Tu p i := by
  have e : Tu p i = cr (p (i+1) - p i) (p (i-1) - p i) := by simp [Tu, cr]; ring
  rw [e]; exact turn_pos hn hp i

lemma qc_pos (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n) : 0 < qc p i :=
  div_pos (Tu_pos hn hp i) (mul_pos (Ar_pos hn hp _) (Ar_pos hn hp _))

lemma radial (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (i : ZMod n) :
    (Ar p i)⁻¹ • (zc p (i+1) - zc p i) + (Ar p (i-1))⁻¹ • (zc p (i-1) - zc p i)
      = -(qc p i • zc p i) := by
  have h1 := (Ar_pos hn hp i).ne'
  have h2 := (Ar_pos hn hp (i-1)).ne'
  have e2 : Ar p (i-1) = cr (zc p (i-1)) (zc p i) := by rw [Ar, sub_add_cancel]
  have e3 : Tu p i = cr (zc p i - zc p (i-1)) (zc p (i+1) - zc p i) := by
    simp only [Tu, zc, sub_sub_sub_cancel_right]
  have pl : Ar p (i-1) • zc p (i+1) + Ar p i • zc p (i-1)
      = (Ar p (i-1) + Ar p i - Tu p i) • zc p i := by
    rw [e2, e3, Ar]
    apply Complex.ext <;> simp [cr] <;> ring
  have E : zc p (i+1)
      = (Ar p (i-1))⁻¹ • ((Ar p (i-1) + Ar p i - Tu p i) • zc p i - Ar p i • zc p (i-1)) := by
    rw [← pl, add_sub_cancel_right, inv_smul_smul₀ h2]
  rw [qc, E]
  match_scalars <;> field_simp <;> ring

lemma wc_proper (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) : Proper p (wc p) := by
  have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have q0 := qc_pos hn hp
  have ccs : ∀ i j, cc p i j = cc p j i := by
    intro i j; unfold cc; simp only [Diag_comm i j, mul_comm (qc p i)]
  have cc0 : ∀ i j, ¬ Diag i j → cc p i j = 0 := fun i j h => ite_eq_right h
  set Q := ∑ j, qc p j with hQ
  have sz : ∑ j, zc p j = 0 := by
    simp only [zc, sum_sub_distrib, sum_const, card_univ, ZMod.card]
    rw [cen, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ nn, sub_self]
  have sq0 : ∑ j, qc p j • zc p j = 0 := by
    have : ∀ j, qc p j • zc p j
        = -((Ar p j)⁻¹ • (zc p (j+1) - zc p j) + (Ar p (j-1))⁻¹ • (zc p (j-1) - zc p j)) := by
      intro j; rw [radial hn hp, neg_neg]
    simp only [this, sum_neg_distrib, sum_add_distrib]
    have sh : ∑ j, (Ar p (j-1))⁻¹ • (zc p (j-1) - zc p j)
        = ∑ j, (Ar p j)⁻¹ • (zc p j - zc p (j+1)) := by
      refine Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun j => ?_)
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [sh, ← sum_add_distrib]
    rw [neg_eq_zero]; exact sum_eq_zero fun j _ => by module
  have cc_qc : ∀ i j, cc p i j • (p j - p i) = cc p i j • (zc p j - zc p i) := by
    intro i j; simp only [zc, sub_sub_sub_cancel_right]
  have equil : ∀ i, ∑ j, wc p i j • (p j - p i) = 0 := by
    intro i
    have full : ∑ j, (qc p i * qc p j) • (zc p j - zc p i) = -((qc p i * Q) • zc p i) := by
      simp only [smul_sub, sum_sub_distrib, mul_smul, ← smul_sum, sq0, smul_zero, zero_sub]
      rw [← sum_smul, ← hQ]
    have split : ∑ j, (qc p i * qc p j) • (zc p j - zc p i)
        = (∑ j, cc p i j • (zc p j - zc p i))
          + (qc p i * qc p (i+1)) • (zc p (i+1) - zc p i)
          + (qc p i * qc p (i-1)) • (zc p (i-1) - zc p i) := by
      have pm : i + 1 ≠ i - 1 := fun h => two_ne hn (by linear_combination h)
      have e : ∀ j, (qc p i * qc p j) • (zc p j - zc p i)
          = cc p i j • (zc p j - zc p i)
            + (if j = i+1 then (qc p i * qc p j) • (zc p j - zc p i) else 0)
            + (if j = i-1 then (qc p i * qc p j) • (zc p j - zc p i) else 0) := by
        intro j
        by_cases a1 : j = i
        · subst a1; simp
        by_cases a2 : j = i+1
        · have : ¬ Diag i j := fun h => h.2.1 a2
          have b : j ≠ i-1 := fun h => pm (a2.symm.trans h)
          rw [cc0 _ _ this, zero_smul, zero_add, ite_eq_left a2, ite_eq_right b, add_zero]
        by_cases a3 : j = i-1
        · have : ¬ Diag i j := fun h => h.2.2 (by rw [a3]; ring)
          rw [cc0 _ _ this, zero_smul, zero_add, ite_eq_right a2, ite_eq_left a3, zero_add]
        have hD : Diag i j := ⟨a1, a2, fun h => a3 (by rw [h]; ring)⟩
        rw [ite_eq_right a2, ite_eq_right a3, add_zero, add_zero, cc, ite_eq_left hD]
      rw [sum_congr rfl fun j _ => e j]
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have rad := radial hn hp i
    have mks := mk_sum (cc p) (tc p) (fun j => p j - p i) i
    rw [wc, mks]
    simp only [cc_qc]
    have zz : ∀ j, p j - p i = zc p j - zc p i := fun j => by
      simp only [zc, sub_sub_sub_cancel_right]
    rw [zz (i+1), zz (i-1)]
    have S : ∑ j, cc p i j • (zc p j - zc p i)
        = -((qc p i * Q) • zc p i) - (qc p i * qc p (i+1)) • (zc p (i+1) - zc p i)
          - (qc p i * qc p (i-1)) • (zc p (i-1) - zc p i) := by
      rw [← full, split]; abel
    have t1 : tc p i = Q * (Ar p i)⁻¹ - qc p i * qc p (i+1) := by
      rw [tc, ← hQ, div_eq_mul_inv]
    have t2 : tc p (i-1) = Q * (Ar p (i-1))⁻¹ - qc p i * qc p (i-1) := by
      rw [tc, ← hQ, sub_add_cancel, div_eq_mul_inv, mul_comm (qc p (i-1))]
    have rad' := congrArg (fun v => Q • v) rad
    simp only [smul_add, smul_neg, smul_smul] at rad'
    rw [S, t1, t2, mul_comm (qc p i) Q]
    rw [mul_comm Q (qc p i)] at rad' ⊢
    linear_combination (norm := module) rad'
  have edge : ∀ i, 0 < tc p i := by
    intro i
    have h := equil i
    rw [wc, mk_sum] at h
    have := edge_neg hn hp i (cc p i)
      (fun j hj => by rw [cc, ite_eq_left hj]; exact mul_pos (q0 _) (q0 _))
      (fun j hj => cc0 _ _ hj) (-tc p i) (-tc p (i-1))
      (by rw [neg_smul, neg_smul]; linear_combination (norm := module) (-1:ℝ) • h)
    linarith [this.1]
  exact ⟨mk_symm _ ccs _,
    fun i => by rw [wc, mk_edge hn _ _ cc0]; exact edge i,
    fun i j h => by
      rw [wc, mk_diag _ _ h, cc, ite_eq_left h]; exact neg_neg_of_pos (mul_pos (q0 _) (q0 _)),
    equil⟩

lemma wc_cont (hn : 4 ≤ n) (p : ℝ → ZMod n → ℂ) (S : Set ℝ)
    (hpc : ∀ i, ContinuousOn (fun s => p s i) S) (hconv : ∀ s ∈ S, Convex' (p s))
    (i j : ZMod n) : ContinuousOn (fun s => wc (p s) i j) S := by
  have crc : ∀ f g : ℝ → ℂ, ContinuousOn f S → ContinuousOn g S →
      ContinuousOn (fun s => cr (f s) (g s)) S := by
    intro f g hf hg
    unfold cr
    exact ((Complex.continuous_re.comp_continuousOn hf).mul
      (Complex.continuous_im.comp_continuousOn hg)).sub
      ((Complex.continuous_im.comp_continuousOn hf).mul
      (Complex.continuous_re.comp_continuousOn hg))
  have zcc : ∀ i, ContinuousOn (fun s => zc (p s) i) S := fun i => by
    unfold zc cen
    have su : ContinuousOn (fun s => ∑ k, p s k) S := continuousOn_finsetSum _ fun k _ => hpc k
    have sc : ContinuousOn (fun s => (n:ℝ)⁻¹ • ∑ k, p s k) S :=
      (continuous_const_smul ((n:ℝ)⁻¹)).comp_continuousOn su
    exact (hpc i).sub sc
  have Ac : ∀ i, ContinuousOn (fun s => Ar (p s) i) S := fun i => crc _ _ (zcc _) (zcc _)
  have Tc : ∀ i, ContinuousOn (fun s => Tu (p s) i) S := fun i =>
    crc _ _ ((hpc _).sub (hpc _)) ((hpc _).sub (hpc _))
  have qcc : ∀ i, ContinuousOn (fun s => qc (p s) i) S := fun i =>
    (Tc i).div ((Ac _).mul (Ac _)) fun s hs =>
      (mul_pos (Ar_pos hn (hconv s hs) _) (Ar_pos hn (hconv s hs) _)).ne'
  have tcc : ∀ i, ContinuousOn (fun s => tc (p s) i) S := fun i =>
    ((continuousOn_finsetSum _ fun k _ => qcc k).div (Ac i)
      fun s hs => (Ar_pos hn (hconv s hs) _).ne').sub ((qcc i).mul (qcc _))
  unfold wc mk cc
  refine (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
  · split_ifs
    · exact ((qcc i).mul (qcc j)).neg
    · exact continuousOn_const.neg
  · split_ifs
    · exact tcc _
    · exact continuousOn_const
  · split_ifs
    · exact tcc _
    · exact continuousOn_const

lemma transfer_wc (hn : 4 ≤ n) (p : ℝ → ZMod n → ℂ)
    (hpc : ∀ i, ContinuousOn (fun s => p s i) (Set.Icc 0 1))
    (hconv : ∀ s ∈ Set.Icc (0:ℝ) 1, Convex' (p s))
    (h1 : ∀ x, 0 ≤ W (wc (p 1)) x) : ∀ x, 0 ≤ W (wc (p 0)) x :=
  transfer hn p (fun s => wc (p s)) hpc (fun i j => wc_cont hn p _ hpc hconv i j) hconv
    (fun s hs => wc_proper hn (hconv s hs)) h1


/-! ### The regular polygon: a discrete Wirtinger inequality -/

noncomputable def χ (j : ZMod n) : ℂ := ZMod.stdAddChar j

noncomputable def reg (j : ZMod n) : ℂ := Complex.I * χ j

lemma χ_add (a b : ZMod n) : χ (a+b) = χ a * χ b := AddChar.map_add_eq_mul _ _ _
lemma χ_zero : χ (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _
lemma χ_neg (a : ZMod n) : χ (-a) = (starRingEnd ℂ) (χ a) := AddChar.map_neg_eq_conj _ _
lemma χ_norm (a : ZMod n) : ‖χ a‖ = 1 := AddChar.norm_apply _ _

lemma χ_sum (b : ZMod n) : ∑ x, χ (x * b) = if b = 0 then (n:ℂ) else 0 := by
  have := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar n)
  simp only [ZMod.card] at this
  unfold χ; rw [this]; split_ifs <;> simp

lemma χ_val (j : ZMod n) : χ j = Complex.exp ((2 * Real.pi * j.val / n : ℝ) * Complex.I) := by
  rw [χ, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1; push_cast; ring

lemma χ_re (j : ZMod n) : (χ j).re = Real.cos (2 * Real.pi * j.val / n) := by
  rw [χ_val, Complex.exp_ofReal_mul_I_re]

lemma χ_im (j : ZMod n) : (χ j).im = Real.sin (2 * Real.pi * j.val / n) := by
  rw [χ_val, Complex.exp_ofReal_mul_I_im]

lemma parseval (x : ZMod n → ℂ) :
    ∑ k, (∑ j, χ (-(j*k)) * x j) * (starRingEnd ℂ) (∑ l, χ (-(l*k)) * x l)
      = (n:ℂ) * ∑ j, x j * (starRingEnd ℂ) (x j) := by
  have e : ∀ k, (∑ j, χ (-(j*k)) * x j) * (starRingEnd ℂ) (∑ l, χ (-(l*k)) * x l)
      = ∑ j, ∑ l, χ (k * (l - j)) * (x j * (starRingEnd ℂ) (x l)) := by
    intro k
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [map_mul, ← χ_neg, neg_neg, show k * (l - j) = -(j*k) + l*k by ring, χ_add]; ring
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, χ_sum, sub_eq_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

lemma cos_le (hn : 4 ≤ n) (k : ZMod n) (hk : k ≠ 0) : (χ k).re ≤ (χ (1 : ZMod n)).re := by
  have : Fact (1 < n) := ⟨by omega⟩
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have k1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h => hk ((ZMod.val_eq_zero k).mp h))
  have k2 : k.val + 1 ≤ n := ZMod.val_lt k
  have k1' : (1:ℝ) ≤ k.val := by exact_mod_cast k1
  have k2' : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast k2
  rw [χ_re, χ_re, ZMod.val_one]
  have pi0 := Real.pi_pos
  by_cases h : 2 * Real.pi * k.val / n ≤ Real.pi
  · apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h
    gcongr
  · rw [← Real.cos_two_pi_sub (2 * Real.pi * k.val / n)]
    have e : 2 * Real.pi - 2 * Real.pi * k.val / n = 2 * Real.pi * (n - k.val) / n := by
      field_simp
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · push Not at h; linarith
    · rw [e]; gcongr; push_cast; linarith

lemma wirtinger (hn : 4 ≤ n) (x : ZMod n → ℝ) :
    2 * (1 - (χ (1 : ZMod n)).re) * ((n:ℝ) * (∑ i, x i ^ 2) - (∑ i, x i)^2)
      ≤ (n:ℝ) * ∑ i, (x (i+1) - x i)^2 := by
  set F : (ZMod n → ℝ) → ZMod n → ℂ := fun y k => ∑ j, χ (-(j*k)) * (y j : ℂ) with hF
  have pv : ∀ y : ZMod n → ℝ, ∑ k, Complex.normSq (F y k) = (n:ℝ) * ∑ j, y j ^ 2 := by
    intro y
    have := parseval (fun j => (y j : ℂ))
    simp only [Complex.mul_conj, Complex.normSq_ofReal, ← sq] at this
    simp only [hF]
    exact_mod_cast this
  set y : ZMod n → ℝ := fun i => x (i+1) - x i with hy
  have Fy : ∀ k, F y k = (χ k - 1) * F x k := by
    intro k
    have shift : ∑ j, χ (-(j*k)) * (x (j+1) : ℂ) = χ k * F x k := by
      simp only [hF, mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => ?_)
      simp only [Equiv.coe_addRight]
      rw [← mul_assoc, ← χ_add]; congr 2; ring
    have : F y k = (∑ j, χ (-(j*k)) * (x (j+1) : ℂ)) - F x k := by
      simp only [hF, hy, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by push_cast; ring
    rw [this, shift]; ring
  have F0 : Complex.normSq (F x 0) = (∑ i, x i)^2 := by
    have : F x 0 = ((∑ i, x i : ℝ) : ℂ) := by
      simp only [hF, mul_zero, neg_zero, χ_zero, one_mul]; push_cast; rfl
    rw [this, Complex.normSq_ofReal, sq]
  have F0y : Complex.normSq (F y 0) = 0 := by rw [Fy, χ_zero, sub_self, zero_mul, map_zero]
  have nsq : ∀ k : ZMod n, Complex.normSq (χ k - 1) = 2 - 2 * (χ k).re := by
    intro k
    have h : Complex.normSq (χ k) = 1 := by
      rw [Complex.normSq_eq_norm_sq, χ_norm, one_pow]
    rw [Complex.normSq_sub, h, map_one, map_one, mul_one]; ring
  rw [← pv, ← pv, ← F0]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n)), add_sub_cancel_right, mul_sum]
  rw [← sum_erase_add univ (fun k => Complex.normSq (F y k)) (mem_univ (0 : ZMod n)), F0y,
    add_zero]
  refine sum_le_sum fun k hk => ?_
  have k0 := (mem_erase.mp hk).1
  rw [Fy, map_mul, nsq]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  linarith [cos_le hn k k0]

lemma sin_one (hn : 4 ≤ n) : 0 < (χ (1 : ZMod n)).im := by
  have : Fact (1 < n) := ⟨by omega⟩
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [χ_im, ZMod.val_one]
  have pi0 := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0:ℝ) < ((1:ℕ):ℝ) := by norm_num
    positivity
  · rw [div_lt_iff₀ nn]; push_cast; nlinarith

lemma cr_reg (a b c : ZMod n) :
    cr (reg b - reg a) (reg c - reg a)
      = cr (χ (b-a) - 1) (χ (c-a) - 1) := by
  have h : ∀ d, reg d - reg a = (Complex.I * χ a) * (χ (d-a) - 1) := by
    intro d
    unfold reg
    rw [mul_sub, mul_assoc, ← χ_add, add_sub_cancel]; ring
  rw [h, h]
  have rot : ∀ z u v : ℂ, cr (z*u) (z*v) = Complex.normSq z * cr u v := by
    intro z u v; simp [cr, Complex.normSq_apply]; ring
  rw [rot, map_mul, Complex.normSq_I, Complex.normSq_eq_norm_sq, χ_norm]; ring

lemma reg_convex (hn : 4 ≤ n) : Convex' (reg : ZMod n → ℂ) := by
  intro i j h1 h2
  rw [cr_reg, show i+1-i = (1 : ZMod n) by ring]
  set m := j - i with hm
  have m0 : m ≠ 0 := sub_ne_zero.mpr h1
  have m1 : m ≠ 1 := fun h => h2 (by linear_combination h - hm)
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : Fact (1 < n) := ⟨by omega⟩
  have v0 : 1 ≤ m.val := Nat.one_le_iff_ne_zero.mpr (fun h => m0 ((ZMod.val_eq_zero m).mp h))
  have v1 : m.val ≠ 1 := fun h => m1 (by
    rw [← ZMod.natCast_zmod_val m, h, Nat.cast_one])
  have v2 : 2 ≤ m.val := by omega
  have v3 : m.val < n := ZMod.val_lt m
  set a := Real.pi / n with ha
  set b := Real.pi * m.val / n with hb
  have e1 : 2 * Real.pi * ((1 : ZMod n).val) / n = 2 * a := by
    rw [ZMod.val_one, ha]; push_cast; ring
  have e2 : 2 * Real.pi * m.val / n = 2 * b := by rw [hb]; ring
  have key : cr (χ (1 : ZMod n) - 1) (χ m - 1)
      = 4 * Real.sin a * Real.sin b * Real.sin (b - a) := by
    simp only [cr, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, χ_re, χ_im,
      e1, e2, sub_zero]
    rw [Real.cos_two_mul', Real.cos_two_mul', Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub]
    have p1 := Real.sin_sq_add_cos_sq a
    have p2 := Real.sin_sq_add_cos_sq b
    linear_combination (2 * Real.sin b * Real.cos b) * p1 - (2 * Real.sin a * Real.cos a) * p2
  rw [key]
  have pi0 := Real.pi_pos
  have m2 : (2:ℝ) ≤ m.val := by exact_mod_cast v2
  have m3 : (m.val:ℝ) < n := by exact_mod_cast v3
  have a0 : 0 < a := by positivity
  have bpi : b < Real.pi := by rw [hb, div_lt_iff₀ nn]; exact mul_lt_mul_of_pos_left m3 pi0
  have ab : a < b := by
    rw [ha, hb]; apply div_lt_div_of_pos_right _ nn; nlinarith
  have s1 := Real.sin_pos_of_pos_of_lt_pi a0 (ab.trans bpi)
  have s2 := Real.sin_pos_of_pos_of_lt_pi (a0.trans ab) bpi
  have s3 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) (by linarith)
  positivity

lemma sum_reg (hn : 4 ≤ n) : ∑ i : ZMod n, reg i = 0 := by
  have h := χ_sum (n := n) 1
  simp only [mul_one, ite_eq_right (one_ne hn)] at h
  simp only [reg, ← mul_sum, h, mul_zero]

lemma reg_data (hn : 4 ≤ n) (i : ZMod n) :
    Ar reg i = (χ (1 : ZMod n)).im ∧
      qc reg i = 2 * (1 - (χ (1 : ZMod n)).re) / (χ (1 : ZMod n)).im := by
  have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c := χ (1 : ZMod n) with hc
  have s0 := (sin_one (n := n) hn).ne'
  rw [← hc] at s0
  have un : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, χ_norm, one_pow]
  have z : ∀ j : ZMod n, zc reg j = reg j := by
    intro j; unfold zc cen; rw [sum_reg hn, smul_zero, sub_zero]
  have rot : ∀ z u v : ℂ, cr (z*u) (z*v) = Complex.normSq z * cr u v := by
    intro z u v; simp [cr, Complex.normSq_apply]; ring
  have N : ∀ k : ZMod n, Complex.normSq (Complex.I * χ k) = 1 := by
    intro k; rw [map_mul, Complex.normSq_I, Complex.normSq_eq_norm_sq, χ_norm]; ring
  have nx : ∀ k : ZMod n, reg (k+1) = (Complex.I * χ k) * c := by
    intro k; rw [reg, χ_add, hc, mul_assoc]
  have self : ∀ k : ZMod n, reg k = (Complex.I * χ k) * 1 := by intro k; rw [reg, mul_one]
  have pv : ∀ k : ZMod n, reg (k-1) = (Complex.I * χ k) * (starRingEnd ℂ) c := by
    intro k
    rw [reg, sub_eq_add_neg, χ_add, χ_neg, hc, mul_assoc]
  have A : ∀ k : ZMod n, Ar reg k = c.im := by
    intro k
    rw [Ar, z, z, nx]
    conv_lhs => arg 1; rw [self k]
    rw [rot, N]; simp [cr]
  refine ⟨A i, ?_⟩
  have T : Tu reg i = 2 * c.im * (1 - c.re) := by
    have e1 : reg i - reg (i-1) = (Complex.I * χ i) * (1 - (starRingEnd ℂ) c) := by
      rw [pv i]; conv_lhs => arg 1; rw [self i]
      ring
    have e2 : reg (i+1) - reg i = (Complex.I * χ i) * (c - 1) := by
      rw [nx i]; conv_lhs => arg 2; rw [self i]
      ring
    rw [Tu, e1, e2, rot, N]; simp [cr]; ring
  rw [qc, A, A, T]; field_simp

lemma reg_psd (hn : 4 ≤ n) (x : ZMod n → ℝ) : 0 ≤ W (wc reg) x := by
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set c := χ (1 : ZMod n) with hc
  have s0 : 0 < c.im := sin_one hn
  set κ := 2 * (1 - c.re) / c.im with hκ
  have q : ∀ i : ZMod n, qc reg i = κ := fun i => (reg_data hn i).2
  have A : ∀ i : ZMod n, Ar reg i = c.im := fun i => (reg_data hn i).1
  set t := n * κ / c.im - κ * κ with ht
  have tcv : ∀ i : ZMod n, tc reg i = t := by
    intro i
    simp only [tc, q, A, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ht]
  have w : ∀ i j : ZMod n, wc reg i j * (x i - x j)^2
      = (-(κ*κ) + (if j = i+1 then n * κ / c.im else 0)
          + (if i = j+1 then n * κ / c.im else 0)) * (x i - x j)^2 := by
    intro i j
    by_cases h0 : j = i
    · rw [h0]; simp
    have pm : ¬ (j = i+1 ∧ i = j+1) := by
      rintro ⟨a, b⟩; exact two_ne hn (by linear_combination -a - b)
    unfold wc mk cc Diag
    simp only [q, tcv, ht]
    congr 1
    have h0' : i ≠ j := fun h => h0 h.symm
    by_cases h1 : j = i+1
    · have h2 : ¬ i = j+1 := fun h => pm ⟨h1, h⟩
      rw [ite_eq_right (fun h => h.2.1 h1), ite_eq_left h1, ite_eq_right h2,
        ite_eq_left h1, ite_eq_right h2]; ring
    by_cases h2 : i = j+1
    · rw [ite_eq_right (fun h => h.2.2 h2), ite_eq_right h1, ite_eq_left h2,
        ite_eq_right h1, ite_eq_left h2]; ring
    rw [ite_eq_left ⟨h0, h1, h2⟩, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h1, ite_eq_right h2]
  have E1 : ∑ i : ZMod n, ∑ j, (x i - x j)^2 = 2 * (n * ∑ i, x i^2 - (∑ i, x i)^2) := by
    have : ∀ i j : ZMod n, (x i - x j)^2 = x i^2 + x j^2 - 2 * (x i * x j) := fun i j => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  have E2 : ∑ i : ZMod n, ∑ j, (if j = i+1 then n * κ / c.im else 0) * (x i - x j)^2
      = n * κ / c.im * ∑ i, (x (i+1) - x i)^2 := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have E3 : ∑ i : ZMod n, ∑ j, (if i = j+1 then n * κ / c.im else 0) * (x i - x j)^2
      = n * κ / c.im * ∑ i, (x (i+1) - x i)^2 := by
    rw [sum_comm]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [mul_sum]
  have Wv : W (wc reg) x = 2 * κ / c.im * ((n:ℝ) * (∑ i, (x (i+1) - x i)^2)
      - κ * c.im * (n * (∑ i, x i^2) - (∑ i, x i)^2)) := by
    unfold W
    simp only [w, add_mul, sum_add_distrib, E2, E3]
    simp only [neg_mul, sum_neg_distrib, ← mul_sum (a := κ*κ), E1]
    field_simp
    ring
  rw [Wv]
  have κ0 : 0 ≤ κ := by
    have : c.re ≤ 1 := by
      have := Complex.re_le_norm c
      rwa [hc, χ_norm, ← hc] at this
    exact div_nonneg (by linarith) s0.le
  have κs : κ * c.im = 2 * (1 - c.re) := by rw [hκ]; field_simp
  have := wirtinger hn x
  rw [← hc] at this
  rw [κs]
  exact mul_nonneg (div_nonneg (by linarith) s0.le) (by linarith)


/-! ### Deforming any strictly convex polygon into the regular one -/

/-- A polygon described by projective data: vertex `0` is fixed at `i`, vertex `j` is the image
of `(t j, y j, 1)`. -/
noncomputable def poly (t y : ZMod n → ℝ) (l : ℝ) (j : ZMod n) : ℂ :=
  if j = 0 then Complex.I else ⟨-2 * t j / (y j + l), (y j - 1) / (y j + l)⟩

def D3 (t y : ZMod n → ℝ) (a b c : ZMod n) : ℝ :=
  (t b - t a) * (y c - y a) - (t c - t a) * (y b - y a)

structure Good (t y : ZMod n → ℝ) (l : ℝ) : Prop where
  l0 : 0 ≤ l
  pos : ∀ j : ZMod n, j ≠ 0 → 0 < y j + l
  dec : ∀ j k : ZMod n, 0 < j.val → j.val < k.val → t k < t j
  turn : ∀ a b c : ZMod n, 0 < a.val → a.val < b.val → b.val < c.val → D3 t y a b c < 0

lemma val_ne {j : ZMod n} (h : 0 < j.val) : j ≠ 0 := by
  intro e; rw [e, ZMod.val_zero] at h; exact lt_irrefl _ h

lemma val_pos' {j : ZMod n} (h : j ≠ 0) : 0 < j.val :=
  Nat.pos_of_ne_zero (fun e => h ((ZMod.val_eq_zero j).mp e))

lemma poly_convex (hn : 4 ≤ n) {t y : ZMod n → ℝ} {l : ℝ} (g : Good t y l) :
    Convex' (poly t y l) := by
  have : Fact (1 < n) := ⟨by omega⟩
  set P := poly t y l with hP
  have O : ∀ a b c : ZMod n, a.val < b.val → b.val < c.val → 0 < cr (P b - P a) (P c - P a) := by
    intro a b c hab hbc
    have b0 : b ≠ 0 := val_ne (by omega)
    have c0 : c ≠ 0 := val_ne (by omega)
    have pb := g.pos b b0
    have pc := g.pos c c0
    have l0 := g.l0
    by_cases a0 : a = 0
    · subst a0
      have e : cr (P b - P 0) (P c - P 0)
          = 2 * (1+l) * (t b - t c) / ((y b + l) * (y c + l)) := by
        simp only [hP, poly, ite_eq_right b0, ite_eq_right c0, ite_true, cr, Complex.sub_re,
          Complex.sub_im, Complex.I_re, Complex.I_im]
        field_simp
        ring
      rw [e]
      have := g.dec b c (val_pos' b0) hbc
      exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos pb pc)
    · have pa := g.pos a a0
      have e : cr (P b - P a) (P c - P a)
          = -2 * (1+l) * D3 t y a b c / ((y a + l) * (y b + l) * (y c + l)) := by
        simp only [hP, poly, ite_eq_right a0, ite_eq_right b0, ite_eq_right c0, cr, D3,
          Complex.sub_re, Complex.sub_im]
        field_simp
        ring
      rw [e]
      have := g.turn a b c (val_pos' a0) hab hbc
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) this) (mul_pos (mul_pos pa pb) pc)
  have cyc : ∀ a b c : ℂ, cr (b - a) (c - a) = cr (c - b) (a - b) := by
    intro a b c; simp [cr]; ring
  intro i j h1 h2
  have v1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have ji : j.val ≠ i.val := fun h => h1 (ZMod.val_injective n h)
  have jn := ZMod.val_lt j
  have il := ZMod.val_lt i
  by_cases hi : i.val + 1 < n
  · have s : (i+1).val = i.val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [v1]; exact hi), v1]
    have js : j.val ≠ i.val + 1 := fun h => h2 (ZMod.val_injective n (by rw [s, h]))
    by_cases hj : j.val < i.val
    · have := O j i (i+1) hj (by omega)
      rw [cyc] at this; exact this
    · exact O i (i+1) j (by omega) (by omega)
  · have s : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod n) = 0 := by
        rw [show i.val + 1 = n by omega, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    have j0 : 0 < j.val := val_pos' (fun h => h2 (by rw [h, s]))
    have := O 0 j i (by rw [ZMod.val_zero]; exact j0) (by omega)
    rw [s, cyc]; exact this

lemma poly_cont (s : Set ℝ) (t y : ℝ → ZMod n → ℝ) (l : ℝ → ℝ)
    (tc : ∀ j, j ≠ 0 → ContinuousOn (fun u => t u j) s)
    (yc : ∀ j, j ≠ 0 → ContinuousOn (fun u => y u j) s) (lc : ContinuousOn l s)
    (g : ∀ u ∈ s, Good (t u) (y u) (l u)) (j : ZMod n) :
    ContinuousOn (fun u => poly (t u) (y u) (l u) j) s := by
  unfold poly
  by_cases h : j = 0
  · simp only [ite_eq_left h]; exact continuousOn_const
  simp only [ite_eq_right h]
  have d : ContinuousOn (fun u => y u j + l u) s := (yc j h).add lc
  have nz : ∀ u ∈ s, y u j + l u ≠ 0 := fun u hu => ((g u hu).pos j h).ne'
  have a : ContinuousOn (fun u => -2 * t u j / (y u j + l u)) s :=
    (continuousOn_const.mul (tc j h)).div d nz
  have b : ContinuousOn (fun u => (y u j - 1) / (y u j + l u)) s :=
    ((yc j h).sub continuousOn_const).div d nz
  have e : (fun u => (⟨-2 * t u j / (y u j + l u), (y u j - 1) / (y u j + l u)⟩ : ℂ))
      = fun u => ((-2 * t u j / (y u j + l u) : ℝ) : ℂ)
        + (((y u j - 1) / (y u j + l u) : ℝ) : ℂ) * Complex.I := by
    funext u; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp_continuousOn a).add
    ((Complex.continuous_ofReal.comp_continuousOn b).mul continuousOn_const)

noncomputable def τ (j : ZMod n) : ℝ :=
  Real.cos (Real.pi * j.val / n) / Real.sin (Real.pi * j.val / n)

lemma sin_tau (j : ZMod n) (h : 0 < j.val) : 0 < Real.sin (Real.pi * j.val / n) := by
  have nn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (0:ℝ) < j.val := by exact_mod_cast h
  have h2 : (j.val:ℝ) < n := by exact_mod_cast ZMod.val_lt j
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ nn]; exact mul_lt_mul_of_pos_left h2 Real.pi_pos

lemma tau_dec (j k : ZMod n) (hj : 0 < j.val) (hjk : j.val < k.val) : τ k < τ j := by
  have nn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sj := sin_tau j hj
  have sk := sin_tau k (by omega)
  have h1 : (0:ℝ) < j.val := by exact_mod_cast hj
  have h2 : (j.val:ℝ) < k.val := by exact_mod_cast hjk
  have h3 : (k.val:ℝ) < n := by exact_mod_cast ZMod.val_lt k
  have pi0 := Real.pi_pos
  have d : 0 < Real.sin (Real.pi * k.val / n - Real.pi * j.val / n) := by
    have e : Real.pi * k.val / n - Real.pi * j.val / n = Real.pi * (k.val - j.val) / n := by ring
    rw [e]
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos pi0 (by linarith)) nn
    · rw [div_lt_iff₀ nn]; exact mul_lt_mul_of_pos_left (by linarith) pi0
  unfold τ
  rw [div_lt_div_iff₀ sk sj]
  rw [Real.sin_sub] at d
  linarith

lemma sq_turn {t : ZMod n → ℝ} (dec : ∀ j k : ZMod n, 0 < j.val → j.val < k.val → t k < t j)
    (a b c : ZMod n) (ha : 0 < a.val) (hab : a.val < b.val) (hbc : b.val < c.val) :
    D3 t (fun j => t j ^ 2) a b c < 0 := by
  have e : D3 t (fun j => t j ^ 2) a b c = (t b - t a) * (t c - t a) * (t c - t b) := by
    unfold D3; ring
  rw [e]
  have h1 := dec a b ha hab
  have h2 := dec a c ha (by omega)
  have h3 := dec b c (by omega) hbc
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)

lemma poly_reg (hn : 4 ≤ n) : poly (τ : ZMod n → ℝ) (fun j => τ j ^ 2) 1 = reg := by
  funext j
  have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold poly reg
  by_cases h : j = 0
  · rw [ite_eq_left h, h, χ_zero, mul_one]
  rw [ite_eq_right h]
  have s0 := (sin_tau j (val_pos' h)).ne'
  set θ := Real.pi * j.val / n with hθ
  have e : 2 * Real.pi * j.val / n = 2 * θ := by rw [hθ]; ring
  have p1 := Real.sin_sq_add_cos_sq θ
  have den : τ j ^ 2 + 1 = 1 / Real.sin θ ^ 2 := by
    unfold τ; rw [← hθ]; field_simp; linear_combination p1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, χ_im, e,
      den]
    unfold τ; rw [← hθ, Real.sin_two_mul]; field_simp
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, χ_re, e,
      den]
    unfold τ; rw [← hθ, Real.cos_two_mul']; field_simp

/-- Connelly's positivity theorem for strictly convex, counterclockwise polygons with cables on the
edges
and struts on all diagonals. -/
theorem connelly (hn : 4 ≤ n) (p : ZMod n → ℂ) (hp : Convex' p) (w : ZMod n → ZMod n → ℝ)
    (hw : Proper p w) (x : ZMod n → ℝ) : 0 ≤ W w x := by
  have : Fact (1 < n) := ⟨by omega⟩
  set d := p 1 - p (-1) with hd
  set H : ZMod n → ℝ := fun j => cr d (p j - p 0) with hH
  have Hpos : ∀ j, j ≠ 0 → 0 < H j := by
    intro j hj
    have e : H j = cr (p (0+1) - p 0) (p j - p 0) + cr (p j - p 0) (p (0-1) - p 0) := by
      simp [hH, hd, cr]; ring
    rw [e]
    have T := turn_pos hn hp 0
    by_cases h1 : j = 0+1
    · subst h1
      have z : cr (p (0+1) - p 0) (p (0+1) - p 0) = 0 := by simp [cr]; ring
      rw [z, zero_add]; exact T
    by_cases h2 : j = 0-1
    · subst h2
      have z : cr (p (0-1) - p 0) (p (0-1) - p 0) = 0 := by simp [cr]; ring
      rw [z, add_zero]; exact T
    have hD : Diag 0 j := ⟨hj, h1, fun h => h2 (by rw [h]; ring)⟩
    have := cone_pos hn hp hD
    exact add_pos this.1 this.2
  set N := Complex.normSq d with hN
  have N0 : 0 < N := by
    rw [hN, Complex.normSq_pos]
    intro h
    have := Hpos 1 one_ne_zero
    simp [hH, h, cr] at this
  set t0 : ZMod n → ℝ := fun j => (d.re * (p j - p 0).re + d.im * (p j - p 0).im) / H j with ht0
  set y0 : ZMod n → ℝ := fun j => (H j)⁻¹ with hy0
  have dec0 : ∀ j k : ZMod n, 0 < j.val → j.val < k.val → t0 k < t0 j := by
    intro j k hj hjk
    have Hj := Hpos j (val_ne hj)
    have Hk := Hpos k (val_ne (by omega))
    have o := triple hn hp 0 j.val k.val hj hjk (ZMod.val_lt k)
    simp only [zero_add, ZMod.natCast_zmod_val] at o
    have id : cr (p j - p 0) (p k - p 0) * N = H j * H k * (t0 j - t0 k) := by
      have e : H j * H k * (t0 j - t0 k)
          = H k * (d.re * (p j - p 0).re + d.im * (p j - p 0).im)
            - H j * (d.re * (p k - p 0).re + d.im * (p k - p 0).im) := by
        simp only [ht0]; field_simp
      rw [e]; simp only [hH, hN, cr, Complex.normSq_apply]; ring
    have : 0 < H j * H k * (t0 j - t0 k) := id ▸ mul_pos o N0
    have := pos_of_mul_pos_right this (mul_pos Hj Hk).le
    linarith
  have turn0 : ∀ a b c : ZMod n, 0 < a.val → a.val < b.val → b.val < c.val →
      D3 t0 y0 a b c < 0 := by
    intro a b c ha hab hbc
    have Ha := Hpos a (val_ne ha)
    have Hb := Hpos b (val_ne (by omega))
    have Hc := Hpos c (val_ne (by omega))
    have cn := ZMod.val_lt c
    have o := triple hn hp a (b.val - a.val) (c.val - a.val) (by omega) (by omega) (by omega)
    have eb : a + ((b.val - a.val : ℕ) : ZMod n) = b := by
      rw [Nat.cast_sub hab.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have ec : a + ((c.val - a.val : ℕ) : ZMod n) = c := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [eb, ec] at o
    have id : cr (p b - p a) (p c - p a) * N = -(H a * H b * H c) * D3 t0 y0 a b c := by
      have e : -(H a * H b * H c) * D3 t0 y0 a b c
          = -((H a * (d.re * (p b - p 0).re + d.im * (p b - p 0).im)
                - H b * (d.re * (p a - p 0).re + d.im * (p a - p 0).im)) * (H a - H c)
              - (H a * (d.re * (p c - p 0).re + d.im * (p c - p 0).im)
                - H c * (d.re * (p a - p 0).re + d.im * (p a - p 0).im)) * (H a - H b)) / H a := by
        simp only [D3, ht0, hy0]; field_simp
      rw [e, eq_div_iff Ha.ne']
      simp only [hH, hN, cr, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    have pos : 0 < -(H a * H b * H c) * D3 t0 y0 a b c := id ▸ mul_pos o N0
    by_contra h
    have := mul_nonneg (mul_pos (mul_pos Ha Hb) Hc).le (not_lt.mp h)
    linarith
  have y0pos : ∀ j : ZMod n, j ≠ 0 → 0 < y0 j := fun j hj => inv_pos.mpr (Hpos j hj)
  -- the three legs of the deformation
  have g1 : ∀ u ∈ Set.Icc (0:ℝ) 1, Good t0 y0 u := fun u hu =>
    ⟨hu.1, fun j hj => add_pos_of_pos_of_nonneg (y0pos j hj) hu.1, dec0, turn0⟩
  set y2 : ℝ → ZMod n → ℝ := fun u j => (1-u) * y0 j + u * t0 j ^ 2 with hy2
  have g2 : ∀ u ∈ Set.Icc (0:ℝ) 1, Good t0 (y2 u) 1 := by
    intro u hu
    refine ⟨zero_le_one, fun j hj => ?_, dec0, fun a b c ha hab hbc => ?_⟩
    · have : 0 ≤ y2 u j := add_nonneg (mul_nonneg (by linarith [hu.2]) (y0pos j hj).le)
        (mul_nonneg hu.1 (sq_nonneg _))
      linarith
    · have e : D3 t0 (y2 u) a b c
          = (1-u) * D3 t0 y0 a b c + u * D3 t0 (fun j => t0 j ^ 2) a b c := by
        simp only [D3, hy2]; ring
      rw [e]
      have h1 := turn0 a b c ha hab hbc
      have h2 := sq_turn dec0 a b c ha hab hbc
      rcases hu.1.lt_or_eq with h | h
      · have := mul_neg_of_pos_of_neg h h2
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) h1.le
        linarith
      · rw [← h]; simpa using h1
  set t3 : ℝ → ZMod n → ℝ := fun u j => (1-u) * t0 j + u * τ j with ht3
  have g3 : ∀ u ∈ Set.Icc (0:ℝ) 1, Good (t3 u) (fun j => t3 u j ^ 2) 1 := by
    intro u hu
    have dec : ∀ j k : ZMod n, 0 < j.val → j.val < k.val → t3 u k < t3 u j := by
      intro j k hj hjk
      have h1 := dec0 j k hj hjk
      have h2 := tau_dec j k hj hjk
      simp only [ht3]
      rcases hu.1.lt_or_eq with h | h
      · have := mul_lt_mul_of_pos_left h2 h
        have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hu.2)
        linarith
      · rw [← h]; simpa using h1
    exact ⟨zero_le_one, fun j _ => by positivity, dec, sq_turn dec⟩
  have end3 : ∀ x, 0 ≤ W (wc (poly (t3 1) (fun j => t3 1 j ^ 2) 1)) x := by
    have e : t3 1 = τ := by funext j; simp [ht3]
    rw [e, poly_reg hn]; exact reg_psd hn
  have end2 : ∀ x, 0 ≤ W (wc (poly (t3 0) (fun j => t3 0 j ^ 2) 1)) x := by
    refine transfer_wc hn (fun u => poly (t3 u) (fun j => t3 u j ^ 2) 1) ?_
      (fun u hu => poly_convex hn (g3 u hu)) end3
    intro j
    have c : ∀ j : ZMod n, Continuous (fun u => t3 u j) := fun j => by
      simp only [ht3]; fun_prop
    exact poly_cont _ t3 (fun u j => t3 u j ^ 2) (fun _ => 1) (fun j _ => (c j).continuousOn)
      (fun j _ => ((c j).pow 2).continuousOn) continuousOn_const g3 j
  have end1 : ∀ x, 0 ≤ W (wc (poly t0 (y2 0) 1)) x := by
    refine transfer_wc hn (fun u => poly t0 (y2 u) 1) ?_ (fun u hu => poly_convex hn (g2 u hu)) ?_
    · intro j
      have c : ∀ j : ZMod n, Continuous (fun u => y2 u j) := fun j => by
        simp only [hy2]; fun_prop
      exact poly_cont _ (fun _ => t0) y2 (fun _ => 1) (fun _ _ => continuousOn_const)
        (fun j _ => (c j).continuousOn) continuousOn_const g2 j
    · have e : y2 1 = fun j => t0 j ^ 2 := by funext j; simp [hy2]
      have e' : t3 0 = t0 := by funext j; simp [ht3]
      rw [e]; rw [e'] at end2; exact end2
  have end0 : ∀ x, 0 ≤ W (wc (poly t0 y0 0)) x := by
    refine transfer_wc hn (fun u => poly t0 y0 u) ?_ (fun u hu => poly_convex hn (g1 u hu)) ?_
    · intro j
      exact poly_cont _ (fun _ => t0) (fun _ => y0) (fun u => u) (fun _ _ => continuousOn_const)
        (fun _ _ => continuousOn_const) continuousOn_id g1 j
    · have e : y2 0 = y0 := by funext j; simp [hy2]
      rw [e] at end1; exact end1
  -- the first polygon of the deformation is an affine image of `p`
  set P := poly t0 y0 0 with hP
  have P0c : Convex' P := poly_convex hn (g1 0 (by simp))
  let G : ℂ →ₗ[ℝ] ℂ :=
    ((-2 * d.re) • Complex.reLm + (-2 * d.im) • Complex.imLm).smulRight 1
      + (d.im • Complex.reLm - d.re • Complex.imLm).smulRight Complex.I
  have Pa : ∀ j, P j = Complex.I + G (p j - p 0) := by
    intro j
    by_cases h : j = 0
    · simp [hP, poly, h]
    have Hj := (Hpos j h).ne'
    simp only [hP, poly, ite_eq_right h, add_zero]
    apply Complex.ext
    · simp only [G, ht0, hy0, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, Complex.reLm_coe, Complex.imLm_coe, Complex.add_re,
        Complex.smul_re, Complex.one_re, Complex.I_re, smul_eq_mul, mul_zero, add_zero, mul_one,
        zero_add]
      field_simp
      ring
    · simp only [G, hy0, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, Complex.reLm_coe, Complex.imLm_coe, Complex.add_im,
        Complex.smul_im, Complex.one_im, Complex.I_im, smul_eq_mul, mul_zero, mul_one,
        zero_add]
      field_simp
      simp only [hH, cr]; ring
  have wP : Proper P w := by
    refine ⟨hw.symm, hw.edge, hw.diag, fun i => ?_⟩
    have e : ∀ j, w i j • (P j - P i) = G (w i j • (p j - p i)) := by
      intro j
      rw [map_smul, Pa j, Pa i, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    simp only [e, ← map_sum, hw.equil, map_zero]
  have wQ := wc_proper hn P0c
  set ws : ℝ → ZMod n → ZMod n → ℝ := fun u i j => (1-u) * w i j + u * wc P i j with hws
  have props : ∀ u ∈ Set.Icc (0:ℝ) 1, Proper P (ws u) := by
    intro u hu
    have mix : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1-u) * a + u * b := by
      intro a b ha hb
      rcases hu.1.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) ha.le) (mul_pos h hb)
      · rw [← h]; simpa using ha
    refine ⟨fun i j => by simp only [hws, wP.symm i j, wQ.symm i j], fun i => ?_,
      fun i j h => ?_, fun i => ?_⟩
    · exact mix _ _ (wP.edge i) (wQ.edge i)
    · have := mix (-w i j) (-wc P i j) (neg_pos.mpr (wP.diag i j h))
        (neg_pos.mpr (wQ.diag i j h))
      simp only [hws]; linarith
    · simp only [hws, add_smul, mul_smul, sum_add_distrib, ← smul_sum, wP.equil, wQ.equil,
        smul_zero, add_zero]
  have fin := transfer hn (fun _ => P) ws (fun _ => continuousOn_const)
    (fun i j => by
      have : Continuous (fun u => ws u i j) := by simp only [hws]; fun_prop
      exact this.continuousOn)
    (fun _ _ => P0c) props (fun x => by
      have e : ws 1 = wc P := by funext i j; simp [hws]
      rw [e]; exact end0 x) x
  have e : ws 0 = w := by funext i j; simp [hws]
  rwa [e] at fin


/-! ### The main theorems -/

/-- Strictly convex, with either orientation: all other vertices lie strictly on the left of every
directed edge, or this holds for the mirror image. -/
def StrictlyConvex (p : ZMod n → ℂ) : Prop :=
  Convex' p ∨ Convex' (fun i => (starRingEnd ℂ) (p i))

/-- The Coulomb potential of a polygon in an arbitrary inner product space. -/
noncomputable def Eg {F : Type*} [NormedAddCommGroup F] (q : ZMod n → ℝ) (Q : ZMod n → F) : ℝ :=
  (∑ i, ∑ j, if Diag i j then q i * q j / ‖Q i - Q j‖ else 0) / 2

lemma Eg_complex (q : ZMod n → ℝ) (p : ZMod n → ℂ) : Eg q p = E q p := rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma minimal_ccw (hn : 4 ≤ n) (p : ZMod n → ℂ) (hp : Convex' p) (q : ZMod n → ℝ)
    (hq : ∀ i, 0 < q i) (hc : Critical q p) (Q : ZMod n → F)
    (hQ : ∀ i, ‖Q (i+1) - Q i‖ = ‖p (i+1) - p i‖) (hcol : ∀ i j, Diag i j → Q i ≠ Q j) :
    E q p ≤ Eg q Q ∧ (Eg q Q = E q p → ∀ i j, ‖Q i - Q j‖ = ‖p i - p j‖) := by
  obtain ⟨t, t0, ht⟩ := stress hn hp q hq hc
  set w := mk (co q p) t with hw
  have co0 : ∀ i j, ¬ Diag i j → co q p i j = 0 := fun i j h => ite_eq_right h
  have copos : ∀ i j, Diag i j → 0 < co q p i j := by
    intro i j h
    rw [co, ite_eq_left h]
    have : p i - p j ≠ 0 := sub_ne_zero.mpr (inj hn hp h.1.symm)
    have := norm_pos_iff.mpr this
    have := hq i; have := hq j
    positivity
  have wsymm : ∀ i j, w i j = w j i := mk_symm _ (co_comm q p) _
  have equil : ∀ i, ∑ j, w i j • (p j - p i) = 0 := by
    intro i
    rw [hw, mk_sum, ht i]; abel
  have prop : Proper p w := ⟨wsymm, fun i => by rw [hw, mk_edge hn _ _ co0]; exact t0 i,
    fun i j h => by rw [hw, mk_diag _ _ h]; exact neg_neg_of_pos (copos i j h), equil⟩
  -- the stress energy vanishes at `p`
  have zero : ∀ f : ℂ →ₗ[ℝ] ℝ, W w (fun i => f (p i)) = 0 := by
    intro f
    rw [W_eq w wsymm]
    have : ∀ i, lap w (fun i => f (p i)) i = 0 := by
      intro i
      have e : ∀ j, w i j * (f (p i) - f (p j)) = -f (w i j • (p j - p i)) := by
        intro j; rw [map_smul, map_sub, smul_eq_mul]; ring
      simp only [lap, e, sum_neg_distrib, ← map_sum, equil, map_zero, neg_zero]
    simp [this]
  have Sp : ∑ i, ∑ j, w i j * ‖p i - p j‖^2 = 0 := by
    have e : ∀ i j, w i j * ‖p i - p j‖^2
        = w i j * ((p i).re - (p j).re)^2 + w i j * ((p i).im - (p j).im)^2 := by
      intro i j
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    simp only [e, sum_add_distrib]
    have h1 := zero Complex.reLm
    have h2 := zero Complex.imLm
    simp only [W, Complex.reLm_coe, Complex.imLm_coe] at h1 h2
    rw [h1, h2, add_zero]
  -- and it is nonnegative at `Q`
  have SQ : 0 ≤ ∑ i, ∑ j, w i j * ‖Q i - Q j‖^2 := by
    set b := stdOrthonormalBasis ℝ F with hb
    have e : ∀ i j, w i j * ‖Q i - Q j‖^2
        = ∑ k, w i j * (inner ℝ (b k) (Q i) - inner ℝ (b k) (Q j))^2 := by
      intro i j
      rw [← b.sum_sq_inner_right (Q i - Q j), mul_sum]
      exact sum_congr rfl fun k _ => by rw [inner_sub_right]
    have e2 : ∑ i, ∑ j, w i j * ‖Q i - Q j‖^2 = ∑ k, W w (fun i => inner ℝ (b k) (Q i)) := by
      simp only [e, W]
      symm
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [e2]
    exact sum_nonneg fun k _ => connelly hn p hp w prop _
  have diff : ∑ i, ∑ j, co q p i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2) ≤ 0 := by
    have key : ∀ i j, w i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2)
        = -(co q p i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2)) := by
      intro i j
      have z : ∀ i, ‖Q i - Q (i+1)‖^2 - ‖p i - p (i+1)‖^2 = 0 := fun i => by
        rw [norm_sub_rev, hQ, norm_sub_rev (p i), sub_self]
      by_cases h1 : j = i+1
      · rw [h1, z, mul_zero, mul_zero, neg_zero]
      by_cases h2 : i = j+1
      · rw [norm_sub_rev (Q i), norm_sub_rev (p i), h2, z, mul_zero, mul_zero, neg_zero]
      rw [hw]; unfold mk; rw [ite_eq_right h1, ite_eq_right h2]; ring
    have : ∑ i, ∑ j, w i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2)
        = (∑ i, ∑ j, w i j * ‖Q i - Q j‖^2) - ∑ i, ∑ j, w i j * ‖p i - p j‖^2 := by
      simp only [mul_sub, sum_sub_distrib]
    simp only [key, sum_neg_distrib] at this
    linarith
  -- convexity of `x ↦ x^(-1/2)`
  set R : ZMod n → ZMod n → ℝ := fun i j =>
    (if Diag i j then q i * q j / ‖Q i - Q j‖ else 0)
      - (if Diag i j then q i * q j / ‖p i - p j‖ else 0)
      + co q p i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2) / 2 with hR
  have Rform : ∀ i j, Diag i j → R i j = q i * q j *
      ((‖Q i - Q j‖ - ‖p i - p j‖)^2 * (‖Q i - Q j‖ + 2 * ‖p i - p j‖)
        / (2 * ‖p i - p j‖^3 * ‖Q i - Q j‖)) := by
    intro i j h
    have d0 : ‖p i - p j‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj hn hp h.1.symm))
    have D0 : ‖Q i - Q j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hcol i j h))
    simp only [hR, co, ite_eq_left h]
    field_simp
    ring
  have R0 : ∀ i j, 0 ≤ R i j := by
    intro i j
    by_cases h : Diag i j
    · rw [Rform i j h]
      have := hq i; have := hq j
      positivity
    · simp [hR, co, h]
  have sumR : ∑ i, ∑ j, R i j = 2 * (Eg q Q - E q p)
      + (∑ i, ∑ j, co q p i j * (‖Q i - Q j‖^2 - ‖p i - p j‖^2)) / 2 := by
    simp only [hR, sum_add_distrib, sum_sub_distrib, ← sum_div, Eg, E]; ring
  have Rsum0 : 0 ≤ ∑ i, ∑ j, R i j := sum_nonneg fun i _ => sum_nonneg fun j _ => R0 i j
  refine ⟨by linarith, fun heq i j => ?_⟩
  have z : ∑ i, ∑ j, R i j = 0 := by
    rw [heq, sub_self, mul_zero, zero_add] at sumR
    linarith
  have diag : ∀ i j, Diag i j → ‖Q i - Q j‖ = ‖p i - p j‖ := by
    intro i j h
    have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => R0 i j)).mp z i
      (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => R0 i j)).mp h1 j (mem_univ _)
    rw [Rform i j h] at h2
    have d0 : 0 < ‖p i - p j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (inj hn hp h.1.symm))
    have D0 : 0 < ‖Q i - Q j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcol i j h))
    have qq : q i * q j ≠ 0 := (mul_pos (hq i) (hq j)).ne'
    have h3 := (mul_eq_zero.mp h2).resolve_left qq
    rw [div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · have h4 := (mul_eq_zero.mp h3).resolve_right (by positivity)
      exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4)
    · exact absurd h3 (by positivity)
  by_cases h0 : j = i
  · simp [h0]
  by_cases h1 : j = i+1
  · rw [h1, norm_sub_rev, hQ, norm_sub_rev]
  by_cases h2 : i = j+1
  · rw [h2, hQ]
  exact diag i j ⟨h0, h1, h2⟩

omit [FiniteDimensional ℝ F] in
lemma Eg_congr (q : ZMod n → ℝ) (p : ZMod n → ℂ) (Q : ZMod n → F)
    (h : ∀ i j, ‖Q i - Q j‖ = ‖p i - p j‖) : Eg q Q = E q p := by
  unfold Eg E; simp only [h]

lemma conj_norm (a b : ℂ) : ‖(starRingEnd ℂ) a - (starRingEnd ℂ) b‖ = ‖a - b‖ := by
  rw [← map_sub, RCLike.norm_conj]

lemma E_conj (q : ZMod n → ℝ) (p : ZMod n → ℂ) :
    E q (fun i => (starRingEnd ℂ) (p i)) = E q p := by
  unfold E; simp only [conj_norm]

lemma Critical_conj (q : ZMod n → ℝ) (p : ZMod n → ℂ) (h : Critical q p) :
    Critical q (fun i => (starRingEnd ℂ) (p i)) := by
  intro v hv
  have inn : ∀ a b : ℂ, inner ℝ a ((starRingEnd ℂ) b) = inner ℝ ((starRingEnd ℂ) a) b := by
    intro a b; simp [Complex.inner]
  have := h (fun i => (starRingEnd ℂ) (v i)) (fun i => by
    rw [← map_sub, inn, map_sub]; exact hv i)
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have e : (fun k => (starRingEnd ℂ) (p k) + t • v k)
      = fun k => (starRingEnd ℂ) (p k + t • (starRingEnd ℂ) (v k)) := by
    funext k
    rw [map_add, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
  change E q _ = E q _
  rw [e, E_conj]

/-- **Minimality.** A strictly convex critical configuration of the Coulomb potential with positive
charges has the smallest potential among all closed polygons with the same edge lengths and without
collisions of non-neighbouring vertices, in any finite dimensional Euclidean space, and only
congruent polygons attain the same value. -/
theorem coulomb_minimum (hn : 4 ≤ n) (p : ZMod n → ℂ) (hp : StrictlyConvex p)
    (q : ZMod n → ℝ) (hq : ∀ i, 0 < q i) (hc : Critical q p) (Q : ZMod n → F)
    (hQ : ∀ i, ‖Q (i+1) - Q i‖ = ‖p (i+1) - p i‖) (hcol : ∀ i j, Diag i j → Q i ≠ Q j) :
    E q p ≤ Eg q Q ∧ (Eg q Q = E q p ↔ ∀ i j, ‖Q i - Q j‖ = ‖p i - p j‖) := by
  have main : E q p ≤ Eg q Q ∧ (Eg q Q = E q p → ∀ i j, ‖Q i - Q j‖ = ‖p i - p j‖) := by
    rcases hp with hp | hp
    · exact minimal_ccw hn p hp q hq hc Q hQ hcol
    · have := minimal_ccw hn _ hp q hq (Critical_conj q p hc) Q
        (fun i => by rw [conj_norm]; exact hQ i) hcol
      simpa only [E_conj, conj_norm] using this
  exact ⟨main.1, main.2, Eg_congr q p Q⟩

lemma diag_ne (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : StrictlyConvex p) {i j : ZMod n}
    (h : Diag i j) : p i ≠ p j := by
  rcases hp with hp | hp
  · exact inj hn hp h.1.symm
  · exact fun e => inj hn hp h.1.symm (congrArg (starRingEnd ℂ) e)

/-- **Uniqueness.** Two strictly convex critical configurations with the same edge lengths are
congruent: for fixed positive charges and edge lengths, the potential has at most one critical point
in the space of strictly convex configurations. -/
theorem coulomb_unique (hn : 4 ≤ n) (p p' : ZMod n → ℂ) (hp : StrictlyConvex p)
    (hp' : StrictlyConvex p') (q : ZMod n → ℝ) (hq : ∀ i, 0 < q i) (hc : Critical q p)
    (hc' : Critical q p') (hl : ∀ i, ‖p' (i+1) - p' i‖ = ‖p (i+1) - p i‖) :
    ∀ i j, ‖p' i - p' j‖ = ‖p i - p j‖ := by
  have h1 := coulomb_minimum hn p hp q hq hc p' hl (fun i j h => diag_ne hn hp' h)
  have h2 := coulomb_minimum hn p' hp' q hq hc' p (fun i => (hl i).symm)
    (fun i j h => diag_ne hn hp h)
  rw [Eg_complex] at h1 h2
  exact h1.2.mp (le_antisymm h2.1 h1.1)

/-! ### The hypotheses can be met: the regular polygon with equal charges -/

lemma critical_of_stress (hn : 4 ≤ n) {p : ZMod n → ℂ} (hp : Convex' p) (q : ZMod n → ℝ) (s : ℝ)
    (h : ∀ k, (∑ j, co q p k j • (p j - p k))
      = s • (p (k+1) - p k) + s • (p (k-1) - p k)) : Critical q p := by
  intro v hv
  have d := deriv_E hn hp q v
  have z : L q p v = 0 := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    simp only [L_single, h, inner_add_left, real_inner_smul_left, sum_add_distrib, ← mul_sum]
    have sh : ∑ k, inner ℝ (p (k-1) - p k) (v k)
        = ∑ k, inner ℝ (p k - p (k+1)) (v (k+1)) := by
      symm
      refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => ?_)
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [sh, ← mul_add, ← sum_add_distrib]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
    have := hv k
    rw [inner_sub_right] at this
    rw [← neg_sub (p (k+1)), inner_neg_left]
    linarith
  change HasDerivAt _ (L q p v) 0 at d
  rwa [z] at d

lemma reg_critical (hn : 4 ≤ n) : Critical (fun _ => 1) (reg : ZMod n → ℂ) := by
  set c := χ (1 : ZMod n) with hc
  have s0 : 0 < c.im := sin_one hn
  have un : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, χ_norm, one_pow]
  have c1 : c.re < 1 := by nlinarith [mul_pos s0 s0]
  set f : ZMod n → ℝ := fun m => co (fun _ => 1) reg 0 m with hf
  have dist : ∀ k j : ZMod n, ‖reg k - reg j‖ = ‖1 - χ (j-k)‖ := by
    intro k j
    have e : reg k - reg j = (Complex.I * χ k) * (1 - χ (j-k)) := by
      unfold reg
      rw [mul_sub, mul_one, mul_assoc, ← χ_add, add_sub_cancel]
    rw [e, norm_mul, norm_mul, Complex.norm_I, χ_norm, one_mul, one_mul]
  have Dg : ∀ k j : ZMod n, Diag k j ↔ Diag 0 (j-k) := by
    intro k j
    have a : j - k ≠ 0 ↔ j ≠ k := sub_ne_zero
    have b : j - k ≠ 0 + 1 ↔ j ≠ k + 1 := by
      rw [zero_add, ne_eq, sub_eq_iff_eq_add, add_comm]
    have d : (0 : ZMod n) ≠ j - k + 1 ↔ k ≠ j + 1 := by
      refine not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    unfold Diag; rw [a, b, d]
  have cof : ∀ k j : ZMod n, co (fun _ => 1) reg k j = f (j-k) := by
    intro k j
    simp only [hf, co]
    rw [dist, dist, sub_zero]
    simp only [Dg k j]
  have fsym : ∀ m, f (-m) = f m := by
    intro m
    have h1 := cof 0 (-m)
    have h2 := cof m 0
    rw [sub_zero] at h1
    rw [zero_sub] at h2
    rw [← h2, co_comm]
  set S : ℂ := ∑ m, f m • (χ m - 1) with hS
  have Sreal : (starRingEnd ℂ) S = S := by
    rw [hS, map_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun m => ?_)
    simp only [Equiv.neg_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, map_sub, map_one,
      fsym, χ_neg]
  have Sre : S = (S.re : ℂ) := (Complex.conj_eq_iff_re.mp Sreal).symm
  have radial : ∀ k : ZMod n, ∑ j, co (fun _ => 1) reg k j • (reg j - reg k) = reg k * S := by
    intro k
    rw [hS, mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun m => ?_)
    simp only [Equiv.coe_addLeft, cof, add_sub_cancel_left]
    unfold reg
    rw [χ_add, Complex.real_smul, Complex.real_smul]; ring
  have edges : ∀ k : ZMod n, (reg (k+1) - reg k) + (reg (k-1) - reg k)
      = reg k * ((2 * c.re - 2 : ℝ) : ℂ) := by
    intro k
    have e : c + (starRingEnd ℂ) c = ((2 * c.re : ℝ) : ℂ) := Complex.add_conj c
    have p1 : reg (k+1) = reg k * c := by unfold reg; rw [χ_add, hc, mul_assoc]
    have m1 : reg (k-1) = reg k * (starRingEnd ℂ) c := by
      unfold reg; rw [sub_eq_add_neg, χ_add, χ_neg, hc, mul_assoc]
    rw [p1, m1, Complex.ofReal_sub, ← e]; push_cast; ring
  refine critical_of_stress hn (reg_convex hn) _ (S.re / (2 * c.re - 2)) (fun k => ?_)
  rw [radial, ← smul_add, edges, Complex.real_smul]
  have nz : (2 * c.re - 2 : ℝ) ≠ 0 := by intro h; linarith
  have e : ((S.re / (2 * c.re - 2) : ℝ) : ℂ) * (reg k * ((2 * c.re - 2 : ℝ) : ℂ))
      = reg k * (S.re : ℂ) := by
    rw [mul_left_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ nz]
  rw [e, ← Sre]

/-- For every `n ≥ 4` there is data satisfying all hypotheses of `coulomb_minimum`. -/
theorem hypotheses_can_be_met (hn : 4 ≤ n) :
    StrictlyConvex (reg : ZMod n → ℂ) ∧ Critical (fun _ => 1) (reg : ZMod n → ℂ) ∧
      (∀ i j : ZMod n, Diag i j → reg i ≠ reg j) :=
  ⟨Or.inl (reg_convex hn), reg_critical hn,
    fun _ _ h => diag_ne hn (Or.inl (reg_convex hn)) h⟩

/-- A counterclockwise weakly convex polygon with positive charges and distinct non-neighbouring
vertices is not critical if it has a flat vertex and some vertex off the line of that vertex. -/
lemma flat_not_critical (hn : 4 ≤ n) (p : ZMod n → ℂ) (q : ZMod n → ℝ) (hq : ∀ i, 0 < q i)
    (hd : ∀ i j, Diag i j → p i ≠ p j)
    (hw : ∀ i j, 0 ≤ cr (p (i+1) - p i) (p j - p i))
    (i : ZMod n) (s : ℝ) (hs : p (i-1) - p i = -(s • (p (i+1) - p i)))
    (hj : ∃ j, Diag i j ∧ 0 < cr (p (i+1) - p i) (p j - p i)) : ¬ Critical q p := by
  intro hc
  set u := p (i+1) - p i with hu
  set v : ZMod n → ℂ := Pi.single i (Complex.I * u) with hv
  have inn : ∀ z : ℂ, inner ℝ z (Complex.I * u) = cr u z := by
    intro z; simp [Complex.inner, cr]; ring
  have uu : inner ℝ u (Complex.I * u) = (0:ℝ) := by rw [inn]; simp [cr]; ring
  have con : ∀ k, ⟪p (k+1) - p k, v (k+1) - v k⟫ = 0 := by
    intro k
    rw [inner_sub_right, hv]
    simp only [Pi.single_apply]
    have a : inner ℝ (p (k+1) - p k) (if k+1 = i then Complex.I * u else 0) = (0:ℝ) := by
      split_ifs with h
      · have e : k = i - 1 := by rw [← h]; ring
        have : p (k+1) - p k = s • u := by
          rw [h, e, ← neg_sub, hs, neg_neg]
        rw [this, real_inner_smul_left, uu, mul_zero]
      · simp
    have b : inner ℝ (p (k+1) - p k) (if k = i then Complex.I * u else 0) = (0:ℝ) := by
      split_ifs with h
      · rw [h, ← hu, uu]
      · simp
    rw [a, b, sub_zero]
  have d : HasDerivAt (fun t : ℝ => E q (fun k => p k + t • v k)) (L q p v) 0 := by
    change HasDerivAt _ ((∑ i, ∑ j, -(co q p i j * ⟪p i - p j, v i - v j⟫)) / 2) 0
    unfold E
    apply HasDerivAt.div_const
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    by_cases h : Diag i j
    · simp only [ite_eq_left h, co]
      have ha : p i - p j ≠ 0 := sub_ne_zero.mpr (hd i j h)
      have := (hasDeriv_inv_norm _ (v i - v j) ha).const_mul (q i * q j)
      have e : (fun t : ℝ => q i * q j / ‖(p i + t • v i) - (p j + t • v j)‖)
          = fun t => q i * q j * ‖(p i - p j) + t • (v i - v j)‖⁻¹ := by
        funext t
        rw [div_eq_mul_inv, smul_sub]; congr 3; abel
      rw [e]
      convert this using 1
      ring
    · simp only [ite_eq_right h, co, zero_mul, neg_zero]
      exact hasDerivAt_const _ _
  have z : L q p v = 0 := d.unique (hc v con)
  rw [hv, L_single, inn] at z
  have lin : cr u (∑ j, co q p i j • (p j - p i)) = ∑ j, co q p i j * cr u (p j - p i) := by
    let f : ℂ →ₗ[ℝ] ℝ := u.re • Complex.imLm - u.im • Complex.reLm
    have hf : ∀ z, f z = cr u z := fun z => by simp [f, cr]
    rw [← hf, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, hf, smul_eq_mul]
  rw [lin] at z
  have nn : ∀ j, 0 ≤ co q p i j := by
    intro j; unfold co; split_ifs
    · have := hq i; have := hq j; positivity
    · exact le_rfl
  obtain ⟨j, hdj, hpos⟩ := hj
  have cp : 0 < co q p i j := by
    rw [co, ite_eq_left hdj]
    have := norm_pos_iff.mpr (sub_ne_zero.mpr (hd i j hdj))
    have := hq i; have := hq j; positivity
  have : 0 < ∑ j, co q p i j * cr u (p j - p i) :=
    sum_pos' (fun k _ => mul_nonneg (nn k) (hw i k)) ⟨j, mem_univ _, mul_pos cp hpos⟩
  linarith

/-! ### Flat angles: the closure of the convex configurations -/

/-- Convex in the closed sense: flat angles are allowed. -/
def WeaklyConvex (p : ZMod n → ℂ) : Prop :=
  (∀ i j, 0 ≤ cr (p (i+1) - p i) (p j - p i)) ∨
    (∀ i j, 0 ≤ cr ((starRingEnd ℂ) (p (i+1)) - (starRingEnd ℂ) (p i))
      ((starRingEnd ℂ) (p j) - (starRingEnd ℂ) (p i)))

/-- For every edge some vertex lies off the line of that edge. -/
def NotCollinear (p : ZMod n → ℂ) : Prop :=
  ∀ i, ∃ j, cr (p (i+1) - p i) (p j - p i) ≠ 0

lemma exists_mul_of_cr_eq_zero {u x : ℂ} (u0 : u ≠ 0) (h : cr u x = 0) :
    ∃ t : ℝ, x = (t:ℂ) * u := by
  refine ⟨(x / u).re, ?_⟩
  have im : (x / u).im = 0 := by
    have : x.im * u.re - x.re * u.im = 0 := by unfold cr at h; linarith
    rw [Complex.div_im, ← sub_div, this, zero_div]
  have : (((x/u).re : ℝ) : ℂ) = x / u :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, im])
  rw [this, div_mul_cancel₀ _ u0]

/-- A weakly convex polygon without flat vertices, whose non-neighbouring vertices are distinct,
is strictly convex. -/
lemma convex_of_turns (hn : 4 ≤ n) {p : ZMod n → ℂ} (hd : ∀ i j, Diag i j → p i ≠ p j)
    (hw : ∀ i j, 0 ≤ cr (p (i+1) - p i) (p j - p i))
    (ht : ∀ i, 0 < cr (p (i+1) - p i) (p (i-1) - p i)) : Convex' p := by
  intro i j h1 h2
  refine lt_of_le_of_ne (hw i j) (fun h0 => ?_)
  have T := ht i
  have u0 : p (i+1) - p i ≠ 0 := by
    intro h; rw [h] at T; simp [cr] at T
  obtain ⟨t, xt⟩ := exists_mul_of_cr_eq_zero u0 h0.symm
  have h3 : j ≠ i - 1 := by
    intro h; rw [h] at h0; exact T.ne h0
  have T1 := ht (i+1)
  rw [add_sub_cancel_right] at T1
  have h4 : j ≠ i + 1 + 1 := by
    intro h
    rw [h] at h0
    have e : cr (p (i+1+1) - p (i+1)) (p i - p (i+1))
        = cr (p (i+1) - p i) (p (i+1+1) - p i) := by simp [cr]; ring
    rw [e, ← h0] at T1
    exact lt_irrefl _ T1
  have hD : Diag i j := ⟨h1, h2, fun h => h3 (by rw [h]; ring)⟩
  have hD1 : Diag (i+1) j := ⟨h2, h4, fun h => h1 (add_right_cancel h).symm⟩
  have t0 : 0 ≤ t := by
    have := hw (i-1) j
    rw [sub_add_cancel] at this
    have e : cr (p i - p (i-1)) (p j - p (i-1)) = cr (p j - p i) (p (i-1) - p i) := by
      simp [cr]; ring
    have e2 : ∀ z : ℂ, cr ((t:ℂ) * (p (i+1) - p i)) z = t * cr (p (i+1) - p i) z := by
      intro z; simp [cr]; ring
    rw [e, xt, e2] at this
    exact nonneg_of_mul_nonneg_left this T
  have t1 : t ≤ 1 := by
    have := hw (i+1) j
    have e : p j - p (i+1) = (p j - p i) - (p (i+1) - p i) := by ring
    have e2 : ∀ z : ℂ, cr z ((t:ℂ) * (p (i+1) - p i) - (p (i+1) - p i))
        = (1 - t) * cr z (p i - p (i+1)) := by
      intro z; simp [cr]; ring
    rw [e, xt, e2] at this
    linarith [nonneg_of_mul_nonneg_left this T1]
  have tpos : 0 < t := by
    refine lt_of_le_of_ne t0 (fun h => ?_)
    rw [← h, Complex.ofReal_zero, zero_mul] at xt
    exact hd i j hD (sub_eq_zero.mp xt).symm
  have tlt : t < 1 := by
    refine lt_of_le_of_ne t1 (fun h => ?_)
    rw [h, Complex.ofReal_one, one_mul] at xt
    exact hd (i+1) j hD1 (sub_left_inj.mp xt).symm
  have ei : p i - p j = -((t:ℂ) * (p (i+1) - p i)) := by rw [← xt]; ring
  have ei1 : p (i+1) - p j = ((1 - t : ℝ) : ℂ) * (p (i+1) - p i) := by
    push_cast; rw [sub_mul, one_mul, ← xt]; ring
  have v0 : cr (p (j+1) - p j) (p (i+1) - p i) = 0 := by
    have a := hw j i
    have b := hw j (i+1)
    have ea : ∀ z u : ℂ, cr z (-((t:ℂ) * u)) = -(t * cr z u) := by
      intro z u; simp [cr]; ring
    have eb : ∀ z u : ℂ, cr z (((1 - t : ℝ) : ℂ) * u) = (1 - t) * cr z u := by
      intro z u; simp [cr]; ring
    rw [ei, ea] at a
    rw [ei1, eb] at b
    have a' : cr (p (j+1) - p j) (p (i+1) - p i) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) tpos
    exact le_antisymm a' (nonneg_of_mul_nonneg_right b (by linarith))
  have y0 : cr (p (j-1) - p j) (p (i+1) - p i) = 0 := by
    have a := hw (j-1) i
    have b := hw (j-1) (i+1)
    rw [sub_add_cancel] at a b
    have e : ∀ k, p k - p (j-1) = (p k - p j) - (p (j-1) - p j) := fun k => by ring
    have e0 : p j - p (j-1) = -(p (j-1) - p j) := by ring
    have ea : ∀ y u : ℂ, cr (-y) (-((t:ℂ) * u) - y) = t * cr y u := by
      intro y u; simp [cr]; ring
    have eb : ∀ y u : ℂ, cr (-y) (((1 - t : ℝ) : ℂ) * u - y) = -((1 - t) * cr y u) := by
      intro y u; simp [cr]; ring
    rw [e0, e i, ei, ea] at a
    rw [e0, e (i+1), ei1, eb] at b
    have b' : cr (p (j-1) - p j) (p (i+1) - p i) ≤ 0 :=
      nonpos_of_mul_nonpos_right (a := 1 - t) (by linarith) (by linarith)
    exact le_antisymm b' (nonneg_of_mul_nonneg_right a tpos)
  have Tj := ht j
  have pl : ∀ v y u : ℂ, (cr v y : ℂ) * u = (cr u y : ℂ) * v + (cr v u : ℂ) * y := by
    intro v y u; apply Complex.ext <;> simp [cr] <;> ring
  have anti : ∀ a b : ℂ, cr a b = - cr b a := by intro a b; simp [cr]; ring
  have := pl (p (j+1) - p j) (p (j-1) - p j) (p (i+1) - p i)
  rw [v0, anti (p (i+1) - p i), y0] at this
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, add_zero] at this
  exact Tj.ne' (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right u0))

/-- The counterclockwise case of `strictlyConvex_of_critical`. -/
lemma convex_of_critical (hn : 4 ≤ n) (p : ZMod n → ℂ) (q : ZMod n → ℝ) (hq : ∀ i, 0 < q i)
    (hc : Critical q p) (he : ∀ i, p (i+1) ≠ p i) (hd : ∀ i j, Diag i j → p i ≠ p j)
    (hw : ∀ i j, 0 ≤ cr (p (i+1) - p i) (p j - p i)) (hnc : NotCollinear p) : Convex' p := by
  apply convex_of_turns hn hd hw
  intro i
  refine lt_of_le_of_ne (hw i (i-1)) (fun h0 => ?_)
  obtain ⟨t, xt⟩ := exists_mul_of_cr_eq_zero (sub_ne_zero.mpr (he i)) h0.symm
  obtain ⟨j, hj⟩ := hnc i
  have jp : 0 < cr (p (i+1) - p i) (p j - p i) := lt_of_le_of_ne (hw i j) (Ne.symm hj)
  have hD : Diag i j := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply hj; rw [h]; simp [cr]
    · intro h; apply hj; rw [h]; simp [cr]; ring
    · intro h; apply hj
      have : j = i - 1 := by rw [h]; ring
      rw [this, ← h0]
  refine flat_not_critical hn p q hq hd hw i (-t) ?_ ⟨j, hD, jp⟩ hc
  rw [xt, Complex.real_smul]; push_cast; ring

/-- A weakly convex critical configuration that is not collinear and has no collisions is
strictly convex. -/
theorem strictlyConvex_of_critical (hn : 4 ≤ n) (p : ZMod n → ℂ) (q : ZMod n → ℝ)
    (hq : ∀ i, 0 < q i) (hc : Critical q p) (he : ∀ i, p (i+1) ≠ p i)
    (hd : ∀ i j, Diag i j → p i ≠ p j) (hw : WeaklyConvex p) (hnc : NotCollinear p) :
    StrictlyConvex p := by
  rcases hw with hw | hw
  · exact Or.inl (convex_of_critical hn p q hq hc he hd hw hnc)
  · refine Or.inr (convex_of_critical hn _ q hq (Critical_conj q p hc)
      (fun i h => he i ((starRingEnd ℂ).injective h))
      (fun i j h e => hd i j h ((starRingEnd ℂ).injective e)) hw (fun i => ?_))
    obtain ⟨j, hj⟩ := hnc i
    refine ⟨j, fun h => hj ?_⟩
    have e : ∀ a b : ℂ, cr ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = - cr a b := by
      intro a b; simp [cr]; ring
    rw [← map_sub, ← map_sub, e] at h
    exact neg_eq_zero.mp h

/-- **Uniqueness with flat angles allowed.** -/
theorem coulomb_unique_weak (hn : 4 ≤ n) (p p' : ZMod n → ℂ) (q : ZMod n → ℝ)
    (hq : ∀ i, 0 < q i) (hc : Critical q p) (hc' : Critical q p') (he : ∀ i, p (i+1) ≠ p i)
    (hd : ∀ i j, Diag i j → p i ≠ p j) (hd' : ∀ i j, Diag i j → p' i ≠ p' j)
    (hw : WeaklyConvex p) (hw' : WeaklyConvex p') (hnc : NotCollinear p) (hnc' : NotCollinear p')
    (hl : ∀ i, ‖p' (i+1) - p' i‖ = ‖p (i+1) - p i‖) : ∀ i j, ‖p' i - p' j‖ = ‖p i - p j‖ := by
  have he' : ∀ i, p' (i+1) ≠ p' i := by
    intro i h
    have := hl i
    rw [h, sub_self, norm_zero] at this
    exact he i (sub_eq_zero.mp (norm_eq_zero.mp this.symm))
  exact coulomb_unique hn p p' (strictlyConvex_of_critical hn p q hq hc he hd hw hnc)
    (strictlyConvex_of_critical hn p' q hq hc' he' hd' hw' hnc') q hq hc hc' hl

/-- The edge constraints have full rank at a strictly convex polygon of either orientation. -/
theorem constraints_full_rank_of_strictlyConvex (hn : 4 ≤ n) {p : ZMod n → ℂ}
    (hp : StrictlyConvex p) : LinearMap.range (A p) = ⊤ := by
  rcases hp with hp | hp
  · exact constraints_full_rank hn hp
  · rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp (constraints_full_rank hn hp) y
    refine ⟨fun i => (starRingEnd ℂ) (v i), ?_⟩
    rw [← hv]
    funext i
    have inn : ∀ a b : ℂ, inner ℝ a ((starRingEnd ℂ) b) = inner ℝ ((starRingEnd ℂ) a) b := by
      intro a b; simp [Complex.inner]
    change inner ℝ (p (i+1) - p i) ((starRingEnd ℂ) (v (i+1)) - (starRingEnd ℂ) (v i))
      = inner ℝ ((starRingEnd ℂ) (p (i+1)) - (starRingEnd ℂ) (p i)) (v (i+1) - v i)
    rw [← map_sub, inn, map_sub]

end AppliedTheorems.CoulombPolygonLinkage
