import Mathlib

/-!
# The decentralized feedback-gain game has exactly one Nash equilibrium

## The game

`A` is a real symmetric negative definite `n × n` matrix, `ρ_i ≥ 0`, `kbar_i > 0`.
Player `i` chooses `k_i ∈ [0, kbar_i]`, and with `K = diag k` pays
`J_i(k) = (1 + ρ_i k_i²)/2 * [(K - A)⁻¹]_ii`.

## Source

Y. Jiang, W. Cui, B. Zhang, J. Cortés, "Equilibria of Fully Decentralized Learning in Networked
Systems", 5th Annual Conference on Learning for Dynamics and Control, PMLR 211, 2023,
arXiv:2305.09002. There the game is eqs. (4) and (5), existence of a pure equilibrium is
Theorem 1, and uniqueness for symmetric strictly diagonally dominant `A` with negative diagonal is
stated as Conjecture 1 (proved there for two players with `ρ = 0`). The conjecture is motivated by
the numerical observation that Rosen's condition (15), `G + Gᵀ` positive definite for the Jacobian
`G` of the pseudo-gradient, always holds under that hypothesis.

## What is proved

Under `(-A).PosDef` (symmetry included), `ρ ≥ 0` and `kbar > 0`:

* `existsUnique_nash` (1): there is exactly one pure Nash equilibrium.
* `nash_unique_minimiser` (2): it is the unique minimiser over `Q = ∏ [0, kbar_i]` of
  `Ψ(k) = ∑ log (1 + ρ_i k_i²) - log det (K - A)`.
* `exact_potential`, `ordinal_potential` (2): `Ψ` is an exact potential for the costs `log J_i`,
  hence an ordinal potential for `J_i`.
* `nash_location` (3): `ρ_i = 0` gives `k_i = kbar_i`; `ρ_i > 0` gives
  `k_i ≤ min (kbar_i) (1/√ρ_i)`.
* `gradient_play_converges` (4): simultaneous projected gradient play with step
  `0 < δ < 2 / (L Jmax)`, where `L = 2 max ρ_i + λ_min(-A)⁻²` and
  `Jmax = max_i (1 + ρ_i kbar_i²) / (2 λ_min(-A))`, converges to the equilibrium from every start
  in `Q`.
* `posDef_neg_of_dominant`, `conjecture_one`: Conjecture 1 of the source, as a special case.
* `unit_step_cycle_one`, `unit_step_cycle_two` (Remark A): the update rule (21) of the source has
  step size one and need not converge. It has exact 2-cycles for one and for two players, although
  the equilibrium is unique.
* `rosen_unweighted_fails` (Remark B): condition (15) of the source fails for a two-player matrix
  satisfying the hypothesis of the conjecture (`sym2_dominant`). So the route suggested by the
  numerical observation does not prove the conjecture.
* `rosen_weighted_fails` (Remark B): for another such matrix, Rosen's test with arbitrary positive
  player weights `r`, that is positive definiteness of `[r_i G_ij + r_j G_ji]`, fails as well: no
  single `r` works at both `(0, 0)` and `(1/8, 1)`.  The counterexamples use large control weights
  (`ρ = 100` and `ρ = 3000`); whether the conditions can fail for `ρ` in `[0, 1]` is not settled here.

## What is not proved

* The cost is taken in the closed form (5) of the source. Its derivation from the expected
  infinite-horizon integral (4) of the linear system is not formalised.
* Convergence is shown for a damped rule only. No rate is given, and the step bound is not claimed
  to be optimal. The estimation of the gradient from sampled trajectories is not treated.
* Nothing is claimed for matrices `A` that are not symmetric.

## Proof idea

`det (K - A)` is affine in each `k_i`: `det (K(t) - A) = det (K - A) * (1 + (t - k_i) f_i)` with
`f_i = [(K - A)⁻¹]_ii`. This gives the potential identity, so a minimiser of `Ψ` over the compact
box `Q` is an equilibrium. Every point satisfying the first order conditions has `ρ_i k_i² < 1`,
where `k ↦ log (1 + ρ_i k²)` is convex. For two such points `p`, `q` with `d = q - p` the remaining
term is `∑ d_i (f_i(p) - f_i(q)) = dᵀ (N_p ⊙ N_q) d`, `N = (K - A)⁻¹`, which is positive for
`d ≠ 0` by the Schur product theorem. Hence the gradient of `Ψ` is strictly monotone there and the
two points agree. For (4), `N ⪯ λ⁻¹` and the Schur product theorem give
`dᵀ (N_p ⊙ N_q) d ≤ λ⁻² |d|²`, hence a descent lemma for `Ψ` with constant `L`; the steps tend to
zero and every cluster point satisfies the first order conditions.
-/

namespace AppliedTheorems.DecentralizedGainGame

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- Cost of player `i`: `(1 + ρ_i k_i²)/2 * [(K - A)⁻¹]_ii` with `K = diag k`. -/
noncomputable def J (A : Matrix ι ι ℝ) (ρ k : ι → ℝ) (i : ι) : ℝ :=
  (1 + ρ i * k i ^ 2) / 2 * (diagonal k - A)⁻¹ i i

/-- The set of action profiles `Q = ∏ [0, kbar_i]`. -/
def Q (kbar : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i => Set.Icc 0 (kbar i)

/-- Pure Nash equilibrium: an admissible profile at which no player can lower the own cost by
choosing another admissible action while the others keep theirs. -/
def IsNash (A : Matrix ι ι ℝ) (ρ kbar k : ι → ℝ) : Prop :=
  k ∈ Q kbar ∧ ∀ i, ∀ t ∈ Set.Icc 0 (kbar i), J A ρ k i ≤ J A ρ (Function.update k i t) i

/-- The potential `Ψ(k) = ∑ log (1 + ρ_i k_i²) - log det (K - A)`. -/
noncomputable def Psi (A : Matrix ι ι ℝ) (ρ k : ι → ℝ) : ℝ :=
  (∑ i, Real.log (1 + ρ i * k i ^ 2)) - Real.log (diagonal k - A).det

/-- Marginal cost `∂J_i/∂k_i`, the partial derivative of the cost of player `i` in the own action. -/
noncomputable def marginal (A : Matrix ι ι ℝ) (ρ k : ι → ℝ) (i : ι) : ℝ :=
  deriv (fun t => J A ρ (Function.update k i t) i) (k i)

/-- One round of simultaneous projected gradient play with step size `δ`. -/
noncomputable def step (A : Matrix ι ι ℝ) (ρ kbar : ι → ℝ) (δ : ℝ) (k : ι → ℝ) : ι → ℝ :=
  fun i => max 0 (min (kbar i) (k i - δ * marginal A ρ k i))

/-- Jacobian of the pseudo-gradient: `G_ij = ∂/∂k_j (∂J_i/∂k_i)`. -/
noncomputable def pseudoJacobian (A : Matrix ι ι ℝ) (ρ k : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => deriv (fun t => marginal A ρ (Function.update k j t) i) (k j)

/-- Rosen's weighted symmetrised Jacobian `[r_i G_ij + r_j G_ji]`. -/
noncomputable def weighted (A : Matrix ι ι ℝ) (ρ r k : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => r i * pseudoJacobian A ρ k i j + r j * pseudoJacobian A ρ k j i

/-- Smallest eigenvalue of a real symmetric matrix. -/
noncomputable def lamMin {B : Matrix ι ι ℝ} (hB : B.IsHermitian) : ℝ := ⨅ i, hB.eigenvalues i

/-- The constant `L = 2 max ρ_i + λ⁻²`. -/
noncomputable def lipL (ρ : ι → ℝ) (lam : ℝ) : ℝ := 2 * (⨆ i, ρ i) + lam⁻¹ ^ 2

/-- The constant `Jmax = max_i (1 + ρ_i kbar_i²) / (2 λ)`. -/
noncomputable def Jmax (ρ kbar : ι → ℝ) (lam : ℝ) : ℝ :=
  ⨆ i, (1 + ρ i * kbar i ^ 2) / (2 * lam)

variable {A : Matrix ι ι ℝ} {ρ kbar k p q : ι → ℝ}

/-! ### Linear algebra of `K - A` -/

omit [Fintype ι] [DecidableEq ι] in
lemma nonneg_of_mem (hk : k ∈ Q kbar) (i : ι) : 0 ≤ k i := (hk i (Set.mem_univ i)).1

omit [Fintype ι] in
lemma update_mem (hk : k ∈ Q kbar) {i : ι} {t : ℝ} (ht : t ∈ Set.Icc 0 (kbar i)) :
    Function.update k i t ∈ Q kbar := by
  intro j _
  rcases eq_or_ne j i with rfl | h
  · simpa using ht
  · simpa [h] using hk j (Set.mem_univ j)

omit [Fintype ι] in
lemma posDef_M (hA : (-A).PosDef) (hk : ∀ i, 0 ≤ k i) : (diagonal k - A).PosDef := by
  rw [sub_eq_add_neg]
  exact PosDef.posSemidef_add (PosSemidef.diagonal hk) hA

lemma det_M_pos (hA : (-A).PosDef) (hk : ∀ i, 0 ≤ k i) : 0 < (diagonal k - A).det :=
  (posDef_M hA hk).det_pos

lemma f_pos (hA : (-A).PosDef) (hk : ∀ i, 0 ≤ k i) (i : ι) : 0 < (diagonal k - A)⁻¹ i i :=
  (posDef_M hA hk).inv.diag_pos

lemma J_pos (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : ∀ i, 0 ≤ k i) (i : ι) :
    0 < J A ρ k i := by
  have := hρ i
  exact mul_pos (by positivity) (f_pos hA hk i)

omit [Fintype ι] in
/-- Changing `k_i` changes only row `i`. -/
lemma M_update (A : Matrix ι ι ℝ) (k : ι → ℝ) (i : ι) (t : ℝ) :
    diagonal (Function.update k i t) - A
      = (diagonal k - A).updateRow i ((diagonal k - A) i + (t - k i) • Pi.single i 1) := by
  ext a b
  rcases eq_or_ne a i with rfl | h
  · rcases eq_or_ne a b with rfl | hb
    · simp
    · simp [hb, hb.symm]
  · rcases eq_or_ne a b with rfl | hb
    · simp [h]
    · simp [h, hb]

lemma adjugate_ii {B : Matrix ι ι ℝ} (hB : B.det ≠ 0) (i : ι) :
    (B.updateRow i (Pi.single i 1)).det = B.det * B⁻¹ i i := by
  rw [← adjugate_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hB]

lemma det_update (h : (diagonal k - A).det ≠ 0) (i : ι) (t : ℝ) :
    (diagonal (Function.update k i t) - A).det
      = (diagonal k - A).det * (1 + (t - k i) * (diagonal k - A)⁻¹ i i) := by
  rw [M_update, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, adjugate_ii h]
  ring

/-- Schur complement in the form `f_i(t) = f_i / (1 + (t - k_i) f_i)`. -/
lemma f_update (h : (diagonal k - A).det ≠ 0) (i : ι) (t : ℝ)
    (ht : 1 + (t - k i) * (diagonal k - A)⁻¹ i i ≠ 0) :
    (diagonal (Function.update k i t) - A)⁻¹ i i
      = (diagonal k - A)⁻¹ i i / (1 + (t - k i) * (diagonal k - A)⁻¹ i i) := by
  have hd : (diagonal (Function.update k i t) - A).det ≠ 0 := by
    rw [det_update h]; exact mul_ne_zero h ht
  have h1 := adjugate_ii hd i
  have h2 : (diagonal (Function.update k i t) - A).updateRow i (Pi.single i 1)
      = (diagonal k - A).updateRow i (Pi.single i 1) := by
    rw [M_update, updateRow_idem]
  rw [h2, adjugate_ii h, det_update h] at h1
  rw [eq_div_iff ht]
  apply mul_left_cancel₀ h
  linear_combination -h1

lemma one_sub_mul_f_pos (hA : (-A).PosDef) (hk : ∀ i, 0 ≤ k i) (i : ι) :
    0 < 1 - k i * (diagonal k - A)⁻¹ i i := by
  have h0 : ∀ j, 0 ≤ Function.update k i 0 j := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simpa [h] using hk j
  have := det_M_pos hA h0
  rw [det_update (det_M_pos hA hk).ne'] at this
  have := (mul_pos_iff_of_pos_left (det_M_pos hA hk)).1 this
  linarith

/-- `d ⬝ (f(p) - f(q))` is the quadratic form of the Hadamard product of the two inverses. -/
lemma sum_f_sub (hA : (-A).PosDef) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∑ i, (q i - p i) * ((diagonal p - A)⁻¹ i i - (diagonal q - A)⁻¹ i i)
      = (q - p) ⬝ᵥ (((diagonal p - A)⁻¹ ⊙ (diagonal q - A)⁻¹) *ᵥ (q - p)) := by
  have hP : IsUnit (diagonal p - A).det := (det_M_pos hA hp).ne'.isUnit
  have hQ : IsUnit (diagonal q - A).det := (det_M_pos hA hq).ne'.isUnit
  have hres : (diagonal p - A)⁻¹ - (diagonal q - A)⁻¹
      = (diagonal p - A)⁻¹ * diagonal (q - p) * (diagonal q - A)⁻¹ := by
    have : diagonal (q - p) = (diagonal q - A) - (diagonal p - A) := by
      rw [sub_sub_sub_cancel_right, diagonal_sub]
      rfl
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hQ,
      nonsing_inv_mul _ hP, Matrix.mul_one, Matrix.one_mul]
  have hsym : ∀ i j, (diagonal q - A)⁻¹ j i = (diagonal q - A)⁻¹ i j := by
    intro i j
    have := (posDef_M hA hq).inv.isHermitian.apply i j
    simpa using this
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.sub_apply, hres, Matrix.mul_apply]
  simp only [mul_diagonal, mulVec, dotProduct, hadamard_apply, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsym i j]
  ring

/-! ### The potential -/

lemma Psi_update (h : 0 < (diagonal k - A).det) (i : ι) (t : ℝ)
    (ht : 0 < 1 + (t - k i) * (diagonal k - A)⁻¹ i i) :
    Psi A ρ (Function.update k i t) = Psi A ρ k
      + (Real.log (1 + ρ i * t ^ 2) - Real.log (1 + ρ i * k i ^ 2))
      - Real.log (1 + (t - k i) * (diagonal k - A)⁻¹ i i) := by
  have hsum : ∑ j, Real.log (1 + ρ j * Function.update k i t j ^ 2)
      = (∑ j, Real.log (1 + ρ j * k j ^ 2))
        + (Real.log (1 + ρ i * t ^ 2) - Real.log (1 + ρ i * k i ^ 2)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  unfold Psi
  rw [hsum, det_update h.ne', Real.log_mul h.ne' ht.ne']
  ring

lemma factor_pos (hA : (-A).PosDef) (hk : ∀ i, 0 ≤ k i) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + (t - k i) * (diagonal k - A)⁻¹ i i := by
  have h1 := one_sub_mul_f_pos hA hk i
  have h2 := mul_nonneg ht (f_pos hA hk i).le
  nlinarith

/-- `Ψ` is an exact potential for the costs `log J_i`. -/
theorem exact_potential (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : k ∈ Q kbar) (i : ι)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (kbar i)) :
    Real.log (J A ρ (Function.update k i t) i) - Real.log (J A ρ k i)
      = Psi A ρ (Function.update k i t) - Psi A ρ k := by
  have hk0 := nonneg_of_mem hk
  have hfac := factor_pos hA hk0 i ht.1
  have hf := f_pos hA hk0 i
  have h1 : (0 : ℝ) < (1 + ρ i * k i ^ 2) / 2 := by have := hρ i; positivity
  have h2 : (0 : ℝ) < (1 + ρ i * t ^ 2) / 2 := by have := hρ i; positivity
  have h3 : (0 : ℝ) < 1 + ρ i * k i ^ 2 := by linarith
  have h4 : (0 : ℝ) < 1 + ρ i * t ^ 2 := by linarith
  rw [Psi_update (det_M_pos hA hk0) i t hfac]
  unfold J
  rw [f_update (det_M_pos hA hk0).ne' i t hfac.ne', Function.update_self,
    Real.log_mul h2.ne' (div_pos hf hfac).ne', Real.log_mul h1.ne' hf.ne',
    Real.log_div hf.ne' hfac.ne', Real.log_div h3.ne' two_ne_zero,
    Real.log_div h4.ne' two_ne_zero]
  ring

/-- `Ψ` is an ordinal potential for the costs `J_i`. -/
theorem ordinal_potential (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : k ∈ Q kbar) (i : ι)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (kbar i)) :
    J A ρ (Function.update k i t) i < J A ρ k i ↔ Psi A ρ (Function.update k i t) < Psi A ρ k := by
  have h := exact_potential hA hρ hk i ht
  have h1 := J_pos hA hρ (nonneg_of_mem hk) i
  have h2 := J_pos hA hρ (nonneg_of_mem (update_mem hk ht)) i
  rw [← Real.log_lt_log_iff h2 h1, ← sub_neg, h, sub_neg]

lemma isNash_of_min (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : k ∈ Q kbar)
    (hmin : ∀ x ∈ Q kbar, Psi A ρ k ≤ Psi A ρ x) : IsNash A ρ kbar k := by
  refine ⟨hk, fun i t ht => ?_⟩
  refine not_lt.1 fun hlt => ?_
  exact absurd ((ordinal_potential hA hρ hk i ht).1 hlt) (not_lt.2 (hmin _ (update_mem hk ht)))

lemma continuousOn_f (hA : (-A).PosDef) (i : ι) :
    ContinuousOn (fun k : ι → ℝ => (diagonal k - A)⁻¹ i i) (Q kbar) := by
  intro x hx
  have hM : Continuous fun k : ι → ℝ => diagonal k - A :=
    continuous_id.matrix_diagonal.sub continuous_const
  have hinv : ContinuousAt Inv.inv (diagonal x - A) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_M_pos hA (nonneg_of_mem hx)).ne'
  have h := ContinuousAt.comp (f := fun k : ι → ℝ => diagonal k - A) hinv hM.continuousAt
  exact ((continuous_id.matrix_elem i i).continuousAt.comp h).continuousWithinAt

lemma continuousOn_Psi (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) :
    ContinuousOn (Psi A ρ) (Q kbar) := by
  refine ContinuousOn.sub ?_ ?_
  · refine (continuous_finsetSum _ fun i _ => ?_).continuousOn
    refine Continuous.log (by fun_prop) fun x => ?_
    have := hρ i
    positivity
  · refine ContinuousOn.log ?_ fun x hx => (det_M_pos hA (nonneg_of_mem hx)).ne'
    exact (continuous_id.matrix_diagonal.sub continuous_const).matrix_det.continuousOn

omit [Fintype ι] [DecidableEq ι] in
lemma isCompact_Q (kbar : ι → ℝ) : IsCompact (Q kbar) := isCompact_univ_pi fun _ => isCompact_Icc

lemma exists_min (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hkbar : ∀ i, 0 ≤ kbar i) :
    ∃ k ∈ Q kbar, ∀ x ∈ Q kbar, Psi A ρ k ≤ Psi A ρ x := by
  have hne : (Q kbar).Nonempty := ⟨0, fun i _ => ⟨le_rfl, hkbar i⟩⟩
  obtain ⟨k, hk, hmin⟩ := (isCompact_Q kbar).exists_isMinOn hne (continuousOn_Psi hA hρ)
  exact ⟨k, hk, fun x hx => hmin hx⟩

/-! ### First order conditions and uniqueness -/

/-- `∂Ψ/∂k_i`. -/
noncomputable def g (A : Matrix ι ι ℝ) (ρ k : ι → ℝ) (i : ι) : ℝ :=
  2 * ρ i * k i / (1 + ρ i * k i ^ 2) - (diagonal k - A)⁻¹ i i

/-- First order condition on `Q`. -/
def FOC (A : Matrix ι ι ℝ) (ρ kbar k : ι → ℝ) : Prop :=
  ∀ i, ∀ t ∈ Set.Icc 0 (kbar i), 0 ≤ g A ρ k i * (t - k i)

lemma hasDerivAt_Psi (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : ∀ i, 0 ≤ k i) (i : ι) :
    HasDerivAt (fun t => Psi A ρ (Function.update k i t)) (g A ρ k i) (k i) := by
  set f := (diagonal k - A)⁻¹ i i with hf
  have h3 : (0 : ℝ) < 1 + ρ i * k i ^ 2 := by have := hρ i; positivity
  have hfac : HasDerivAt (fun t => 1 + (t - k i) * f) f (k i) := by
    simpa using (((hasDerivAt_id (k i)).sub_const (k i)).mul_const f).const_add 1
  have hev : ∀ᶠ t in 𝓝 (k i), 0 < 1 + (t - k i) * f :=
    hfac.continuousAt.eventually_const_lt (by simp)
  have hquad : HasDerivAt (fun t => 1 + ρ i * t ^ 2) (ρ i * (2 * k i)) (k i) := by
    simpa using ((hasDerivAt_pow 2 (k i)).const_mul (ρ i)).const_add 1
  have h := (((hquad.log h3.ne').sub_const (Real.log (1 + ρ i * k i ^ 2))).const_add
    (Psi A ρ k)).sub (hfac.log (by simp))
  have h' : HasDerivAt (fun t => Psi A ρ k
      + (Real.log (1 + ρ i * t ^ 2) - Real.log (1 + ρ i * k i ^ 2))
      - Real.log (1 + (t - k i) * f)) (g A ρ k i) (k i) := by
    refine h.congr_deriv ?_
    simp only [g, ← hf, sub_self, zero_mul, add_zero, div_one]
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  exact Psi_update (det_M_pos hA hk) i t ht

lemma foc_of_isNash (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (h : IsNash A ρ kbar k) :
    FOC A ρ kbar k := by
  intro i t ht
  have hk := h.1
  have hmin : IsMinOn (fun t => Psi A ρ (Function.update k i t)) (Set.Icc 0 (kbar i)) (k i) := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Function.update_eq_self]
    refine not_lt.1 fun hlt => ?_
    exact absurd ((ordinal_potential hA hρ hk i hs).2 hlt) (not_lt.2 (h.2 i s hs))
  have hmem : t - k i ∈ posTangentConeAt (Set.Icc 0 (kbar i)) (k i) := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [add_sub_cancel]
    exact (convex_Icc _ _).segment_subset (hk i (Set.mem_univ i)) ht
  have := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hasDerivAt_Psi hA hρ (nonneg_of_mem hk) i).hasFDerivAt.hasFDerivWithinAt hmem
  simpa [mul_comm] using this

/-- A point satisfying the first order conditions has `ρ_i k_i² < 1`. -/
lemma rho_mul_sq_lt_one (hA : (-A).PosDef) (hk : k ∈ Q kbar) (h : FOC A ρ kbar k)
    (i : ι) : ρ i * k i ^ 2 < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hk0 := nonneg_of_mem hk
  have hkpos : 0 < k i := by
    refine lt_of_le_of_ne (hk0 i) fun h0 => ?_
    rw [← h0] at hc
    norm_num at hc
  have hg := h i 0 ⟨le_rfl, (hk i (Set.mem_univ i)).1.trans (hk i (Set.mem_univ i)).2⟩
  have hg' : g A ρ k i ≤ 0 := by
    by_contra hh
    rw [not_le] at hh
    have := mul_pos hh hkpos
    linarith
  have h1 : 1 ≤ k i * (2 * ρ i * k i / (1 + ρ i * k i ^ 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have h2 := one_sub_mul_f_pos hA hk0 i
  have h3 := mul_le_mul_of_nonneg_left
    (show 2 * ρ i * k i / (1 + ρ i * k i ^ 2) ≤ (diagonal k - A)⁻¹ i i by
      unfold g at hg'; linarith) hkpos.le
  linarith

lemma eq_of_foc (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hp : p ∈ Q kbar) (hq : q ∈ Q kbar)
    (fp : FOC A ρ kbar p) (fq : FOC A ρ kbar q) : p = q := by
  by_contra hne
  have hp0 := nonneg_of_mem hp
  have hq0 := nonneg_of_mem hq
  have hpos : 0 < (q - p) ⬝ᵥ (((diagonal p - A)⁻¹ ⊙ (diagonal q - A)⁻¹) *ᵥ (q - p)) := by
    have := ((posDef_M hA hp0).inv.hadamard (posDef_M hA hq0).inv).dotProduct_mulVec_pos
      (sub_ne_zero.2 (Ne.symm hne))
    simpa using this
  rw [← sum_f_sub hA hp0 hq0] at hpos
  have hterm : ∀ i, 0 ≤ g A ρ p i * (q i - p i) + g A ρ q i * (p i - q i) := fun i =>
    add_nonneg (fp i _ (hq i (Set.mem_univ i))) (fq i _ (hp i (Set.mem_univ i)))
  have hmono : ∀ i, g A ρ p i * (q i - p i) + g A ρ q i * (p i - q i)
      ≤ -((q i - p i) * ((diagonal p - A)⁻¹ i i - (diagonal q - A)⁻¹ i i)) := by
    intro i
    have hx := rho_mul_sq_lt_one hA hp fp i
    have hy := rho_mul_sq_lt_one hA hq fq i
    have hr := hρ i
    have hxy : ρ i * p i * q i ≤ 1 := by
      nlinarith [mul_nonneg hr (sq_nonneg (p i - q i))]
    have h1 : (0 : ℝ) < 1 + ρ i * p i ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + ρ i * q i ^ 2 := by positivity
    have key : (2 * ρ i * p i / (1 + ρ i * p i ^ 2) - 2 * ρ i * q i / (1 + ρ i * q i ^ 2))
          * (q i - p i)
        = -(2 * ρ i * (p i - q i) ^ 2 * (1 - ρ i * p i * q i)
            / ((1 + ρ i * p i ^ 2) * (1 + ρ i * q i ^ 2))) := by
      field_simp
      ring
    have hnn : 0 ≤ 2 * ρ i * (p i - q i) ^ 2 * (1 - ρ i * p i * q i)
            / ((1 + ρ i * p i ^ 2) * (1 + ρ i * q i ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith))
        (by positivity)
    unfold g
    linear_combination hnn + key
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => (hterm i).trans (hmono i)
  rw [Finset.sum_const_zero, Finset.sum_neg_distrib] at this
  linarith

/-! ### Main statements (1) to (3) -/

/-- **(1)** The game has exactly one pure Nash equilibrium. -/
theorem existsUnique_nash (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hkbar : ∀ i, 0 < kbar i) :
    ∃! k, IsNash A ρ kbar k := by
  obtain ⟨k, hk, hmin⟩ := exists_min hA hρ fun i => (hkbar i).le
  have hN := isNash_of_min hA hρ hk hmin
  exact ⟨k, hN, fun x hx =>
    eq_of_foc hA hρ hx.1 hk (foc_of_isNash hA hρ hx) (foc_of_isNash hA hρ hN)⟩

/-- **(2)** The Nash equilibrium is the unique minimiser of `Ψ` over `Q`. -/
theorem nash_unique_minimiser (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (h : IsNash A ρ kbar k) :
    ∀ x ∈ Q kbar, x ≠ k → Psi A ρ k < Psi A ρ x := by
  intro x hx hne
  have hkbar : ∀ i, 0 ≤ kbar i := fun i =>
    (h.1 i (Set.mem_univ i)).1.trans (h.1 i (Set.mem_univ i)).2
  obtain ⟨m, hm, hmin⟩ := exists_min hA hρ hkbar
  have hN := isNash_of_min hA hρ hm hmin
  have hmk : m = k :=
    eq_of_foc hA hρ hm h.1 (foc_of_isNash hA hρ hN) (foc_of_isNash hA hρ h)
  subst hmk
  refine lt_of_le_of_ne (hmin x hx) fun he => hne ?_
  have hN' := isNash_of_min hA hρ hx fun y hy => he ▸ hmin y hy
  exact eq_of_foc hA hρ hx hm (foc_of_isNash hA hρ hN') (foc_of_isNash hA hρ hN)

/-- **(3)** Location of the equilibrium. -/
theorem nash_location (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (h : IsNash A ρ kbar k) (i : ι) :
    (ρ i = 0 → k i = kbar i) ∧ (0 < ρ i → k i ≤ min (kbar i) (√(ρ i))⁻¹) := by
  have hF := foc_of_isNash hA hρ h
  have hki := h.1 i (Set.mem_univ i)
  refine ⟨fun h0 => ?_, fun hpos => le_min hki.2 ?_⟩
  · have hf := f_pos hA (nonneg_of_mem h.1) i
    have := hF i (kbar i) ⟨hki.1.trans hki.2, le_rfl⟩
    have hg : g A ρ k i = -(diagonal k - A)⁻¹ i i := by simp [g, h0]
    rw [hg] at this
    refine le_antisymm hki.2 (not_lt.1 fun hlt => ?_)
    have := mul_pos hf (sub_pos.2 hlt)
    linarith
  · have h1 := rho_mul_sq_lt_one hA h.1 hF i
    have hs : 0 < √(ρ i) := Real.sqrt_pos.2 hpos
    rw [← one_div, le_div_iff₀ hs]
    have h2 : (k i * √(ρ i)) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt hpos.le, mul_comm]; exact h1
    exact (abs_lt_of_sq_lt_sq' (by simpa using h2) zero_le_one).2.le

/-! ### (4) Convergence of damped projected gradient play -/

/-- Closed formula for the marginal cost. -/
lemma marginal_eq (h : (diagonal k - A).det ≠ 0) (i : ι) :
    marginal A ρ k i = ρ i * k i * (diagonal k - A)⁻¹ i i
      - (1 + ρ i * k i ^ 2) * ((diagonal k - A)⁻¹ i i) ^ 2 / 2 := by
  set f := (diagonal k - A)⁻¹ i i with hf
  have hfac : HasDerivAt (fun t => 1 + (t - k i) * f) f (k i) := by
    simpa using (((hasDerivAt_id (k i)).sub_const (k i)).mul_const f).const_add 1
  have hev : ∀ᶠ t in 𝓝 (k i), 1 + (t - k i) * f ≠ 0 :=
    hfac.continuousAt.eventually_ne (by simp)
  have hquad : HasDerivAt (fun t => (1 + ρ i * t ^ 2) / 2) (ρ i * k i) (k i) := by
    refine ((((hasDerivAt_pow 2 (k i)).const_mul (ρ i)).const_add 1).div_const 2).congr_deriv ?_
    push_cast
    ring
  have hfr := (hasDerivAt_const (k i) f).div hfac (by simp)
  have h' : HasDerivAt (fun t => (1 + ρ i * t ^ 2) / 2 * (f / (1 + (t - k i) * f)))
      (ρ i * k i * f - (1 + ρ i * k i ^ 2) * f ^ 2 / 2) (k i) := by
    refine (hquad.mul hfr).congr_deriv ?_
    simp only [sub_self, zero_mul, add_zero, div_one, one_pow, Pi.div_apply]
    ring
  refine (h'.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hev] with t ht
  simp only [J, Function.update_self]
  rw [f_update h i t ht]

lemma marginal_eq_J_mul_g (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) (hk : ∀ i, 0 ≤ k i) (i : ι) :
    marginal A ρ k i = J A ρ k i * g A ρ k i := by
  have h3 : (1 + ρ i * k i ^ 2 : ℝ) ≠ 0 := by have := hρ i; positivity
  rw [marginal_eq (det_M_pos hA hk).ne']
  unfold J g
  field_simp

/-- A uniform bound `x ⬝ (K - A)⁻¹ x ≤ λ⁻¹ x ⬝ x`. -/
lemma quad_inv_le (hA : (-A).PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x)) (hk : ∀ i, 0 ≤ k i) (x : ι → ℝ) :
    x ⬝ᵥ ((diagonal k - A)⁻¹ *ᵥ x) ≤ lam⁻¹ * (x ⬝ᵥ x) := by
  set y := (diagonal k - A)⁻¹ *ᵥ x with hy
  have hx : (diagonal k - A) *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ (det_M_pos hA hk).ne'.isUnit, one_mulVec]
  have h1 : lam * (y ⬝ᵥ y) ≤ x ⬝ᵥ y := by
    refine (hq y).trans ?_
    rw [dotProduct_comm x, ← hx, sub_eq_add_neg, add_mulVec, dotProduct_add]
    refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_)
    rw [mulVec_diagonal]
    nlinarith [mul_nonneg (hk i) (mul_self_nonneg (y i))]
  have h2 : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ x y
  have h3 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h4 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have h5 : 0 ≤ x ⬝ᵥ y := (mul_nonneg hlam.le h4).trans h1
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  rcases h5.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact h3
  · refine le_of_mul_le_mul_left ?_ h0
    calc (x ⬝ᵥ y) * ((x ⬝ᵥ y) * lam) = (x ⬝ᵥ y) ^ 2 * lam := by ring
      _ ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) * lam := mul_le_mul_of_nonneg_right h2 hlam.le
      _ = (x ⬝ᵥ x) * (lam * (y ⬝ᵥ y)) := by ring
      _ ≤ (x ⬝ᵥ x) * (x ⬝ᵥ y) := mul_le_mul_of_nonneg_left h1 h3
      _ = (x ⬝ᵥ y) * (x ⬝ᵥ x) := mul_comm _ _

lemma f_le (hA : (-A).PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x)) (hk : ∀ i, 0 ≤ k i) (i : ι) :
    (diagonal k - A)⁻¹ i i ≤ lam⁻¹ := by
  simpa using quad_inv_le hA hlam hq hk (Pi.single i 1)

/-- Bound for the quadratic form of the Hadamard product of two inverses (Schur). -/
lemma hadamard_le (hA : (-A).PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x))
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i, 0 ≤ k i) (d : ι → ℝ) :
    d ⬝ᵥ (((diagonal p - A)⁻¹ ⊙ (diagonal k - A)⁻¹) *ᵥ d) ≤ lam⁻¹ ^ 2 * (d ⬝ᵥ d) := by
  have hB : (lam⁻¹ • (1 : Matrix ι ι ℝ) - (diagonal k - A)⁻¹).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact ((isHermitian_one).smul (IsSelfAdjoint.all _)).sub (posDef_M hA hk).inv.isHermitian
    · have := quad_inv_le hA hlam hq hk x
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith
  have h := ((posDef_M hA hp).inv.posSemidef.hadamard hB).dotProduct_mulVec_nonneg d
  have hsub : (diagonal p - A)⁻¹ ⊙ (lam⁻¹ • (1 : Matrix ι ι ℝ) - (diagonal k - A)⁻¹)
      = diagonal (fun i => lam⁻¹ * (diagonal p - A)⁻¹ i i)
        - (diagonal p - A)⁻¹ ⊙ (diagonal k - A)⁻¹ := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_comm]
      ring
    · simp [hij]
  rw [star_trivial, hsub, sub_mulVec, dotProduct_sub] at h
  have hdiag : d ⬝ᵥ (diagonal (fun i => lam⁻¹ * (diagonal p - A)⁻¹ i i) *ᵥ d)
      ≤ lam⁻¹ ^ 2 * (d ⬝ᵥ d) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    have h1 := f_le hA hlam hq hp i
    have h2 : 0 ≤ lam⁻¹ * (d i * d i) := mul_nonneg (inv_pos.2 hlam).le (mul_self_nonneg _)
    have := mul_le_mul_of_nonneg_left h1 h2
    linear_combination this
  linarith

/-- Derivative of `log det (K - A)` along a diagonal direction. -/
lemma hasDerivAt_logdet (hA : (-A).PosDef) (d : ι → ℝ) {s : ℝ} (hk : ∀ i, 0 ≤ k i + s * d i) :
    HasDerivAt (fun s => Real.log (diagonal (fun i => k i + s * d i) - A).det)
      (∑ i, d i * (diagonal (fun i => k i + s * d i) - A)⁻¹ i i) s := by
  set B := diagonal (fun i => k i + s * d i) - A with hB
  have hdet : 0 < B.det := det_M_pos hA hk
  set C := B⁻¹ * diagonal d with hC
  have h1 : HasDerivAt (fun h : ℝ => (1 + h • C).det) C.trace 0 := by
    have hpoly := ((Polynomial.hasDerivAt (det (1 + (Polynomial.X : Polynomial ℝ)
      • C.map Polynomial.C)) 0))
    rw [derivative_det_one_add_X_smul] at hpoly
    refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    change _ = Polynomial.evalRingHom h _
    rw [RingHom.map_det]
    refine congrArg det ?_
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.one_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    split_ifs <;> simp
  have h2 : HasDerivAt (fun x : ℝ => B.det * (1 + (x - s) • C).det) (B.det * C.trace) s := by
    have h0 : HasDerivAt (fun h : ℝ => (1 + h • C).det) C.trace (s - s) := by rwa [sub_self]
    exact (h0.comp_sub_const s s).const_mul _
  have h3 : HasDerivAt (fun x => (diagonal (fun i => k i + x * d i) - A).det)
      (B.det * C.trace) s := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have : diagonal (fun i => k i + x * d i) - A = B * (1 + (x - s) • C) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hC,
        mul_nonsing_inv_cancel_left _ _ hdet.ne'.isUnit, hB]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp; ring
      · simp [hij]
    simp only [this, det_mul]
  refine (h3.log hdet.ne').congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hdet.ne', hC, trace]
  exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal, mul_comm]

/-- Second order bound for `-log det`, with the sharp constant `λ⁻² / 2`. -/
lemma logdet_descent (hA : (-A).PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x))
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i, 0 ≤ k i) :
    Real.log (diagonal p - A).det - Real.log (diagonal k - A).det
      ≤ -(∑ i, (k i - p i) * (diagonal p - A)⁻¹ i i)
        + lam⁻¹ ^ 2 / 2 * ∑ i, (k i - p i) ^ 2 := by
  set d := k - p with hd
  have hdi : ∀ i, k i - p i = d i := fun i => rfl
  simp only [hdi]
  set c := lam⁻¹ ^ 2 * ∑ i, d i ^ 2 with hc
  set a := ∑ i, d i * (diagonal p - A)⁻¹ i i with ha
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ p i + s * d i := by
    intro s hs i
    have h1 := mul_nonneg hs.1 (hk i)
    have h2 := mul_nonneg (sub_nonneg.2 hs.2) (hp i)
    rw [← hdi]
    nlinarith
  set ψ : ℝ → ℝ := fun s =>
    -Real.log (diagonal (fun i => p i + s * d i) - A).det + s * a - s ^ 2 * (c / 2) with hψ
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (-(∑ i, d i * (diagonal (fun i => p i + s * d i) - A)⁻¹ i i) + a - s * c) s := by
    intro s hs
    have h := (((hasDerivAt_logdet hA d (hnn s hs)).neg).add ((hasDerivAt_id s).mul_const a)).sub
      ((hasDerivAt_pow 2 s).mul_const (c / 2))
    refine h.congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    have h1 := sum_f_sub hA hp (hnn s hs')
    have h2 := hadamard_le hA hlam hq hp (hnn s hs') d
    have h3 : (fun i => p i + s * d i) - p = s • d := by
      ext i; simp
    have h4 : ∀ i, p i + s * d i - p i = s * d i := fun i => by ring
    simp only [h3, h4, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at h1
    have h5 : d ⬝ᵥ d = ∑ i, d i ^ 2 := by simp [dotProduct, sq]
    rw [h5, ← hc] at h2
    rcases hs'.1.eq_or_lt with h0 | h0
    · simp [← h0, ha]
    · have h6 : a - ∑ i, d i * (diagonal (fun i => p i + s * d i) - A)⁻¹ i i
          = s * (d ⬝ᵥ (((diagonal p - A)⁻¹ ⊙ (diagonal (fun i => p i + s * d i) - A)⁻¹) *ᵥ d)) := by
        refine mul_left_cancel₀ h0.ne' ?_
        rw [ha]
        linear_combination h1
      have h7 := mul_le_mul_of_nonneg_left h2 h0.le
      linarith
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have e0 : (fun i => p i + 0 * d i) = p := by ext i; simp
  have e1 : (fun i => p i + 1 * d i) = k := by ext i; simp [hd]
  simp only [hψ, e0, e1] at h
  have : lam⁻¹ ^ 2 / 2 * ∑ i, d i ^ 2 = c / 2 := by rw [hc]; ring
  rw [this]
  linarith

/-- Descent lemma: `Ψ(k) ≤ Ψ(p) + ∇Ψ(p) · (k - p) + L/2 |k - p|²` on `Q`. -/
lemma Psi_descent [Nonempty ι] (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x))
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i, 0 ≤ k i) :
    Psi A ρ k ≤ Psi A ρ p + (∑ i, g A ρ p i * (k i - p i))
      + lipL ρ lam / 2 * ∑ i, (k i - p i) ^ 2 := by
  have h1 : ∀ i, Real.log (1 + ρ i * k i ^ 2) - Real.log (1 + ρ i * p i ^ 2)
      ≤ 2 * ρ i * p i / (1 + ρ i * p i ^ 2) * (k i - p i) + (⨆ j, ρ j) * (k i - p i) ^ 2 := by
    intro i
    have hr := hρ i
    have hx : (0 : ℝ) < 1 + ρ i * p i ^ 2 := by positivity
    have hy : (0 : ℝ) < 1 + ρ i * k i ^ 2 := by positivity
    rw [← Real.log_div hy.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans ?_
    have e : (1 + ρ i * k i ^ 2) / (1 + ρ i * p i ^ 2) - 1
        = 2 * ρ i * p i / (1 + ρ i * p i ^ 2) * (k i - p i)
          + ρ i * (k i - p i) ^ 2 / (1 + ρ i * p i ^ 2) := by
      field_simp
      ring
    rw [e]
    have h2 : ρ i * (k i - p i) ^ 2 / (1 + ρ i * p i ^ 2) ≤ ρ i * (k i - p i) ^ 2 :=
      div_le_self (mul_nonneg hr (sq_nonneg _)) (by nlinarith [mul_nonneg hr (sq_nonneg (p i))])
    have h3 : ρ i ≤ ⨆ j, ρ j := le_ciSup (Set.finite_range ρ).bddAbove i
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (k i - p i))
    linarith
  have h2 := logdet_descent hA hlam hq hp hk
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have h4 : ∑ i, g A ρ p i * (k i - p i)
      = (∑ i, 2 * ρ i * p i / (1 + ρ i * p i ^ 2) * (k i - p i))
        - ∑ i, (k i - p i) * (diagonal p - A)⁻¹ i i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold g; ring
  unfold Psi lipL
  rw [h4]
  linear_combination h2 + h3

/-- Obtuse angle property of the projection onto an interval. -/
lemma proj_sq_le {x v u : ℝ} (hx : x ∈ Set.Icc 0 u) :
    (max 0 (min u (x - v)) - x) ^ 2 ≤ -v * (max 0 (min u (x - v)) - x) := by
  obtain ⟨h0, hu⟩ := hx
  have hu0 : 0 ≤ u := h0.trans hu
  rcases le_total (x - v) 0 with h | h
  · rw [min_eq_right (h.trans hu0), max_eq_left h]
    nlinarith
  rcases le_total (x - v) u with h' | h'
  · rw [min_eq_right h', max_eq_right h]
    exact le_of_eq (by ring)
  · rw [min_eq_left h', max_eq_right hu0]
    nlinarith

/-- A fixed point of the projected step satisfies the variational inequality. -/
lemma proj_fixed {x v u t : ℝ} (h : max 0 (min u (x - v)) = x) (ht : t ∈ Set.Icc 0 u) :
    0 ≤ v * (t - x) := by
  obtain ⟨h0, hu⟩ := ht
  have hu0 : 0 ≤ u := h0.trans hu
  rcases le_total (x - v) 0 with h1 | h1
  · rw [min_eq_right (h1.trans hu0), max_eq_left h1] at h
    subst h
    exact mul_nonneg (by linarith) (by linarith)
  rcases le_total (x - v) u with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1] at h
    have : v = 0 := by linarith
    simp [this]
  · rw [min_eq_left h2, max_eq_right hu0] at h
    subst h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

lemma step_mem (hkbar : ∀ i, 0 ≤ kbar i) (δ : ℝ) (k : ι → ℝ) :
    step A ρ kbar δ k ∈ Q kbar :=
  fun i _ => ⟨le_max_left _ _, max_le (hkbar i) (min_le_left _ _)⟩

lemma continuousOn_step (hA : (-A).PosDef) (δ : ℝ) :
    ContinuousOn (step A ρ kbar δ) (Q kbar) := by
  refine continuousOn_pi.2 fun i => ?_
  have hf := continuousOn_f (kbar := kbar) hA i
  have hm : ContinuousOn (fun k => marginal A ρ k i) (Q kbar) := by
    have : ContinuousOn (fun k : ι → ℝ => ρ i * k i * (diagonal k - A)⁻¹ i i
        - (1 + ρ i * k i ^ 2) * ((diagonal k - A)⁻¹ i i) ^ 2 / 2) (Q kbar) :=
      (ContinuousOn.mul (by fun_prop) hf).sub
        ((ContinuousOn.mul (by fun_prop) (hf.pow 2)).div_const 2)
    exact this.congr fun x hx => marginal_eq (det_M_pos hA (nonneg_of_mem hx)).ne' i
  have h : ContinuousOn (fun k : ι → ℝ => k i - δ * marginal A ρ k i) (Q kbar) :=
    (continuous_apply i).continuousOn.sub (continuousOn_const.mul hm)
  exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn h

/-- `λ_min |x|² ≤ x ⬝ B x`. -/
lemma lamMin_mul_le {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : ι → ℝ) :
    lamMin hB * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  set U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hsp : B = U * diagonal hB.eigenvalues * star U := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  set y := star U *ᵥ x with hy
  have hxU : x ᵥ* U = y := by
    rw [hy, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  have h1 : x ⬝ᵥ (B *ᵥ x) = ∑ i, hB.eigenvalues i * y i ^ 2 := by
    conv_lhs => rw [hsp]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hxU, ← hy]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have h2 : x ⬝ᵥ x = ∑ i, y i ^ 2 := by
    have : x ⬝ᵥ x = y ⬝ᵥ y := by
      conv_rhs => arg 2; rw [hy]
      rw [dotProduct_mulVec, ← hxU, vecMul_vecMul, hUU, vecMul_one]
    rw [this]
    simp [dotProduct, sq]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact ciInf_le (Set.finite_range _).bddBelow i

lemma lamMin_pos [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) : 0 < lamMin hB.isHermitian := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hB.isHermitian.eigenvalues)
  unfold lamMin
  rw [← hi]
  exact hB.eigenvalues_pos i

/-- **(4)** For `0 < δ < 2 / (L Jmax)` simultaneous projected gradient play converges to the Nash
equilibrium from every start in `Q`. -/
theorem gradient_play_converges [Nonempty ι] (hA : (-A).PosDef) (hρ : ∀ i, 0 ≤ ρ i)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 / (lipL ρ (lamMin hA.isHermitian) * Jmax ρ kbar (lamMin hA.isHermitian)))
    {kstar : ι → ℝ} (hN : IsNash A ρ kbar kstar) {k0 : ι → ℝ} (hk0 : k0 ∈ Q kbar) :
    Tendsto (fun n => (step A ρ kbar δ)^[n] k0) atTop (𝓝 kstar) := by
  set lam := lamMin hA.isHermitian with hlamdef
  have hlam : 0 < lam := lamMin_pos hA
  have hq : ∀ x : ι → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x) := lamMin_mul_le hA.isHermitian
  have hkbar : ∀ i, 0 ≤ kbar i := fun i => (hk0 i (Set.mem_univ i)).1.trans (hk0 i (Set.mem_univ i)).2
  set T := step A ρ kbar δ with hT
  set x : ℕ → ι → ℝ := fun n => T^[n] k0 with hx
  have hsucc : ∀ n, x (n + 1) = T (x n) := fun n => Function.iterate_succ_apply' T n k0
  have hmem : ∀ n, x n ∈ Q kbar := by
    intro n
    cases n with
    | zero => exact hk0
    | succ n => rw [hsucc]; exact step_mem hkbar _ _
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hJmax : ∀ k ∈ Q kbar, ∀ i, J A ρ k i ≤ Jmax ρ kbar lam := by
    intro k hk i
    have hr := hρ i
    have h1 : J A ρ k i ≤ (1 + ρ i * kbar i ^ 2) / (2 * lam) := by
      have hki := hk i (Set.mem_univ i)
      have h2 : k i ^ 2 ≤ kbar i ^ 2 := pow_le_pow_left₀ hki.1 hki.2 2
      have h3 := f_le hA hlam hq (nonneg_of_mem hk) i
      have h4 := mul_le_mul
        (show (1 + ρ i * k i ^ 2) / 2 ≤ (1 + ρ i * kbar i ^ 2) / 2 by
          have := mul_le_mul_of_nonneg_left h2 hr; linarith)
        h3 (f_pos hA (nonneg_of_mem hk) i).le (by positivity)
      refine h4.trans_eq ?_
      field_simp
    exact h1.trans (le_ciSup (f := fun j => (1 + ρ j * kbar j ^ 2) / (2 * lam))
      (Set.finite_range _).bddAbove i)
  have hJpos : 0 < Jmax ρ kbar lam :=
    (J_pos hA hρ (nonneg_of_mem hk0) i0).trans_le (hJmax k0 hk0 i0)
  have hL : 0 < lipL ρ lam := by
    have h1 : 0 ≤ ⨆ i, ρ i := (hρ i0).trans (le_ciSup (Set.finite_range ρ).bddAbove i0)
    have h2 : 0 < lam⁻¹ ^ 2 := by positivity
    unfold lipL
    linarith
  set c := (δ * Jmax ρ kbar lam)⁻¹ - lipL ρ lam / 2 with hc
  have hcpos : 0 < c := by
    rw [lt_div_iff₀ (mul_pos hL hJpos)] at hδ'
    have h1 : lipL ρ lam / 2 < (δ * Jmax ρ kbar lam)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hδ hJpos)]
      linear_combination hδ' / 2
    linarith
  have hdec : ∀ k ∈ Q kbar, c * ∑ i, (T k i - k i) ^ 2 ≤ Psi A ρ k - Psi A ρ (T k) := by
    intro k hk
    have hTk : T k ∈ Q kbar := step_mem hkbar _ _
    have h1 := Psi_descent (p := k) (k := T k) hA hρ hlam hq (nonneg_of_mem hk) (nonneg_of_mem hTk)
    have h2 : ∑ i, g A ρ k i * (T k i - k i)
        ≤ ∑ i, -((δ * Jmax ρ kbar lam)⁻¹ * (T k i - k i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 : (T k i - k i) ^ 2 ≤ -(δ * marginal A ρ k i) * (T k i - k i) :=
        proj_sq_le (hk i (Set.mem_univ i))
      rw [marginal_eq_J_mul_g hA hρ (nonneg_of_mem hk)] at h3
      have hJ := J_pos hA hρ (nonneg_of_mem hk) i
      have h4 : 0 ≤ -(g A ρ k i * (T k i - k i)) := by
        by_contra hh
        rw [not_le] at hh
        have := mul_neg_of_pos_of_neg (mul_pos hδ hJ) hh
        nlinarith [sq_nonneg (T k i - k i)]
      have h5 : (T k i - k i) ^ 2
          ≤ δ * Jmax ρ kbar lam * -(g A ρ k i * (T k i - k i)) := by
        have h7 : δ * J A ρ k i ≤ δ * Jmax ρ kbar lam :=
          mul_le_mul_of_nonneg_left (hJmax k hk i) hδ.le
        have h8 := mul_le_mul_of_nonneg_right h7 h4
        linear_combination h3 + h8
      have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 (mul_pos hδ hJpos)).le
      rw [inv_mul_cancel_left₀ (mul_pos hδ hJpos).ne'] at h6
      linarith
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
    rw [hc, sub_mul]
    linarith
  have hsq : ∀ k : ι → ℝ, 0 ≤ ∑ i, (T k i - k i) ^ 2 := fun k =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hanti : Antitone fun n => Psi A ρ (x n) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h := hdec _ (hmem n)
    have := mul_nonneg hcpos.le (hsq (x n))
    rw [hsucc]
    linarith
  have hbdd : BddBelow (Set.range fun n => Psi A ρ (x n)) := by
    refine ⟨Psi A ρ kstar, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne (x n) kstar with h | h
    · exact (congrArg (Psi A ρ) h).ge
    · exact (nash_unique_minimiser hA hρ hN _ (hmem n) h).le
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun n => Psi A ρ (x n) - Psi A ρ (x (n + 1))) atTop (𝓝 0) := by
    simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hsum : Tendsto (fun n => ∑ i, (T (x n) i - x n i) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => c⁻¹ * (Psi A ρ (x n) - Psi A ρ (x (n + 1)))) atTop (𝓝 0) := by
      simpa using hdiff.const_mul c⁻¹
    refine squeeze_zero (fun n => hsq _) (fun n => ?_) h0
    rw [le_inv_mul_iff₀ hcpos, hsucc]
    exact hdec _ (hmem n)
  refine (isCompact_Q kbar).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem) fun y hy hcl => ?_
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  have hTlim : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (T y)) := by
    refine (continuousOn_step hA δ y hy).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hφlim, Eventually.of_forall fun n => hmem _⟩
  have hfix : T y = y := by
    funext i
    have h1 : Tendsto (fun n => (T (x (φ n)) i - x (φ n) i) ^ 2) atTop (𝓝 ((T y i - y i) ^ 2)) :=
      ((tendsto_pi_nhds.1 hTlim i).sub (tendsto_pi_nhds.1 hφlim i)).pow 2
    have h2 : Tendsto (fun n => (T (x (φ n)) i - x (φ n) i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) (hsum.comp hφ.tendsto_atTop)
      exact Finset.single_le_sum (f := fun j => (T (x (φ n)) j - x (φ n) j) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique h1 h2))
  have hF : FOC A ρ kbar y := by
    intro i t ht
    have h1 : 0 ≤ δ * marginal A ρ y i * (t - y i) := proj_fixed (congrFun hfix i) ht
    rw [marginal_eq_J_mul_g hA hρ (nonneg_of_mem hy)] at h1
    have hJ := J_pos hA hρ (nonneg_of_mem hy) i
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos hδ hJ)
    exact h1.trans_eq (by ring)
  exact eq_of_foc hA hρ hy hN.1 hF (foc_of_isNash hA hρ hN)

/-! ### The conjecture as stated by its authors -/

/-- A symmetric strictly diagonally dominant matrix with negative diagonal is negative definite. -/
theorem posDef_neg_of_dominant (hsym : A.IsSymm) (hdiag : ∀ i, A i i < 0)
    (hdom : ∀ i, ∑ j ∈ univ.erase i, |A i j| < |A i i|) : (-A).PosDef := by
  have hH : (-A).IsHermitian := by
    refine Matrix.IsHermitian.neg ?_
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hsym
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hev : Module.End.HasEigenvalue (toLin' (-A)) (hH.eigenvalues i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (hH.eigenvectorBasis i).ofLp) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, toLin'_apply, hH.mulVec_eigenvectorBasis]
    · intro h
      exact hH.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 (by simpa using h))
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall, Real.dist_eq] at hj
  have h1 := (abs_le.1 hj).1
  have h2 := hdom j
  rw [abs_of_neg (hdiag j)] at h2
  simp only [Matrix.neg_apply, norm_neg, Real.norm_eq_abs] at h1
  linarith

/-- Conjecture 1 of Jiang, Cui, Zhang and Cortés (2023). -/
theorem conjecture_one (hsym : A.IsSymm) (hdiag : ∀ i, A i i < 0)
    (hdom : ∀ i, ∑ j ∈ univ.erase i, |A i j| < |A i i|) (hρ : ∀ i, 0 ≤ ρ i)
    (hkbar : ∀ i, 0 < kbar i) : ∃! k, IsNash A ρ kbar k :=
  existsUnique_nash (posDef_neg_of_dominant hsym hdiag hdom) hρ hkbar

/-! ### Remark A: the undamped rule need not converge -/

lemma not_tendsto_of_two_cycle {α : Type*} [TopologicalSpace α] [T2Space α] {T : α → α} {a b : α}
    (hab : T a = b) (hba : T b = a) (hne : a ≠ b) :
    ¬ ∃ y, Tendsto (fun n => T^[n] a) atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  have h2 : ∀ n, T^[2 * n] a = a := by
    intro n
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (show T^[2] a = a by simp [hab, hba]) n
  have h3 : ∀ n, T^[2 * n + 1] a = b := fun n => by
    rw [Function.iterate_succ_apply', h2, hab]
  have e : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by lia) tendsto_id
  have o : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by lia) tendsto_id
  have ha : y = a := tendsto_nhds_unique (hy.comp e)
    (tendsto_const_nhds.congr fun n => (h2 n).symm)
  have hb : y = b := tendsto_nhds_unique (hy.comp o)
    (tendsto_const_nhds.congr fun n => (h3 n).symm)
  exact hne (ha.symm.trans hb)

lemma inv_one_player (k : Fin 1 → ℝ) (hk : k 0 + 1 ≠ 0) :
    (diagonal k - !![(-1 : ℝ)]).det ≠ 0 ∧
      (diagonal k - !![(-1 : ℝ)])⁻¹ 0 0 = (k 0 + 1)⁻¹ := by
  have hd : (diagonal k - !![(-1 : ℝ)]).det = k 0 + 1 := by
    rw [det_fin_one]; simp
  refine ⟨hd ▸ hk, ?_⟩
  rw [Matrix.inv_def, hd, adjugate_fin_one]
  simp

/-- One player, `A = -1`, `ρ = 10`, `kbar ≥ 1/2`: step size one cycles `0 → 1/2 → 0`, although the
matrix is negative definite, so that the game has a unique equilibrium. -/
theorem unit_step_cycle_one {kbar : Fin 1 → ℝ} (hkbar : 1 / 2 ≤ kbar 0) :
    (-!![(-1 : ℝ)]).PosDef ∧
    step !![(-1 : ℝ)] (fun _ => 10) kbar 1 (fun _ => 0) = (fun _ => 1 / 2) ∧
    step !![(-1 : ℝ)] (fun _ => 10) kbar 1 (fun _ => 1 / 2) = (fun _ => 0) ∧
    ¬ ∃ y, Tendsto (fun n => (step !![(-1 : ℝ)] (fun _ => 10) kbar 1)^[n] fun _ => 0)
      atTop (𝓝 y) := by
  have hpd : (-!![(-1 : ℝ)]).PosDef := by
    refine posDef_neg_of_dominant ?_ ?_ ?_
    · ext i j
      fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; norm_num
    · intro i
      obtain rfl := Subsingleton.elim i 0
      rw [show (univ : Finset (Fin 1)).erase 0 = ∅ by decide]
      norm_num
  have hm : ∀ x : ℝ, x + 1 ≠ 0 → marginal !![(-1 : ℝ)] (fun _ => 10) (fun _ => x) 0
      = 10 * x * (x + 1)⁻¹ - (1 + 10 * x ^ 2) * ((x + 1)⁻¹) ^ 2 / 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := inv_one_player (fun _ => x) hx
    rw [marginal_eq h1, h2]
  have h1 : step !![(-1 : ℝ)] (fun _ => 10) kbar 1 (fun _ => 0) = (fun _ => 1 / 2) := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    unfold step
    rw [hm 0 (by norm_num)]
    norm_num at hkbar ⊢
    rw [min_eq_right hkbar, max_eq_right (by norm_num)]
  have h2 : step !![(-1 : ℝ)] (fun _ => 10) kbar 1 (fun _ => 1 / 2) = (fun _ => 0) := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    unfold step
    rw [hm (1 / 2) (by norm_num)]
    exact max_eq_left ((min_le_right _ _).trans (by norm_num))
  refine ⟨hpd, h1, h2, not_tendsto_of_two_cycle h1 h2 fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-- The symmetric two-player matrix with diagonal `-h` and coupling `c`. -/
def sym2 (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-h, c; c, -h]

/-- For `0 ≤ c < h` the matrix `sym2 h c` satisfies the hypothesis of the conjecture. -/
lemma sym2_dominant {h c : ℝ} (hc : 0 ≤ c) (hch : c < h) :
    (sym2 h c).IsSymm ∧ (∀ i, sym2 h c i i < 0) ∧
      (∀ i, ∑ j ∈ univ.erase i, |sym2 h c i j| < |sym2 h c i i|) := by
  have hh : 0 < h := hc.trans_lt hch
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> simpa [sym2] using hh
  · intro i; fin_cases i
    · rw [show (univ : Finset (Fin 2)).erase ((fun i => i) ⟨0, by norm_num⟩) = {1} by decide]
      simpa [sym2, abs_of_nonneg hc, abs_of_pos hh] using hch
    · rw [show (univ : Finset (Fin 2)).erase ((fun i => i) ⟨1, by norm_num⟩) = {0} by decide]
      simpa [sym2, abs_of_nonneg hc, abs_of_pos hh] using hch

lemma det_sym2 (h c : ℝ) (k : Fin 2 → ℝ) :
    (diagonal k - sym2 h c).det = (k 0 + h) * (k 1 + h) - c ^ 2 := by
  rw [det_fin_two]
  simp [sym2]
  ring

lemma marginal_sym2 {h c : ℝ} {ρ k : Fin 2 → ℝ} (hd : (k 0 + h) * (k 1 + h) - c ^ 2 ≠ 0) :
    marginal (sym2 h c) ρ k 0
      = ρ 0 * k 0 * ((k 1 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2))
        - (1 + ρ 0 * k 0 ^ 2) * ((k 1 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2)) ^ 2 / 2 ∧
    marginal (sym2 h c) ρ k 1
      = ρ 1 * k 1 * ((k 0 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2))
        - (1 + ρ 1 * k 1 ^ 2) * ((k 0 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2)) ^ 2 / 2 := by
  have hd' : (diagonal k - sym2 h c).det ≠ 0 := by rwa [det_sym2]
  have h0 : (diagonal k - sym2 h c)⁻¹ 0 0 = (k 1 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2) := by
    rw [Matrix.inv_def, det_sym2, adjugate_fin_two, Ring.inverse_eq_inv']
    simp [sym2, div_eq_inv_mul]
  have h1 : (diagonal k - sym2 h c)⁻¹ 1 1 = (k 0 + h) / ((k 0 + h) * (k 1 + h) - c ^ 2) := by
    rw [Matrix.inv_def, det_sym2, adjugate_fin_two, Ring.inverse_eq_inv']
    simp [sym2, div_eq_inv_mul]
  exact ⟨by rw [marginal_eq hd', h0], by rw [marginal_eq hd', h1]⟩

/-- Two players, `A = [[-3/2, 1], [1, -3/2]]`, `ρ = (100, 100)`, `kbar_i ≥ 18/25`: step size one
cycles `(0,0) ↔ (18/25, 18/25)`. -/
theorem unit_step_cycle_two {kbar : Fin 2 → ℝ} (hkbar : ∀ i, 18 / 25 ≤ kbar i) :
    (-sym2 (3 / 2) 1).PosDef ∧
    step (sym2 (3 / 2) 1) (fun _ => 100) kbar 1 (fun _ => 0) = (fun _ => 18 / 25) ∧
    step (sym2 (3 / 2) 1) (fun _ => 100) kbar 1 (fun _ => 18 / 25) = (fun _ => 0) ∧
    ¬ ∃ y, Tendsto (fun n => (step (sym2 (3 / 2) 1) (fun _ => 100) kbar 1)^[n] fun _ => 0)
      atTop (𝓝 y) := by
  have hdom := sym2_dominant (h := 3 / 2) (c := 1) zero_le_one (by norm_num)
  have h1 : step (sym2 (3 / 2) 1) (fun _ => 100) kbar 1 (fun _ => 0) = (fun _ => 18 / 25) := by
    have hm := marginal_sym2 (h := 3 / 2) (c := 1) (ρ := fun _ => 100) (k := fun _ => 0)
      (by norm_num)
    funext i
    have hi := hkbar i
    unfold step
    have : marginal (sym2 (3 / 2) 1) (fun _ => 100) (fun _ => 0) i = -(18 / 25) := by
      fin_cases i
      · refine hm.1.trans (by norm_num)
      · refine hm.2.trans (by norm_num)
    rw [this]
    norm_num at hi ⊢
    rw [min_eq_right hi, max_eq_right (by norm_num)]
  have h2 : step (sym2 (3 / 2) 1) (fun _ => 100) kbar 1 (fun _ => 18 / 25) = (fun _ => 0) := by
    have hm := marginal_sym2 (h := 3 / 2) (c := 1) (ρ := fun _ => 100) (k := fun _ => 18 / 25)
      (by norm_num)
    funext i
    unfold step
    refine max_eq_left ((min_le_right _ _).trans ?_)
    fin_cases i
    · have := hm.1
      norm_num at this ⊢
      rw [this]
      norm_num
    · have := hm.2
      norm_num at this ⊢
      rw [this]
      norm_num
  refine ⟨posDef_neg_of_dominant hdom.1 hdom.2.1 hdom.2.2, h1, h2,
    not_tendsto_of_two_cycle h1 h2 fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-! ### Remark B: Rosen's condition fails -/

lemma hasDerivAt_own (h c ρ m x : ℝ) (hd : (x + h) * m - c ^ 2 ≠ 0) :
    HasDerivAt (fun t => ρ * t * (m / ((t + h) * m - c ^ 2))
        - (1 + ρ * t ^ 2) * (m / ((t + h) * m - c ^ 2)) ^ 2 / 2)
      (ρ * (m / ((x + h) * m - c ^ 2)) - 2 * ρ * x * (m / ((x + h) * m - c ^ 2)) ^ 2
        + (1 + ρ * x ^ 2) * (m / ((x + h) * m - c ^ 2)) ^ 3) x := by
  have hD : HasDerivAt (fun t => (t + h) * m - c ^ 2) m x := by
    simpa using (((hasDerivAt_id x).add_const h).mul_const m).sub_const (c ^ 2)
  have hf : HasDerivAt (fun t => m / ((t + h) * m - c ^ 2))
      (-(m / ((x + h) * m - c ^ 2)) ^ 2) x := by
    refine ((hasDerivAt_const x m).div hD hd).congr_deriv ?_
    rw [div_pow]
    ring
  have h1 := ((hasDerivAt_id x).const_mul ρ).mul hf
  have h2 := (((hasDerivAt_pow 2 x).const_mul ρ).const_add 1).mul (hf.pow 2)
  refine (h1.sub (h2.div_const 2)).congr_deriv ?_
  simp only [Pi.pow_apply, id]
  push_cast
  ring

lemma hasDerivAt_cross (h c ρ x m y : ℝ) (hd : m * (y + h) - c ^ 2 ≠ 0) :
    HasDerivAt (fun t => ρ * x * ((t + h) / (m * (t + h) - c ^ 2))
        - (1 + ρ * x ^ 2) * ((t + h) / (m * (t + h) - c ^ 2)) ^ 2 / 2)
      ((c / (m * (y + h) - c ^ 2)) ^ 2
        * ((1 + ρ * x ^ 2) * ((y + h) / (m * (y + h) - c ^ 2)) - ρ * x)) y := by
  have hN : HasDerivAt (fun t => t + h) 1 y := (hasDerivAt_id y).add_const h
  have hD : HasDerivAt (fun t => m * (t + h) - c ^ 2) (m * 1) y :=
    (hN.const_mul m).sub_const (c ^ 2)
  have hf : HasDerivAt (fun t => (t + h) / (m * (t + h) - c ^ 2))
      (-(c / (m * (y + h) - c ^ 2)) ^ 2) y := by
    refine (hN.div hD hd).congr_deriv ?_
    rw [div_pow, ← neg_div]
    ring
  have h1 := hf.const_mul (ρ * x)
  have h2 := (hf.pow 2).const_mul (1 + ρ * x ^ 2)
  refine (h1.sub (h2.div_const 2)).congr_deriv ?_
  push_cast
  ring

lemma pseudoJacobian_sym2 {h c : ℝ} {ρ k : Fin 2 → ℝ} {D f0 f1 : ℝ}
    (hD : D = (k 0 + h) * (k 1 + h) - c ^ 2) (hd : D ≠ 0)
    (hf0 : f0 = (k 1 + h) / D) (hf1 : f1 = (k 0 + h) / D) :
    pseudoJacobian (sym2 h c) ρ k =
      !![ρ 0 * f0 - 2 * ρ 0 * k 0 * f0 ^ 2 + (1 + ρ 0 * k 0 ^ 2) * f0 ^ 3,
          (c / D) ^ 2 * ((1 + ρ 0 * k 0 ^ 2) * f0 - ρ 0 * k 0);
        (c / D) ^ 2 * ((1 + ρ 1 * k 1 ^ 2) * f1 - ρ 1 * k 1),
          ρ 1 * f1 - 2 * ρ 1 * k 1 * f1 ^ 2 + (1 + ρ 1 * k 1 ^ 2) * f1 ^ 3] := by
  subst hf0 hf1
  have hA : (k 0 + h) * (k 1 + h) - c ^ 2 ≠ 0 := hD ▸ hd
  have hB : (k 1 + h) * (k 0 + h) - c ^ 2 ≠ 0 := by rwa [mul_comm]
  have hDB : D = (k 1 + h) * (k 0 + h) - c ^ 2 := by rw [hD, mul_comm]
  have ev : ∀ (m y : ℝ), (y + h) * m - c ^ 2 ≠ 0 →
      ∀ᶠ t in 𝓝 y, (t + h) * m - c ^ 2 ≠ 0 := fun m y hy =>
    (show Continuous fun t : ℝ => (t + h) * m - c ^ 2 by fun_prop).continuousAt.eventually_ne hy
  ext i j
  fin_cases i <;> fin_cases j
  · change deriv (fun t => marginal (sym2 h c) ρ (Function.update k 0 t) 0) (k 0) = _
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_)
      ((hasDerivAt_own h c (ρ 0) (k 1 + h) (k 0) hA).deriv.trans (by rw [← hD]; rfl))
    filter_upwards [ev (k 1 + h) (k 0) hA] with t ht
    have := (marginal_sym2 (h := h) (c := c) (ρ := ρ) (k := Function.update k 0 t)
      (by simpa using ht)).1
    simpa using this
  · change deriv (fun t => marginal (sym2 h c) ρ (Function.update k 1 t) 0) (k 1) = _
    have hA' : (k 1 + h) * (k 0 + h) - c ^ 2 ≠ 0 := hB
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_)
      ((hasDerivAt_cross h c (ρ 0) (k 0) (k 0 + h) (k 1) hA).deriv.trans (by rw [← hD]; rfl))
    filter_upwards [ev (k 0 + h) (k 1) hA'] with t ht
    have := (marginal_sym2 (h := h) (c := c) (ρ := ρ) (k := Function.update k 1 t)
      (by simpa [mul_comm] using ht)).1
    simpa using this
  · change deriv (fun t => marginal (sym2 h c) ρ (Function.update k 0 t) 1) (k 0) = _
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_)
      ((hasDerivAt_cross h c (ρ 1) (k 1) (k 1 + h) (k 0) hB).deriv.trans (by rw [← hDB]; rfl))
    filter_upwards [ev (k 1 + h) (k 0) hA] with t ht
    have := (marginal_sym2 (h := h) (c := c) (ρ := ρ) (k := Function.update k 0 t)
      (by simpa using ht)).2
    simpa [mul_comm] using this
  · change deriv (fun t => marginal (sym2 h c) ρ (Function.update k 1 t) 1) (k 1) = _
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_)
      ((hasDerivAt_own h c (ρ 1) (k 0 + h) (k 1) hB).deriv.trans (by rw [← hDB]; rfl))
    filter_upwards [ev (k 0 + h) (k 1) hB] with t ht
    have := (marginal_sym2 (h := h) (c := c) (ρ := ρ) (k := Function.update k 1 t)
      (by simpa [mul_comm] using ht)).2
    simpa [mul_comm] using this

/-- Condition (15) of the source (`G + Gᵀ` positive definite on `Q`) fails under strict diagonal
dominance: `A = [[-3/2, 1], [1, -3/2]]`, `ρ = (0, 100)`, `k = (0, 2)`. -/
theorem rosen_unweighted_fails {kbar : Fin 2 → ℝ} (h0 : 0 ≤ kbar 0) (h1 : 2 ≤ kbar 1) :
    ![0, 2] ∈ Q kbar ∧
    ¬ (pseudoJacobian (sym2 (3 / 2) 1) ![0, 100] ![0, 2]
        + (pseudoJacobian (sym2 (3 / 2) 1) ![0, 100] ![0, 2])ᵀ).PosDef := by
  refine ⟨?_, fun hP => ?_⟩
  · intro i _
    fin_cases i
    · exact ⟨le_rfl, h0⟩
    · exact ⟨zero_le_two, h1⟩
  have hG : pseudoJacobian (sym2 (3 / 2) 1) ![0, 100] ![0, 2]
      = !![2744 / 4913, 224 / 4913; -15904 / 4913, 15216 / 4913] := by
    rw [pseudoJacobian_sym2 (D := 17 / 4) (f0 := 14 / 17) (f1 := 6 / 17) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hG] at hP
  have := hP.dotProduct_mulVec_pos (x := ![2, 1]) (by
    intro h
    have := congrFun h 1
    norm_num at this)
  simp [dotProduct, mulVec, Fin.sum_univ_two] at this
  norm_num at this

/-- Even Rosen's weighted condition fails: for `A = [[-1/2, 49/100], [49/100, -1/2]]` and
`ρ = (0, 3000)` no positive weights make `[r_i G_ij + r_j G_ji]` positive definite at both
`(0, 0)` and `(1/8, 1)`. -/
theorem rosen_weighted_fails {kbar : Fin 2 → ℝ} (h0 : 1 / 8 ≤ kbar 0) (h1 : 1 ≤ kbar 1) :
    ![0, 0] ∈ Q kbar ∧ ![1 / 8, 1] ∈ Q kbar ∧
    ¬ ∃ r : Fin 2 → ℝ, (∀ i, 0 < r i) ∧
      (weighted (sym2 (1 / 2) (49 / 100)) ![0, 3000] r ![0, 0]).PosDef ∧
      (weighted (sym2 (1 / 2) (49 / 100)) ![0, 3000] r ![1 / 8, 1]).PosDef := by
  have m0 : ![0, 0] ∈ Q kbar := by
    intro i _
    fin_cases i
    · exact ⟨le_rfl, (by norm_num : (0 : ℝ) ≤ 1 / 8).trans h0⟩
    · exact ⟨le_rfl, zero_le_one.trans h1⟩
  have m1 : ![1 / 8, 1] ∈ Q kbar := by
    intro i _
    fin_cases i
    · exact ⟨by norm_num, h0⟩
    · exact ⟨zero_le_one, h1⟩
  refine ⟨m0, m1, ?_⟩
  rintro ⟨r, hr, hP0, hP1⟩
  have d0 := hP0.det_pos
  have d1 := hP1.det_pos
  unfold weighted at d0 d1
  rw [pseudoJacobian_sym2 (D := 99 / 10000) (f0 := 5000 / 99) (f1 := 5000 / 99) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), det_fin_two] at d0
  rw [pseudoJacobian_sym2 (D := 6974 / 10000) (f0 := 7500 / 3487) (f1 := 3125 / 3487) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), det_fin_two] at d1
  norm_num at d0 d1
  have hr0 := hr 0
  have hr1 := hr 1
  rcases le_total (10 * r 1) (r 0) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hr0.le, sq_nonneg (r 0 - 10 * r 1), mul_pos hr0 hr0]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hr1.le, sq_nonneg (r 0 - 10 * r 1), mul_pos hr1 hr1]

end AppliedTheorems.DecentralizedGainGame
