import Mathlib

/-!
# Concentration for ferromagnetic Ising models by convex comparison of two copies

## Model

`V` is a finite set and a spin configuration is `x : V → Bool` (`true` is `+1`, `false` is `-1`).
`avg K h` is the expectation under the measure proportional to
`exp (∑ i j, K i j x_i x_j + ∑ i, h i x_i)`, with `K i j ≥ 0` on ordered pairs.  The usual model
with a sum over `i < j` is the special case of `energy_upper`.  `corr K i j` is the matrix `Σ` of
two point functions at zero field, `corrForm K c` is `c^T Σ c`, `HasIncr F c` says that flipping
spin `i` changes `F` by at most `c i`, and `linStat c x` is `S(x) = ∑ i, c i x_i / 2`.
Throughout, `x` and `x'` are independent copies, and the field `h` is arbitrary unless it is said
to vanish.

## What is proved

* `convexOrder`: `F x - F x'` is dominated by `S x - S x'` in convex order, that is, against every
  convex `φ : ℝ → ℝ`.
* (i) `two_sided_mgf`, `mgf_le`, `tail_bound`:
  `log E e^{t(F-EF)} + log E e^{-t(F-EF)} ≤ t^2 c^T Σ c / 4`, each term obeys the same bound, and
  `Pr [F - EF ≥ s] ≤ exp (-s^2 / c^T Σ c)` for `s ≥ 0`.  (In the degenerate case `c = 0` the right side is
  `1`, because division by zero is zero.)
* (ii) `corrForm_le_lamMax`, `lamMax_le_rowSum`, `corrForm_le_rowSum`, `mgf_le_lamMax`:
  `c^T Σ c ≤ λ_max |c|^2 ≤ χ |c|^2`.  `best_constant`, `sInf_good_mem`: the best constant `C` in
  `E e^{F-EF} ≤ e^{C|c|^2}`, over all fields and all `F`, lies in `[λ_max/8, λ_max/4]`.
* (iii) `convexOrder_odd`, `mgf_odd`: at zero field and for odd `F`, `F` is dominated by `S` and
  `E e^F ≤ exp (c^T Σ c / 8)`.  `odd_constant_optimal`: for every `K ≥ 0` and every `c ≥ 0`,
  `c ≠ 0`, no constant below `1/8` works, already for the linear functions `t S`.
* (iv) `moment_le`: `E |F - EF|^p ≤ E |S x - S x'|^p` for `p ≥ 1`.
* Extension to supermodular pair interactions on totally ordered alphabets with σ-finite reference
  measures: `convexOrder_general` (domination by `∑ i, c i sgn (x_i - x'_i)`) and
  `exp_bound_general` (`E e^{F x - F x'} ≤ exp (c^T Σbar c / 2)`, `Σbar` the zero-field Ising
  correlation matrix for any nonnegative upper bound `Kbar` of half the second differences).
  For the Ising interaction this gives couplings `2 J` (`ising_second_difference`) and the constant `1/2` in
  place of `1/4`, both weaker than (i).
* The CFN (symmetric two-state) model on a finite tree: `cfn_corr`, `cfn_corr_abs`,
  `cfn_convexOrder`, `cfn_two_sided_mgf`, `cfn_tail_bound`, `cfn_mgf_le_lamMax`, `cfn_mgf_odd`.
  The matrix is `Σ i j = ∏ |ρ e|` over the edges of the path from `i` to `j`, for `|ρ e| < 1`.  In
  `cfn_convexOrder` the linear statistic is `∑ i, c i τ i x_i / 2` for a sign pattern `τ`.
* Uniformity in the volume, finite form: `mgf_le_of_dominated`.  A bound `χ` on the zero-field row
  sums of a system with couplings `K'` bounds the constant of every system with `0 ≤ K ≤ K'`, for
  every field (so also for boundary conditions, which act as fields).
* `corrForm_no_coupling`: for independent spins `Σ` is the identity, so the tail bound in (i) is a
  factor 2 weaker in the exponent than McDiarmid's inequality.
* Tools proved on the way: `dss_influence` and `cov_le_corr` (the covariance in any field is at
  most the zero-field correlation) and `corr_mono` (Griffiths' second inequality).

## What is not proved

* Nothing in infinite volume: Gibbs measures on `Z^d` are not constructed, and the finiteness of
  the zero-field susceptibility below the critical inverse temperature (Aizenman, Barsky,
  Fernández) is not formalised.  The lattice statement "below the critical point the constants are
  bounded by the zero-field susceptibility, uniformly in the volume, for any field and boundary
  condition" is covered only up to these two inputs, by `mgf_le_of_dominated`.
* For the best constant only the window `[λ_max/8, λ_max/4]` is given, not its value.
* In the general extension the sets `{a < b}` are assumed measurable, `F` measurable, `exp` of the
  interaction integrable and `c ≥ 0`.  `Kbar` is any upper bound, not necessarily the supremum.
* The CFN tree is given by a parent map with `p k ≤ k` (vertex `k + 1` has parent `p k`).  That
  every finite rooted tree can be numbered like this is not proved here.
* What was known: that the ferromagnetic covariance in any field is at most the zero-field one (Ding,
  Song and Sun), qualitative Gaussian concentration on `Z^d` at zero field (Chazottes, Gallo and
  Takahashi), and a coupling method that should give explicit but larger bounds in any field
  (Chazottes, Collet, Külske and Redig).  The convex order comparison and the constant `c^T Σ c` were
  not found in the literature.  That is a statement about a search, not a claim of priority.

## Proof idea

Percus duplication: fix the unordered pairs `{x_i, x'_i}`.  The orientations then form a zero-field
ferromagnetic Ising model on the sites where the copies disagree (`exists_weight_sorted`).  At zero
field an odd function with increments at most `2 d i` is dominated in convex order by
`∑ i, d i x_i`: expand into random clusters (Edwards and Sokal) and compare with independent signs
on the clusters (`zeroField_dom`).  This gives the comparison theorem.  For the exponential bound,
the second derivative of `log E_h e^{tS}` is a variance under another field, and every such
covariance is at most the zero-field correlation (Ding, Song and Sun; their theorem is proved here
by induction and the FKG inequality).  In the general case Griffiths' second inequality replaces
the random couplings of the duplicated system by `Kbar`.

## Sources

* J. Ding, J. Song, R. Sun, arXiv:2107.09243, Theorem 1.1 and Corollary 1.3.
* Classical: J. K. Percus (duplicate variables), R. G. Edwards and A. D. Sokal (random cluster
  representation), R. B. Griffiths and J. Ginibre (correlation inequalities), C. M. Fortuin,
  P. W. Kasteleyn and J. Ginibre (FKG), C. M. Newman (Gaussian bounds for ferromagnets).
* J.-R. Chazottes, P. Collet, C. Külske, F. Redig, Probab. Theory Related Fields 137 (2007):
  concentration through couplings and a disagreement matrix.  This is the closest route to an
  explicit bound valid in any field.
* J.-R. Chazottes, S. Gallo, D. Y. Takahashi, arXiv:2602.14618, Theorem 4.1: qualitative Gaussian
  concentration for the nearest neighbour Ising model on `Z^d`, `d ≥ 2`, in the uniqueness
  regime.  That theorem is for zero external field.
* Phylogenetics: `Σ` has to be built from `|ρ e|`.  With the signed `ρ e` the bound is false: for
  one edge with `ρ = -0.9` and `F = (x_1 - x_2)/2` the variance of `F` is `0.95`, while the signed
  matrix gives `c^T Σ c / 4 = 0.05`.
-/

namespace AppliedTheorems.IsingConvexOrder

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The model -/

/-- The spin value of a boolean: `true` is `+1`, `false` is `-1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The exponent `∑ i j, K i j x_i x_j + ∑ i, h i x_i` of the Gibbs weight. -/
def energy (K : V → V → ℝ) (h : V → ℝ) (x : V → Bool) : ℝ :=
  (∑ i, ∑ j, K i j * (spin (x i) * spin (x j))) + ∑ i, h i * spin (x i)

/-- The Gibbs weight. -/
noncomputable def weight (K : V → V → ℝ) (h : V → ℝ) (x : V → Bool) : ℝ :=
  Real.exp (energy K h x)

/-- The partition function. -/
noncomputable def partition (K : V → V → ℝ) (h : V → ℝ) : ℝ := ∑ x, weight K h x

/-- Expectation under the Ising measure with couplings `K` and field `h`. -/
noncomputable def avg (K : V → V → ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ x, weight K h x * f x) / partition K h

/-- Zero-field two-point function. -/
noncomputable def corr (K : V → V → ℝ) (i j : V) : ℝ :=
  avg K 0 (fun x => spin (x i) * spin (x j))

/-- The quadratic form `c^T Σ c` of the zero-field correlation matrix. -/
noncomputable def corrForm (K : V → V → ℝ) (c : V → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * corr K i j

/-- Flip the spin at `i`. -/
def flip (x : V → Bool) (i : V) : V → Bool := Function.update x i (!x i)

/-- Flipping spin `i` changes `F` by at most `c i`. -/
def HasIncr (F : (V → Bool) → ℝ) (c : V → ℝ) : Prop := ∀ x i, |F x - F (flip x i)| ≤ c i

/-- The linear statistic `S(x) = ∑ i, c i x_i / 2`. -/
noncomputable def linStat (c : V → ℝ) (x : V → Bool) : ℝ := ∑ i, c i * spin (x i) / 2

@[simp] lemma spin_true : spin true = 1 := rfl
@[simp] lemma spin_false : spin false = -1 := rfl
@[simp] lemma spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp
@[simp] lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp

lemma weight_pos (K : V → V → ℝ) (h : V → ℝ) (x : V → Bool) : 0 < weight K h x := Real.exp_pos _

lemma partition_pos (K : V → V → ℝ) (h : V → ℝ) : 0 < partition K h :=
  sum_pos (fun x _ => weight_pos K h x) univ_nonempty

section Avg

variable (K : V → V → ℝ) (h : V → ℝ)

lemma avg_const (a : ℝ) : avg K h (fun _ => a) = a := by
  have := (partition_pos K h).ne'
  unfold avg
  rw [← sum_mul]
  unfold partition at *
  field_simp

lemma avg_add (f g : (V → Bool) → ℝ) : avg K h (fun x => f x + g x) = avg K h f + avg K h g := by
  simp [avg, mul_add, sum_add_distrib, add_div]

lemma avg_sub (f g : (V → Bool) → ℝ) : avg K h (fun x => f x - g x) = avg K h f - avg K h g := by
  simp [avg, mul_sub, sum_sub_distrib, sub_div]

lemma avg_const_mul (a : ℝ) (f : (V → Bool) → ℝ) : avg K h (fun x => a * f x) = a * avg K h f := by
  simp only [avg, mul_left_comm _ a, ← mul_sum, mul_div_assoc]

lemma avg_mul_const (a : ℝ) (f : (V → Bool) → ℝ) : avg K h (fun x => f x * a) = avg K h f * a := by
  rw [mul_comm, ← avg_const_mul]; simp only [mul_comm]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → (V → Bool) → ℝ) :
    avg K h (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg K h (f i) := by
  unfold avg
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

lemma avg_mono {f g : (V → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) : avg K h f ≤ avg K h g :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (weight_pos K h x).le)
    (partition_pos K h).le

lemma avg_nonneg {f : (V → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg K h f := by
  simpa [avg_const] using avg_mono K h (f := fun _ => 0) hf

end Avg

/-! ### Random cluster (Edwards-Sokal) expansion -/

/-- **Edwards-Sokal.** A zero-field ferromagnetic Ising sum is a positive combination of
uniform sums over cluster signs.  Here `π` maps a site to its cluster. -/
theorem fk_nonneg (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (f : (V → Bool) → ℝ)
    (hf : ∀ (n : ℕ) (π : V → Fin n), 0 ≤ ∑ σ : Fin n → Bool, f (σ ∘ π)) :
    0 ≤ ∑ x, weight K 0 x * f x := by
  classical
  have hw : ∀ x : V → Bool, weight K 0 x = (∏ p : V × V, Real.exp (-K p.1 p.2)) *
      ∑ t ∈ (univ : Finset (V × V)).powerset, (∏ p ∈ t, (Real.exp (2 * K p.1 p.2) - 1)) *
        (if ∀ p ∈ t, x p.1 = x p.2 then 1 else 0) := by
    intro x
    have h1 : ∀ p : V × V, Real.exp (K p.1 p.2 * (spin (x p.1) * spin (x p.2))) =
        Real.exp (-K p.1 p.2) *
          (1 + (Real.exp (2 * K p.1 p.2) - 1) * (if x p.1 = x p.2 then 1 else 0)) := by
      intro p
      by_cases he : x p.1 = x p.2
      · simp only [he, ite_true, spin_mul_self, mul_one, add_sub_cancel, ← Real.exp_add]
        congr 1; ring
      · have : spin (x p.1) * spin (x p.2) = -1 := by
          revert he; cases x p.1 <;> cases x p.2 <;> simp
        simp only [he, ite_false, this, mul_zero, add_zero, mul_one, mul_neg_one]
    have h2 : weight K 0 x = ∏ p : V × V, Real.exp (K p.1 p.2 * (spin (x p.1) * spin (x p.2))) := by
      rw [← Real.exp_sum, Fintype.sum_prod_type]; simp [weight, energy]
    rw [h2, prod_congr rfl (fun p _ => h1 p), prod_mul_distrib, prod_one_add]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib, prod_boole]
    congr
  simp_rw [hw, mul_assoc, ← mul_sum]
  refine mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_nonneg fun t _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  refine mul_nonneg (prod_nonneg fun p _ => ?_) ?_
  · have := Real.one_le_exp (mul_nonneg zero_le_two (hK p.1 p.2)); linarith
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  let r : V → V → Prop := fun a b => (a, b) ∈ t
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quot r)
  set π : V → Fin n := fun v => e (Quot.mk r v) with hπ
  have hsurj : Function.Surjective π := fun k => by
    obtain ⟨v, hv⟩ := Quot.exists_rep (e.symm k)
    exact ⟨v, by simp [hπ, hv]⟩
  have himg : (univ.filter fun x : V → Bool => ∀ p ∈ t, x p.1 = x p.2) =
      univ.image (fun σ : Fin n → Bool => σ ∘ π) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      refine ⟨fun k => Quot.lift x (fun a b (hab : r a b) => hx (a, b) hab) (e.symm k), ?_⟩
      funext v
      simp [hπ]
    · rintro ⟨σ, rfl⟩ p hp
      have : Quot.mk r p.1 = Quot.mk r p.2 := Quot.sound hp
      simp [hπ, this]
  rw [himg, sum_image (fun a _ b _ hab => hsurj.injective_comp_right hab)]
  exact hf n π

/-! ### Rademacher signs: the linear function is extremal -/

lemma convex_spread {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {u δ d : ℝ} (h : |δ| ≤ d) :
    φ (u + δ) + φ (u - δ) ≤ φ (u + d) + φ (u - d) := by
  rcases (abs_nonneg δ |>.trans h).eq_or_lt with hd | hd
  · have : δ = 0 := abs_nonpos_iff.mp (h.trans hd.ge)
    simp [this, ← hd]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  set a : ℝ := (d + δ) / (2 * d) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha1 : 0 ≤ 1 - a := by
    rw [sub_nonneg, ha, div_le_one (by linarith)]; linarith
  have e1 := hφ.2 (Set.mem_univ (u + d)) (Set.mem_univ (u - d)) ha0 ha1 (by ring)
  have e2 := hφ.2 (Set.mem_univ (u + d)) (Set.mem_univ (u - d)) ha1 ha0 (by ring)
  have k1 : a • (u + d) + (1 - a) • (u - d) = u + δ := by
    simp only [smul_eq_mul, ha]; field_simp; ring
  have k2 : (1 - a) • (u + d) + a • (u - d) = u - δ := by
    simp only [smul_eq_mul, ha]; field_simp; ring
  rw [k1] at e1
  rw [k2] at e2
  simp only [smul_eq_mul] at e1 e2
  linarith

lemma sum_bool_cube_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ σ, f σ = ∑ τ : Fin n → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sum_add_distrib]
  rfl

/-- A function of independent uniform signs whose `k`-th increment is at most `2 d k` is dominated
in convex order by its mean plus `∑ k, d k σ_k`. -/
theorem rademacher_dom (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ) (d : Fin n → ℝ),
      (∀ σ k, |g σ - g (flip σ k)| ≤ 2 * d k) →
      ∑ σ, φ (g σ) ≤ ∑ σ : Fin n → Bool, φ ((∑ τ, g τ) / 2 ^ n + ∑ k, d k * spin (σ k)) := by
  intro n
  induction n with
  | zero =>
    intro g d _
    simp
  | succ n ih =>
    intro g d hg
    set gt : (Fin n → Bool) → ℝ := fun τ => g (Fin.cons true τ) with hgt
    set gf : (Fin n → Bool) → ℝ := fun τ => g (Fin.cons false τ) with hgf
    set mt : ℝ := (∑ τ, gt τ) / 2 ^ n with hmt
    set mf : ℝ := (∑ τ, gf τ) / 2 ^ n with hmf
    set d' : Fin n → ℝ := fun k => d k.succ
    have hinc : ∀ b : Bool, ∀ σ k, |g (Fin.cons b σ) - g (Fin.cons b (flip σ k))| ≤ 2 * d' k := by
      intro b σ k
      have := hg (Fin.cons b σ) k.succ
      rwa [show flip (Fin.cons b σ : Fin (n + 1) → Bool) k.succ = Fin.cons b (flip σ k) by
        simp only [flip, Fin.cons_succ, Fin.cons_update]] at this
    have hδ : |(mt - mf) / 2| ≤ d 0 := by
      have hsum : |∑ τ, (gt τ - gf τ)| ≤ (2 : ℝ) ^ n * (2 * d 0) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * d 0) fun τ _ => ?_).trans
          (by simp))
        have := hg (Fin.cons true τ) 0
        rwa [show flip (Fin.cons true τ : Fin (n + 1) → Bool) 0 = Fin.cons false τ by
          simp only [flip, Fin.cons_zero, Fin.update_cons_zero, Bool.not_true]] at this
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      rw [hmt, hmf, div_sub_div_same, ← sum_sub_distrib, abs_div, abs_div, abs_of_pos h2,
        abs_two, div_div, div_le_iff₀ (by positivity)]
      linarith
    have hmean : (∑ τ, g τ) / 2 ^ (n + 1) = (mt + mf) / 2 := by
      rw [sum_bool_cube_succ, sum_add_distrib, hmt, hmf, pow_succ]
      simp only [hgt, hgf]
      ring
    rw [sum_bool_cube_succ, sum_bool_cube_succ, hmean, sum_add_distrib]
    have it := ih gt d' (hinc true)
    have if_ := ih gf d' (hinc false)
    refine (add_le_add it if_).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun τ _ => ?_
    set R : ℝ := ∑ k, d' k * spin (τ k)
    have hR : ∀ b : Bool, ∑ k : Fin (n + 1), d k * spin ((Fin.cons b τ : Fin (n + 1) → Bool) k)
        = d 0 * spin b + R := by
      intro b
      rw [Fin.sum_univ_succ]
      simp [R, d']
    rw [hR, hR, ← hmt, ← hmf]
    have := convex_spread hφ (u := (mt + mf) / 2 + R) hδ
    have e1 : mt + R = (mt + mf) / 2 + R + (mt - mf) / 2 := by ring
    have e2 : mf + R = (mt + mf) / 2 + R - (mt - mf) / 2 := by ring
    have e3 : (mt + mf) / 2 + (d 0 * spin true + R) = (mt + mf) / 2 + R + d 0 := by
      rw [spin_true]; ring
    have e4 : (mt + mf) / 2 + (d 0 * spin false + R) = (mt + mf) / 2 + R - d 0 := by
      rw [spin_false]; ring
    rwa [e1, e2, e3, e4]

/-- Changing the spins in `s` changes `G` by at most the sum of the single-flip bounds. -/
lemma abs_sub_flipSet (G : (V → Bool) → ℝ) (e : V → ℝ) (hG : ∀ x i, |G x - G (flip x i)| ≤ e i)
    (x : V → Bool) (s : Finset V) :
    |G x - G (fun i => if i ∈ s then !x i else x i)| ≤ ∑ i ∈ s, e i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have : (fun i => if i ∈ insert a s then !x i else x i)
        = flip (fun i => if i ∈ s then !x i else x i) a := by
      funext i
      by_cases hi : i = a
      · subst hi; simp [flip, ha]
      · simp [flip, hi]
    rw [this, sum_insert ha, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add ih (hG _ a))

/-- Zero-field ferromagnetic Ising model: an odd function with increments `2 d i` is dominated in
convex order by `∑ i, d i x_i`. -/
theorem zeroField_dom (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (G : (V → Bool) → ℝ) (d : V → ℝ)
    (hodd : ∀ x : V → Bool, G (fun i => !x i) = -G x)
    (hG : ∀ x i, |G x - G (flip x i)| ≤ 2 * d i) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ x, weight K 0 x * φ (G x) ≤ ∑ x, weight K 0 x * φ (∑ i, d i * spin (x i)) := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine fk_nonneg K hK _ fun n π => ?_
  rw [sum_sub_distrib, sub_nonneg]
  set g : (Fin n → Bool) → ℝ := fun σ => G (σ ∘ π) with hg
  set D : Fin n → ℝ := fun k => ∑ i ∈ univ.filter (fun i => π i = k), d i with hD
  have hinc : ∀ σ k, |g σ - g (flip σ k)| ≤ 2 * D k := by
    intro σ k
    have : (flip σ k) ∘ π = fun i => if i ∈ univ.filter (fun i => π i = k) then !(σ ∘ π) i
        else (σ ∘ π) i := by
      funext i
      by_cases hi : π i = k
      · simp [flip, hi]
      · simp [flip, hi]
    simp only [hg, this, hD, mul_sum]
    exact abs_sub_flipSet G (fun i => 2 * d i) hG _ _
  have hmean : ∑ σ, g σ = 0 := by
    have hinv : Function.Involutive (fun (σ : Fin n → Bool) k => !σ k) := fun σ => by
      funext k; simp
    have h1 : ∑ σ : Fin n → Bool, g (fun k => !σ k) = ∑ σ, g σ :=
      Equiv.sum_comp (hinv.toPerm _) g
    have h2 : ∑ σ : Fin n → Bool, g (fun k => !σ k) = -∑ σ, g σ := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun σ _ => hodd (σ ∘ π)
    linarith
  have hlin : ∀ σ : Fin n → Bool, ∑ k, D k * spin (σ k) = ∑ i, d i * spin ((σ ∘ π) i) := by
    intro σ
    rw [← sum_fiberwise univ π (fun i => d i * spin ((σ ∘ π) i))]
    refine sum_congr rfl fun k _ => ?_
    rw [hD, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp [(mem_filter.mp hi).2]
  have := rademacher_dom φ hφ n g D hinc
  simp_rw [hmean, zero_div, zero_add, hlin] at this
  exact this

/-! ### Two replicas: conditioning on the unordered pairs `{x i, x' i}` -/

section Sorted

variable {α : V → Type*} [∀ i, LinearOrder (α i)]

/-- The exponent `∑ i j, U i j (x i) (x j)` for a general pair potential. -/
def pot (U : ∀ i j, α i → α j → ℝ) (x : ∀ i, α i) : ℝ := ∑ i, ∑ j, U i j (x i) (x j)

/-- Each off-diagonal pair potential is supermodular. -/
def Supermodular (U : ∀ i j, α i → α j → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, a ≤ b → ∀ a' b', a' ≤ b' → U i j a b' + U i j b a' ≤ U i j a a' + U i j b b'

/-- Changing the value at site `i` changes `F` by at most `c i`. -/
def HasIncrOn (F : (∀ i, α i) → ℝ) (c : V → ℝ) : Prop :=
  ∀ x i a, |F x - F (Function.update x i a)| ≤ c i

/-- First replica after sorting: the larger value where `z i`, else the smaller one. -/
def upper (z : V → Bool) (x x' : ∀ i, α i) : ∀ i, α i :=
  fun i => if z i then max (x i) (x' i) else min (x i) (x' i)

/-- Second replica after sorting. -/
def lower (z : V → Bool) (x x' : ∀ i, α i) : ∀ i, α i :=
  fun i => if z i then min (x i) (x' i) else max (x i) (x' i)

/-- Exchange the two replicas at the sites where `τ` holds (first component). -/
def swapL (τ : V → Bool) (x x' : ∀ i, α i) : ∀ i, α i := fun i => if τ i then x' i else x i

/-- Exchange the two replicas at the sites where `τ` holds (second component). -/
def swapR (τ : V → Bool) (x x' : ∀ i, α i) : ∀ i, α i := fun i => if τ i then x i else x' i

/-- The couplings of the signs, given the unordered pairs. -/
noncomputable def gain (U : ∀ i j, α i → α j → ℝ) (x x' : ∀ i, α i) (i j : V) : ℝ :=
  if i = j then 0 else
    (U i j (max (x i) (x' i)) (max (x j) (x' j)) + U i j (min (x i) (x' i)) (min (x j) (x' j))
      - U i j (max (x i) (x' i)) (min (x j) (x' j))
      - U i j (min (x i) (x' i)) (max (x j) (x' j))) / 2

/-- The increment bounds on the disagreement set. -/
noncomputable def dinc (c : V → ℝ) (x x' : ∀ i, α i) (i : V) : ℝ := if x i = x' i then 0 else c i

/-- Averaging over all exchanges is averaging over all orientations of the sorted pairs. -/
lemma sum_swap_eq_sum_sorted {M : Type*} [AddCommMonoid M]
    (f : (∀ i, α i) → (∀ i, α i) → M) (x x' : ∀ i, α i) :
    ∑ τ : V → Bool, f (swapL τ x x') (swapR τ x x') =
      ∑ z : V → Bool, f (upper z x x') (lower z x x') := by
  have hinv : Function.Involutive
      (fun (τ : V → Bool) i => xor (τ i) (decide (x' i < x i))) := fun τ => by
    funext i; simp
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun τ => ?_
  have h1 : swapL τ x x' = upper (hinv.toPerm _ τ) x x' := by
    funext i
    simp only [swapL, upper, Function.Involutive.coe_toPerm]
    by_cases ht : τ i = true <;> rcases lt_or_ge (x' i) (x i) with h | h
    · simp [ht, h, min_eq_right h.le]
    · simp [ht, not_lt.mpr h, max_eq_right h]
    · simp [ht, h, max_eq_left h.le]
    · simp [ht, not_lt.mpr h, min_eq_left h]
  have h2 : swapR τ x x' = lower (hinv.toPerm _ τ) x x' := by
    funext i
    simp only [swapR, lower, Function.Involutive.coe_toPerm]
    by_cases ht : τ i = true <;> rcases lt_or_ge (x' i) (x i) with h | h
    · simp [ht, h, max_eq_left h.le]
    · simp [ht, not_lt.mpr h, min_eq_left h]
    · simp [ht, h, min_eq_right h.le]
    · simp [ht, not_lt.mpr h, max_eq_right h]
  rw [h1, h2]

lemma gain_nonneg {U : ∀ i j, α i → α j → ℝ} (hU : Supermodular U) (x x' : ∀ i, α i) (i j : V) :
    0 ≤ gain U x x' i j := by
  unfold gain
  split_ifs with h
  · exact le_rfl
  have := hU i j h _ _ (min_le_max (a := x i) (b := x' i)) _ _ (min_le_max (a := x j) (b := x' j))
  linarith

/-- Given the unordered pairs, the signs form a zero-field Ising model with couplings `gain`. -/
lemma exists_weight_sorted (U : ∀ i j, α i → α j → ℝ) (x x' : ∀ i, α i) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : V → Bool,
      Real.exp (pot U (upper z x x')) * Real.exp (pot U (lower z x x'))
        = A * weight (gain U x x') 0 z := by
  set M : ∀ i, α i := fun i => max (x i) (x' i) with hM
  set m : ∀ i, α i := fun i => min (x i) (x' i) with hm
  set base : V → V → ℝ := fun i j => if i = j then U i j (M i) (M j) + U i j (m i) (m j) else
    (U i j (M i) (M j) + U i j (m i) (m j) + U i j (M i) (m j) + U i j (m i) (M j)) / 2
    with hbase
  refine ⟨Real.exp (∑ i, ∑ j, base i j), Real.exp_pos _, fun z => ?_⟩
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have key : ∀ i j, U i j (upper z x x' i) (upper z x x' j) + U i j (lower z x x' i) (lower z x x' j)
      = base i j + gain U x x' i j * (spin (z i) * spin (z j)) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [hbase, gain, ite_true, zero_mul, add_zero, upper, lower, hM, hm]
      cases z i <;> simp [add_comm]
    · simp only [hbase, gain, h, ite_false, upper, lower, hM, hm]
      cases z i <;> cases z j <;> simp [spin] <;> ring
  simp only [pot, energy, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, ← sum_add_distrib, key]

/-- **The conditional comparison.**  For fixed unordered pairs, the Gibbs weighted sum over the
orientations of
`φ (F x - F x')` is at most that of `φ (∑ i, c i z i)` over the disagreement set. -/
theorem sorted_dom (U : ∀ i j, α i → α j → ℝ) (hU : Supermodular U)
    (F : (∀ i, α i) → ℝ) (c : V → ℝ) (hF : HasIncrOn F c) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x x' : ∀ i, α i) :
    ∑ z : V → Bool, Real.exp (pot U (upper z x x')) * Real.exp (pot U (lower z x x'))
        * φ (F (upper z x x') - F (lower z x x'))
      ≤ ∑ z : V → Bool, Real.exp (pot U (upper z x x')) * Real.exp (pot U (lower z x x'))
        * φ (∑ i, dinc c x x' i * spin (z i)) := by
  obtain ⟨A, hA, hw⟩ := exists_weight_sorted U x x'
  simp_rw [hw, mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  refine zeroField_dom (gain U x x') (gain_nonneg hU x x')
    (fun z => F (upper z x x') - F (lower z x x')) (dinc c x x') (fun z => ?_) (fun z i => ?_) φ hφ
  · have h1 : upper (fun i => !z i) x x' = lower z x x' := by
      funext i; by_cases hz : z i = true <;> simp [upper, lower, hz]
    have h2 : lower (fun i => !z i) x x' = upper z x x' := by
      funext i; by_cases hz : z i = true <;> simp [upper, lower, hz]
    simp only [h1, h2, neg_sub]
  · have h1 : upper (flip z i) x x' = Function.update (upper z x x') i (lower z x x' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; by_cases hz : z j = true <;> simp [upper, lower, flip, hz]
      · simp [upper, flip, hj]
    have h2 : lower (flip z i) x x' = Function.update (lower z x x') i (upper z x x' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; by_cases hz : z j = true <;> simp [upper, lower, flip, hz]
      · simp [lower, flip, hj]
    rw [h1, h2]
    by_cases he : x i = x' i
    · have e : lower z x x' i = upper z x x' i := by simp [upper, lower, he]
      have e1 : Function.update (upper z x x') i (lower z x x' i) = upper z x x' := by
        rw [e, Function.update_eq_self]
      have e2 : Function.update (lower z x x') i (upper z x x' i) = lower z x x' := by
        rw [← e, Function.update_eq_self]
      simp [e1, e2, dinc, he]
    · simp only [dinc, he, ite_false]
      have a := hF (upper z x x') i (lower z x x' i)
      have b := hF (lower z x x') i (upper z x x' i)
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]

end Sorted

/-! ### The comparison theorem for the Ising model -/

/-- The Ising model with field written as a pair potential; fields sit on the diagonal. -/
def isingPot (K : V → V → ℝ) (h : V → ℝ) (i j : V) (a b : Bool) : ℝ :=
  K i j * (spin a * spin b) + if i = j then h i * spin a else 0

lemma pot_isingPot (K : V → V → ℝ) (h : V → ℝ) (x : V → Bool) :
    pot (isingPot K h) x = energy K h x := by
  simp [pot, isingPot, energy, sum_add_distrib, sum_ite_eq]

lemma supermodular_isingPot (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ) :
    Supermodular (α := fun _ => Bool) (isingPot K h) := by
  intro i j hij a b hab a' b' hab'
  simp only [isingPot, hij, ite_false, add_zero]
  have h1 : spin a ≤ spin b := by revert hab; cases a <;> cases b <;> simp [spin]
  have h2 : spin a' ≤ spin b' := by revert hab'; cases a' <;> cases b' <;> simp [spin]
  nlinarith [mul_nonneg (hK i j) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

lemma incr_nonneg {F : (V → Bool) → ℝ} {c : V → ℝ} (hF : HasIncr F c) (i : V) : 0 ≤ c i :=
  (abs_nonneg _).trans (hF (fun _ => true) i)

lemma HasIncr.hasIncrOn {F : (V → Bool) → ℝ} {c : V → ℝ} (hF : HasIncr F c) :
    HasIncrOn (α := fun _ => Bool) F c := by
  intro x i a
  by_cases h : a = x i
  · subst h; simpa using incr_nonneg hF i
  · have : a = !x i := by revert h; cases a <;> cases x i <;> simp
    subst this; exact hF x i

lemma linStat_sorted_term (r : ℝ) (a b t : Bool) :
    r * spin (if t = true then max a b else min a b) / 2
      - r * spin (if t = true then min a b else max a b) / 2
      = (if a = b then 0 else r) * spin t := by
  have e1 : max true false = true := rfl
  have e2 : max false true = true := rfl
  have e3 : min true false = false := rfl
  have e4 : min false true = false := rfl
  cases a <;> cases b <;> cases t <;> simp <;> ring

/-- **Comparison theorem.**  For a ferromagnetic Ising model with arbitrary field and two
independent copies `x, x'`, `F x - F x'` is dominated in convex order by `S x - S x'`. -/
theorem convexOrder (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    avg K h (fun x => avg K h (fun x' => φ (F x - F x')))
      ≤ avg K h (fun x => avg K h (fun x' => φ (linStat c x - linStat c x'))) := by
  have key : ∀ G : (V → Bool) → ℝ, avg K h (fun x => avg K h (fun x' => φ (G x - G x')))
      = (∑ p : (V → Bool) × (V → Bool), weight K h p.1 * weight K h p.2 * φ (G p.1 - G p.2))
        / partition K h ^ 2 := by
    intro G
    rw [Fintype.sum_prod_type]
    simp only [avg, mul_div_assoc', ← sum_div, div_div, ← sq, mul_sum, mul_assoc]
  rw [key F, key (linStat c)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  set α : V → Type := fun _ => Bool
  have hswap : ∀ f : (V → Bool) → (V → Bool) → ℝ,
      (2 : ℝ) ^ Fintype.card V * ∑ p : (V → Bool) × (V → Bool), f p.1 p.2
        = ∑ p : (V → Bool) × (V → Bool), ∑ z : V → Bool,
            f (upper (α := α) z p.1 p.2) (lower (α := α) z p.1 p.2) := by
    intro f
    have h1 : ∀ τ : V → Bool, ∑ p : (V → Bool) × (V → Bool),
        f (swapL (α := α) τ p.1 p.2) (swapR (α := α) τ p.1 p.2) = ∑ p : (V → Bool) × (V → Bool), f p.1 p.2 := by
      intro τ
      have hinv : Function.Involutive (fun p : (V → Bool) × (V → Bool) =>
          ((swapL (α := α) τ p.1 p.2, swapR (α := α) τ p.1 p.2) :
            (V → Bool) × (V → Bool))) := by
        intro p
        ext i <;> simp only [swapL, swapR] <;> cases τ i <;> rfl
      exact Equiv.sum_comp (hinv.toPerm _) (fun p => f p.1 p.2)
    simp_rw [← sum_swap_eq_sum_sorted (α := α) f]
    rw [sum_comm]
    simp only [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_mul_le_mul_left ?_ (pow_pos (two_pos : (0 : ℝ) < 2) (Fintype.card V))
  rw [hswap (fun x x' => weight K h x * weight K h x' * φ (F x - F x')),
    hswap (fun x x' => weight K h x * weight K h x' * φ (linStat c x - linStat c x'))]
  refine sum_le_sum fun p _ => ?_
  have hlin : ∀ z : V → Bool, linStat c (upper (α := α) z p.1 p.2)
      - linStat c (lower (α := α) z p.1 p.2) = ∑ i, dinc (α := α) c p.1 p.2 i * spin (z i) := by
    intro z
    simp only [linStat, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact linStat_sorted_term (c i) (p.1 i) (p.2 i) (z i)
  have := sorted_dom (α := α) (isingPot K h) (supermodular_isingPot K hK h) F c hF.hasIncrOn φ hφ
    p.1 p.2
  simp only [pot_isingPot] at this
  simp only [weight, hlin]
  exact this

/-! ### The Ding-Song-Sun inequality -/

lemma spin_cases (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp

lemma real_tanh_add (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have ha := (Real.cosh_pos a).ne'
  have hb := (Real.cosh_pos b).ne'
  have hab := (Real.cosh_pos (a + b)).ne'
  rw [Real.cosh_add] at hab
  have : (1 + Real.sinh a / Real.cosh a * (Real.sinh b / Real.cosh b)) =
      (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b) / (Real.cosh a * Real.cosh b) := by
    field_simp
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add, this]
  field_simp

/-- The algebraic heart of the Ding-Song-Sun induction: a common shift `d` exists. -/
lemma exists_shift_aux (a b c : ℝ) (hab : b ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ a + b) :
    ∃ d, -1 < d ∧ d < 1 ∧
      (1 + a * c) * (1 - d) ≤ (1 + a * d) * (1 + (a - b) / 2 * c) ∧
      (1 - b * c) * (1 + d) ≤ (1 + b * d) * (1 + (a - b) / 2 * c) := by
  have ha0 : 0 ≤ a := by linarith
  set P := 1 + a * c with hP
  set Q := 1 + (a - b) / 2 * c with hQ
  have hQ0 : 0 < Q := by have := mul_nonneg (show 0 ≤ (a - b) / 2 by linarith) hc; linarith
  have hPQ : Q ≤ P := by
    have := mul_nonneg (show 0 ≤ (a + b) / 2 by linarith) hc
    rw [hP, hQ]; nlinarith
  have hD : 0 < P + a * Q := by have := mul_nonneg ha0 hQ0.le; linarith
  set d := (P - Q) / (P + a * Q) with hd
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hD.le
  have hd1 : d < 1 := by
    rw [hd, div_lt_one hD]; have := mul_nonneg ha0 hQ0.le; linarith
  have hmul : d * (P + a * Q) = P - Q := by rw [hd]; exact div_mul_cancel₀ _ hD.ne'
  refine ⟨d, by linarith, hd1, ?_, ?_⟩
  · have : (1 + a * d) * Q - P * (1 - d) = 0 := by linear_combination hmul
    linarith
  · have hbc : 1 - b * c = 2 * Q - P := by rw [hP, hQ]; ring
    rw [hbc]
    have key : 0 ≤ (P - Q) * (2 * (P - Q) + (a + b) * Q) :=
      mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg hs hQ0.le))
    have : ((1 + b * d) * Q - (2 * Q - P) * (1 + d)) * (P + a * Q)
        = (P - Q) * (2 * (P - Q) + (a + b) * Q) := by
      linear_combination (b * Q - 2 * Q + P) * hmul
    have h0 : 0 ≤ (1 + b * d) * Q - (2 * Q - P) * (1 + d) :=
      nonneg_of_mul_nonneg_left (this ▸ key) hD
    linarith

lemma exists_shift (a b c : ℝ) (hab : b ≤ a) (hc : 0 ≤ c) :
    ∃ d, -1 < d ∧ d < 1 ∧
      (1 + a * c) * (1 - d) ≤ (1 + a * d) * (1 + (a - b) / 2 * c) ∧
      (1 - b * c) * (1 + d) ≤ (1 + b * d) * (1 + (a - b) / 2 * c) := by
  rcases le_total 0 (a + b) with hs | hs
  · exact exists_shift_aux a b c hab hc hs
  · obtain ⟨d, h1, h2, h3, h4⟩ := exists_shift_aux (-b) (-a) c (by linarith) hc (by linarith)
    refine ⟨-d, by linarith, by linarith, ?_, ?_⟩
    · convert h4 using 1 <;> ring
    · convert h3 using 1 <;> ring

/-- Lemma 2.1 of Ding-Song-Sun, with `a = tanh x`, `b = tanh y`, `c = tanh h_v`, `t = tanh z` and
`d = tanh H`. -/
lemma shift_ineq (a b c t : ℝ) (hb : -1 < b) (hab : b ≤ a) (ha : a < 1) (hc : 0 ≤ c) (hc1 : c < 1)
    (ht : (a - b) / 2 ≤ t) :
    ∃ d, -1 < d ∧ d < 1 ∧ ∀ C1 C2 : ℝ, 0 ≤ C1 → 0 ≤ C2 →
      C1 * ((a + c) / (1 + a * c)) - C2 * ((b - c) / (1 - b * c)) ≤
        C1 * ((1 - c) / (1 + t * c) * ((a + d) / (1 + a * d)) + (1 - (1 - c) / (1 + t * c)))
        - C2 * ((1 - c) / (1 + t * c) * ((b + d) / (1 + b * d)) - (1 - (1 - c) / (1 + t * c))) := by
  obtain ⟨d, hd, hd1, h1, h2⟩ := exists_shift a b c hab hc
  refine ⟨d, hd, hd1, fun C1 C2 hC1 hC2 => ?_⟩
  have hac : 0 < 1 + a * c := by
    nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) hc]
  have hbc : 0 < 1 - b * c := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) hc]
  have had : 0 < 1 + a * d := by
    nlinarith [mul_pos (show 0 < 1 + a by linarith) (show 0 < 1 + d by linarith),
      mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 - d by linarith)]
  have hbd : 0 < 1 + b * d := by
    nlinarith [mul_pos (show 0 < 1 + b by linarith) (show 0 < 1 + d by linarith),
      mul_pos (show 0 < 1 - b by linarith) (show 0 < 1 - d by linarith)]
  set m := (a - b) / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hmc : 0 < 1 + m * c := by have := mul_nonneg hm0 hc; linarith
  have htc : 1 + m * c ≤ 1 + t * c := by have := mul_le_mul_of_nonneg_right ht hc; linarith
  have htc0 : 0 < 1 + t * c := hmc.trans_le htc
  set α := (1 - c) / (1 + t * c) with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) htc0.le
  have hα1 : α ≤ (1 - c) / (1 + m * c) := div_le_div_of_nonneg_left (by linarith) hmc htc
  have k1 : α * ((1 - d) / (1 + a * d)) ≤ (1 - c) / (1 + a * c) := by
    refine (mul_le_mul_of_nonneg_right hα1 (div_nonneg (by linarith) had.le)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hmc had) hac]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - c by linarith)
    nlinarith [this]
  have k2 : α * ((1 + d) / (1 + b * d)) ≤ (1 - c) / (1 - b * c) := by
    refine (mul_le_mul_of_nonneg_right hα1 (div_nonneg (by linarith) hbd.le)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hmc hbd) hbc]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - c by linarith)
    nlinarith [this]
  have e1 : (a + c) / (1 + a * c) = 1 - (1 - a) * ((1 - c) / (1 + a * c)) := by
    field_simp; ring
  have e2 : (b - c) / (1 - b * c) = (1 + b) * ((1 - c) / (1 - b * c)) - 1 := by
    field_simp; ring
  have e3 : (a + d) / (1 + a * d) = 1 - (1 - a) * ((1 - d) / (1 + a * d)) := by
    field_simp; ring
  have e4 : (b + d) / (1 + b * d) = (1 + b) * ((1 + d) / (1 + b * d)) - 1 := by
    field_simp; ring
  rw [e1, e2, e3, e4]
  have p1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hC1 (show 0 ≤ 1 - a by linarith))
  have p2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hC2 (show 0 ≤ 1 + b by linarith))
  nlinarith [p1, p2]

/-! #### Fields, conditioning on one spin, monotonicity -/

/-- The couplings with site `v` removed. -/
def cut (K : V → V → ℝ) (v : V) (i j : V) : ℝ := if i = v ∨ j = v then 0 else K i j

/-- The field that a spin `+1` at `v` puts on the other sites. -/
def kfield (K : V → V → ℝ) (v u : V) : ℝ := if u = v then 0 else K u v + K v u

/-- Conditional expectation given `x v = b`, written as an expectation in the model without `v`. -/
noncomputable def condMean (K : V → V → ℝ) (f : V → ℝ) (v : V) (b : Bool)
    (g : (V → Bool) → ℝ) : ℝ :=
  avg (cut K v) (Function.update f v 0 + spin b • kfield K v) g

lemma cut_nonneg {K : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j) (v i j : V) : 0 ≤ cut K v i j := by
  unfold cut; split_ifs; exacts [le_rfl, hK i j]

lemma kfield_nonneg {K : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j) (v u : V) : 0 ≤ kfield K v u := by
  unfold kfield; split_ifs; exacts [le_rfl, add_nonneg (hK _ _) (hK _ _)]

lemma field_split (f : V → ℝ) (v : V) (x : V → Bool) :
    ∑ i, f i * spin (x i) = (∑ i, Function.update f v 0 i * spin (x i)) + f v * spin (x v) := by
  have : ∀ i, Function.update f v 0 i * spin (x i)
      = f i * spin (x i) - if i = v then f v * spin (x v) else 0 := by
    intro i
    by_cases h : i = v
    · subst h; simp
    · simp [h]
  simp [this, sum_sub_distrib]

lemma energy_field_split (K : V → V → ℝ) (f : V → ℝ) (v : V) (x : V → Bool) :
    energy K f x = energy K (Function.update f v 0) x + f v * spin (x v) := by
  simp only [energy, field_split f v x]; ring

lemma energy_cut (K : V → V → ℝ) (f : V → ℝ) (v : V) (x : V → Bool) :
    energy K f x = energy (cut K v) (Function.update f v 0 + spin (x v) • kfield K v) x
      + (f v * spin (x v) + K v v) := by
  have hquad : ∑ i, ∑ j, K i j * (spin (x i) * spin (x j))
      = (∑ i, ∑ j, cut K v i j * (spin (x i) * spin (x j)))
        + (∑ u, spin (x v) * kfield K v u * spin (x u)) + K v v := by
    have h1 : ∀ i j, K i j * (spin (x i) * spin (x j))
        = cut K v i j * (spin (x i) * spin (x j))
          + (if i = v then K v j * (spin (x v) * spin (x j)) else 0)
          + (if j = v then K i v * (spin (x i) * spin (x v)) else 0)
          - (if i = v then (if j = v then K v v else 0) else 0) := by
      intro i j
      unfold cut
      by_cases hi : i = v <;> by_cases hj : j = v <;> simp [hi, hj]
    have h2 : ∀ u, spin (x v) * kfield K v u * spin (x u)
        = K u v * (spin (x u) * spin (x v)) + K v u * (spin (x v) * spin (x u))
          - (if u = v then 2 * K v v else 0) := by
      intro u
      unfold kfield
      by_cases hu : u = v
      · subst hu; simp [two_mul]
      · simp [hu]; ring
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h1 i j, sum_congr rfl fun u _ => h2 u]
    simp only [sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_univ, ite_true]
    ring
  simp only [energy, field_split f v x, hquad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    sum_add_distrib]
  ring

lemma flip_flip (x : V → Bool) (v : V) : flip (flip x v) v = x := by
  funext i; by_cases h : i = v
  · subst h; simp [flip]
  · simp [flip, h]

@[simp] lemma flip_self (x : V → Bool) (v : V) : flip x v v = !x v := by simp [flip]

/-- A sum over the fibre `x v = b` of a function ignoring `x v` is half of the full sum. -/
lemma sum_fibre_half (v : V) (b : Bool) (g : (V → Bool) → ℝ) (hg : ∀ x, g (flip x v) = g x) :
    ∑ x ∈ univ.filter (fun x : V → Bool => x v = b), g x = (∑ x, g x) / 2 := by
  have h : ∑ x ∈ univ.filter (fun x : V → Bool => x v = b), g x
      = ∑ x ∈ univ.filter (fun x : V → Bool => ¬ x v = b), g x := by
    refine sum_nbij' (fun x => flip x v) (fun x => flip x v) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [hx]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      revert hx; cases b <;> cases hxv : x v <;> simp [hxv]
    · exact fun x _ => flip_flip x v
    · exact fun x _ => flip_flip x v
    · exact fun x _ => (hg x).symm
  have := sum_filter_add_sum_filter_not univ (fun x : V → Bool => x v = b) g
  linarith

lemma energy_flip_of_zero (K : V → V → ℝ) (g : V → ℝ) (v : V) (hg : g v = 0) (x : V → Bool) :
    energy (cut K v) g (flip x v) = energy (cut K v) g x := by
  have h : ∀ i, i ≠ v → flip x v i = x i := fun i hi => by simp [flip, hi]
  unfold energy
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = v ∨ j = v
    · simp [cut, hij]
    · rw [not_or] at hij; rw [h i hij.1, h j hij.2]
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = v
    · simp [hi, hg]
    · rw [h i hi]

/-- The partial partition function of the fibre `x v = b`. -/
noncomputable def fibreZ (K : V → V → ℝ) (f : V → ℝ) (v : V) (b : Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x : V → Bool => x v = b), weight K f x

lemma fibreZ_pos (K : V → V → ℝ) (f : V → ℝ) (v : V) (b : Bool) : 0 < fibreZ K f v b :=
  sum_pos (fun x _ => weight_pos K f x) ⟨fun _ => b, by simp⟩

lemma sum_split_spin (v : V) (g : (V → Bool) → ℝ) :
    ∑ x, g x = (∑ x ∈ univ.filter (fun x : V → Bool => x v = true), g x)
      + ∑ x ∈ univ.filter (fun x : V → Bool => x v = false), g x := by
  rw [← sum_filter_add_sum_filter_not univ (fun x : V → Bool => x v = true) g]
  simp only [Bool.not_eq_true]

lemma sum_fibre_weight (K : V → V → ℝ) (f : V → ℝ) (v : V) (b : Bool) (g : (V → Bool) → ℝ)
    (hg : ∀ x, g (flip x v) = g x) :
    ∑ x ∈ univ.filter (fun x : V → Bool => x v = b), weight K f x * g x
      = fibreZ K f v b * condMean K f v b g := by
  set f' : V → ℝ := Function.update f v 0 + spin b • kfield K v with hf'
  set C : ℝ := Real.exp (f v * spin b + K v v) with hC
  have hf'v : f' v = 0 := by simp [hf', kfield]
  have hw : ∀ x : V → Bool, x v = b → weight K f x = C * weight (cut K v) f' x := by
    intro x hx
    unfold weight
    rw [energy_cut K f v x, hx, ← hf', hC, ← Real.exp_add, add_comm]
  have hsum : ∀ g' : (V → Bool) → ℝ, (∀ x, g' (flip x v) = g' x) →
      ∑ x ∈ univ.filter (fun x : V → Bool => x v = b), weight K f x * g' x
        = C * ((∑ x, weight (cut K v) f' x * g' x) / 2) := by
    intro g' hg'
    rw [← sum_fibre_half v b (fun x => weight (cut K v) f' x * g' x) (fun x => by
      simp only [weight, energy_flip_of_zero K f' v hf'v, hg']), mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hw x (mem_filter.mp hx).2, mul_assoc]
  have hZ : fibreZ K f v b = C * (partition (cut K v) f' / 2) := by
    have := hsum (fun _ => 1) (fun _ => rfl)
    simpa [fibreZ, partition] using this
  have hp := (partition_pos (cut K v) f').ne'
  rw [hsum g hg, hZ]
  unfold condMean avg
  rw [← hf']
  field_simp

/-- Decomposition of an expectation according to the spin at `v`. -/
lemma avg_decomp (K : V → V → ℝ) (f : V → ℝ) (v : V) (g : (V → Bool) → ℝ)
    (hg : ∀ x, g (flip x v) = g x) :
    avg K f g = (condMean K f v true g + condMean K f v false g) / 2
        + (condMean K f v true g - condMean K f v false g) / 2 * avg K f (fun x => spin (x v)) ∧
    avg K f (fun x => g x * spin (x v))
      = (condMean K f v true g - condMean K f v false g) / 2
        + (condMean K f v true g + condMean K f v false g) / 2
          * avg K f (fun x => spin (x v)) := by
  have hZ : partition K f = fibreZ K f v true + fibreZ K f v false := sum_split_spin v _
  have hS : ∑ x, weight K f x * spin (x v) = fibreZ K f v true - fibreZ K f v false := by
    rw [sum_split_spin v, sub_eq_add_neg]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, spin_true, mul_one]
    · rw [fibreZ, ← sum_neg_distrib]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, spin_false, mul_neg_one]
  have hG : ∑ x, weight K f x * g x = fibreZ K f v true * condMean K f v true g
      + fibreZ K f v false * condMean K f v false g := by
    rw [sum_split_spin v, sum_fibre_weight K f v true g hg, sum_fibre_weight K f v false g hg]
  have hGS : ∑ x, weight K f x * (g x * spin (x v)) = fibreZ K f v true * condMean K f v true g
      - fibreZ K f v false * condMean K f v false g := by
    rw [sum_split_spin v, ← sum_fibre_weight K f v true g hg,
      ← sum_fibre_weight K f v false g hg, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, spin_true, mul_one]
    · exact sum_congr rfl fun x hx => by
        rw [(mem_filter.mp hx).2, spin_false, mul_neg_one, mul_neg]
  have h1 := fibreZ_pos K f v true
  have h2 := fibreZ_pos K f v false
  have h3 : fibreZ K f v true + fibreZ K f v false ≠ 0 := by positivity
  unfold avg
  rw [hZ, hS, hG, hGS]
  constructor <;> field_simp <;> ring

/-- The effective field on `v` produced by the rest of the system. -/
noncomputable def effField (K : V → V → ℝ) (f : V → ℝ) (v : V) : ℝ :=
  (Real.log (fibreZ K (Function.update f v 0) v true)
    - Real.log (fibreZ K (Function.update f v 0) v false)) / 2

lemma avg_spin_eq_tanh (K : V → V → ℝ) (f : V → ℝ) (v : V) :
    avg K f (fun x => spin (x v)) = Real.tanh (effField K f v + f v) := by
  set A := fibreZ K (Function.update f v 0) v true with hA
  set B := fibreZ K (Function.update f v 0) v false with hB
  have hA0 : 0 < A := fibreZ_pos _ _ _ _
  have hB0 : 0 < B := fibreZ_pos _ _ _ _
  have hfib : ∀ b, fibreZ K f v b
      = Real.exp (f v * spin b) * fibreZ K (Function.update f v 0) v b := by
    intro b
    unfold fibreZ
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    unfold weight
    rw [energy_field_split K f v x, (mem_filter.mp hx).2, ← Real.exp_add, add_comm]
  have hZ : partition K f = fibreZ K f v true + fibreZ K f v false := sum_split_spin v _
  have hS : ∑ x, weight K f x * spin (x v) = fibreZ K f v true - fibreZ K f v false := by
    rw [sum_split_spin v, sub_eq_add_neg]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, spin_true, mul_one]
    · rw [fibreZ, ← sum_neg_distrib]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, spin_false, mul_neg_one]
  have hl : effField K f v = (Real.log A - Real.log B) / 2 := rfl
  set l := effField K f v
  set μ := (Real.log A + Real.log B) / 2 with hμ
  have eA : Real.exp (f v) * A = Real.exp μ * Real.exp (l + f v) := by
    conv_lhs => rw [← Real.exp_log hA0]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hl, hμ]; ring
  have eB : Real.exp (-f v) * B = Real.exp μ * Real.exp (-(l + f v)) := by
    conv_lhs => rw [← Real.exp_log hB0]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hl, hμ]; ring
  unfold avg
  rw [hZ, hS, hfib, hfib, ← hA, ← hB, spin_true, spin_false, mul_one, mul_neg_one, eA, eB,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ (Real.exp_pos μ).ne']
  field_simp

lemma effField_congr (K : V → V → ℝ) {f f' : V → ℝ} {v : V}
    (h : Function.update f v 0 = Function.update f' v 0) : effField K f v = effField K f' v := by
  unfold effField; rw [h]

lemma energy_neg_field (K : V → V → ℝ) (f : V → ℝ) (x : V → Bool) :
    energy K (-f) (fun i => !x i) = energy K f x := by
  simp [energy]

/-- Global spin flip reverses the field. -/
lemma avg_neg_field (K : V → V → ℝ) (f : V → ℝ) (g : (V → Bool) → ℝ) :
    avg K (-f) g = avg K f (fun x => g (fun i => !x i)) := by
  have hinv : Function.Involutive (fun (x : V → Bool) i => !x i) := fun x => by funext i; simp
  have key : ∀ g : (V → Bool) → ℝ, ∑ x, weight K (-f) x * g x
      = ∑ x, weight K f x * g (fun i => !x i) := by
    intro g
    rw [← Equiv.sum_comp (hinv.toPerm _) (fun x => weight K (-f) x * g x)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm, weight, energy_neg_field]
  have hZ : partition K (-f) = partition K f := by
    simpa [partition] using key (fun _ => 1)
  unfold avg
  rw [key, hZ]

/-- Griffiths / FKG: magnetisations increase with the field. -/
lemma avg_spin_mono (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) {f f' : V → ℝ} (hf : ∀ i, f i ≤ f' i)
    (o : V) : avg K f (fun x => spin (x o)) ≤ avg K f' (fun x => spin (x o)) := by
  have hmono : ∀ i, Monotone (fun x : V → Bool => spin (x i)) := by
    intro i x y hxy
    have := hxy i
    revert this
    dsimp only
    cases x i <;> cases y i <;> simp [spin]
  set r : (V → Bool) → ℝ := fun x => Real.exp (∑ i, (f' i - f i) * spin (x i)) with hr
  have hrw : ∀ x, weight K f' x = weight K f x * r x := by
    intro x
    simp only [weight, hr, energy, ← Real.exp_add]
    congr 1
    rw [add_assoc]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hlsm : ∀ x y : V → Bool, weight K f x * weight K f y
      ≤ weight K f (x ⊓ y) * weight K f (x ⊔ y) := by
    intro x y
    simp only [weight, ← Real.exp_add, Real.exp_le_exp, energy]
    have hfield : ∑ i, f i * spin (x i) + ∑ i, f i * spin (y i)
        = ∑ i, f i * spin ((x ⊓ y) i) + ∑ i, f i * spin ((x ⊔ y) i) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.inf_apply, Pi.sup_apply]
      cases x i <;> cases y i <;> simp [add_comm]
    have hquad : ∑ i, ∑ j, K i j * (spin (x i) * spin (x j))
          + ∑ i, ∑ j, K i j * (spin (y i) * spin (y j))
        ≤ ∑ i, ∑ j, K i j * (spin ((x ⊓ y) i) * spin ((x ⊓ y) j))
          + ∑ i, ∑ j, K i j * (spin ((x ⊔ y) i) * spin ((x ⊔ y) j)) := by
      simp only [← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hK i j)
      simp only [Pi.inf_apply, Pi.sup_apply]
      cases x i <;> cases y i <;> cases x j <;> cases y j <;> norm_num [spin]
    linarith
  have h := fkg (α := V → Bool) (β := ℝ) (fun x => spin (x o) + 1) r (weight K f)
    (fun x => (weight_pos K f x).le)
    (fun x => by rcases spin_cases (x o) with h | h <;> simp [h])
    (fun x => (Real.exp_pos _).le)
    (fun x y hxy => add_le_add (hmono o hxy) le_rfl)
    (fun x y hxy => Real.exp_le_exp.mpr (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hmono i hxy) (sub_nonneg.mpr (hf i))))
    hlsm
  have hZ' : ∑ x, weight K f x * r x = partition K f' := sum_congr rfl fun x _ => (hrw x).symm
  have hN : ∑ x, weight K f x * ((spin (x o) + 1) * r x)
      = ∑ x, weight K f' x * (spin (x o) + 1) :=
    sum_congr rfl fun x _ => by rw [hrw]; ring
  rw [hZ', hN] at h
  have h2 : avg K f (fun x => spin (x o) + 1) ≤ avg K f' (fun x => spin (x o) + 1) := by
    unfold avg
    rw [div_le_div_iff₀ (partition_pos K f) (partition_pos K f')]
    rw [mul_comm (∑ x, weight K f' x * (spin (x o) + 1))]
    exact h
  rw [avg_add, avg_add, avg_const, avg_const] at h2
  linarith

/-! #### The induction -/

/-- Mixing the two induction steps of Ding-Song-Sun with weights `α` and `1 - α`. -/
lemma combine_branches {p1 m1 p2 m2 p3 m3 p4 m4 α t Ta Tb ta tb : ℝ} (hα0 : 0 ≤ α)
    (hα1 : 0 ≤ 1 - α)
    (I1 : (p1 + m1) / 2 + (p1 - m1) / 2 * ta - ((p2 + m2) / 2 + (p2 - m2) / 2 * tb)
      ≤ (p3 + m3) / 2 + (p3 - m3) / 2 * t - ((p4 + m4) / 2 + (p4 - m4) / 2 * -t))
    (I2 : p1 - m2 ≤ p3 - m4)
    (hL : (p1 - m1) / 2 * Ta - (p2 - m2) / 2 * Tb
      ≤ (p1 - m1) / 2 * (α * ta + (1 - α)) - (p2 - m2) / 2 * (α * tb - (1 - α))) :
    (p1 + m1) / 2 + (p1 - m1) / 2 * Ta - ((p2 + m2) / 2 + (p2 - m2) / 2 * Tb)
      ≤ (p3 + m3) / 2 + (p3 - m3) / 2 * (α * t + (1 - α))
        - ((p4 + m4) / 2 + (p4 - m4) / 2 * -(α * t + (1 - α))) := by
  have J1 := mul_le_mul_of_nonneg_left I1 hα0
  have J2 := mul_le_mul_of_nonneg_left I2 hα1
  linear_combination J1 + J2 + hL

lemma dss_aux (U : Finset V) : ∀ (K : V → V → ℝ) (g h : V → ℝ) (o : V),
    (∀ i j, 0 ≤ K i j) → (∀ i, 0 ≤ h i) → (∀ i j, K i j ≠ 0 → i ∈ U ∧ j ∈ U) →
    (∀ i, h i ≠ 0 → i ∈ U) →
    avg K (g + h) (fun x => spin (x o)) - avg K (g - h) (fun x => spin (x o))
      ≤ avg K h (fun x => spin (x o)) - avg K (-h) (fun x => spin (x o)) := by
  induction U using Finset.strongInductionOn with
  | _ U ihU =>
  intro K g h
  induction hm : (univ.filter fun i => h i ≠ 0).card using Nat.strong_induction_on
    generalizing K g h with
  | _ m ihm =>
  intro o hK hh hKU hhU
  by_cases hex : ∃ v, v ≠ o ∧ h v ≠ 0
  swap
  · -- only `o` carries a field
    have hoff : ∀ i, i ≠ o → h i = 0 := fun i hi => by
      by_contra hc; exact hex ⟨i, hi, hc⟩
    have u1 : Function.update (g + h) o 0 = Function.update g o 0 := by
      funext i; by_cases hi : i = o
      · simp [hi]
      · simp [hi, hoff i hi]
    have u2 : Function.update (g - h) o 0 = Function.update g o 0 := by
      funext i; by_cases hi : i = o
      · simp [hi]
      · simp [hi, hoff i hi]
    have u3 : Function.update h o 0 = 0 := by
      funext i; by_cases hi : i = o
      · simp [hi]
      · simp [hi, hoff i hi]
    have hz : effField K h o = 0 := by
      have h0 := avg_neg_field K (0 : V → ℝ) (fun x => spin (x o))
      rw [neg_zero] at h0
      simp only [spin_not] at h0
      have h1 : avg K 0 (fun x => -spin (x o)) = -avg K 0 (fun x => spin (x o)) := by
        simpa using avg_const_mul K 0 (-1) (fun x => spin (x o))
      rw [h1] at h0
      have h2 : avg K 0 (fun x => spin (x o)) = 0 := by linarith
      rw [avg_spin_eq_tanh, Pi.zero_apply, add_zero] at h2
      have h3 : effField K 0 o = 0 := Real.tanh_injective (h2.trans Real.tanh_zero.symm)
      rw [← h3]
      exact effField_congr K (by rw [u3]; funext i; simp [Function.update_apply])
    have hz' : effField K (-h) o = 0 := by
      rw [← hz]
      refine effField_congr K ?_
      rw [u3]; funext i; by_cases hi : i = o
      · simp [hi]
      · simp [hi, hoff i hi]
    rw [avg_spin_eq_tanh, avg_spin_eq_tanh, avg_spin_eq_tanh, avg_spin_eq_tanh,
      effField_congr K u1, effField_congr K u2, hz, hz']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, zero_add, Real.tanh_neg, sub_neg_eq_add]
    set w := effField K g o + g o with hw
    have e1 : effField K g o + (g o + h o) = w + h o := by rw [hw]; ring
    have e2 : effField K g o + (g o - h o) = w - h o := by rw [hw]; ring
    rw [e1, e2]
    set η := h o
    have hη : 0 ≤ η := hh o
    have c1 := Real.cosh_pos (w + η)
    have c2 := Real.cosh_pos (w - η)
    have c3 := Real.cosh_pos η
    have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.mpr hη
    have hprod : Real.cosh η ^ 2 ≤ Real.cosh (w + η) * Real.cosh (w - η) := by
      rw [Real.cosh_add, Real.cosh_sub]
      have a := Real.cosh_sq_sub_sinh_sq w
      have b := Real.cosh_sq_sub_sinh_sq η
      have : 1 ≤ Real.cosh w ^ 2 := by nlinarith [Real.one_le_cosh w]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (Real.cosh η)),
        mul_le_mul_of_nonneg_right this (sq_nonneg (Real.sinh η))]
    have hdiff : Real.tanh (w + η) - Real.tanh (w - η)
        = 2 * Real.sinh η * Real.cosh η / (Real.cosh (w + η) * Real.cosh (w - η)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_sub_div _ _ c1.ne' c2.ne', ← Real.sinh_sub, ← Real.sinh_two_mul]
      congr 2
      ring
    have hrhs : Real.tanh η + Real.tanh η = 2 * Real.sinh η * Real.cosh η / Real.cosh η ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring
    rw [hdiff, hrhs]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hs) c3.le)
      (pow_pos c3 2) hprod
  · obtain ⟨v, hvo, hv⟩ := hex
    have hvU : v ∈ U := hhU v hv
    have hv0 : 0 < h v := lt_of_le_of_ne (hh v) (Ne.symm hv)
    set h0 : V → ℝ := Function.update h v 0 with hh0
    set g0 : V → ℝ := Function.update g v 0 with hg0
    have hh0n : ∀ i, 0 ≤ h0 i := fun i => by
      by_cases hi : i = v
      · simp [hh0, hi]
      · simp [hh0, hi, hh i]
    have hh0U : ∀ i, h0 i ≠ 0 → i ∈ U := fun i hi => by
      by_cases hiv : i = v
      · exact hiv ▸ hvU
      · exact hhU i (by simpa [hh0, hiv] using hi)
    have hcard : (univ.filter fun i => h0 i ≠ 0).card < m := by
      rw [← hm]
      refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_cases hiv : i = v
        · simp [hh0, hiv] at hi
        · simpa [hh0, hiv] using hi
      · have := hsub (show v ∈ univ.filter fun i => h i ≠ 0 by simp [hv])
        simp [hh0] at this
    have ih0 : ∀ (g' : V → ℝ) (o' : V),
        avg K (g' + h0) (fun x => spin (x o')) - avg K (g' - h0) (fun x => spin (x o'))
          ≤ avg K h0 (fun x => spin (x o')) - avg K (-h0) (fun x => spin (x o')) :=
      fun g' o' => ihm _ hcard K g' h0 rfl o' hK hh0n hKU hh0U
    -- the three effective fields on `v`
    set X : ℝ := effField K (g + h0) v + g v with hX
    set Y : ℝ := effField K (g - h0) v + g v with hY
    set z : ℝ := effField K h0 v with hz
    have h0v : h0 v = 0 := by simp [hh0]
    have nz : effField K (-h0) v = -z := by
      have a := avg_neg_field K h0 (fun x => spin (x v))
      simp only [spin_not] at a
      have b : avg K h0 (fun x => -spin (x v)) = -avg K h0 (fun x => spin (x v)) := by
        simpa using avg_const_mul K h0 (-1) (fun x => spin (x v))
      rw [b, avg_spin_eq_tanh, avg_spin_eq_tanh, Pi.neg_apply, h0v, neg_zero, add_zero,
        add_zero, ← Real.tanh_neg] at a
      exact Real.tanh_injective a
    have tX : avg K (g + h0) (fun x => spin (x v)) = Real.tanh X := by
      rw [avg_spin_eq_tanh, Pi.add_apply, h0v, add_zero]
    have tY : avg K (g - h0) (fun x => spin (x v)) = Real.tanh Y := by
      rw [avg_spin_eq_tanh, Pi.sub_apply, h0v, sub_zero]
    have tz : avg K h0 (fun x => spin (x v)) = Real.tanh z := by
      rw [avg_spin_eq_tanh, h0v, add_zero]
    have tz' : avg K (-h0) (fun x => spin (x v)) = -Real.tanh z := by
      rw [avg_spin_eq_tanh, Pi.neg_apply, h0v, neg_zero, add_zero, nz, Real.tanh_neg]
    have hba : Real.tanh Y ≤ Real.tanh X := by
      rw [← tX, ← tY]
      refine avg_spin_mono K hK (fun i => ?_) v
      have := hh0n i
      simp only [Pi.add_apply, Pi.sub_apply]; linarith
    have hmid : (Real.tanh X - Real.tanh Y) / 2 ≤ Real.tanh z := by
      have := ih0 g v
      rw [tX, tY, tz, tz'] at this
      linarith
    have hc0 : 0 ≤ Real.tanh (h v) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hv0.le) (Real.cosh_pos _).le
    obtain ⟨d, hd, hd1, hineq⟩ := shift_ineq (Real.tanh X) (Real.tanh Y) (Real.tanh (h v))
      (Real.tanh z) (Real.neg_one_lt_tanh _) hba (Real.tanh_lt_one _) hc0 (Real.tanh_lt_one _) hmid
    set H : ℝ := Real.artanh d with hH
    have hdH : Real.tanh H = d := Real.tanh_artanh ⟨hd, hd1⟩
    set g' : V → ℝ := Function.update g v (g v + H) with hg'
    -- values of the magnetisation at `v`
    have eff_gh : effField K (g + h) v = effField K (g + h0) v := effField_congr K (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have eff_gh' : effField K (g - h) v = effField K (g - h0) v := effField_congr K (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have eff_h : effField K h v = z := effField_congr K (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have eff_h' : effField K (-h) v = -z := by
      rw [← nz]
      refine effField_congr K ?_
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0]
    have eff_g' : effField K (g' + h0) v = effField K (g + h0) v := effField_congr K (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hg'])
    have eff_g'' : effField K (g' - h0) v = effField K (g - h0) v := effField_congr K (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hg'])
    have m_gh : avg K (g + h) (fun x => spin (x v)) = Real.tanh (X + h v) := by
      rw [avg_spin_eq_tanh, eff_gh, Pi.add_apply, ← add_assoc]
    have m_gh' : avg K (g - h) (fun x => spin (x v)) = Real.tanh (Y - h v) := by
      rw [avg_spin_eq_tanh, eff_gh', Pi.sub_apply, ← add_sub_assoc]
    have m_h : avg K h (fun x => spin (x v)) = Real.tanh (z + h v) := by
      rw [avg_spin_eq_tanh, eff_h]
    have m_h' : avg K (-h) (fun x => spin (x v)) = -Real.tanh (z + h v) := by
      rw [avg_spin_eq_tanh, eff_h', Pi.neg_apply, ← neg_add, Real.tanh_neg]
    have m_g' : avg K (g' + h0) (fun x => spin (x v)) = Real.tanh (X + H) := by
      rw [avg_spin_eq_tanh, eff_g', Pi.add_apply, h0v, add_zero]
      simp [hg', hX, add_assoc]
    have m_g'' : avg K (g' - h0) (fun x => spin (x v)) = Real.tanh (Y + H) := by
      rw [avg_spin_eq_tanh, eff_g'', Pi.sub_apply, h0v, sub_zero]
      simp [hg', hY, add_assoc]
    -- decomposition of the magnetisation at `o`
    set so : (V → Bool) → ℝ := fun x => spin (x o) with hso
    have hso_inv : ∀ x, so (flip x v) = so x := fun x => by simp [hso, flip, Ne.symm hvo]
    set M : (V → ℝ) → Bool → ℝ := fun f b => condMean K f v b so with hM
    have hdec : ∀ f : V → ℝ, avg K f so = (M f true + M f false) / 2
        + (M f true - M f false) / 2 * avg K f (fun x => spin (x v)) :=
      fun f => (avg_decomp K f v so hso_inv).1
    have hMc : ∀ f f' : V → ℝ, Function.update f v 0 = Function.update f' v 0 → M f = M f' := by
      intro f f' e; funext b; simp only [hM, condMean, e]
    have hC : ∀ f : V → ℝ, 0 ≤ (M f true - M f false) / 2 := by
      intro f
      have : M f false ≤ M f true := by
        refine avg_spin_mono (cut K v) (cut_nonneg hK v) (fun i => ?_) o
        have := kfield_nonneg hK v i
        simp only [Pi.add_apply, Pi.smul_apply, spin_true, spin_false, smul_eq_mul]
        linarith
      linarith
    have M1 : M (g + h) = M (g + h0) := hMc _ _ (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have M2 : M (g - h) = M (g - h0) := hMc _ _ (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have M3 : M h = M h0 := hMc _ _ (by rw [hh0, Function.update_idem])
    have M4 : M (-h) = M (-h0) := hMc _ _ (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hh0])
    have M5 : M (g' + h0) = M (g + h0) := hMc _ _ (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hg'])
    have M6 : M (g' - h0) = M (g - h0) := hMc _ _ (by
      funext i; by_cases hi : i = v
      · simp [hi]
      · simp [hi, hg'])
    -- first induction step: same vertex set, one field less
    have I1 := ih0 g' o
    rw [← hso, hdec (g' + h0), hdec (g' - h0), hdec h0, hdec (-h0), M5, M6, m_g', m_g'', tz,
      tz'] at I1
    -- second induction step: remove `v`
    set h2 : V → ℝ := h0 + kfield K v with hh2
    have I2 : M (g + h0) true - M (g - h0) false ≤ M h0 true - M (-h0) false := by
      have hr := ihU (U.erase v) (erase_ssubset hvU) (cut K v) g0 h2 o (cut_nonneg hK v)
        (fun i => add_nonneg (hh0n i) (kfield_nonneg hK v i))
        (fun i j hij => by
          unfold cut at hij
          split_ifs at hij with hc
          · exact absurd rfl hij
          rw [not_or] at hc
          exact ⟨mem_erase.mpr ⟨hc.1, (hKU i j hij).1⟩, mem_erase.mpr ⟨hc.2, (hKU i j hij).2⟩⟩)
        (fun i hi => by
          by_cases hiv : i = v
          · subst hiv; simp [hh2, h0v, kfield] at hi
          refine mem_erase.mpr ⟨hiv, ?_⟩
          by_contra hiU
          have k1 : h0 i = 0 := by
            by_contra hc; exact hiU (hh0U i hc)
          have k2 : K i v = 0 := by
            by_contra hc; exact hiU (hKU i v hc).1
          have k3 : K v i = 0 := by
            by_contra hc; exact hiU (hKU v i hc).2
          simp [hh2, k1, kfield, hiv, k2, k3] at hi)
      have e1 : M (g + h0) true = avg (cut K v) (g0 + h2) so := by
        simp only [hM, condMean, spin_true, one_smul]
        congr 1
        funext i; by_cases hi : i = v
        · simp [hi, hg0, hh2, h0v, kfield]
        · simp [hi, hg0, hh2, add_assoc]
      have e2 : M (g - h0) false = avg (cut K v) (g0 - h2) so := by
        simp only [hM, condMean, spin_false, neg_one_smul]
        congr 1
        funext i; by_cases hi : i = v
        · simp [hi, hg0, hh2, h0v, kfield]
        · simp [hi, hg0, hh2]; ring
      have e3 : M h0 true = avg (cut K v) h2 so := by
        simp only [hM, condMean, spin_true, one_smul]
        congr 1
        rw [hh2, hh0, Function.update_idem]
      have e4 : M (-h0) false = avg (cut K v) (-h2) so := by
        simp only [hM, condMean, spin_false, neg_one_smul]
        congr 1
        funext i; by_cases hi : i = v
        · simp [hi, hh2, h0v, kfield]
        · simp [hi, hh2]; ring
      rw [e1, e2, e3, e4]
      exact hr
    -- combine
    set t := Real.tanh z with ht
    set cc := Real.tanh (h v) with hcc
    set α : ℝ := (1 - cc) / (1 + t * cc) with hα
    have ht0 : 0 ≤ t := le_trans (by linarith) hmid
    have htc : 0 < 1 + t * cc := by
      have := mul_nonneg ht0 hc0
      linarith
    have hα0 : 0 ≤ α :=
      div_nonneg (by have := Real.tanh_lt_one (h v); rw [← hcc] at this; linarith) htc.le
    have hα1 : 0 ≤ 1 - α := by
      rw [sub_nonneg, hα, div_le_one htc]
      have := mul_nonneg ht0 hc0
      linarith
    have tzh : Real.tanh (z + h v) = α * t + (1 - α) := by
      rw [real_tanh_add, ← ht, ← hcc, hα]
      field_simp
      ring
    have hL := hineq _ _ (hC (g + h0)) (hC (g - h0))
    have eXc : Real.tanh (X + h v) = (Real.tanh X + cc) / (1 + Real.tanh X * cc) := by
      rw [real_tanh_add, ← hcc]
    have eYc : Real.tanh (Y - h v) = (Real.tanh Y - cc) / (1 - Real.tanh Y * cc) := by
      rw [sub_eq_add_neg, real_tanh_add, Real.tanh_neg, ← hcc]; ring
    have eXH : Real.tanh (X + H) = (Real.tanh X + d) / (1 + Real.tanh X * d) := by
      rw [real_tanh_add, hdH]
    have eYH : Real.tanh (Y + H) = (Real.tanh Y + d) / (1 + Real.tanh Y * d) := by
      rw [real_tanh_add, hdH]
    rw [← eXc, ← eYc, ← eXH, ← eYH] at hL
    rw [hdec (g + h), hdec (g - h), hdec h, hdec (-h), M1, M2, M3, M4, m_gh, m_gh', m_h, m_h', tzh]
    exact combine_branches hα0 hα1 I1 I2 hL

/-- **Ding-Song-Sun, Theorem 1.1** (finite fields): the influence of a non-negative field `h` on a
magnetisation is largest when the background field `g` vanishes. -/
theorem dss_influence (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (g h : V → ℝ) (hh : ∀ i, 0 ≤ h i)
    (o : V) :
    avg K (g + h) (fun x => spin (x o)) - avg K (g - h) (fun x => spin (x o))
      ≤ avg K h (fun x => spin (x o)) - avg K (-h) (fun x => spin (x o)) :=
  dss_aux univ K g h o hK hh (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) (fun _ _ => mem_univ _)

lemma corr_self (K : V → V → ℝ) (i : V) : corr K i i = 1 := by
  simp [corr, avg_const]

/-- **Ding-Song-Sun, Corollary 1.3**: covariances are maximal at zero field. -/
theorem cov_le_corr (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (f : V → ℝ) (i j : V) :
    avg K f (fun x => spin (x i) * spin (x j))
      - avg K f (fun x => spin (x i)) * avg K f (fun x => spin (x j)) ≤ corr K i j := by
  by_cases hij : i = j
  · subst hij
    simp only [spin_mul_self, avg_const, corr_self]
    nlinarith [sq_nonneg (avg K f (fun x => spin (x i)))]
  set si : (V → Bool) → ℝ := fun x => spin (x i) with hsi
  have hinv : ∀ x, si (flip x j) = si x := fun x => by simp [hsi, flip, hij]
  have hsym : avg K 0 (fun x => spin (x j)) = 0 := by
    have h0 := avg_neg_field K (0 : V → ℝ) (fun x => spin (x j))
    rw [neg_zero] at h0
    simp only [spin_not] at h0
    have h1 : avg K 0 (fun x => -spin (x j)) = -avg K 0 (fun x => spin (x j)) := by
      simpa using avg_const_mul K 0 (-1) (fun x => spin (x j))
    linarith
  set f0 : V → ℝ := Function.update f j 0 with hf0
  set k : V → ℝ := kfield K j with hk
  have mf : ∀ b, condMean K f j b si = avg (cut K j) (f0 + spin b • k) si := fun b => rfl
  have m0 : ∀ b, condMean K 0 j b si = avg (cut K j) (spin b • k) si := fun b => by
    have : Function.update (0 : V → ℝ) j 0 = 0 := Function.update_eq_self j (0 : V → ℝ)
    rw [condMean, this, zero_add]
  have hmono : condMean K f j false si ≤ condMean K f j true si := by
    rw [mf, mf]
    refine avg_spin_mono (cut K j) (cut_nonneg hK j) (fun u => ?_) i
    have := kfield_nonneg hK j u
    rw [← hk] at this
    simp only [Pi.add_apply, Pi.smul_apply, spin_true, spin_false, smul_eq_mul]
    linarith
  have hinfl : condMean K f j true si - condMean K f j false si
      ≤ condMean K 0 j true si - condMean K 0 j false si := by
    have := dss_influence (cut K j) (cut_nonneg hK j) f0 k (kfield_nonneg hK j) i
    simp only [mf, m0, spin_true, spin_false, one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact this
  have d := avg_decomp K f j si hinv
  have d0 := (avg_decomp K 0 j si hinv).2
  rw [hsym, mul_zero, add_zero] at d0
  have hcorr : corr K i j = (condMean K 0 j true si - condMean K 0 j false si) / 2 := d0
  rw [hcorr, d.2, d.1]
  set t := avg K f (fun x => spin (x j))
  set a := condMean K f j true si
  set b := condMean K f j false si
  nlinarith [mul_nonneg (show 0 ≤ (a - b) / 2 by linarith) (sq_nonneg t)]

/-! ### Properties of the correlation matrix -/

lemma corr_comm (K : V → V → ℝ) (i j : V) : corr K i j = corr K j i := by
  simp only [corr, mul_comm]

/-- Griffiths' first inequality at zero field. -/
lemma corr_nonneg (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (i j : V) : 0 ≤ corr K i j := by
  refine div_nonneg (fk_nonneg K hK _ fun n π => ?_) (partition_pos K 0).le
  simp only [Function.comp]
  by_cases h : π i = π j
  · exact sum_nonneg fun σ _ => by rw [h, spin_mul_self]; exact zero_le_one
  -- distinct clusters: flipping the sign of one of them gives zero
  have hinv : Function.Involutive (fun σ : Fin n → Bool => flip σ (π i)) := fun σ => flip_flip σ _
  have h1 : ∑ σ : Fin n → Bool, spin (flip σ (π i) (π i)) * spin (flip σ (π i) (π j))
      = ∑ σ : Fin n → Bool, spin (σ (π i)) * spin (σ (π j)) :=
    Equiv.sum_comp (hinv.toPerm _) (fun σ => spin (σ (π i)) * spin (σ (π j)))
  have h2 : ∀ σ : Fin n → Bool, spin (flip σ (π i) (π i)) * spin (flip σ (π i) (π j))
      = -(spin (σ (π i)) * spin (σ (π j))) := by
    intro σ
    rw [flip_self, show flip σ (π i) (π j) = σ (π j) by simp [flip, Ne.symm h], spin_not, neg_mul]
  rw [sum_congr rfl fun σ _ => h2 σ, sum_neg_distrib] at h1
  linarith

lemma corrForm_nonneg (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ corrForm K c :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hc i) (hc j)) (corr_nonneg K hK i j)

/-- `u^T Σ u` is at most the maximal row sum times `|u|^2`. -/
theorem corrForm_le_rowSum (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) {χ : ℝ}
    (hχ : ∀ i, ∑ j, corr K i j ≤ χ) (u : V → ℝ) : corrForm K u ≤ χ * ∑ i, u i ^ 2 := by
  have h1 : corrForm K u ≤ ∑ i, ∑ j, (u i ^ 2 + u j ^ 2) / 2 * corr K i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u i - u j)]) (corr_nonneg K hK i j)
  have h2 : ∑ i, ∑ j, (u i ^ 2 + u j ^ 2) / 2 * corr K i j
      = ∑ i, u i ^ 2 * ∑ j, corr K i j := by
    have s : ∑ i, ∑ j, u j ^ 2 * corr K i j = ∑ i, ∑ j, u i ^ 2 * corr K i j := by
      rw [sum_comm]; simp only [corr_comm K]
    simp only [add_div, add_mul, sum_add_distrib, div_mul_eq_mul_div, ← sum_div]
    rw [s, add_halves]
    simp only [mul_sum]
  refine h1.trans (h2.le.trans ?_)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm χ]; exact mul_le_mul_of_nonneg_left (hχ i) (sq_nonneg _)

/-- The zero-field correlation matrix `Σ`. -/
noncomputable def corrMatrix (K : V → V → ℝ) : Matrix V V ℝ := Matrix.of (corr K)

lemma corrMatrix_isHermitian (K : V → V → ℝ) : (corrMatrix K).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [corrMatrix, corr_comm K]

/-- The largest eigenvalue of the zero-field correlation matrix. -/
noncomputable def lamMax (K : V → V → ℝ) : ℝ := ⨆ k, (corrMatrix_isHermitian K).eigenvalues k

lemma corrForm_eq_inner (K : V → V → ℝ) (u : V → ℝ) :
    corrForm K u = u ⬝ᵥ (corrMatrix K).mulVec u := by
  simp only [corrForm, dotProduct, Matrix.mulVec, corrMatrix, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `u^T Σ u ≤ λ_max |u|^2`. -/
theorem corrForm_le_lamMax (K : V → V → ℝ) (u : V → ℝ) :
    corrForm K u ≤ lamMax K * ∑ i, u i ^ 2 := by
  set hA := corrMatrix_isHermitian K
  set b := hA.eigenvectorBasis
  set T := Matrix.toEuclideanLin (corrMatrix K)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set v : EuclideanSpace ℝ V := WithLp.toLp 2 u with hv
  have hbk : ∀ k, T (b k) = hA.eigenvalues k • b k := by
    intro k
    apply PiLp.ext
    intro i
    have := congrFun (hA.mulVec_eigenvectorBasis k) i
    simpa [T, b, Matrix.toLpLin_apply] using this
  have h1 : corrForm K u = inner ℝ v (T v) := by
    rw [corrForm_eq_inner, PiLp.inner_apply]
    simp [dotProduct, T, hv, Matrix.toLpLin_apply, mul_comm]
  have h2 : ∑ i, u i ^ 2 = ∑ k, inner ℝ (b k) v ^ 2 := by
    rw [b.sum_sq_inner_right v, EuclideanSpace.real_norm_sq_eq]
  have h3 : inner ℝ v (T v) = ∑ k, hA.eigenvalues k * inner ℝ (b k) v ^ 2 := by
    rw [← b.sum_inner_mul_inner v (T v)]
    refine sum_congr rfl fun k _ => ?_
    rw [← hT (b k) v, hbk, real_inner_smul_left, real_inner_comm v (b k)]
    ring
  rw [h1, h2, h3, mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (le_ciSup (Finite.bddAbove_range hA.eigenvalues) k) (sq_nonneg _)

/-- Every eigenvalue is attained as a Rayleigh quotient on a unit vector. -/
lemma exists_unit_eigen (K : V → V → ℝ) (k : V) :
    ∃ u : V → ℝ, ∑ i, u i ^ 2 = 1 ∧ corrForm K u = (corrMatrix_isHermitian K).eigenvalues k := by
  set hA := corrMatrix_isHermitian K
  set b := hA.eigenvectorBasis
  have h1 : ∑ i, (b k) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, b.orthonormal.1 k, one_pow]
  refine ⟨fun i => b k i, h1, ?_⟩
  rw [corrForm_eq_inner, hA.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
  have : (⇑(b k) : V → ℝ) ⬝ᵥ ⇑(b k) = 1 := by
    rw [← h1]; simp [dotProduct, sq]
  change hA.eigenvalues k * ((⇑(b k) : V → ℝ) ⬝ᵥ ⇑(b k)) = _
  rw [this, mul_one]

/-- `λ_max` is at most the maximal row sum. -/
theorem lamMax_le_rowSum [Nonempty V] (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) {χ : ℝ}
    (hχ : ∀ i, ∑ j, corr K i j ≤ χ) : lamMax K ≤ χ := by
  refine ciSup_le fun k => ?_
  obtain ⟨u, hu, he⟩ := exists_unit_eigen K k
  have := corrForm_le_rowSum K hK hχ u
  rwa [hu, mul_one, he] at this

/-! ### Exponential moments -/

lemma avg_jensen (K : V → V → ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : φ (avg K h f) ≤ avg K h (fun x => φ (f x)) := by
  have hZ := partition_pos K h
  have key : ∀ g : (V → Bool) → ℝ, avg K h g = ∑ x, (weight K h x / partition K h) • g x := by
    intro g
    simp only [avg, sum_div, smul_eq_mul, div_mul_eq_mul_div]
  rw [key, key]
  refine hφ.map_sum_le (fun x _ => div_nonneg (weight_pos K h x).le hZ.le) ?_
    (fun _ _ => Set.mem_univ _)
  rw [← sum_div]
  exact div_self hZ.ne'

lemma convexOn_exp_mul (t : ℝ) : ConvexOn ℝ Set.univ (fun u : ℝ => Real.exp (t * u)) := by
  have := convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ t)
  simpa [Function.comp_def, LinearMap.mulLeft] using this

/-- Two independent copies factorise the exponential of a difference. -/
lemma avg_avg_exp_sub (K : V → V → ℝ) (h : V → ℝ) (G : (V → Bool) → ℝ) (t : ℝ) :
    avg K h (fun x => avg K h (fun x' => Real.exp (t * (G x - G x'))))
      = avg K h (fun x => Real.exp (t * G x)) * avg K h (fun x => Real.exp (-t * G x)) := by
  have e : ∀ x x', Real.exp (t * (G x - G x')) = Real.exp (t * G x) * Real.exp (-t * G x') := by
    intro x x'; rw [← Real.exp_add]; congr 1; ring
  simp only [e, avg_const_mul, avg_mul_const]

/-- The variance of the linear statistic is at most `c^T Σ c / 4`, uniformly in the field. -/
lemma var_linStat_le (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (f c : V → ℝ) (hc : ∀ i, 0 ≤ c i) :
    avg K f (fun x => linStat c x ^ 2) - avg K f (linStat c) ^ 2 ≤ corrForm K c / 4 := by
  have h1 : avg K f (linStat c) = ∑ i, c i / 2 * avg K f (fun x => spin (x i)) := by
    have : linStat c = fun x => ∑ i, c i / 2 * spin (x i) := by
      funext x; exact sum_congr rfl fun i _ => by ring
    rw [this, avg_sum]
    simp only [avg_const_mul]
  have h2 : avg K f (fun x => linStat c x ^ 2)
      = ∑ i, ∑ j, c i / 2 * (c j / 2) * avg K f (fun x => spin (x i) * spin (x j)) := by
    have : (fun x => linStat c x ^ 2)
        = fun x => ∑ i, ∑ j, c i / 2 * (c j / 2) * (spin (x i) * spin (x j)) := by
      funext x
      rw [sq, linStat, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, avg_sum]
    simp only [avg_sum, avg_const_mul]
  rw [h1, h2, sq, sum_mul_sum, corrForm, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (cov_le_corr K hK f i j)
    (mul_nonneg (hc i) (hc j))
  linear_combination this / 4

/-- `E_h e^{tS} E_h e^{-tS} ≤ exp(t^2 c^T Σ c / 4)` for every field `h`, if `c ≥ 0`. -/
theorem linStat_mgf (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h c : V → ℝ) (hc : ∀ i, 0 ≤ c i)
    (t : ℝ) :
    avg K h (fun x => Real.exp (t * linStat c x)) * avg K h (fun x => Real.exp (-t * linStat c x))
      ≤ Real.exp (t ^ 2 * corrForm K c / 4) := by
  set S := linStat c with hS
  set Q := corrForm K c with hQ
  set M : ℕ → ℝ → ℝ := fun n s => ∑ x, weight K h x * (S x ^ n * Real.exp (s * S x)) with hM
  have hM0 : ∀ s, 0 < M 0 s := fun s =>
    sum_pos (fun x _ => mul_pos (weight_pos K h x) (by positivity)) univ_nonempty
  have hderiv : ∀ n s, HasDerivAt (M n) (M (n + 1) s) s := by
    intro n s
    refine HasDerivAt.fun_sum fun x _ => ?_
    have := ((((hasDerivAt_id s).mul_const (S x)).exp).const_mul (S x ^ n)).const_mul
      (weight K h x)
    refine this.congr_deriv ?_
    simp only [id]; ring
  -- the tilted measures
  have htilt : ∀ (n : ℕ) (s : ℝ),
      avg K (h + (s / 2) • c) (fun x => S x ^ n) = M n s / M 0 s := by
    intro n s
    have hw : ∀ x, weight K (h + (s / 2) • c) x = weight K h x * Real.exp (s * S x) := by
      intro x
      unfold weight
      rw [← Real.exp_add]
      congr 1
      simp only [energy, hS, linStat, mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sum_add_distrib]
      rw [add_assoc]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    unfold avg partition
    simp only [hM, pow_zero, one_mul]
    congr 1
    · exact sum_congr rfl fun x _ => by rw [hw]; ring
    · exact sum_congr rfl fun x _ => hw x
  have hvar : ∀ s, M 2 s / M 0 s - (M 1 s / M 0 s) ^ 2 ≤ Q / 4 := by
    intro s
    have := var_linStat_le K hK (h + (s / 2) • c) c hc
    rw [← hS, ← hQ, htilt 2 s] at this
    have e := htilt 1 s
    simp only [pow_one] at e
    rwa [e] at this
  set L : ℝ → ℝ := fun s => Real.log (M 0 s) with hL
  set D : ℝ → ℝ := fun s => M 1 s / M 0 s with hD
  have dL : ∀ s, HasDerivAt L (D s) s := fun s => (hderiv 0 s).log (hM0 s).ne'
  have dD : ∀ s, HasDerivAt D (M 2 s / M 0 s - (M 1 s / M 0 s) ^ 2) s := by
    intro s
    refine ((hderiv 1 s).div (hderiv 0 s) (hM0 s).ne').congr_deriv ?_
    have := (hM0 s).ne'
    rw [show (1 : ℕ) + 1 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl]
    field_simp
  set g : ℝ → ℝ := fun s => Q * s ^ 2 / 4 - (L s + L (-s)) with hg
  set g' : ℝ → ℝ := fun s => Q * s / 2 - (D s - D (-s)) with hg'
  have dg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have a := (((hasDerivAt_pow 2 s).const_mul Q).div_const 4)
    have b := (dL s).add ((dL (-s)).comp s (hasDerivAt_neg s))
    refine (a.sub b).congr_deriv ?_
    simp only [hg']; push_cast; ring
  have dg' : ∀ s, HasDerivAt g' (Q / 2 - ((M 2 s / M 0 s - (M 1 s / M 0 s) ^ 2)
      + (M 2 (-s) / M 0 (-s) - (M 1 (-s) / M 0 (-s)) ^ 2))) s := by
    intro s
    have a := (((hasDerivAt_id s).const_mul Q).div_const 2)
    have b := (dD s).sub ((dD (-s)).comp s (hasDerivAt_neg s))
    refine (a.sub b).congr_deriv ?_
    ring
  have mono' : Monotone g' :=
    monotone_of_hasDerivAt_nonneg dg' fun s => by
      have := hvar s
      have := hvar (-s)
      simp only [Pi.zero_apply]; linarith
  have hg'0 : g' 0 = 0 := by simp [hg']
  have key : ∀ s, 0 ≤ s → g 0 ≤ g s := by
    intro s hs
    have : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0)
        (fun x _ => (dg x).continuousAt.continuousWithinAt)
        (fun x _ => (dg x).hasDerivWithinAt) (fun x hx => ?_)
      rw [interior_Ici] at hx
      simpa [hg'0] using mono' (le_of_lt hx)
    exact this Set.self_mem_Ici hs hs
  have gabs : g |t| = g t := by
    rcases abs_choice t with e | e <;> rw [e]
    simp only [hg, neg_neg, neg_sq, add_comm (L (-t))]
  have hfin := key |t| (abs_nonneg t)
  rw [gabs] at hfin
  have e0 : ∀ s, avg K h (fun x => Real.exp (s * S x)) = M 0 s / M 0 0 := by
    intro s
    unfold avg partition
    simp [hM]
  rw [e0, e0, ← Real.exp_log (hM0 t), ← Real.exp_log (hM0 (-t)), ← Real.exp_log (hM0 0),
    ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  simp only [hg, hL, neg_zero] at hfin
  nlinarith

/-! ### The consequences (i) to (iv) -/

/-- **(i)**, product form. -/
lemma mgf_mul_le (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (t : ℝ) :
    avg K h (fun x => Real.exp (t * (F x - avg K h F)))
        * avg K h (fun x => Real.exp (-t * (F x - avg K h F)))
      ≤ Real.exp (t ^ 2 * corrForm K c / 4) := by
  have a := convexOrder K hK h F c hF _ (convexOn_exp_mul t)
  rw [avg_avg_exp_sub] at a
  have b := avg_avg_exp_sub K h (fun x => F x - avg K h F) t
  simp only [sub_sub_sub_cancel_right] at b
  rw [avg_avg_exp_sub] at b
  rw [← b]
  exact a.trans ((avg_avg_exp_sub K h (linStat c) t).le.trans
    (linStat_mgf K hK h c (incr_nonneg hF) t))

lemma one_le_mgf (K : V → V → ℝ) (h : V → ℝ) (F : (V → Bool) → ℝ) (t : ℝ) :
    1 ≤ avg K h (fun x => Real.exp (t * (F x - avg K h F))) := by
  have := avg_jensen K h (fun x => F x - avg K h F) (convexOn_exp_mul t)
  rwa [avg_sub, avg_const, sub_self, mul_zero, Real.exp_zero] at this

/-- **(i)**, the two-sided bound on the logarithmic moment generating function. -/
theorem two_sided_mgf (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (t : ℝ) :
    Real.log (avg K h (fun x => Real.exp (t * (F x - avg K h F))))
        + Real.log (avg K h (fun x => Real.exp (-t * (F x - avg K h F))))
      ≤ t ^ 2 * corrForm K c / 4 := by
  have p := one_le_mgf K h F t
  have q := one_le_mgf K h F (-t)
  rw [← Real.log_mul (by positivity) (by positivity), Real.log_le_iff_le_exp (by positivity)]
  exact mgf_mul_le K hK h F c hF t

/-- **(i)**, each logarithm separately. -/
theorem mgf_le (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (t : ℝ) :
    Real.log (avg K h (fun x => Real.exp (t * (F x - avg K h F)))) ≤ t ^ 2 * corrForm K c / 4 := by
  have := two_sided_mgf K hK h F c hF t
  have := Real.log_nonneg (one_le_mgf K h F (-t))
  linarith

/-- The probability of an event under the Ising measure. -/
noncomputable def prob (K : V → V → ℝ) (h : V → ℝ) (E : (V → Bool) → Prop) [DecidablePred E] : ℝ :=
  avg K h (fun x => if E x then 1 else 0)

/-- **(i)**, the tail bound `Pr[F - E F ≥ s] ≤ exp(-s^2 / c^T Σ c)`. -/
theorem tail_bound (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (s : ℝ) (hs : 0 ≤ s) :
    prob K h (fun x => s ≤ F x - avg K h F) ≤ Real.exp (-s ^ 2 / corrForm K c) := by
  set Q := corrForm K c with hQ
  have hQ0 : 0 ≤ Q := corrForm_nonneg K hK (incr_nonneg hF)
  unfold prob
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, Real.exp_zero]
    exact (avg_mono K h (g := fun _ => 1) fun x => by split_ifs <;> norm_num).trans
      (avg_const K h 1).le
  set t := 2 * s / Q with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hQ0
  have h1 : avg K h (fun x => if s ≤ F x - avg K h F then (1 : ℝ) else 0)
      ≤ avg K h (fun x => Real.exp (-(t * s)) * Real.exp (t * (F x - avg K h F))) := by
    refine avg_mono K h fun x => ?_
    rw [← Real.exp_add]
    split_ifs with hx
    · exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hx ht0])
    · exact (Real.exp_pos _).le
  rw [avg_const_mul] at h1
  have h2 := (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (one_le_mgf K h F t))).mp
    (mgf_le K hK h F c hF t)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp, ← hQ, ht]
  apply le_of_eq
  field_simp
  ring

lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (fun u : ℝ => |u| ^ p) := by
  have himg : (fun u : ℝ => |u|) '' Set.univ = Set.Ici 0 := by
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩; exact abs_nonneg u
    · intro hy; exact ⟨y, Set.mem_univ _, abs_of_nonneg hy⟩
  have habs : ConvexOn ℝ Set.univ (fun u : ℝ => |u|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ConvexOn.comp (g := fun x : ℝ => x ^ p) ?_ habs ?_
  · rw [himg]; exact convexOn_rpow hp
  · rw [himg]
    exact fun a ha b _ hab => Real.rpow_le_rpow ha hab (by linarith)

/-- **(iv)** Moment comparison. -/
theorem moment_le (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (p : ℝ) (hp : 1 ≤ p) :
    avg K h (fun x => |F x - avg K h F| ^ p)
      ≤ avg K h (fun x => avg K h (fun x' => |linStat c x - linStat c x'| ^ p)) := by
  have h1 : ∀ x, |F x - avg K h F| ^ p ≤ avg K h (fun x' => |F x - F x'| ^ p) := by
    intro x
    have := avg_jensen K h (fun x' => F x - F x') (convexOn_abs_rpow hp)
    rwa [avg_sub, avg_const] at this
  exact (avg_mono K h h1).trans
    (convexOrder K hK h F c hF (fun u => |u| ^ p) (convexOn_abs_rpow hp))

/-- **(ii)**, upper bound: `E e^{F - E F} ≤ exp(λ_max |c|^2 / 4)` for all fields and all `F`. -/
theorem mgf_le_lamMax (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) :
    avg K h (fun x => Real.exp (F x - avg K h F)) ≤ Real.exp (lamMax K / 4 * ∑ i, c i ^ 2) := by
  have h1 := (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (one_le_mgf K h F 1))).mp
    (mgf_le K hK h F c hF 1)
  simp only [one_mul, one_pow] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have := corrForm_le_lamMax K c
  linarith

/-! #### Sharpness -/

lemma avg_zero_neg (K : V → V → ℝ) (g : (V → Bool) → ℝ) :
    avg K 0 (fun x => g (fun i => !x i)) = avg K 0 g := by
  rw [← avg_neg_field, neg_zero]

lemma linStat_not (c : V → ℝ) (x : V → Bool) : linStat c (fun i => !x i) = -linStat c x := by
  simp only [linStat, spin_not, mul_neg, neg_div, sum_neg_distrib]

lemma avg_linStat_zero (K : V → V → ℝ) (c : V → ℝ) : avg K 0 (linStat c) = 0 := by
  have h := avg_zero_neg K (linStat c)
  simp only [linStat_not] at h
  have e : avg K 0 (fun x => -linStat c x) = -avg K 0 (linStat c) := by
    simpa using avg_const_mul K 0 (-1) (linStat c)
  linarith

lemma avg_linStat_sq (K : V → V → ℝ) (c : V → ℝ) :
    avg K 0 (fun x => linStat c x ^ 2) = corrForm K c / 4 := by
  have : (fun x => linStat c x ^ 2)
      = fun x => ∑ i, ∑ j, c i * c j / 4 * (spin (x i) * spin (x j)) := by
    funext x
    rw [sq, linStat, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this, avg_sum, corrForm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [avg_const_mul, corr]
  ring

lemma exp_mgf_zero_symm (K : V → V → ℝ) (c : V → ℝ) (t : ℝ) :
    avg K 0 (fun x => Real.exp (-t * linStat c x)) = avg K 0 (fun x => Real.exp (t * linStat c x)) := by
  rw [← avg_zero_neg K (fun x => Real.exp (t * linStat c x))]
  simp only [linStat_not, neg_mul, mul_neg]

lemma one_add_sq_half_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
    have := Real.cosh_two_mul (y / 2)
    rw [mul_div_cancel₀ y two_ne_zero, Real.cosh_sq] at this
    linarith
  have h2 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  nlinarith

/-- Second order lower bound for the exponential moment at zero field. -/
lemma mgf_zero_lower (K : V → V → ℝ) (c : V → ℝ) (t : ℝ) :
    1 + t ^ 2 * corrForm K c / 8 ≤ avg K 0 (fun x => Real.exp (t * linStat c x)) := by
  have h1 : avg K 0 (fun x => Real.cosh (t * linStat c x))
      = avg K 0 (fun x => Real.exp (t * linStat c x)) := by
    have : (fun x => Real.cosh (t * linStat c x))
        = fun x => (1 / 2) * (Real.exp (t * linStat c x) + Real.exp (-t * linStat c x)) := by
      funext x; rw [Real.cosh_eq, neg_mul]; ring
    rw [this, avg_const_mul, avg_add, exp_mgf_zero_symm]
    ring
  have h2 : avg K 0 (fun x => 1 + t ^ 2 / 2 * linStat c x ^ 2) = 1 + t ^ 2 * corrForm K c / 8 := by
    rw [avg_add, avg_const, avg_const_mul, avg_linStat_sq]; ring
  rw [← h1, ← h2]
  refine avg_mono K 0 fun x => ?_
  have := one_add_sq_half_le_cosh (t * linStat c x)
  linear_combination this

lemma le_of_quadratic_le_exp {a C : ℝ} (h : ∀ t : ℝ, 0 < t → 1 + a * t ^ 2 ≤ Real.exp (C * t ^ 2)) :
    a ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := min (1 / (|C| + 1)) ((a - C) / (2 * (C ^ 2 + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have h1 := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε0)
  rw [Real.sq_sqrt hε0.le] at h1
  have habs : |C * ε| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε0]
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _ : ε ≤ _) (abs_nonneg C)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
  have h3 : ε * (2 * (C ^ 2 + 1)) ≤ a - C :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h4 : ε * (a - C) ≤ ε * (C ^ 2 * ε) := by nlinarith
  have h5 := le_of_mul_le_mul_left h4 hε0
  nlinarith [sq_nonneg C]

/-- `C` is a sub-Gaussian constant valid for all fields and all functions with increments `c`. -/
def GoodConstant (K : V → V → ℝ) (C : ℝ) : Prop :=
  ∀ (h : V → ℝ) (F : (V → Bool) → ℝ) (c : V → ℝ), HasIncr F c →
    avg K h (fun x => Real.exp (F x - avg K h F)) ≤ Real.exp (C * ∑ i, c i ^ 2)

lemma hasIncr_mul_linStat {t : ℝ} (ht : 0 ≤ t) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) :
    HasIncr (fun x => t * linStat c x) (fun i => t * c i) := by
  intro x i
  have : linStat c x - linStat c (flip x i) = c i * spin (x i) := by
    have e : ∀ j, c j * spin (x j) / 2 - c j * spin (flip x i j) / 2
        = if j = i then c i * spin (x i) else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp only [flip_self, spin_not, ite_true]; ring
      · simp [flip, h]
    simp only [linStat, ← sum_sub_distrib, e, sum_ite_eq', mem_univ, ite_true]
  rw [← mul_sub, this, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (hc i)]
  have : |spin (x i)| = 1 := by cases x i <;> simp
  rw [this, mul_one]

/-- **(ii)**, lower bound: a good constant controls the quadratic form, `u^T Σ u ≤ 8 C |u|^2`. -/
theorem corrForm_le_of_good (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) {C : ℝ}
    (hC : GoodConstant K C) (u : V → ℝ) : corrForm K u ≤ 8 * C * ∑ i, u i ^ 2 := by
  set c : V → ℝ := fun i => |u i| with hcdef
  have hc : ∀ i, 0 ≤ c i := fun i => abs_nonneg _
  have h1 : corrForm K u ≤ corrForm K c := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (corr_nonneg K hK i j)
    rw [hcdef]; dsimp only; rw [← abs_mul]; exact le_abs_self _
  have h2 : corrForm K c / 8 ≤ C * ∑ i, u i ^ 2 := by
    refine le_of_quadratic_le_exp fun t ht => ?_
    have a := mgf_zero_lower K c t
    have b := hC 0 _ _ (hasIncr_mul_linStat ht.le hc)
    have e : avg K 0 (fun x => t * linStat c x) = 0 := by
      rw [avg_const_mul, avg_linStat_zero, mul_zero]
    simp only [e, sub_zero] at b
    have s : C * ∑ i, (t * c i) ^ 2 = C * (∑ i, u i ^ 2) * t ^ 2 := by
      simp only [mul_pow, ← mul_sum, hcdef, sq_abs]; ring
    rw [s] at b
    refine le_trans (le_of_eq ?_) (a.trans b)
    ring
  linarith

/-- **(ii)** `λ_max / 4` is a good constant and no good constant is below `λ_max / 8`. -/
theorem best_constant [Nonempty V] (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    GoodConstant K (lamMax K / 4) ∧ ∀ C, GoodConstant K C → lamMax K / 8 ≤ C := by
  refine ⟨fun h F c hF => mgf_le_lamMax K hK h F c hF, fun C hC => ?_⟩
  have : lamMax K ≤ 8 * C := by
    refine ciSup_le fun k => ?_
    obtain ⟨u, hu, he⟩ := exists_unit_eigen K k
    have := corrForm_le_of_good K hK hC u
    rwa [hu, mul_one, he] at this
  linarith

/-- **(ii)** The best constant (the infimum of the good ones) lies in `[λ_max/8, λ_max/4]`. -/
theorem sInf_good_mem [Nonempty V] (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    sInf {C | GoodConstant K C} ∈ Set.Icc (lamMax K / 8) (lamMax K / 4) := by
  obtain ⟨h1, h2⟩ := best_constant K hK
  exact ⟨le_csInf ⟨_, h1⟩ h2, csInf_le ⟨_, h2⟩ h1⟩

/-- **(iii)** At zero field an odd `F` is dominated by `S` itself. -/
theorem convexOrder_odd (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c)
    (hodd : ∀ x : V → Bool, F (fun i => !x i) = -F x) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    avg K 0 (fun x => φ (F x)) ≤ avg K 0 (fun x => φ (linStat c x)) := by
  refine div_le_div_of_nonneg_right ?_ (partition_pos K 0).le
  have h := zeroField_dom K hK F (fun i => c i / 2) hodd
    (fun x i => by rw [mul_div_cancel₀ (c i) two_ne_zero]; exact hF x i) φ hφ
  have e : ∀ x : V → Bool, ∑ i, c i / 2 * spin (x i) = linStat c x :=
    fun x => sum_congr rfl fun i _ => by ring
  simpa only [e] using h

/-- `E e^{S} ≤ exp(c^T Σ c / 8)` at zero field, for `c ≥ 0`. -/
lemma mgf_zero_upper (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (c : V → ℝ) (hc : ∀ i, 0 ≤ c i) :
    avg K 0 (fun x => Real.exp (linStat c x)) ≤ Real.exp (corrForm K c / 8) := by
  have h := linStat_mgf K hK 0 c hc 1
  rw [exp_mgf_zero_symm] at h
  simp only [one_mul, one_pow, ← sq] at h
  have e : Real.exp (corrForm K c / 4) = Real.exp (corrForm K c / 8) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [e] at h
  exact (pow_le_pow_iff_left₀ (avg_nonneg K 0 fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    two_ne_zero).mp h

/-- **(iii)** `E e^F ≤ exp(c^T Σ c / 8)` for odd `F` at zero field. -/
theorem mgf_odd (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c)
    (hodd : ∀ x : V → Bool, F (fun i => !x i) = -F x) :
    avg K 0 (fun x => Real.exp (F x)) ≤ Real.exp (corrForm K c / 8) :=
  (convexOrder_odd K hK F c hF hodd _ convexOn_exp).trans
    (mgf_zero_upper K hK c (incr_nonneg hF))

/-- **(iii)** The constant `1/8` is optimal, already for the linear functions `t S`, on every
graph and for every non-zero weight vector `c ≥ 0`. -/
theorem odd_constant_optimal (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (c : V → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0) (κ : ℝ)
    (hκ : ∀ t : ℝ, 0 < t →
      avg K 0 (fun x => Real.exp (t * linStat c x)) ≤ Real.exp (κ * (t ^ 2 * corrForm K c))) :
    1 / 8 ≤ κ := by
  have hQ : 0 < corrForm K c := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    have hi' : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
    have hnn : ∀ a b, 0 ≤ c a * c b * corr K a b := fun a b =>
      mul_nonneg (mul_nonneg (hc a) (hc b)) (corr_nonneg K hK a b)
    refine sum_pos' (fun a _ => sum_nonneg fun b _ => hnn a b) ⟨i, mem_univ _, ?_⟩
    refine sum_pos' (fun b _ => hnn i b) ⟨i, mem_univ _, ?_⟩
    rw [corr_self, mul_one]; exact mul_pos hi' hi'
  have : corrForm K c / 8 ≤ κ * corrForm K c := by
    refine le_of_quadratic_le_exp fun t ht => ?_
    refine le_trans (le_of_eq (by ring)) (((mgf_zero_lower K c t).trans (hκ t ht)).trans
      (le_of_eq (by congr 1; ring)))
  have : (1 / 8) * corrForm K c ≤ κ * corrForm K c := by linarith
  exact le_of_mul_le_mul_right this hQ

/-- Without couplings `Σ` is the identity: then (i) reads `exp(-s^2/|c|^2)`, a factor 2 weaker in
the exponent than McDiarmid's inequality. -/
lemma corrForm_no_coupling (c : V → ℝ) : corrForm (0 : V → V → ℝ) c = ∑ i, c i ^ 2 := by
  have hc : ∀ i j : V, corr 0 i j = if i = j then 1 else 0 := by
    intro i j
    split_ifs with h
    · rw [h, corr_self]
    have hw : ∀ x : V → Bool, weight 0 0 x = 1 := fun x => by simp [weight, energy]
    have hinv : Function.Involutive (fun x : V → Bool => flip x i) := fun x => flip_flip x i
    have h1 : ∑ x : V → Bool, spin (flip x i i) * spin (flip x i j)
        = ∑ x : V → Bool, spin (x i) * spin (x j) :=
      Equiv.sum_comp (hinv.toPerm _) (fun x => spin (x i) * spin (x j))
    have h2 : ∀ x : V → Bool, spin (flip x i i) * spin (flip x i j)
        = -(spin (x i) * spin (x j)) := fun x => by
      rw [flip_self, show flip x i j = x j by simp [flip, Ne.symm h], spin_not, neg_mul]
    rw [sum_congr rfl fun x _ => h2 x, sum_neg_distrib] at h1
    have h3 : ∑ x : V → Bool, spin (x i) * spin (x j) = 0 := by linarith
    simp [corr, avg, hw, h3]
  simp only [corrForm, hc, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, sq]

/-- With couplings `J i j` on the pairs `i < j` only, `energy` is the usual Ising exponent. -/
lemma energy_upper [LinearOrder V] (J : V → V → ℝ) (h : V → ℝ) (x : V → Bool) :
    energy (fun i j => if i < j then J i j else 0) h x
      = (∑ i, ∑ j ∈ univ.filter (i < ·), J i j * (spin (x i) * spin (x j)))
        + ∑ i, h i * spin (x i) := by
  simp only [energy, sum_filter, ite_mul, zero_mul]

/-! ### Change of signs -/

/-- The configuration `x` multiplied by the signs `τ`. -/
def gauge (τ x : V → Bool) : V → Bool := fun i => x i == τ i

lemma spin_gauge (τ x : V → Bool) (i : V) : spin (gauge τ x i) = spin (x i) * spin (τ i) := by
  unfold gauge; cases x i <;> cases τ i <;> simp

lemma gauge_involutive (τ : V → Bool) : Function.Involutive (gauge τ) := by
  intro x; funext i; unfold gauge; cases x i <;> cases τ i <;> rfl

lemma gauge_flip (τ x : V → Bool) (i : V) : gauge τ (flip x i) = flip (gauge τ x) i := by
  funext j
  by_cases h : j = i
  · subst h; simp only [gauge, flip, Function.update_self]; cases x j <;> cases τ j <;> rfl
  · simp [gauge, flip, h]

/-- The couplings after a change of signs; they need not be ferromagnetic. -/
def signed (K : V → V → ℝ) (τ : V → Bool) (i j : V) : ℝ := K i j * (spin (τ i) * spin (τ j))

/-! ### Monotonicity of the zero-field correlations (Griffiths, Ginibre) -/

/-- Griffiths' second inequality: `Σ` increases with the couplings. -/
theorem corr_mono (K K' : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hle : ∀ i j, K i j ≤ K' i j)
    (i j : V) : corr K i j ≤ corr K' i j := by
  have hK' : ∀ a b, 0 ≤ K' a b := fun a b => (hK a b).trans (hle a b)
  set s : (V → Bool) → ℝ := fun x => spin (x i) * spin (x j) with hs
  have hsg : ∀ t x : V → Bool, s (gauge t x) = s x * s t := by
    intro t x; simp only [hs, spin_gauge]; ring
  have hL0 : ∀ (t : V → Bool) a b, 0 ≤ K' a b + signed K t a b := by
    intro t a b
    have : -1 ≤ spin (t a) * spin (t b) := by
      cases t a <;> cases t b <;> norm_num [spin]
    have := mul_le_mul_of_nonneg_left this (hK a b)
    unfold signed
    linarith [hle a b]
  have hw : ∀ t x : V → Bool, weight K' 0 x * weight K 0 (gauge t x)
      = weight (fun a b => K' a b + signed K t a b) 0 x := by
    intro t x
    unfold weight
    rw [← Real.exp_add]
    congr 1
    simp only [energy, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, add_mul,
      sum_add_distrib, spin_gauge, signed]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have key : 0 ≤ ∑ x, ∑ y, weight K' 0 x * weight K 0 y * (s x - s y) := by
    have e : ∀ x : V → Bool, ∑ y, weight K' 0 x * weight K 0 y * (s x - s y)
        = ∑ t, weight K' 0 x * weight K 0 (gauge t x) * (s x - s (gauge t x)) := by
      intro x
      have hinv : Function.Involutive (fun t : V → Bool => gauge t x) := by
        intro t; funext a; simp only [gauge]; cases x a <;> cases t a <;> rfl
      exact (Equiv.sum_comp (hinv.toPerm _)
        (fun y => weight K' 0 x * weight K 0 y * (s x - s y))).symm
    rw [sum_congr rfl fun x _ => e x, sum_comm]
    refine sum_nonneg fun t _ => ?_
    have h1 : ∑ x, weight K' 0 x * weight K 0 (gauge t x) * (s x - s (gauge t x))
        = (1 - s t) * ∑ x, weight (fun a b => K' a b + signed K t a b) 0 x * s x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [hw, hsg]; ring
    rw [h1]
    refine mul_nonneg ?_ ?_
    · have : s t ≤ 1 := by
        simp only [hs]; cases t i <;> cases t j <;> norm_num [spin]
      linarith
    · have := corr_nonneg _ (hL0 t) i j
      unfold corr avg at this
      have h2 := mul_nonneg this (partition_pos (fun a b => K' a b + signed K t a b) 0).le
      rwa [div_mul_cancel₀ _ (partition_pos _ _).ne'] at h2
  have h3 : ∑ x, ∑ y, weight K' 0 x * weight K 0 y * (s x - s y)
      = (∑ x, weight K' 0 x * s x) * partition K 0
        - partition K' 0 * ∑ y, weight K 0 y * s y := by
    unfold partition
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h3] at key
  unfold corr avg
  rw [div_le_div_iff₀ (partition_pos K 0) (partition_pos K' 0)]
  linarith

/-- **Uniformity in the volume.**  If the couplings `K` are dominated by `K'` (for instance a
sub-volume of a larger box, couplings outside set to zero), then a bound `χ` on the zero-field row
sums of the larger system bounds the constant of the smaller one, for every field, hence for every
boundary condition that acts as a field. -/
theorem mgf_le_of_dominated (K K' : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hle : ∀ i j, K i j ≤ K' i j)
    {χ : ℝ} (hχ : ∀ i, ∑ j, corr K' i j ≤ χ) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (t : ℝ) :
    Real.log (avg K h (fun x => Real.exp (t * (F x - avg K h F))))
      ≤ t ^ 2 * (χ * ∑ i, c i ^ 2) / 4 := by
  refine (mgf_le K hK h F c hF t).trans ?_
  have := corrForm_le_rowSum K hK (χ := χ)
    (fun i => (sum_le_sum fun j _ => corr_mono K K' hK hle i j).trans (hχ i)) c
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (sq_nonneg t)) (by norm_num)

/-! ### General pair interactions on totally ordered alphabets -/

section General

open MeasureTheory

variable {α : V → Type*} [∀ i, MeasurableSpace (α i)]

/-- Expectation under the measure proportional to `exp(pot U) ∏ ν_i`. -/
noncomputable def gibbs (ν : ∀ i, Measure (α i)) (U : ∀ i j, α i → α j → ℝ)
    (f : (∀ i, α i) → ℝ) : ℝ :=
  (∫ x, Real.exp (pot U x) * f x ∂Measure.pi ν) / ∫ x, Real.exp (pot U x) ∂Measure.pi ν

variable (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]

/-- Pairing two configurations site by site preserves the product measures. -/
lemma measurePreserving_zip :
    MeasurePreserving (fun p : (∀ i, α i) × (∀ i, α i) => fun i => (p.1 i, p.2 i))
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi fun i => (ν i).prod (ν i)) := by
  have hm : Measurable (fun p : (∀ i, α i) × (∀ i, α i) => fun i => (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq_generateFrom (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
    (fun i => (ν i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn)
    (fun s hs => ?_)).symm⟩
  choose a ha b hb hab using hs
  have hsm : ∀ i, MeasurableSet (s i) := fun i => by
    rw [← hab i]; exact MeasurableSet.prod (ha i) (hb i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hsm)]
  have e : (fun p : (∀ i, α i) × (∀ i, α i) => fun i => (p.1 i, p.2 i)) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← hab, forall_and]
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← hab i, Measure.prod_prod]

variable [∀ i, LinearOrder (α i)]

/-- Exchanging the replicas on a set of sites preserves `μ ⊗ μ`, so an integral of a function of
two replicas can be compared orientation by orientation. -/
lemma integral_le_of_sorted (f g : (∀ i, α i) → (∀ i, α i) → ℝ)
    (hf : Integrable (fun p => f p.1 p.2) ((Measure.pi ν).prod (Measure.pi ν)))
    (hg : Integrable (fun p => g p.1 p.2) ((Measure.pi ν).prod (Measure.pi ν)))
    (hfg : ∀ x x', ∑ z : V → Bool, f (upper z x x') (lower z x x')
      ≤ ∑ z : V → Bool, g (upper z x x') (lower z x x')) :
    ∫ p, f p.1 p.2 ∂(Measure.pi ν).prod (Measure.pi ν)
      ≤ ∫ p, g p.1 p.2 ∂(Measure.pi ν).prod (Measure.pi ν) := by
  set P := (Measure.pi ν).prod (Measure.pi ν) with hP
  let zip : ((∀ i, α i) × (∀ i, α i)) ≃ᵐ (∀ i, α i × α i) :=
    { toEquiv := (Equiv.arrowProdEquivProdArrow V α α).symm
      measurable_toFun := (measurePreserving_zip ν).measurable
      measurable_invFun :=
        (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)) }
  have hzip : MeasurePreserving zip P (Measure.pi fun i => (ν i).prod (ν i)) :=
    measurePreserving_zip ν
  have hsw : ∀ τ : V → Bool, ∃ Φ : ((∀ i, α i) × (∀ i, α i)) ≃ᵐ ((∀ i, α i) × (∀ i, α i)),
      MeasurePreserving Φ P P ∧ ∀ p, Φ p = (swapL τ p.1 p.2, swapR τ p.1 p.2) := by
    intro τ
    set ψ : ∀ i, α i × α i → α i × α i := fun i => if τ i then Prod.swap else id with hψ
    have hψp : ∀ i, MeasurePreserving (ψ i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
      intro i
      simp only [hψ]
      split_ifs
      · exact Measure.measurePreserving_swap
      · exact MeasurePreserving.id _
    have hpi := measurePreserving_pi (fun i => (ν i).prod (ν i)) (fun i => (ν i).prod (ν i)) hψp
    have hψi : Function.Involutive (fun (a : ∀ i, α i × α i) i => ψ i (a i)) := by
      intro a; funext i; simp only [hψ]; split_ifs <;> simp
    let Ψ : (∀ i, α i × α i) ≃ᵐ (∀ i, α i × α i) :=
      { toEquiv := hψi.toPerm _
        measurable_toFun := hpi.measurable
        measurable_invFun := hpi.measurable }
    have hΨ : MeasurePreserving Ψ (Measure.pi fun i => (ν i).prod (ν i))
        (Measure.pi fun i => (ν i).prod (ν i)) := hpi
    refine ⟨(zip.trans Ψ).trans zip.symm, (hzip.trans hΨ).trans (hzip.symm zip), fun p => ?_⟩
    change zip.symm (Ψ (zip p)) = _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (ψ i (p.1 i, p.2 i)).1 = swapL τ p.1 p.2 i
      simp only [hψ, swapL]; split_ifs <;> rfl
    · change (ψ i (p.1 i, p.2 i)).2 = swapR τ p.1 p.2 i
      simp only [hψ, swapR]; split_ifs <;> rfl
  choose Φ hΦ hΦv using hsw
  have main : ∀ e : (∀ i, α i) → (∀ i, α i) → ℝ, Integrable (fun p => e p.1 p.2) P →
      (2 : ℝ) ^ Fintype.card V * ∫ p, e p.1 p.2 ∂P
          = ∫ p, ∑ z : V → Bool, e (upper z p.1 p.2) (lower z p.1 p.2) ∂P
        ∧ Integrable (fun p => ∑ z : V → Bool, e (upper z p.1 p.2) (lower z p.1 p.2)) P := by
    intro e he
    have hi : ∀ τ, Integrable (fun p => e (Φ τ p).1 (Φ τ p).2) P := fun τ =>
      ((hΦ τ).integrable_comp_emb (Φ τ).measurableEmbedding).mpr he
    have hv : ∀ τ, ∫ p, e (Φ τ p).1 (Φ τ p).2 ∂P = ∫ p, e p.1 p.2 ∂P := fun τ =>
      (hΦ τ).integral_comp' (f := Φ τ) (fun p => e p.1 p.2)
    have hs : (fun p => ∑ z : V → Bool, e (upper z p.1 p.2) (lower z p.1 p.2))
        = fun p => ∑ τ : V → Bool, e (Φ τ p).1 (Φ τ p).2 := by
      funext p
      rw [← sum_swap_eq_sum_sorted]
      exact sum_congr rfl fun τ _ => by rw [hΦv]
    rw [hs]
    refine ⟨?_, integrable_finsetSum _ fun τ _ => hi τ⟩
    rw [integral_finsetSum _ fun τ _ => hi τ]
    simp only [hv, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨f1, f2⟩ := main f hf
  obtain ⟨g1, g2⟩ := main g hg
  refine le_of_mul_le_mul_left ?_ (pow_pos (two_pos : (0 : ℝ) < 2) (Fintype.card V))
  rw [f1, g1]
  exact integral_mono f2 g2 fun p => hfg p.1 p.2

/-- The sign of `a - b`. -/
def sgn {β : Type*} [LinearOrder β] (a b : β) : ℝ := if a = b then 0 else if b < a then 1 else -1

lemma abs_sgn_le {β : Type*} [LinearOrder β] (a b : β) : |sgn a b| ≤ 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma measurable_sgn {β : Type*} [LinearOrder β] [MeasurableSpace β]
    (h : MeasurableSet {p : β × β | p.1 < p.2}) : Measurable (fun p : β × β => sgn p.1 p.2) := by
  have hgt : MeasurableSet {p : β × β | p.2 < p.1} := measurable_swap h
  have heq : MeasurableSet {p : β × β | p.1 = p.2} := by
    have : {p : β × β | p.1 = p.2} = ({p | p.1 < p.2} ∪ {p | p.2 < p.1})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt]
      exact ⟨fun e => ⟨e.ge, e.le⟩, fun e => le_antisymm e.2 e.1⟩
    rw [this]; exact (h.union hgt).compl
  exact Measurable.ite heq measurable_const (Measurable.ite hgt measurable_const measurable_const)

lemma sum_sgn_sorted (c : V → ℝ) (x x' : ∀ i, α i) (z : V → Bool) :
    ∑ i, c i * sgn (upper z x x' i) (lower z x x' i) = ∑ i, dinc c x x' i * spin (z i) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases he : x i = x' i
  · simp [upper, lower, dinc, sgn, he]
  have hlt : min (x i) (x' i) < max (x i) (x' i) := min_lt_max.mpr he
  have hz : sgn (upper z x x' i) (lower z x x' i) = spin (z i) := by
    unfold sgn upper lower spin
    cases z i
    · simp only [Bool.false_eq_true, ite_false, hlt.ne, not_lt.mpr hlt.le]
    · simp only [ite_true, hlt.ne', ite_false, hlt]
  rw [hz]
  simp only [dinc, he, ite_false]

lemma hasIncrOn_bound {F : (∀ i, α i) → ℝ} {c : V → ℝ} (hF : HasIncrOn F c) (x y : ∀ i, α i) :
    |F x - F y| ≤ ∑ i, c i := by
  have key : ∀ s : Finset V, |F x - F (fun i => if i ∈ s then y i else x i)| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have e : (fun i => if i ∈ insert a s then y i else x i)
          = Function.update (fun i => if i ∈ s then y i else x i) a (y a) := by
        funext i
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      rw [sum_insert ha, e, add_comm]
      exact (abs_sub_le _ (F (fun i => if i ∈ s then y i else x i)) _).trans
        (add_le_add ih (hF _ a (y a)))
  simpa using key univ

variable (U : ∀ i j, α i → α j → ℝ)

/-- Integrability of the two-replica weight times a bounded measurable function. -/
lemma integrable_pair (hint : Integrable (fun x => Real.exp (pot U x)) (Measure.pi ν))
    (G : (∀ i, α i) → (∀ i, α i) → ℝ) (hG : Measurable (fun p : (∀ i, α i) × (∀ i, α i) => G p.1 p.2))
    (B : ℝ) (hB : ∀ x x', |G x x'| ≤ B) :
    Integrable (fun p => Real.exp (pot U p.1) * Real.exp (pot U p.2) * G p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν)) :=
  (hint.mul_prod hint).mul_bdd (c := B) hG.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (hB _ _))

lemma gibbs_gibbs (G : (∀ i, α i) → (∀ i, α i) → ℝ)
    (hi : Integrable (fun p => Real.exp (pot U p.1) * Real.exp (pot U p.2) * G p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν))) :
    gibbs ν U (fun x => gibbs ν U (G x))
      = (∫ p, Real.exp (pot U p.1) * Real.exp (pot U p.2) * G p.1 p.2
          ∂(Measure.pi ν).prod (Measure.pi ν))
        / (∫ x, Real.exp (pot U x) ∂Measure.pi ν) ^ 2 := by
  rw [integral_prod _ hi]
  simp only [gibbs, mul_div_assoc', integral_div, div_div, ← sq, mul_assoc, ← integral_const_mul]

/-- **Comparison theorem, general form.**  For supermodular pair interactions on totally ordered
alphabets, `F x - F x'` is dominated in convex order by `∑ i, c i sgn (x i - x' i)`. -/
theorem convexOrder_general (hU : Supermodular U)
    (hlt : ∀ i, MeasurableSet {p : α i × α i | p.1 < p.2})
    (hint : Integrable (fun x => Real.exp (pot U x)) (Measure.pi ν))
    (F : (∀ i, α i) → ℝ) (hFm : Measurable F) (c : V → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hF : HasIncrOn F c) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    gibbs ν U (fun x => gibbs ν U (fun x' => φ (F x - F x')))
      ≤ gibbs ν U (fun x => gibbs ν U (fun x' => φ (∑ i, c i * sgn (x i) (x' i)))) := by
  have hφc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -∑ i, c i) (b := ∑ i, c i)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hsum : ∀ x x' : ∀ i, α i, |∑ i, c i * sgn (x i) (x' i)| ≤ ∑ i, c i := by
    intro x x'
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hc i)]
    exact mul_le_of_le_one_right (hc i) (abs_sgn_le _ _)
  have i1 := integrable_pair ν U hint (fun x x' => φ (F x - F x'))
    (hφc.measurable.comp ((hFm.comp measurable_fst).sub (hFm.comp measurable_snd))) B
    (fun x x' => hB _ (abs_le.mp (hasIncrOn_bound hF x x')))
  have i2 := integrable_pair ν U hint (fun x x' => φ (∑ i, c i * sgn (x i) (x' i)))
    (hφc.measurable.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_sgn (hlt i)).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))))) B
    (fun x x' => hB _ (abs_le.mp (hsum x x')))
  rw [gibbs_gibbs ν U _ i1, gibbs_gibbs ν U _ i2]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine integral_le_of_sorted ν
    (fun x x' => Real.exp (pot U x) * Real.exp (pot U x') * φ (F x - F x'))
    (fun x x' => Real.exp (pot U x) * Real.exp (pot U x') * φ (∑ i, c i * sgn (x i) (x' i)))
    i1 i2 fun x x' => ?_
  simp only [sum_sgn_sorted]
  exact sorted_dom U hU F c hF φ hφ x x'

/-- **The exponential bound, general form.**  `Kbar` is any nonnegative bound on half the second
differences of the pair interactions; the matrix on the right is the zero-field Ising correlation
matrix with couplings `Kbar`. -/
theorem exp_bound_general (hU : Supermodular U)
    (Kbar : V → V → ℝ) (hKbar : ∀ i j, 0 ≤ Kbar i j)
    (hD : ∀ i j, i ≠ j → ∀ a b, a < b → ∀ a' b', a' < b' →
      (U i j b b' + U i j a a' - U i j b a' - U i j a b') / 2 ≤ Kbar i j)
    (hint : Integrable (fun x => Real.exp (pot U x)) (Measure.pi ν)) (hne : Measure.pi ν ≠ 0)
    (F : (∀ i, α i) → ℝ) (hFm : Measurable F) (c : V → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hF : HasIncrOn F c) :
    gibbs ν U (fun x => gibbs ν U (fun x' => Real.exp (F x - F x')))
      ≤ Real.exp (corrForm Kbar c / 2) := by
  have : NeZero (Measure.pi ν) := ⟨hne⟩
  have hZ : 0 < ∫ x, Real.exp (pot U x) ∂Measure.pi ν := integral_exp_pos hint
  set E := Real.exp (corrForm Kbar c / 2) with hE
  have i1 := integrable_pair ν U hint (fun x x' => Real.exp (F x - F x'))
    (Real.measurable_exp.comp ((hFm.comp measurable_fst).sub (hFm.comp measurable_snd)))
    (Real.exp (∑ i, c i)) (fun x x' => by
      rw [Real.abs_exp, Real.exp_le_exp]
      exact (le_abs_self _).trans (hasIncrOn_bound hF x x'))
  have i2 := integrable_pair ν U hint (fun _ _ => E) measurable_const E (fun _ _ => by
    rw [hE, Real.abs_exp])
  rw [gibbs_gibbs ν U _ i1, div_le_iff₀ (pow_pos hZ 2)]
  refine (integral_le_of_sorted ν
    (fun x x' => Real.exp (pot U x) * Real.exp (pot U x') * Real.exp (F x - F x'))
    (fun x x' => Real.exp (pot U x) * Real.exp (pot U x') * E)
    i1 i2 fun x x' => ?_).trans (le_of_eq ?_)
  swap
  · rw [integral_mul_const, integral_prod_mul (μ := Measure.pi ν) (ν := Measure.pi ν)
      (fun x => Real.exp (pot U x)) (fun x => Real.exp (pot U x)), ← sq, mul_comm]
  -- the conditional bound, for fixed unordered pairs
  have hgain : ∀ i j, gain U x x' i j ≤ Kbar i j := by
    intro i j
    unfold gain
    split_ifs with h
    · exact hKbar i j
    by_cases hi : x i = x' i
    · rw [hi]; simp only [max_self, min_self]; exact le_trans (le_of_eq (by ring)) (hKbar i j)
    by_cases hj : x j = x' j
    · rw [hj]; simp only [max_self, min_self]; exact le_trans (le_of_eq (by ring)) (hKbar i j)
    exact hD i j h _ _ (min_lt_max.mpr hi) _ _ (min_lt_max.mpr hj)
  have hd0 : ∀ i, 0 ≤ dinc c x x' i := fun i => by
    unfold dinc; split_ifs; exacts [le_rfl, hc i]
  have hdc : ∀ i, dinc c x x' i ≤ c i := fun i => by
    unfold dinc; split_ifs; exacts [hc i, le_rfl]
  have hQ : corrForm (gain U x x') (dinc c x x') ≤ corrForm Kbar c := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine mul_le_mul (mul_le_mul (hdc i) (hdc j) (hd0 j) (hc i))
      (corr_mono _ _ (gain_nonneg hU x x') hgain i j)
      (corr_nonneg _ (gain_nonneg hU x x') i j) (mul_nonneg (hc i) (hc j))
  have hIs : avg (gain U x x') 0 (fun z => Real.exp (∑ i, dinc c x x' i * spin (z i))) ≤ E := by
    have h1 := mgf_zero_upper (gain U x x') (gain_nonneg hU x x') (fun i => 2 * dinc c x x' i)
      (fun i => mul_nonneg zero_le_two (hd0 i))
    have h2 : ∀ z : V → Bool, linStat (fun i => 2 * dinc c x x' i) z
        = ∑ i, dinc c x x' i * spin (z i) := fun z => sum_congr rfl fun i _ => by ring
    have h3 : corrForm (gain U x x') (fun i => 2 * dinc c x x' i)
        = 4 * corrForm (gain U x x') (dinc c x x') := by
      simp only [corrForm, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [h2, h3] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    linarith
  obtain ⟨A, hA, hw⟩ := exists_weight_sorted U x x'
  have hexp := sorted_dom U hU F c hF Real.exp convexOn_exp x x'
  refine hexp.trans ?_
  simp_rw [hw, mul_assoc, ← mul_sum, ← sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  unfold avg at hIs
  rw [div_le_iff₀ (partition_pos _ _)] at hIs
  refine hIs.trans (le_of_eq ?_)
  rw [mul_comm]
  rfl

/-- For the Ising interaction `J x_i x_j`, half the second difference is `2 J`: the general bound
then uses couplings twice as large as the Ising theorem above. -/
lemma ising_second_difference (J : ℝ) :
    (J * (spin true * spin true) + J * (spin false * spin false)
      - J * (spin true * spin false) - J * (spin false * spin true)) / 2 = 2 * J := by
  simp only [spin_true, spin_false]; ring

end General

/-! ### Signs of the couplings and the CFN model on a tree -/

lemma avg_signed (K : V → V → ℝ) (τ : V → Bool) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    avg (signed K τ) h f
      = avg K (fun i => h i * spin (τ i)) (fun x => f (gauge τ x)) := by
  have hw : ∀ x, weight (signed K τ) h x
      = weight K (fun i => h i * spin (τ i)) (gauge τ x) := by
    intro x
    unfold weight energy signed
    congr 2
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        simp only [spin_gauge]; ring
    · exact sum_congr rfl fun i _ => by
        simp only [spin_gauge]
        linear_combination (-(h i * spin (x i))) * spin_mul_self (τ i)
  have e : ∀ g : (V → Bool) → ℝ, ∑ x, g (gauge τ x) = ∑ x, g x := fun g =>
    Equiv.sum_comp ((gauge_involutive τ).toPerm _) g
  unfold avg partition
  congr 1
  · rw [← e (fun x => weight K (fun i => h i * spin (τ i)) x * f (gauge τ x))]
    exact sum_congr rfl fun x _ => by rw [hw, gauge_involutive τ x]
  · rw [← e (weight K (fun i => h i * spin (τ i)))]
    exact sum_congr rfl fun x _ => hw x

lemma corr_signed (K : V → V → ℝ) (τ : V → Bool) (i j : V) :
    corr (signed K τ) i j = spin (τ i) * spin (τ j) * corr K i j := by
  unfold corr
  rw [avg_signed, show (fun i => (0 : V → ℝ) i * spin (τ i)) = 0 by funext; simp,
    ← avg_const_mul]
  congr 1
  funext x
  simp only [spin_gauge]; ring

lemma HasIncr.gauge {F : (V → Bool) → ℝ} {c : V → ℝ} (hF : HasIncr F c) (τ : V → Bool) :
    HasIncr (fun x => F (gauge τ x)) c := fun x i => by
  simp only [gauge_flip]; exact hF _ i

/-- (i) for couplings that are ferromagnetic after a change of signs: `Σ` is that of `K`. -/
theorem two_sided_mgf_signed (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (τ : V → Bool) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (t : ℝ) :
    Real.log (avg (signed K τ) h (fun x => Real.exp (t * (F x - avg (signed K τ) h F))))
        + Real.log (avg (signed K τ) h (fun x => Real.exp (-t * (F x - avg (signed K τ) h F))))
      ≤ t ^ 2 * corrForm K c / 4 := by
  simp only [avg_signed]
  exact two_sided_mgf K hK _ _ c (hF.gauge τ) t

theorem tail_bound_signed (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (τ : V → Bool) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (s : ℝ) (hs : 0 ≤ s) :
    avg (signed K τ) h (fun x => if s ≤ F x - avg (signed K τ) h F then 1 else 0)
      ≤ Real.exp (-s ^ 2 / corrForm K c) := by
  simp only [avg_signed]
  exact tail_bound K hK _ _ c (hF.gauge τ) s hs

lemma linStat_gauge_gauge (τ : V → Bool) (c : V → ℝ) (x : V → Bool) :
    linStat c (gauge τ (gauge τ x)) = linStat c x := by rw [gauge_involutive τ x]

/-- The comparison theorem after a change of signs: `S` is gauged along. -/
theorem convexOrder_signed (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (τ : V → Bool) (h : V → ℝ)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    avg (signed K τ) h (fun x => avg (signed K τ) h (fun x' => φ (F x - F x')))
      ≤ avg (signed K τ) h (fun x => avg (signed K τ) h
          (fun x' => φ (linStat c (gauge τ x) - linStat c (gauge τ x')))) := by
  simp only [avg_signed, linStat_gauge_gauge]
  exact convexOrder K hK _ _ c (hF.gauge τ) φ hφ

theorem mgf_odd_signed (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j) (τ : V → Bool)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hF : HasIncr F c)
    (hodd : ∀ x : V → Bool, F (fun i => !x i) = -F x) :
    avg (signed K τ) 0 (fun x => Real.exp (F x)) ≤ Real.exp (corrForm K c / 8) := by
  rw [avg_signed, show (fun i => (0 : V → ℝ) i * spin (τ i)) = 0 by funext; simp]
  refine mgf_odd K hK _ c (hF.gauge τ) fun x => ?_
  have e : gauge τ (fun i => !x i) = fun i => !(gauge τ x i) := by
    funext i; simp only [gauge]; cases x i <;> cases τ i <;> rfl
  simp only [e, hodd]

/-! #### The CFN (symmetric two-state) model

The vertices of the tree are `Fin (n + 1)`, numbered so that the parent of `k + 1`, called `p k`,
has a number at most `k`.  Edge `k` joins `k + 1` to `p k` and keeps the spin with correlation
`ρ k`. -/

section CFN

variable {n : ℕ} (p : Fin n → Fin (n + 1)) (ρ : Fin n → ℝ)

/-- The law of the CFN model: uniform root, each edge copies the parent spin with probability
`(1 + ρ k) / 2` and flips it otherwise. -/
noncomputable def cfnProb (x : Fin (n + 1) → Bool) : ℝ :=
  (1 / 2) * ∏ k, (1 + ρ k * (spin (x k.succ) * spin (x (p k)))) / 2

/-- The edges of the tree as a graph. -/
def cfnGraph : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b => ∃ k : Fin n, a = k.succ ∧ b = p k

variable (hp : ∀ k, (p k : ℕ) ≤ k)

/-- The Ising couplings of the CFN model, `artanh ρ k` on edge `k`. -/
noncomputable def cfnCoupling (i j : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if i = k.succ ∧ j = p k then Real.artanh (ρ k) else 0

include hp

/-- A configuration is determined by the root spin and the agreement pattern along the edges. -/
lemma cfn_bijective : Function.Bijective
    (fun x : Fin (n + 1) → Bool => (x 0, fun k : Fin n => x k.succ == x (p k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [pow_succ, mul_comm]⟩
  obtain ⟨h0, h1⟩ := Prod.mk.inj h
  have : ∀ m : ℕ, ∀ v : Fin (n + 1), (v : ℕ) = m → x v = y v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      induction v using Fin.cases with
      | zero => exact h0
      | succ k =>
        have hpk : x (p k) = y (p k) :=
          ih _ (by have := hp k; rw [Fin.val_succ] at hv; omega) _ rfl
        have := congrFun h1 k
        simp only [hpk] at this
        revert this
        cases x k.succ <;> cases y k.succ <;> cases y (p k) <;> simp
  funext v
  exact this _ v rfl

/-- The moments of the edge variables. -/
lemma cfn_moment (T : Finset (Fin n)) :
    ∑ x, cfnProb p ρ x * ∏ k ∈ T, spin (x k.succ) * spin (x (p k)) = ∏ k ∈ T, ρ k := by
  have hagree : ∀ a b : Bool, spin a * spin b = spin (a == b) := by
    intro a b; cases a <;> cases b <;> simp
  set f : Fin n → Bool → ℝ := fun k t => (1 + ρ k * spin t) / 2 * (if k ∈ T then spin t else 1)
    with hf
  have e : ∀ x : Fin (n + 1) → Bool,
      cfnProb p ρ x * ∏ k ∈ T, spin (x k.succ) * spin (x (p k))
        = (1 / 2) * ∏ k, f k (x k.succ == x (p k)) := by
    intro x
    simp only [cfnProb, hagree, hf, prod_mul_distrib, prod_ite_mem, univ_inter, mul_assoc]
  rw [sum_congr rfl fun x _ => e x]
  have := Fintype.sum_bijective _ (cfn_bijective p hp)
    (fun x : Fin (n + 1) → Bool => (1 / 2 : ℝ) * ∏ k, f k (x k.succ == x (p k)))
    (fun q : Bool × (Fin n → Bool) => (1 / 2 : ℝ) * ∏ k, f k (q.2 k)) (fun _ => rfl)
  rw [this, Fintype.sum_prod_type]
  simp only [← mul_sum, ← Fintype.prod_sum, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  have hsum : ∀ k, ∑ t, f k t = if k ∈ T then ρ k else 1 := by
    intro k
    simp only [hf, Fintype.sum_bool, spin_true, spin_false]
    split_ifs <;> ring
  simp only [hsum, prod_ite_mem, univ_inter]
  push_cast; ring

/-- The CFN model is the zero-field Ising model with couplings `artanh ρ`. -/
lemma cfn_eq_avg (hρ : ∀ k, |ρ k| < 1) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, cfnProb p ρ x * f x = avg (cfnCoupling p ρ) 0 f := by
  have henergy : ∀ x, energy (cfnCoupling p ρ) 0 x
      = ∑ k, Real.artanh (ρ k) * (spin (x k.succ) * spin (x (p k))) := by
    intro x
    simp only [energy, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, cfnCoupling, sum_mul,
      ite_mul]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp [ite_and, sum_ite_eq']
  have hedge : ∀ (k : Fin n) (a b : Bool), Real.exp (Real.artanh (ρ k) * (spin a * spin b))
      = Real.cosh (Real.artanh (ρ k)) * (1 + ρ k * (spin a * spin b)) := by
    intro k a b
    have hm : ρ k ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (hρ k)
    have ht := Real.tanh_artanh hm
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne'] at ht
    have hsign : spin a * spin b = 1 ∨ spin a * spin b = -1 := by
      cases a <;> cases b <;> simp
    rcases hsign with h | h <;> rw [h]
    · rw [mul_one, mul_one, ← Real.cosh_add_sinh, ht]; ring
    · rw [mul_neg_one, mul_neg_one, ← Real.cosh_sub_sinh, ht]; ring
  set A : ℝ := ∏ k, Real.cosh (Real.artanh (ρ k)) * 2 with hA
  have hA0 : 0 < A := prod_pos fun k _ => mul_pos (Real.cosh_pos _) two_pos
  have hw : ∀ x, weight (cfnCoupling p ρ) 0 x = 2 * A * cfnProb p ρ x := by
    intro x
    unfold weight cfnProb
    rw [henergy, Real.exp_sum, prod_congr rfl fun k _ => hedge k (x k.succ) (x (p k))]
    rw [show 2 * A * (1 / 2 * ∏ k, (1 + ρ k * (spin (x k.succ) * spin (x (p k)))) / 2)
        = A * ∏ k, (1 + ρ k * (spin (x k.succ) * spin (x (p k)))) / 2 by ring, hA,
      ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by ring
  have htot : ∑ x, cfnProb p ρ x = 1 := by
    have := cfn_moment p ρ hp ∅
    simpa using this
  unfold avg partition
  simp only [hw, mul_assoc, ← mul_sum]
  rw [htot, mul_one, mul_div_mul_left _ _ two_ne_zero, mul_div_cancel_left₀ _ hA0.ne']

/-- The tree is connected. -/
lemma cfnGraph_reachable (v : Fin (n + 1)) : (cfnGraph p).Reachable 0 v := by
  have : ∀ m : ℕ, ∀ v : Fin (n + 1), (v : ℕ) = m → (cfnGraph p).Reachable 0 v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      induction v using Fin.cases with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k =>
        have h1 := ih _ (by have := hp k; rw [Fin.val_succ] at hv; omega) (p k) rfl
        have h2 : (cfnGraph p).Adj (p k) k.succ := by
          refine ⟨fun e => ?_, Or.inr ⟨k, rfl, rfl⟩⟩
          have := hp k
          have e' := congrArg Fin.val e
          rw [Fin.val_succ] at e'
          omega
        exact h1.trans h2.reachable
  exact this _ v rfl

/-- The indices `k` of the tree edges `{k + 1, p k}` that a walk uses. -/
def walkEdges {i j : Fin (n + 1)} (q : (cfnGraph p).Walk i j) : Finset (Fin n) :=
  univ.filter fun k => s(k.succ, p k) ∈ q.edges

/-- `E x_i x_j` is the product of the signed edge correlations `ρ e` along the path from `i` to `j`.
-/
theorem cfn_corr {i j : Fin (n + 1)} (q : (cfnGraph p).Walk i j)
    (hq : q.IsPath) :
    ∑ x, cfnProb p ρ x * (spin (x i) * spin (x j)) = ∏ k ∈ walkEdges p q, ρ k := by
  rw [← cfn_moment p ρ hp (walkEdges p q)]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  let g : Sym2 (Fin (n + 1)) → ℝ :=
    Sym2.lift ⟨fun a b => spin (x a) * spin (x b), fun a b => mul_comm _ _⟩
  -- telescoping along the walk
  have tel : ∀ {a b : Fin (n + 1)} (w : (cfnGraph p).Walk a b),
      (w.edges.map g).prod = spin (x a) * spin (x b) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons u v w' _ w ih =>
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons, ih]
      change spin (x u) * spin (x v) * (spin (x v) * spin (x w')) = _
      linear_combination (spin (x u) * spin (x w')) * spin_mul_self (x v)
  -- each edge of the walk is exactly one edge of the tree
  have inj : Set.InjOn (fun k : Fin n => s(k.succ, p k)) (walkEdges p q) := by
    intro k _ l _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.succ_injective _ h1
    · have a := congrArg Fin.val h1
      have b := congrArg Fin.val h2
      rw [Fin.val_succ] at a b
      have := hp k
      have := hp l
      omega
  have img : (walkEdges p q).image (fun k : Fin n => s(k.succ, p k)) = q.edges.toFinset := by
    ext e
    simp only [walkEdges, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro he
      have hadj := q.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨-, ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩⟩ := hadj
        · subst h1 h2; exact ⟨k, he, rfl⟩
        · subst h1 h2
          exact ⟨k, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
  have hg : ∀ k : Fin n, spin (x k.succ) * spin (x (p k)) = g s(k.succ, p k) := fun _ => rfl
  rw [← tel q, ← List.prod_toFinset g hq.isTrail.edges_nodup, ← img, prod_image inj]
  exact prod_congr rfl fun k _ => (hg k).symm

omit hp in
lemma cfnCoupling_abs_nonneg (i j : Fin (n + 1)) :
    0 ≤ cfnCoupling p (fun k => |ρ k|) i j :=
  sum_nonneg fun k _ => by
    split_ifs
    · exact Real.artanh_nonneg (abs_nonneg _)
    · exact le_rfl

/-- `Σ` for the absolute values: the product of `|ρ|` along the path. -/
theorem cfn_corr_abs (hρ : ∀ k, |ρ k| < 1) {i j : Fin (n + 1)} (q : (cfnGraph p).Walk i j)
    (hq : q.IsPath) :
    corr (cfnCoupling p (fun k => |ρ k|)) i j = ∏ k ∈ walkEdges p q, |ρ k| := by
  have h : ∀ k, |(fun k => |ρ k|) k| < 1 := fun k => by simpa using hρ k
  rw [corr, ← cfn_eq_avg p _ hp h]
  exact cfn_corr p _ hp q hq

/-- The signs of the CFN couplings come from a change of signs of the spins. -/
lemma exists_cfn_sign (hρ : ∀ k, |ρ k| < 1) : ∃ τ : Fin (n + 1) → Bool,
    cfnCoupling p ρ = signed (cfnCoupling p (fun k => |ρ k|)) τ := by
  obtain ⟨y, hy⟩ := (cfn_bijective p hp).surjective (true, fun k => decide (0 ≤ ρ k))
  refine ⟨y, ?_⟩
  have h2 : ∀ k, (y k.succ == y (p k)) = decide (0 ≤ ρ k) := congrFun (Prod.mk.inj hy).2
  funext i j
  unfold signed cfnCoupling
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  swap
  · rw [zero_mul]
  obtain ⟨rfl, rfl⟩ := h
  have e : spin (y k.succ) * spin (y (p k)) = spin (decide (0 ≤ ρ k)) := by
    rw [← h2 k]
    cases y k.succ <;> cases y (p k) <;> simp
  rw [e]
  dsimp only
  by_cases h0 : 0 ≤ ρ k
  · simp [h0, abs_of_nonneg h0]
  · rw [abs_of_neg (not_le.mp h0)]
    have : Real.artanh (-ρ k) = -Real.artanh (ρ k) := by
      conv_lhs => rw [← Real.tanh_artanh (abs_lt.mp (hρ k)), ← Real.tanh_neg]
      rw [Real.artanh_tanh]
    simp [h0, this]

/-- **(i) for the CFN model**, with `Σ i j` the product of `|ρ e|` along the path from `i` to `j`
(`cfn_corr_abs`). -/
theorem cfn_two_sided_mgf (hρ : ∀ k, |ρ k| < 1) (F : (Fin (n + 1) → Bool) → ℝ)
    (c : Fin (n + 1) → ℝ) (hF : HasIncr F c) (t : ℝ) :
    Real.log (∑ x, cfnProb p ρ x * Real.exp (t * (F x - ∑ y, cfnProb p ρ y * F y)))
        + Real.log (∑ x, cfnProb p ρ x * Real.exp (-t * (F x - ∑ y, cfnProb p ρ y * F y)))
      ≤ t ^ 2 * corrForm (cfnCoupling p (fun k => |ρ k|)) c / 4 := by
  obtain ⟨τ, hτ⟩ := exists_cfn_sign p ρ hp hρ
  simp only [cfn_eq_avg p ρ hp hρ, hτ]
  exact two_sided_mgf_signed _ (cfnCoupling_abs_nonneg p ρ) τ 0 F c hF t

theorem cfn_tail_bound (hρ : ∀ k, |ρ k| < 1) (F : (Fin (n + 1) → Bool) → ℝ)
    (c : Fin (n + 1) → ℝ) (hF : HasIncr F c) (s : ℝ) (hs : 0 ≤ s) :
    ∑ x, cfnProb p ρ x * (if s ≤ F x - ∑ y, cfnProb p ρ y * F y then 1 else 0)
      ≤ Real.exp (-s ^ 2 / corrForm (cfnCoupling p (fun k => |ρ k|)) c) := by
  obtain ⟨τ, hτ⟩ := exists_cfn_sign p ρ hp hρ
  rw [cfn_eq_avg p ρ hp hρ (fun x => if s ≤ F x - ∑ y, cfnProb p ρ y * F y then 1 else 0),
    cfn_eq_avg p ρ hp hρ F, hτ]
  exact tail_bound_signed _ (cfnCoupling_abs_nonneg p ρ) τ 0 F c hF s hs

/-- **(iii) for the CFN model**: `E e^F ≤ exp(c^T Σ c / 8)` for odd `F`. -/
theorem cfn_mgf_odd (hρ : ∀ k, |ρ k| < 1) (F : (Fin (n + 1) → Bool) → ℝ)
    (c : Fin (n + 1) → ℝ) (hF : HasIncr F c)
    (hodd : ∀ x : Fin (n + 1) → Bool, F (fun i => !x i) = -F x) :
    ∑ x, cfnProb p ρ x * Real.exp (F x)
      ≤ Real.exp (corrForm (cfnCoupling p (fun k => |ρ k|)) c / 8) := by
  obtain ⟨τ, hτ⟩ := exists_cfn_sign p ρ hp hρ
  rw [cfn_eq_avg p ρ hp hρ (fun x => Real.exp (F x)), hτ]
  exact mgf_odd_signed _ (cfnCoupling_abs_nonneg p ρ) τ F c hF hodd

/-- **The comparison theorem for the CFN model.**  The signs `τ` turn the couplings ferromagnetic,
and the linear statistic is read in the signed spins. -/
theorem cfn_convexOrder (hρ : ∀ k, |ρ k| < 1) : ∃ τ : Fin (n + 1) → Bool,
    ∀ (F : (Fin (n + 1) → Bool) → ℝ) (c : Fin (n + 1) → ℝ), HasIncr F c →
    ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
      ∑ x, cfnProb p ρ x * ∑ x', cfnProb p ρ x' * φ (F x - F x')
        ≤ ∑ x, cfnProb p ρ x * ∑ x', cfnProb p ρ x' *
            φ (linStat c (gauge τ x) - linStat c (gauge τ x')) := by
  obtain ⟨τ, hτ⟩ := exists_cfn_sign p ρ hp hρ
  refine ⟨τ, fun F c hF φ hφ => ?_⟩
  simp only [cfn_eq_avg p ρ hp hρ, hτ]
  exact convexOrder_signed _ (cfnCoupling_abs_nonneg p ρ) τ 0 F c hF φ hφ

/-- **(ii) for the CFN model**, upper bound: `E e^{F - E F} ≤ exp(λ_max |c|^2 / 4)`. -/
theorem cfn_mgf_le_lamMax (hρ : ∀ k, |ρ k| < 1) (F : (Fin (n + 1) → Bool) → ℝ)
    (c : Fin (n + 1) → ℝ) (hF : HasIncr F c) :
    ∑ x, cfnProb p ρ x * Real.exp (F x - ∑ y, cfnProb p ρ y * F y)
      ≤ Real.exp (lamMax (cfnCoupling p (fun k => |ρ k|)) / 4 * ∑ i, c i ^ 2) := by
  obtain ⟨τ, hτ⟩ := exists_cfn_sign p ρ hp hρ
  rw [cfn_eq_avg p ρ hp hρ (fun x => Real.exp (F x - ∑ y, cfnProb p ρ y * F y)),
    cfn_eq_avg p ρ hp hρ F, hτ]
  simp only [avg_signed]
  exact mgf_le_lamMax _ (cfnCoupling_abs_nonneg p ρ) _ _ c (hF.gauge τ)

end CFN

end AppliedTheorems.IsingConvexOrder
