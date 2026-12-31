import Mathlib

/-!
# A sharp gain bound in terms of the longest directed path

## Setting

A finite digraph is a relation `A` on a finite type: `A u v` means that there is an arc from `u` to
`v`. A matrix `W` on the vertices carries the weight of the arc `u → v` in the entry `W v u`.
All norms of matrices are `ℓ²` operator norms. For `Δ ≥ 1` the class `InClass Δ` consists of the
digraphs in which every vertex has (indegree at most 1 and outdegree at most 1), or (indegree 0 and
outdegree at most `Δ`), or (outdegree 0 and indegree at most `Δ`). With `Δ = 2` it contains all
oriented paths and all orientations of cycles that are not directed cycles. Let `E_l` be the
`(l+1) × (l+1)` matrix with entries `a^(k-j)` for `k > j` and `0` otherwise, `C` the diagonal matrix
`diag(√Δ, 1, …, 1, √Δ)`, and `β_{l,Δ}(a) = ‖I + C E_l C‖` (`beta Δ a l`). Below `a = w/d`.

## What is proved

* **(A)** `gain_bound`, `resolvent_bound`: for a digraph of the class without directed cycles whose
  directed paths have at most `L ≥ 1` arcs, every `W` supported on the arcs with `|W_e| ≤ w` (any
  signs or phases), every real diagonal `D ≥ d > 0` and every real `ω`, the matrix `iωI + D - W` is
  invertible and the norm of its inverse is at most `(1/d) max_{1 ≤ l ≤ L} β_{l,Δ}(w/d)`.
* **(B)** Sharpness with the same constant. `sharpness_complete_bipartite`: `K_{Δ,Δ}`, all arcs from
  one side to the other, each arc subdivided into a chain of `l` arcs, has norm exactly
  `β_{l,Δ}(w/d)/d`. `sharpness_max`: hence the bound of (A) is attained. `zigzag_isLUB` and
  `orientedPaths_isLUB`: for `Δ = 2`, oriented paths alone already give this supremum.
* **(C)** `beta_mono`, `betaMax_eq`: if `Δ ≤ 2` or `a ≥ 1`, then `β_{l,Δ}(a)` is nondecreasing in
  `l`, so the maximum in (A) is `β_{L,Δ}(a)`. `beta_not_monotone`: this fails for `Δ = 10`,
  `a = 1/20`.
* **(D)** `oriented_path`: for an oriented path with longest directed path `L ≥ 1`, `|W_e| = w` and
  damping `d`, the supremum over `ω` is attained at `ω = 0` with all weights replaced by `w`, and it
  lies between `M_L/d` and `β_{L,2}/d ≤ 2 M_L/d`, where `M_L = ‖(I - aJ)⁻¹‖` for the directed chain
  `J` with `L` arcs (`chainGain`). Further `beta_one_eq` (closed form of `β_{1,Δ}`), `beta_two_le`
  (`β_{l,2} ≤ 1/(1-a)` for `a < 1`), `ratio_tendsto_of_lt_one` and `ratio_tendsto_of_one_lt`
  (`β_{L,2}/M_L` tends to `1` for `a < 1` and to `2 - 1/a²` for `a > 1`), `factor_two_sharp` (the
  factor `2` cannot be lowered), and `beta_div_pow_tendsto`.

## What is not proved

* Nothing is claimed about monotonicity in general for `Δ > 2` and `a < 1`.
* The supremum over oriented paths is shown to be a least upper bound; whether some oriented path
  attains it is not addressed.
* Nothing is claimed for digraphs outside the class (for instance with a vertex that has one arc in
  and two arcs out, or two in and two out) or with directed cycles.
* The limit of `β_{L,2}/M_L` at `a = 1` is not treated.
* No claim of novelty is made.

## Proof idea

The equation `(diag z - W) y = b` with `|z_i| ≥ d` gives entrywise
`|y_v| ≤ |b_v|/d + a ∑_{u → v} |y_u|`. It suffices to bound nonnegative functions with this property
(`sum_sq_le_of_subsolution`); invertibility follows, and no series expansion is needed. The arcs
split into runs, maximal directed paths from a source to a sink. Give the two ends of a run the
weight `1/Δ`. On one run the relevant operator is `T_l`, which is `I + E_l` with the off-diagonal
part of the last row multiplied by `Δ`, and in the weighted norm its norm is `β_{l,Δ}`. At a sink
the runs are glued by the Cauchy-Schwarz inequality. For sharpness one puts the same function on
every run. Monotonicity: for `a ≥ 1` delete one index and compare entrywise; for `Δ = 1` take a
principal submatrix; for `Δ = 2`, `a < 1` use `β_{l,2} ≤ 1/(1-a)` and a test vector with one entry
repeated. On an oriented path the phases can be removed by a diagonal unitary change of basis.

## Sources

The statement and the paper proof that are formalised here come from an unpublished note. Related
work, none of which was found to state this result (MathSciNet and zbMATH were not searched):

* G. Baggio, S. Zampieri, *On the relation between non-normality and diameter in linear dynamical
  networks*, European Control Conference 2018 (bounds on transient growth by the diameter).
* M. Asllani, R. Lambiotte, T. Carletti, *Structure and dynamical behavior of non-normal networks*,
  Science Advances 2018.
* C. Godsil, *Inverses of trees*, Combinatorica 1985.
* S. Rani, S. Barik, *On alternating paths and the smallest positive eigenvalue of trees*, Journal of
  Combinatorial Optimization 39 (2020) (only the abstract was consulted).
* M. Pirani, H. Sandberg, K. H. Johansson and coauthors, *A graph-theoretic approach to the
  H-infinity performance of dynamical systems on directed and undirected networks*,
  arXiv:1804.10483.
-/

namespace AppliedTheorems.OrientedGain

open Matrix Finset
open scoped Matrix.Norms.L2Operator

universe u

/-! ## Norm helpers -/

section Norms

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma sum_normSq_mulVec_le {𝕜 : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) (v : n → 𝕜) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  exact h2

lemma norm_le_of_sum_normSq {𝕜 : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : n → 𝕜, ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun v => ?_)
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hc (norm_nonneg _)) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

lemma sum_sq_mulVec_le (M : Matrix m n ℝ) (v : n → ℝ) :
    ∑ i, (M *ᵥ v) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, v j ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using sum_normSq_mulVec_le M v

lemma norm_le_of_sum_sq (M : Matrix m n ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : n → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ c ^ 2 * ∑ j, v j ^ 2) : ‖M‖ ≤ c :=
  norm_le_of_sum_normSq M c hc (fun v => by simpa only [Real.norm_eq_abs, sq_abs] using h v)

/-- a nonnegative matrix dominated entrywise by a submatrix of `Q` has norm at most `‖Q‖` -/
lemma norm_le_of_le_submatrix {m' n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n']
    [DecidableEq n']
    (P : Matrix m n ℝ) (Q : Matrix m' n' ℝ) (f : m → m') (g : n → n') (hf : Function.Injective f)
    (hg : Function.Injective g) (h0 : ∀ i j, 0 ≤ P i j) (h : ∀ i j, P i j ≤ Q (f i) (g j)) :
    ‖P‖ ≤ ‖Q‖ := by
  refine norm_le_of_sum_sq P _ (norm_nonneg _) (fun v => ?_)
  set w : n' → ℝ := Function.extend g (fun j => |v j|) 0 with hw
  have hwg : ∀ j, w (g j) = |v j| := fun j => hg.extend_apply _ _ _
  have hw0 : ∀ k, k ∉ Set.range g → w k = 0 := fun k hk => by
    rw [hw, Function.extend_apply' _ _ _ (by simpa using hk)]; rfl
  have hsum : ∀ (F : n' → ℝ), (∀ k, k ∉ Set.range g → F k = 0) → ∑ k, F k = ∑ j, F (g j) := by
    intro F hF
    refine (Fintype.sum_of_injective g hg (fun j => F (g j)) F hF (fun _ => rfl)).symm
  have hQ : ∀ i, (Q *ᵥ w) (f i) = ∑ j, Q (f i) (g j) * |v j| := by
    intro i
    simp only [mulVec, dotProduct]
    rw [hsum _ (fun k hk => by rw [hw0 k hk, mul_zero])]
    simp only [hwg]
  have h1 : ∀ i, (P *ᵥ v) i ^ 2 ≤ (Q *ᵥ w) (f i) ^ 2 := by
    intro i
    have h2 : |(P *ᵥ v) i| ≤ (Q *ᵥ w) (f i) := by
      rw [hQ]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
      rw [abs_mul, abs_of_nonneg (h0 i j)]
      exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs] at this
  calc ∑ i, (P *ᵥ v) i ^ 2 ≤ ∑ i, (Q *ᵥ w) (f i) ^ 2 := sum_le_sum (fun i _ => h1 i)
    _ = ∑ k ∈ univ.image f, (Q *ᵥ w) k ^ 2 := by
        rw [sum_image (fun a _ b _ e => hf e)]
    _ ≤ ∑ k, (Q *ᵥ w) k ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ‖Q‖ ^ 2 * ∑ k, w k ^ 2 := sum_sq_mulVec_le Q w
    _ = ‖Q‖ ^ 2 * ∑ j, v j ^ 2 := by
        rw [hsum _ (fun k hk => by rw [hw0 k hk]; ring)]
        simp only [hwg, sq_abs]

end Norms

/-! ## The constant -/

/-- `E_l`: the `(l+1) × (l+1)` matrix with entries `a^(k-j)` for `k > j` and `0` otherwise. -/
def chainE (a : ℝ) (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun k j => if (j : ℕ) < k then a ^ ((k : ℕ) - j) else 0

/-- the diagonal of `C = diag(√Δ, 1, …, 1, √Δ)` -/
noncomputable def endC (Δ l : ℕ) : Fin (l + 1) → ℝ :=
  fun k => if (k : ℕ) = 0 ∨ (k : ℕ) = l then √(Δ : ℝ) else 1

/-- the matrix `I + C E_l C` -/
noncomputable def betaMatrix (Δ : ℕ) (a : ℝ) (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  1 + diagonal (endC Δ l) * chainE a l * diagonal (endC Δ l)

/-- `β_{l,Δ}(a) = ‖I + C E_l C‖₂` -/
noncomputable def beta (Δ : ℕ) (a : ℝ) (l : ℕ) : ℝ := ‖betaMatrix Δ a l‖

/-- `max_{1 ≤ l ≤ L} β_{l,Δ}(a)` (see `isGreatest_betaMax`) -/
noncomputable def betaMax (Δ : ℕ) (a : ℝ) (L : ℕ) : ℝ := sSup (beta Δ a '' Set.Icc 1 L)

lemma isGreatest_betaMax (Δ : ℕ) (a : ℝ) (L : ℕ) (hL : 1 ≤ L) :
    IsGreatest (beta Δ a '' Set.Icc 1 L) (betaMax Δ a L) := by
  have hf : (beta Δ a '' Set.Icc 1 L).Finite := (Set.finite_Icc 1 L).image _
  have hne : (beta Δ a '' Set.Icc 1 L).Nonempty := (Set.nonempty_Icc.2 hL).image _
  exact ⟨hne.csSup_mem hf, fun x hx => le_csSup hf.bddAbove hx⟩

/-- the endpoint weights `1/Δ, 1, …, 1, 1/Δ` -/
noncomputable def mu (Δ l k : ℕ) : ℝ := if k = 0 ∨ k = l then (Δ : ℝ)⁻¹ else 1

/-- the weighted sum `∑_{k ≤ l} μ_k f_k` -/
noncomputable def wsum (Δ l : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ range (l + 1), mu Δ l k * f k

/-- the run operator `T_l = I + E_l`, last row off-diagonal part multiplied by `Δ` -/
def runT (Δ : ℕ) (a : ℝ) (l : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k + (if k = l then (Δ : ℝ) else 1) * ∑ j ∈ range k, a ^ (k - j) * u j

lemma runT_zero (Δ : ℕ) (a : ℝ) (l : ℕ) (u : ℕ → ℝ) : runT Δ a l u 0 = u 0 := by
  simp [runT]

lemma runT_of_lt (Δ : ℕ) (a : ℝ) {l k : ℕ} (u : ℕ → ℝ) (h : k < l) :
    runT Δ a l u k = ∑ j ∈ range (k + 1), a ^ (k - j) * u j := by
  rw [runT, ite_eq_right h.ne, one_mul, sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm]

/-- the one-step recursion of the run operator -/
lemma runT_succ (Δ : ℕ) (a : ℝ) {l k : ℕ} (u : ℕ → ℝ) (h : k < l) :
    runT Δ a l u (k + 1)
      = u (k + 1) + (if k + 1 = l then (Δ : ℝ) else 1) * (a * runT Δ a l u k) := by
  have e : ∑ j ∈ range (k + 1), a ^ (k + 1 - j) * u j = a * runT Δ a l u k := by
    rw [runT_of_lt Δ a u h, Finset.mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    ring
  rw [← e]
  rfl

lemma wsum_split (Δ : ℕ) {l : ℕ} (hl : 1 ≤ l) (f : ℕ → ℝ) :
    wsum Δ l f = (Δ : ℝ)⁻¹ * f 0 + ∑ k ∈ Ico 1 l, f k + (Δ : ℝ)⁻¹ * f l := by
  have h1 : ∑ k ∈ Ico 1 l, mu Δ l k * f k = ∑ k ∈ Ico 1 l, f k := by
    refine sum_congr rfl (fun k hk => ?_)
    rw [mem_Ico] at hk
    rw [mu, ite_eq_right (by omega), one_mul]
  rw [wsum, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < l),
    zero_add, h1]
  simp [mu]

lemma mu_nonneg (Δ l k : ℕ) : 0 ≤ mu Δ l k := by
  unfold mu; split_ifs
  · positivity
  · norm_num

lemma wsum_nonneg (Δ l : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ wsum Δ l f :=
  sum_nonneg (fun k _ => mul_nonneg (mu_nonneg _ _ _) (hf k))

/-- the diagonal `D_μ^{1/2}` -/
noncomputable def sq_mu (Δ l k : ℕ) : ℝ := if k = 0 ∨ k = l then (√(Δ : ℝ))⁻¹ else 1

lemma sq_mu_sq (Δ l k : ℕ) : sq_mu Δ l k ^ 2 = mu Δ l k := by
  unfold sq_mu mu; split_ifs
  · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · norm_num

lemma sum_fin_sq_mu (Δ l : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin (l + 1), (sq_mu Δ l k * f k) ^ 2 = wsum Δ l (fun k => f k ^ 2) := by
  rw [wsum, Fin.sum_univ_eq_sum_range (fun k => (sq_mu Δ l k * f k) ^ 2)]
  exact sum_congr rfl (fun k _ => by rw [mul_pow, sq_mu_sq])

lemma endC_mul_sq_mu {Δ : ℕ} (hΔ : 1 ≤ Δ) (l : ℕ) (k : Fin (l + 1)) :
    endC Δ l k * sq_mu Δ l k = 1 := by
  have h : √(Δ : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hΔ)).ne'
  unfold endC sq_mu; split_ifs
  · exact mul_inv_cancel₀ h
  · norm_num

/-- `(I + C E C) D_μ^{1/2} u = D_μ^{1/2} T u` -/
lemma betaMatrix_mulVec {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℝ) (l : ℕ) (u : ℕ → ℝ) (k : Fin (l + 1)) :
    (betaMatrix Δ a l *ᵥ fun j => sq_mu Δ l j * u j) k = sq_mu Δ l k * runT Δ a l u k := by
  have h1 : (chainE a l *ᵥ (diagonal (endC Δ l) *ᵥ fun j : Fin (l + 1) => sq_mu Δ l j * u j)) k
      = ∑ j ∈ range (k : ℕ), a ^ ((k : ℕ) - j) * u j := by
    have e : ∀ j : Fin (l + 1), chainE a l k j *
        (diagonal (endC Δ l) *ᵥ fun j : Fin (l + 1) => sq_mu Δ l j * u j) j
        = (fun j : ℕ => if j < (k : ℕ) then a ^ ((k : ℕ) - j) * u j else 0) j := by
      intro j
      rw [mulVec_diagonal, ← mul_assoc (endC Δ l j), endC_mul_sq_mu hΔ, one_mul]
      simp only [chainE, of_apply, ite_mul, zero_mul]
    rw [mulVec, dotProduct, sum_congr rfl (fun j _ => e j),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < (k : ℕ) then a ^ ((k : ℕ) - j) * u j else 0),
      ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_range]
    have := k.isLt
    omega
  rw [betaMatrix, add_mulVec, one_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_diagonal, h1, runT, mul_add]
  congr 1
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · simp [h0]
  have h : √(Δ : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hΔ)).ne'
  rw [← mul_assoc]
  congr 1
  unfold endC sq_mu
  by_cases hk : (k : ℕ) = l
  · rw [ite_eq_left (Or.inr hk), ite_eq_left (Or.inr hk), ite_eq_left hk]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  · have : ¬ ((k : ℕ) = 0 ∨ (k : ℕ) = l) := by omega
    rw [ite_eq_right this, ite_eq_right this, ite_eq_right hk, one_mul]

/-- `‖T_l u‖_μ ≤ β_l ‖u‖_μ` -/
lemma wsum_runT_le {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℝ) (l : ℕ) (u : ℕ → ℝ) :
    wsum Δ l (fun k => runT Δ a l u k ^ 2) ≤ beta Δ a l ^ 2 * wsum Δ l (fun k => u k ^ 2) := by
  have h := sum_sq_mulVec_le (betaMatrix Δ a l) (fun j => sq_mu Δ l j * u j)
  simp only [betaMatrix_mulVec hΔ] at h
  rwa [sum_fin_sq_mu, sum_fin_sq_mu] at h

/-- conversely, `β_l` is the smallest such constant -/
lemma beta_le_of_wsum {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℝ) (l : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u : ℕ → ℝ, wsum Δ l (fun k => runT Δ a l u k ^ 2)
      ≤ c ^ 2 * wsum Δ l (fun k => u k ^ 2)) : beta Δ a l ≤ c := by
  refine norm_le_of_sum_sq _ c hc (fun v => ?_)
  set u : ℕ → ℝ := fun k => if hk : k < l + 1 then endC Δ l ⟨k, hk⟩ * v ⟨k, hk⟩ else 0 with hu
  have hv : v = fun j : Fin (l + 1) => sq_mu Δ l j * u j := by
    funext j
    simp only [hu, dite_eq_left j.isLt, Fin.eta]
    rw [← mul_assoc, mul_comm (sq_mu _ _ _), endC_mul_sq_mu hΔ, one_mul]
  rw [hv]
  simp only [betaMatrix_mulVec hΔ]
  rw [sum_fin_sq_mu, sum_fin_sq_mu]
  exact h u

lemma one_le_beta (Δ : ℕ) (a : ℝ) (l : ℕ) : 1 ≤ beta Δ a l := by
  have h := sum_sq_mulVec_le (betaMatrix Δ a l) (Pi.single (Fin.last l) 1)
  have hcol : betaMatrix Δ a l *ᵥ Pi.single (Fin.last l) 1 = Pi.single (Fin.last l) 1 := by
    rw [betaMatrix, add_mulVec, one_mulVec, add_eq_left]
    funext k
    rw [mulVec_single_one]
    have h : ¬ ((Fin.last l : Fin (l + 1)) : ℕ) < (k : ℕ) := by
      have := k.isLt; rw [Fin.val_last]; omega
    change (diagonal (endC Δ l) * chainE a l * diagonal (endC Δ l)) k (Fin.last l) = 0
    rw [mul_diagonal, diagonal_mul, chainE, of_apply, ite_eq_right h, mul_zero, zero_mul]
  have h1 : ∑ i : Fin (l + 1), (Pi.single (Fin.last l) 1 : Fin (l + 1) → ℝ) i ^ 2 = 1 := by
    rw [sum_eq_single (Fin.last l)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hcol, h1, mul_one] at h
  have h0 : 0 ≤ beta Δ a l := norm_nonneg _
  unfold beta at h0 ⊢
  nlinarith

/-! ## Digraphs -/

section Graph

variable {V : Type*}

/-- number of arcs `u → v` entering `v`; `A u v` means that there is an arc from `u` to `v` -/
noncomputable def indeg (A : V → V → Prop) (v : V) : ℕ := {u | A u v}.ncard

/-- number of arcs leaving `v` -/
noncomputable def outdeg (A : V → V → Prop) (v : V) : ℕ := {u | A v u}.ncard

/-- the class of the theorem: every vertex has (indegree ≤ 1 and outdegree ≤ 1), or (indegree 0 and
outdegree ≤ Δ), or (outdegree 0 and indegree ≤ Δ) -/
def InClass (Δ : ℕ) (A : V → V → Prop) : Prop :=
  ∀ v, (indeg A v ≤ 1 ∧ outdeg A v ≤ 1) ∨ (indeg A v = 0 ∧ outdeg A v ≤ Δ) ∨
    (outdeg A v = 0 ∧ indeg A v ≤ Δ)

/-- no directed cycle (in particular no loop) -/
def Acyclic (A : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen A v v

/-- `p 0 → p 1 → … → p n` is a directed path with `n` arcs and distinct vertices -/
def IsDiPath (A : V → V → Prop) (n : ℕ) (p : ℕ → V) : Prop :=
  (∀ k < n, A (p k) (p (k + 1))) ∧ Set.InjOn p (Set.Iic n)

/-- every directed path has at most `L` arcs -/
def PathsAtMost (A : V → V → Prop) (L : ℕ) : Prop := ∀ n p, IsDiPath A n p → n ≤ L

lemma walk_transGen {A : V → V → Prop} {n : ℕ} {p : ℕ → V} (hp : ∀ k < n, A (p k) (p (k + 1)))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) : Relation.TransGen A (p i) (p j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · exact (ih h (by omega)).tail (hp j (by omega))
    · subst h; exact .single (hp i (by omega))

/-- in an acyclic digraph every walk is a path -/
lemma isDiPath_of_walk {A : V → V → Prop} (hac : Acyclic A) {n : ℕ} {p : ℕ → V}
    (hp : ∀ k < n, A (p k) (p (k + 1))) : IsDiPath A n p := by
  refine ⟨hp, fun i hi j hj e => ?_⟩
  rw [Set.mem_Iic] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (e ▸ walk_transGen hp h hj) (hac _)
  · exact h
  · exact absurd (e ▸ walk_transGen hp h hi) (hac _)

lemma wf_of_acyclic [Finite V] {A : V → V → Prop} (hac : Acyclic A) : WellFounded A := by
  have : Std.Irrefl (Relation.TransGen A) := ⟨hac⟩
  exact Subrelation.wf (r := Relation.TransGen A) Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl _)

lemma wf_swap_of_acyclic [Finite V] {A : V → V → Prop} (hac : Acyclic A) :
    WellFounded (Function.swap A) :=
  wf_of_acyclic (fun v h => hac v (Relation.transGen_swap.1 h))

lemma exists_walk_to_sink [Finite V] {A : V → V → Prop} (hac : Acyclic A) (v : V) :
    ∃ n, ∃ p : ℕ → V, p 0 = v ∧ (∀ k < n, A (p k) (p (k + 1))) ∧ ∀ u, ¬ A (p n) u := by
  induction v using (wf_swap_of_acyclic hac).induction with
  | _ v ih =>
    by_cases h : ∃ u, A v u
    · obtain ⟨u, hu⟩ := h
      obtain ⟨n, p, h0, h1, h2⟩ := ih u hu
      refine ⟨n + 1, fun k => Nat.casesOn k v p, rfl, fun k hk => ?_, h2⟩
      cases k with
      | zero => change A v (p 0); rw [h0]; exact hu
      | succ k => exact h1 k (by omega)
    · exact ⟨0, fun _ => v, rfl, fun k hk => by omega, fun u hu => h ⟨u, hu⟩⟩

lemma indeg_eq_card [Fintype V] (A : V → V → Prop) [DecidableRel A] (v : V) :
    indeg A v = (univ.filter fun u => A u v).card := by
  rw [indeg, ← Set.ncard_coe_finset]; simp

lemma outdeg_eq_card [Fintype V] (A : V → V → Prop) [DecidableRel A] (v : V) :
    outdeg A v = (univ.filter fun u => A v u).card := by
  rw [outdeg, ← Set.ncard_coe_finset]; simp

lemma unique_in [Finite V] {Δ : ℕ} {A : V → V → Prop} (hcl : InClass Δ A) {u u' v t : V}
    (hu : A u v) (hu' : A u' v) (ht : A v t) : u = u' := by
  rcases hcl v with h | h | h
  · exact (Set.ncard_le_one (Set.toFinite _)).1 h.1 u hu u' hu'
  · have := (Set.ncard_eq_zero (Set.toFinite _)).1 h.1
    exact absurd (show u ∈ {x | A x v} from hu) (this ▸ Set.notMem_empty u)
  · have := (Set.ncard_eq_zero (Set.toFinite _)).1 h.1
    exact absurd (show t ∈ {x | A v x} from ht) (this ▸ Set.notMem_empty t)

lemma unique_out [Finite V] {Δ : ℕ} {A : V → V → Prop} (hcl : InClass Δ A) {t v u u' : V}
    (ht : A t v) (hu : A v u) (hu' : A v u') : u = u' := by
  rcases hcl v with h | h | h
  · exact (Set.ncard_le_one (Set.toFinite _)).1 h.2 u hu u' hu'
  · have := (Set.ncard_eq_zero (Set.toFinite _)).1 h.1
    exact absurd (show t ∈ {x | A x v} from ht) (this ▸ Set.notMem_empty t)
  · have := (Set.ncard_eq_zero (Set.toFinite _)).1 h.1
    exact absurd (show u ∈ {x | A v x} from hu) (this ▸ Set.notMem_empty u)

/-- Every arc lies on exactly one maximal run from a source to a sink. -/
lemma exists_runs {V : Type u} [Finite V] {Δ : ℕ} {A : V → V → Prop} (hac : Acyclic A) (hcl : InClass Δ A) :
    ∃ (ρ : Type u) (_ : Fintype ρ) (len : ρ → ℕ) (path : ρ → ℕ → V),
      (∀ r, 1 ≤ len r) ∧ (∀ r, ∀ k < len r, A (path r k) (path r (k + 1))) ∧
      (∀ r u, ¬ A u (path r 0)) ∧ (∀ r u, ¬ A (path r (len r)) u) ∧
      (∀ u v, A u v → ∃ r k, k < len r ∧ path r k = u ∧ path r (k + 1) = v) ∧
      (∀ r r' k k', k < len r → k' < len r' → path r k = path r' k' →
        path r (k + 1) = path r' (k' + 1) → r = r' ∧ k = k') := by
  classical
  have _ := Fintype.ofFinite V
  set ρ := {e : V × V // A e.1 e.2 ∧ ∀ u, ¬ A u e.1} with hρ
  have hex : ∀ r : ρ, ∃ n, ∃ p : ℕ → V, 1 ≤ n ∧ p 0 = r.1.1 ∧ p 1 = r.1.2 ∧
      (∀ k < n, A (p k) (p (k + 1))) ∧ ∀ u, ¬ A (p n) u := by
    intro r
    obtain ⟨n, p, h0, h1, h2⟩ := exists_walk_to_sink hac r.1.2
    refine ⟨n + 1, fun k => Nat.casesOn k r.1.1 p, by omega, rfl, h0, fun k hk => ?_, h2⟩
    cases k with
    | zero => change A r.1.1 (p 0); rw [h0]; exact r.2.1
    | succ k => exact h1 k (by omega)
  choose len path hlen h0 h1 harc hsink using hex
  have hsrc : ∀ r u, ¬ A u (path r 0) := fun r u => by rw [h0]; exact r.2.2 u
  refine ⟨ρ, inferInstance, len, path, hlen, harc, hsrc, hsink, ?_, ?_⟩
  · intro u
    induction u using (wf_of_acyclic hac).induction with
    | _ u ih =>
      intro v huv
      by_cases h : ∃ t, A t u
      · obtain ⟨t, ht⟩ := h
        obtain ⟨r, k, hk, _, e2⟩ := ih t ht u ht
        have hk1 : k + 1 < len r := by
          rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
          · exact h
          · exact absurd (show A (path r (len r)) v by rw [← h, e2]; exact huv) (hsink r v)
        refine ⟨r, k + 1, hk1, e2, ?_⟩
        have h3 := harc r (k + 1) hk1
        rw [e2] at h3
        exact unique_out hcl ht h3 huv
      · let r : ρ := ⟨(u, v), huv, fun t ht => h ⟨t, ht⟩⟩
        exact ⟨r, 0, hlen r, h0 r, h1 r⟩
  · intro r r' k
    induction k with
    | zero =>
      intro k' hk hk' e1 e2
      have hk0 : k' = 0 := by
        cases k' with
        | zero => rfl
        | succ j => exact absurd (e1 ▸ harc r' j (by omega)) (hsrc r _)
      subst hk0
      refine ⟨Subtype.ext (Prod.ext ?_ ?_), rfl⟩
      · rw [← h0 r, ← h0 r', e1]
      · rw [← h1 r, ← h1 r', e2]
    | succ k ih =>
      intro k' hk hk' e1 e2
      cases k' with
      | zero => exact absurd (e1 ▸ harc r k (by omega)) (hsrc r' _)
      | succ j =>
        have a1 := harc r k (by omega)
        have a2 := harc r' j (by omega)
        rw [← e1] at a2
        have e0 := unique_in hcl a1 a2 (harc r (k + 1) hk)
        obtain ⟨h1', h2'⟩ := ih j (by omega) (by omega) e0 e1
        exact ⟨h1', by omega⟩

/-- **The norm inequality.** If `y ≥ 0` satisfies `y_v ≤ x_v + a ∑_{u → v} y_u`, then `‖y‖ ≤ c ‖x‖`,
where `c` bounds `β_n` for the lengths `n` of all source-to-sink paths. -/
theorem sum_sq_le_of_subsolution [Fintype V] {Δ : ℕ} (hΔ : 1 ≤ Δ) {A : V → V → Prop}
    [DecidableRel A] (hac : Acyclic A) (hcl : InClass Δ A) (a c : ℝ) (ha : 0 ≤ a) (hc1 : 1 ≤ c)
    (hc : ∀ n p, 1 ≤ n → IsDiPath A n p → (∀ u, ¬ A u (p 0)) → (∀ u, ¬ A (p n) u) →
      beta Δ a n ≤ c)
    (x y : V → ℝ) (hy : ∀ v, 0 ≤ y v) (hsub : ∀ v, y v ≤ x v + a * ∑ u with A u v, y u) :
    ∑ v, y v ^ 2 ≤ c ^ 2 * ∑ v, x v ^ 2 := by
  classical
  obtain ⟨ρ, _, len, path, hlen, harc, hsrc, hsink, hcover, huniq⟩ := exists_runs hac hcl
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hβ : ∀ r, beta Δ a (len r) ≤ c := fun r =>
    hc (len r) (path r) (hlen r) (isDiPath_of_walk hac (harc r)) (hsrc r) (hsink r)
  -- the three kinds of vertices
  set src : Finset V := univ.filter (fun v => (∃ u, A v u) ∧ ∀ u, ¬ A u v) with hsrcdef
  set inn : Finset V := univ.filter (fun v => (∃ u, A v u) ∧ ∃ u, A u v) with hinndef
  set snk : Finset V := univ.filter (fun v => ∀ u, ¬ A v u) with hsnkdef
  have hpart : ∀ f : V → ℝ, ∑ v, f v = ∑ v ∈ src, f v + ∑ v ∈ inn, f v + ∑ v ∈ snk, f v := by
    intro f
    have h1 := sum_filter_add_sum_filter_not univ (fun v => ∃ u, A v u) f
    have h2 := sum_filter_add_sum_filter_not (univ.filter fun v => ∃ u, A v u)
      (fun v => ∃ u, A u v) f
    rw [filter_filter, filter_filter] at h2
    have e1 : src = univ.filter (fun v => (∃ u, A v u) ∧ ¬ ∃ u, A u v) := by
      rw [hsrcdef]; exact filter_congr (fun v _ => by rw [not_exists])
    have e2 : snk = univ.filter (fun v => ¬ ∃ u, A v u) := by
      rw [hsnkdef]; exact filter_congr (fun v _ => by rw [not_exists])
    rw [e1, e2, hinndef]
    linarith
  -- inner vertices are the inner positions of the runs
  have hinn : ∀ g : V → ℝ, ∑ r, ∑ k ∈ Ico 1 (len r), g (path r k) = ∑ v ∈ inn, g v := by
    intro g
    rw [sum_sigma']
    refine sum_nbij (fun z => path z.1 z.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r, k⟩ hz
      simp only [mem_sigma, mem_univ, true_and, mem_Ico] at hz
      simp only [hinndef, mem_filter, mem_univ, true_and]
      refine ⟨⟨_, harc r k hz.2⟩, path r (k - 1), ?_⟩
      have := harc r (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    · rintro ⟨r, k⟩ hz ⟨r', k'⟩ hz' e
      simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, coe_Ico,
        Set.mem_Ico] at hz hz'
      simp only at e
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', k' = j' + 1 := ⟨k' - 1, by omega⟩
      have a1 := harc r j (by omega)
      have a2 := harc r' j' (by omega)
      rw [← e] at a2
      have e0 := unique_in hcl a1 a2 (harc r (j + 1) hz.2)
      obtain ⟨h1, h2⟩ := huniq r r' j j' (by omega) (by omega) e0 e
      subst h1; subst h2; rfl
    · intro v hv
      simp only [hinndef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := hv
      obtain ⟨r, k, hk, _, e2⟩ := hcover u v hu
      have hk1 : k + 1 < len r := by
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
        · exact h
        · exact absurd (show A (path r (len r)) t by rw [← h, e2]; exact ht) (hsink r t)
      refine ⟨⟨r, k + 1⟩, ?_, e2⟩
      simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, coe_Ico,
        Set.mem_Ico]
      omega
  -- runs starting at a source
  have hfib0 : ∀ v ∈ src, (univ.filter fun r => path r 0 = v).card = outdeg A v := by
    intro v hv
    simp only [hsrcdef, mem_filter, mem_univ, true_and] at hv
    rw [outdeg_eq_card]
    refine card_nbij (fun r => path r 1) ?_ ?_ ?_
    · intro r hr
      rw [mem_coe, mem_filter] at hr ⊢
      have := harc r 0 (hlen r)
      rw [hr.2] at this
      exact ⟨mem_univ _, this⟩
    · intro r hr r' hr' e
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hr hr'
      exact (huniq r r' 0 0 (hlen r) (hlen r') (hr.trans hr'.symm) e).1
    · intro u hu
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
      obtain ⟨r, k, hk, e1, e2⟩ := hcover v u hu
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ j => exact absurd (e1 ▸ harc r j (by omega)) (hv.2 _)
      subst hk0
      refine ⟨r, ?_, e2⟩
      simpa using e1
  -- runs ending at a sink
  have hfib1 : ∀ v ∈ snk, (univ.filter fun r => path r (len r) = v).card = indeg A v := by
    intro v hv
    simp only [hsnkdef, mem_filter, mem_univ, true_and] at hv
    rw [indeg_eq_card]
    have hlast : ∀ r, A (path r (len r - 1)) (path r (len r)) := by
      intro r
      have h1 := hlen r
      have := harc r (len r - 1) (by omega)
      rwa [show len r - 1 + 1 = len r by omega] at this
    refine card_nbij (fun r => path r (len r - 1)) ?_ ?_ ?_
    · intro r hr
      rw [mem_coe, mem_filter] at hr ⊢
      have := hlast r
      rw [hr.2] at this
      exact ⟨mem_univ _, this⟩
    · intro r hr r' hr' e
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hr hr'
      have h1 := hlen r
      have h2 := hlen r'
      refine (huniq r r' (len r - 1) (len r' - 1) (by omega) (by omega) e ?_).1
      rw [show len r - 1 + 1 = len r by omega, show len r' - 1 + 1 = len r' by omega, hr, hr']
    · intro u hu
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
      obtain ⟨r, k, hk, e1, e2⟩ := hcover u v hu
      have hk1 : k + 1 = len r := by
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
        · exact absurd (e2 ▸ harc r (k + 1) h) (hv _)
        · exact h
      refine ⟨r, ?_, ?_⟩
      · simpa [← hk1] using e2
      · simp only [← hk1, Nat.add_sub_cancel, e1]
  have hsum0 : ∀ g : V → ℝ, ∑ r, g (path r 0) = ∑ v ∈ src, (outdeg A v : ℝ) * g v := by
    intro g
    have hm : ∀ r ∈ (univ : Finset ρ), path r 0 ∈ src := by
      intro r _
      simp only [hsrcdef, mem_filter, mem_univ, true_and]
      exact ⟨⟨_, harc r 0 (hlen r)⟩, hsrc r⟩
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl (fun v hv => ?_)
    rw [sum_congr rfl (g := fun _ => g v) (fun r hr => by rw [(mem_filter.1 hr).2]),
      sum_const, nsmul_eq_mul, hfib0 v hv]
  have hm1 : ∀ r ∈ (univ : Finset ρ), path r (len r) ∈ snk := by
    intro r _
    simp only [hsnkdef, mem_filter, mem_univ, true_and]
    exact hsink r
  have hsum1 : ∀ g : V → ℝ, ∑ r, g (path r (len r)) = ∑ v ∈ snk, (indeg A v : ℝ) * g v := by
    intro g
    rw [← sum_fiberwise_of_maps_to hm1]
    refine sum_congr rfl (fun v hv => ?_)
    rw [sum_congr rfl (g := fun _ => g v) (fun r hr => by rw [(mem_filter.1 hr).2]),
      sum_const, nsmul_eq_mul, hfib1 v hv]
  -- degrees at sources and sinks
  have hdout : ∀ v ∈ src, (outdeg A v : ℝ) ≤ Δ := by
    intro v _
    have : outdeg A v ≤ Δ := by
      rcases hcl v with h | h | h
      · exact h.2.trans hΔ
      · exact h.2
      · rw [h.1]; exact Nat.zero_le _
    exact_mod_cast this
  have hdin : ∀ v ∈ snk, (indeg A v : ℝ) ≤ Δ := by
    intro v _
    have : indeg A v ≤ Δ := by
      rcases hcl v with h | h | h
      · exact h.1.trans hΔ
      · rw [h.1]; exact Nat.zero_le _
      · exact h.2
    exact_mod_cast this
  -- the run vectors
  set z : ρ → ℕ → ℝ := fun r k => runT Δ a (len r) (fun j => x (path r j)) k with hz
  have hpred : ∀ r k, k < len r → ∀ u, A u (path r (k + 1)) → k + 1 < len r →
      u = path r k := by
    intro r k hk u hu hk1
    exact unique_in hcl hu (harc r k hk) (harc r (k + 1) hk1)
  have hrun : ∀ r k, k < len r → y (path r k) ≤ z r k := by
    intro r k
    induction k with
    | zero =>
      intro _
      have h := hsub (path r 0)
      rw [filter_false_of_mem (fun u _ => hsrc r u), sum_empty, mul_zero, add_zero] at h
      simpa only [hz, runT_zero] using h
    | succ k ih =>
      intro hk
      have h := hsub (path r (k + 1))
      have e : (univ.filter fun u => A u (path r (k + 1))) = {path r k} := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hu => hpred r k (by omega) u hu hk, fun hu => hu ▸ harc r k (by omega)⟩
      rw [e, sum_singleton] at h
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) ha
      have h3 : z r (k + 1) = x (path r (k + 1)) + a * z r k := by
        simp only [hz]
        rw [runT_succ Δ a _ (by omega : k < len r), ite_eq_right (by omega), one_mul]
      linarith
  have hinner : ∑ v ∈ inn, y v ^ 2 ≤ ∑ r, ∑ k ∈ Ico 1 (len r), z r k ^ 2 := by
    rw [← hinn (fun v => y v ^ 2)]
    refine sum_le_sum (fun r _ => sum_le_sum (fun k hk => ?_))
    rw [mem_Ico] at hk
    exact pow_le_pow_left₀ (hy _) (hrun r k hk.2) 2
  have hsource : ∑ v ∈ src, y v ^ 2 ≤ (Δ : ℝ)⁻¹ * ∑ r, z r 0 ^ 2
      + ∑ v ∈ src, (1 - (outdeg A v : ℝ) / Δ) * x v ^ 2 := by
    have e : ∑ r, z r 0 ^ 2 = ∑ v ∈ src, (outdeg A v : ℝ) * x v ^ 2 := by
      rw [← hsum0 (fun v => x v ^ 2)]
      simp only [hz, runT_zero]
    rw [e, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun v hv => ?_)
    have h := hsub v
    have hv' := hv
    simp only [hsrcdef, mem_filter, mem_univ, true_and] at hv'
    rw [filter_false_of_mem (fun u _ => hv'.2 u), sum_empty, mul_zero, add_zero] at h
    calc y v ^ 2 ≤ x v ^ 2 := pow_le_pow_left₀ (hy _) h 2
      _ = _ := by field_simp; ring
  have hsinks : ∑ v ∈ snk, y v ^ 2 ≤ (Δ : ℝ)⁻¹ * ∑ r, z r (len r) ^ 2
      + ∑ v ∈ snk, (1 - (indeg A v : ℝ) / Δ) * x v ^ 2 := by
    rw [← sum_fiberwise_of_maps_to hm1, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun v hv => ?_)
    set R := univ.filter (fun r => path r (len r) = v) with hR
    set α : ρ → ℝ := fun r => ∑ j ∈ range (len r), a ^ (len r - j) * x (path r j) with hα
    have hzα : ∀ r ∈ R, z r (len r) = x v + Δ * α r := by
      intro r hr
      rw [hR, mem_filter] at hr
      simp only [hz, runT, ite_eq_left, hr.2, hα]
    have hRΔ : (R.card : ℝ) ≤ Δ := by rw [hfib1 v hv]; exact hdin v hv
    have hle : y v ≤ x v + ∑ r ∈ R, α r := by
      have h := hsub v
      have hv' := hv
      simp only [hsnkdef, mem_filter, mem_univ, true_and] at hv'
      have e : ∑ u with A u v, y u = ∑ r ∈ R, y (path r (len r - 1)) := by
        symm
        refine sum_nbij (fun r => path r (len r - 1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr
          rw [hR, mem_filter] at hr
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          have h1 := hlen r
          have := harc r (len r - 1) (by omega)
          rwa [show len r - 1 + 1 = len r by omega, hr.2] at this
        · intro r hr r' hr' e
          rw [hR, mem_coe, mem_filter] at hr hr'
          have h1 := hlen r
          have h2 := hlen r'
          refine (huniq r r' (len r - 1) (len r' - 1) (by omega) (by omega) e ?_).1
          rw [show len r - 1 + 1 = len r by omega, show len r' - 1 + 1 = len r' by omega,
            hr.2, hr'.2]
        · intro u hu
          rw [mem_coe, mem_filter] at hu
          obtain ⟨r, k, hk, e1, e2⟩ := hcover u v hu.2
          have hk1 : k + 1 = len r := by
            rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
            · exact absurd (e2 ▸ harc r (k + 1) h) (hv' _)
            · exact h
          refine ⟨r, ?_, ?_⟩
          · rw [hR, mem_coe, mem_filter]
            exact ⟨mem_univ _, by rw [← hk1, e2]⟩
          · simp only [← hk1, Nat.add_sub_cancel, e1]
      rw [e, mul_sum] at h
      refine h.trans (add_le_add le_rfl (sum_le_sum (fun r _ => ?_)))
      have h1 := hlen r
      have h2 := mul_le_mul_of_nonneg_left (hrun r (len r - 1) (by omega)) ha
      refine h2.trans (le_of_eq ?_)
      simp only [hz, hα]
      rw [runT_of_lt Δ a _ (by omega : len r - 1 < len r), mul_sum,
        show len r - 1 + 1 = len r by omega]
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      rw [show len r - j = (len r - 1 - j) + 1 by omega, pow_succ']
      ring
    have hcs : (∑ r ∈ R, α r) ^ 2 ≤ Δ * ∑ r ∈ R, α r ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_right hRΔ (sum_nonneg (fun _ _ => sq_nonneg _)))
    have e : (∑ r ∈ R, (Δ : ℝ)⁻¹ * z r (len r) ^ 2) + (1 - (indeg A v : ℝ) / Δ) * x v ^ 2
        = x v ^ 2 + 2 * x v * (∑ r ∈ R, α r) + Δ * ∑ r ∈ R, α r ^ 2 := by
      have e1 : ∑ r ∈ R, (Δ : ℝ)⁻¹ * z r (len r) ^ 2
          = ∑ r ∈ R, ((Δ : ℝ)⁻¹ * x v ^ 2 + 2 * x v * α r + Δ * α r ^ 2) := by
        refine sum_congr rfl (fun r hr => ?_)
        rw [hzα r hr]; field_simp; ring
      rw [e1, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hfib1 v hv,
        ← mul_sum, ← mul_sum]
      ring
    rw [mul_sum, e]
    calc y v ^ 2 ≤ (x v + ∑ r ∈ R, α r) ^ 2 := pow_le_pow_left₀ (hy _) hle 2
      _ ≤ _ := by nlinarith
  -- the identity for `‖x‖²`
  have hx : ∑ v, x v ^ 2 = ∑ r, wsum Δ (len r) (fun k => x (path r k) ^ 2)
      + ∑ v ∈ src, (1 - (outdeg A v : ℝ) / Δ) * x v ^ 2
      + ∑ v ∈ snk, (1 - (indeg A v : ℝ) / Δ) * x v ^ 2 := by
    have e : ∑ r, wsum Δ (len r) (fun k => x (path r k) ^ 2)
        = (Δ : ℝ)⁻¹ * ∑ v ∈ src, (outdeg A v : ℝ) * x v ^ 2 + ∑ v ∈ inn, x v ^ 2
          + (Δ : ℝ)⁻¹ * ∑ v ∈ snk, (indeg A v : ℝ) * x v ^ 2 := by
      rw [← hsum0 (fun v => x v ^ 2), ← hsum1 (fun v => x v ^ 2), ← hinn (fun v => x v ^ 2),
        mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun r _ => wsum_split Δ (hlen r) _)
    have e1 : ∀ (s : Finset V) (d : V → ℝ), (Δ : ℝ)⁻¹ * ∑ v ∈ s, d v * x v ^ 2
        + ∑ v ∈ s, (1 - d v / Δ) * x v ^ 2 = ∑ v ∈ s, x v ^ 2 := by
      intro s d
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun v _ => by ring)
    rw [hpart (fun v => x v ^ 2), e, ← e1 src (fun v => (outdeg A v : ℝ)),
      ← e1 snk (fun v => (indeg A v : ℝ))]
    ring
  have hysum : ∑ v, y v ^ 2 ≤ ∑ r, wsum Δ (len r) (fun k => z r k ^ 2)
      + ∑ v ∈ src, (1 - (outdeg A v : ℝ) / Δ) * x v ^ 2
      + ∑ v ∈ snk, (1 - (indeg A v : ℝ) / Δ) * x v ^ 2 := by
    have e : ∑ r, wsum Δ (len r) (fun k => z r k ^ 2)
        = (Δ : ℝ)⁻¹ * ∑ r, z r 0 ^ 2 + ∑ r, ∑ k ∈ Ico 1 (len r), z r k ^ 2
          + (Δ : ℝ)⁻¹ * ∑ r, z r (len r) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun r _ => wsum_split Δ (hlen r) _)
    rw [hpart (fun v => y v ^ 2), e]
    linarith
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
  have hnn : ∀ (s : Finset V) (d : V → ℝ), (∀ v ∈ s, d v ≤ Δ) →
      ∑ v ∈ s, (1 - d v / Δ) * x v ^ 2 ≤ c ^ 2 * ∑ v ∈ s, (1 - d v / Δ) * x v ^ 2 := by
    intro s d hd
    refine le_mul_of_one_le_left (sum_nonneg (fun v hv => mul_nonneg ?_ (sq_nonneg _))) hc2
    rw [sub_nonneg, div_le_one hΔ0]
    exact hd v hv
  have hmain : ∑ r, wsum Δ (len r) (fun k => z r k ^ 2)
      ≤ c ^ 2 * ∑ r, wsum Δ (len r) (fun k => x (path r k) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum (fun r _ => ?_)
    refine (wsum_runT_le hΔ a (len r) (fun j => x (path r j))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hβ r) 2)
      (wsum_nonneg _ _ (fun _ => sq_nonneg _))
  have h1 := hnn src _ hdout
  have h2 := hnn snk _ hdin
  rw [hx, mul_add, mul_add]
  linarith

/-! ## (A) The bound -/

/-- `W` is supported on the arcs and `|W_e| ≤ w`; the entry `W i j` belongs to the arc `j → i` -/
def Supported (A : V → V → Prop) (w : ℝ) (W : Matrix V V ℂ) : Prop :=
  (∀ i j, A j i → ‖W i j‖ ≤ w) ∧ (∀ i j, ¬ A j i → W i j = 0)

variable [Fintype V] [DecidableEq V]

/-- the entrywise form of `(diag z - W) y = b` -/
lemma abs_subsolution {A : V → V → Prop} [DecidableRel A] {w d : ℝ} (hd : 0 < d)
    {W : Matrix V V ℂ} (hW : Supported A w W) {z : V → ℂ} (hz : ∀ i, d ≤ ‖z i‖) {y b : V → ℂ}
    (h : (diagonal z - W) *ᵥ y = b) (v : V) :
    ‖y v‖ ≤ ‖b v‖ / d + w / d * ∑ u with A u v, ‖y u‖ := by
  have hrow : z v * y v = b v + ∑ u with A u v, W v u * y u := by
    have h1 := congrFun h v
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal] at h1
    have e : (W *ᵥ y) v = ∑ u with A u v, W v u * y u := by
      rw [mulVec, dotProduct, sum_filter_of_ne]
      intro u _ hu
      by_contra hA
      exact hu (by rw [hW.2 v u hA, zero_mul])
    rw [e] at h1
    rw [← h1]; ring
  have h2 : d * ‖y v‖ ≤ ‖b v‖ + w * ∑ u with A u v, ‖y u‖ := by
    calc d * ‖y v‖ ≤ ‖z v‖ * ‖y v‖ := mul_le_mul_of_nonneg_right (hz v) (norm_nonneg _)
      _ = ‖b v + ∑ u with A u v, W v u * y u‖ := by rw [← norm_mul, hrow]
      _ ≤ ‖b v‖ + ∑ u with A u v, ‖W v u * y u‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ _ := by
          rw [mul_sum]
          refine add_le_add le_rfl (sum_le_sum (fun u hu => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hW.1 v u (mem_filter.1 hu).2) (norm_nonneg _)
  have h3 : ‖b v‖ / d + w / d * ∑ u with A u v, ‖y u‖
      = (‖b v‖ + w * ∑ u with A u v, ‖y u‖) / d := by ring
  rw [h3, le_div_iff₀ hd, mul_comm]
  exact h2

/-- if `M y = b` forces `‖y‖ ≤ c ‖b‖`, then `M` is invertible and `‖M⁻¹‖ ≤ c` -/
lemma inv_bound_of_apriori (M : Matrix V V ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y b : V → ℂ, M *ᵥ y = b → ∑ v, ‖y v‖ ^ 2 ≤ c ^ 2 * ∑ v, ‖b v‖ ^ 2) :
    IsUnit M ∧ ‖M⁻¹‖ ≤ c := by
  have hinj : Function.Injective M.mulVec := by
    intro y y' e
    have h1 := h (y - y') 0 (by rw [mulVec_sub, e, sub_self])
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, mul_zero] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg ‖(y - y') v‖)).1
      (le_antisymm h1 (sum_nonneg (fun _ _ => sq_nonneg _)))
    funext v
    have := h2 v (mem_univ _)
    simpa [sub_eq_zero] using this
  have hu : IsUnit M := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hu, norm_le_of_sum_normSq _ c hc (fun b => h _ _ ?_)⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).1 hu), one_mulVec]

/-- (A) with any constant that bounds `β_n` over the lengths of all source-to-sink paths -/
theorem gain_bound_of_runs {Δ : ℕ} (hΔ : 1 ≤ Δ) {A : V → V → Prop} (hac : Acyclic A)
    (hcl : InClass Δ A) {d w c : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (hc1 : 1 ≤ c)
    (hc : ∀ n p, 1 ≤ n → IsDiPath A n p → (∀ u, ¬ A u (p 0)) → (∀ u, ¬ A (p n) u) →
      beta Δ (w / d) n ≤ c)
    {W : Matrix V V ℂ} (hW : Supported A w W) {z : V → ℂ} (hz : ∀ i, d ≤ ‖z i‖) :
    IsUnit (diagonal z - W) ∧ ‖(diagonal z - W)⁻¹‖ ≤ c / d := by
  classical
  refine inv_bound_of_apriori _ _ (div_nonneg (zero_le_one.trans hc1) hd.le) (fun y b h => ?_)
  have h1 := sum_sq_le_of_subsolution hΔ hac hcl (w / d) c (div_nonneg hw hd.le) hc1 hc
    (fun v => ‖b v‖ / d) (fun v => ‖y v‖) (fun _ => norm_nonneg _)
    (fun v => abs_subsolution hd hW hz h v)
  refine h1.trans (le_of_eq ?_)
  rw [mul_sum, mul_sum]
  exact sum_congr rfl (fun v _ => by ring)

/-- **(A)** For a digraph without directed cycles, in the class with parameter `Δ`, whose directed paths
have at most `L ≥ 1` arcs: for every `W` supported on the arcs with `|W_e| ≤ w`, and every complex
diagonal `z` with `|z_i| ≥ d > 0`, `diag z - W` is invertible and
`‖(diag z - W)⁻¹‖ ≤ (1/d) max_{1 ≤ l ≤ L} β_{l,Δ}(w/d)`. -/
theorem gain_bound {Δ L : ℕ} (hΔ : 1 ≤ Δ) (hL : 1 ≤ L) {A : V → V → Prop} (hac : Acyclic A)
    (hcl : InClass Δ A) (hpaths : PathsAtMost A L) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    {W : Matrix V V ℂ} (hW : Supported A w W) {z : V → ℂ} (hz : ∀ i, d ≤ ‖z i‖) :
    IsUnit (diagonal z - W) ∧ ‖(diagonal z - W)⁻¹‖ ≤ betaMax Δ (w / d) L / d := by
  have hg := isGreatest_betaMax Δ (w / d) L hL
  refine gain_bound_of_runs hΔ hac hcl hd hw ?_ (fun n p hn hp _ _ => ?_) hW hz
  · exact (one_le_beta Δ (w / d) 1).trans (hg.2 ⟨1, ⟨le_rfl, hL⟩, rfl⟩)
  · exact hg.2 ⟨n, ⟨hn, hpaths n p hp⟩, rfl⟩

/-- **(A)** in the form `‖(iωI + D - W)⁻¹‖`, `D = diag(d_i)`, `d_i ≥ d`. -/
theorem resolvent_bound {Δ L : ℕ} (hΔ : 1 ≤ Δ) (hL : 1 ≤ L) {A : V → V → Prop} (hac : Acyclic A)
    (hcl : InClass Δ A) (hpaths : PathsAtMost A L) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    {W : Matrix V V ℂ} (hW : Supported A w W) (D : V → ℝ) (hD : ∀ i, d ≤ D i) (ω : ℝ) :
    IsUnit (diagonal (fun i => Complex.I * ω + D i) - W) ∧
      ‖(diagonal (fun i => Complex.I * ω + D i) - W)⁻¹‖ ≤ betaMax Δ (w / d) L / d := by
  refine gain_bound hΔ hL hac hcl hpaths hd hw hW (fun i => ?_)
  refine (hD i).trans ((le_abs_self _).trans ?_)
  have := Complex.abs_re_le_norm (Complex.I * ω + D i)
  simpa using this

/-- digraphs in which every vertex lies on at most two arcs (orientations of paths and cycles) are in
the class with `Δ = 2` -/
lemma inClass_two_of_degree_le_two {V : Type*} (A : V → V → Prop)
    (h : ∀ v, indeg A v + outdeg A v ≤ 2) : InClass 2 A := by
  intro v
  have := h v
  omega

/-! ## (B) Sharpness -/

/-- the matrix with entry `w` at `(i, j)` for every arc `j → i`, and `0` elsewhere -/
noncomputable def weights (A : V → V → Prop) (w : ℝ) : Matrix V V ℂ :=
  open Classical in Matrix.of fun i j => if A j i then (w : ℂ) else 0

omit [Fintype V] [DecidableEq V] in
lemma supported_weights (A : V → V → Prop) {w : ℝ} (hw : 0 ≤ w) : Supported A w (weights A w) := by
  classical
  constructor
  · intro i j h
    simp [weights, h, abs_of_nonneg hw]
  · intro i j h
    simp [weights, h]

omit [DecidableEq V] in
lemma weights_mulVec (A : V → V → Prop) [DecidableRel A] (w : ℝ) (y : V → ℂ) (v : V) :
    (weights A w *ᵥ y) v = w * ∑ u with A u v, y u := by
  rw [mulVec, dotProduct, mul_sum, sum_filter]
  refine sum_congr rfl (fun u _ => ?_)
  simp only [weights, of_apply, ite_mul, zero_mul]

/-- a real solution of `y = x + (w/d) N y` gives a lower bound for the norm of the resolvent -/
lemma sum_sq_le_of_solution {A : V → V → Prop} [DecidableRel A] {d w : ℝ} (hd : 0 < d)
    (hu : IsUnit (diagonal (fun _ => (d : ℂ)) - weights A w)) (x y : V → ℝ)
    (h : ∀ v, y v = x v + w / d * ∑ u with A u v, y u) :
    ∑ v, y v ^ 2
      ≤ (d * ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖) ^ 2 * ∑ v, x v ^ 2 := by
  set M := diagonal (fun _ => (d : ℂ)) - weights A w with hM
  have hMy : M *ᵥ (fun v => (y v : ℂ)) = fun v => ((d * x v : ℝ) : ℂ) := by
    funext v
    have e : d * y v - w * ∑ u with A u v, y u = d * x v := by
      conv_lhs => rw [h v]
      rw [← h v]
      have := h v
      field_simp at this ⊢
      linarith
    rw [hM, sub_mulVec, Pi.sub_apply, mulVec_diagonal, weights_mulVec, ← e]
    push_cast
    ring
  have hy : (fun v => (y v : ℂ)) = M⁻¹ *ᵥ fun v => ((d * x v : ℝ) : ℂ) := by
    rw [← hMy, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 hu), one_mulVec]
  have h1 := sum_normSq_mulVec_le M⁻¹ (fun v => ((d * x v : ℝ) : ℂ))
  rw [← hy] at h1
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_pow, mul_comm (d ^ 2), mul_assoc, mul_sum univ (fun i => x i ^ 2)]
  congr 1
  exact sum_congr rfl (fun v _ => by ring)

omit [DecidableEq V] in
/-- a levelled digraph: every arc raises the level by one, vertices of level `1 … l-1` have indegree `1`
and vertices of level `l` have indegree `Δ`. Then `x = u ∘ level` is mapped to `(T_l u) ∘ level`. -/
lemma levelled_solution {A : V → V → Prop} [DecidableRel A] {Δ l : ℕ} (a : ℝ) (level : V → ℕ)
    (hlv : ∀ v, level v ≤ l) (hstep : ∀ u v, A u v → level v = level u + 1)
    (hdeg : ∀ v, level v ≠ 0 → indeg A v = if level v = l then Δ else 1) (u : ℕ → ℝ) (v : V) :
    runT Δ a l u (level v)
      = u (level v) + a * ∑ t with A t v, runT Δ a l u (level t) := by
  rcases h : level v with _ | k
  · have : (univ.filter fun t => A t v) = ∅ := by
      refine filter_false_of_mem (fun t _ ht => ?_)
      have := hstep t v ht
      omega
    rw [this, sum_empty, mul_zero, add_zero, runT_zero]
  · have hk : k < l := by have := hlv v; omega
    have e : ∑ t with A t v, runT Δ a l u (level t)
        = ∑ t with A t v, runT Δ a l u k := by
      refine sum_congr rfl (fun t ht => ?_)
      have := hstep t v (mem_filter.1 ht).2
      rw [show level t = k by omega]
    rw [e, sum_const, ← indeg_eq_card, hdeg v (by omega), h, nsmul_eq_mul,
      runT_succ Δ a u hk]
    split_ifs
    · ring
    · push_cast; ring

lemma acyclic_of_level {V : Type*} {A : V → V → Prop} (level : V → ℕ)
    (hstep : ∀ u v, A u v → level v = level u + 1) : Acyclic A := by
  intro v h
  have key : ∀ a b, Relation.TransGen A a b → level a < level b := by
    intro a b hab
    induction hab with
    | single h => rw [hstep _ _ h]; omega
    | tail _ h ih => rw [hstep _ _ h]; omega
  exact lt_irrefl _ (key v v h)

lemma level_path {V : Type*} {A : V → V → Prop} (level : V → ℕ)
    (hstep : ∀ u v, A u v → level v = level u + 1) {n : ℕ} {p : ℕ → V}
    (hp : ∀ k < n, A (p k) (p (k + 1))) : ∀ k ≤ n, level (p k) = level (p 0) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [hstep _ _ (hp k (by omega)), ih (by omega)]
    omega

lemma pathsAtMost_of_level {V : Type*} {A : V → V → Prop} {l : ℕ} (level : V → ℕ)
    (hlv : ∀ v, level v ≤ l) (hstep : ∀ u v, A u v → level v = level u + 1) :
    PathsAtMost A l := by
  intro n p hp
  have := level_path level hstep hp.1 n le_rfl
  have := hlv (p n)
  omega

end Graph

/-! ### `K_{Δ,Δ}` with every arc subdivided into a chain of `l` arcs -/

/-- vertices: `Δ` sources, `Δ` sinks, and `l - 1` inner vertices for each pair -/
abbrev KVert (Δ l : ℕ) := (Fin Δ ⊕ Fin Δ) ⊕ (Fin Δ × Fin Δ × Fin (l - 1))

/-- the `k`-th vertex (`k = 0 … l`) of the chain from source `i` to sink `j` -/
def node (Δ l : ℕ) (i j : Fin Δ) (k : ℕ) : KVert Δ l :=
  if h0 : k = 0 then .inl (.inl i)
  else if h : k < l then .inr (i, j, ⟨k - 1, by omega⟩)
  else .inl (.inr j)

/-- the arcs of the subdivided `K_{Δ,Δ}`: consecutive vertices of each chain -/
def kArc (Δ l : ℕ) (u v : KVert Δ l) : Prop :=
  ∃ i j k, k < l ∧ u = node Δ l i j k ∧ v = node Δ l i j (k + 1)

def kLevel (Δ l : ℕ) : KVert Δ l → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => l
  | .inr (_, _, k) => k.val + 1

lemma kLevel_node {Δ l : ℕ} (i j : Fin Δ) {k : ℕ} (hk : k ≤ l) :
    kLevel Δ l (node Δ l i j k) = k := by
  unfold node
  split_ifs with h0 h1
  · simp [kLevel, h0]
  · simp only [kLevel]; omega
  · simp only [kLevel]; omega

lemma kLevel_le (Δ l : ℕ) (v : KVert Δ l) : kLevel Δ l v ≤ l := by
  rcases v with (i | j) | ⟨i, j, k⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · have := k.isLt; simp only [kLevel]; omega

lemma kArc_step (Δ l : ℕ) (u v : KVert Δ l) (h : kArc Δ l u v) :
    kLevel Δ l v = kLevel Δ l u + 1 := by
  obtain ⟨i, j, k, hk, rfl, rfl⟩ := h
  rw [kLevel_node i j (by omega), kLevel_node i j (by omega)]

lemma node_mid {Δ l : ℕ} (i j : Fin Δ) {k : ℕ} (h0 : k ≠ 0) (h1 : k < l) :
    node Δ l i j k = .inr (i, j, ⟨k - 1, by omega⟩) := by
  rw [node, dite_eq_right h0, dite_eq_left h1]

lemma node_end {Δ l : ℕ} (hl : 1 ≤ l) (i j : Fin Δ) : node Δ l i j l = .inl (.inr j) := by
  rw [node, dite_eq_right (by omega), dite_eq_right (lt_irrefl _)]

lemma kArc_indeg {Δ l : ℕ} (hΔ : 1 ≤ Δ) (hl : 1 ≤ l) (v : KVert Δ l) (hv : kLevel Δ l v ≠ 0) :
    indeg (kArc Δ l) v = if kLevel Δ l v = l then Δ else 1 := by
  classical
  have : NeZero Δ := ⟨by omega⟩
  rcases v with (i | j) | ⟨i, j, k⟩
  · exact absurd rfl hv
  · rw [ite_eq_left (show kLevel Δ l (.inl (.inr j)) = l from rfl), indeg]
    have e : {u | kArc Δ l u (.inl (.inr j))}
        = Set.range (fun i : Fin Δ => node Δ l i j (l - 1)) := by
      ext u
      constructor
      · rintro ⟨i', j', k, hk, rfl, hv'⟩
        have h1 := congrArg (kLevel Δ l) hv'
        rw [kLevel_node i' j' (by omega)] at h1
        have hkl : k + 1 = l := h1.symm
        rw [hkl, node_end hl] at hv'
        cases hv'
        exact ⟨i', by simp only; rw [show l - 1 = k by omega]⟩
      · rintro ⟨i', rfl⟩
        refine ⟨i', j, l - 1, by omega, rfl, ?_⟩
        rw [show l - 1 + 1 = l by omega, node_end hl]
    have inj : Function.Injective (fun i : Fin Δ => node Δ l i j (l - 1)) := by
      intro i1 i2 h
      simp only at h
      by_cases h0 : l - 1 = 0
      · simpa [node, h0] using h
      · rw [node_mid i1 j h0 (by omega), node_mid i2 j h0 (by omega)] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        exact h.1
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hk := k.isLt
    have hlv : kLevel Δ l (.inr (i, j, k)) = k.val + 1 := rfl
    rw [hlv, ite_eq_right (by omega), indeg]
    have hmid : node Δ l i j (k.val + 1) = .inr (i, j, k) := by
      rw [node_mid i j (by omega) (by omega)]
      congr 3
    have e : {u | kArc Δ l u (.inr (i, j, k))} = {node Δ l i j k.val} := by
      ext u
      constructor
      · rintro ⟨i', j', k', hk', rfl, hv'⟩
        have h1 := congrArg (kLevel Δ l) hv'
        rw [kLevel_node i' j' (by omega), hlv] at h1
        have hkk : k' = k.val := by omega
        subst hkk
        rw [node_mid i' j' (by omega) (by omega)] at hv'
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl, rfl, _⟩ := hv'
        exact rfl
      · rintro rfl
        exact ⟨i, j, k.val, by omega, rfl, hmid.symm⟩
    rw [e, Set.ncard_singleton]

lemma kArc_inClass {Δ l : ℕ} (hΔ : 1 ≤ Δ) (hl : 1 ≤ l) : InClass Δ (kArc Δ l) := by
  classical
  intro v
  have hzero : kLevel Δ l v = 0 → indeg (kArc Δ l) v = 0 := by
    intro h
    rw [indeg]
    convert Set.ncard_empty (KVert Δ l)
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    have := kArc_step Δ l u v hu
    omega
  have htop : kLevel Δ l v = l → outdeg (kArc Δ l) v = 0 := by
    intro h
    rw [outdeg]
    convert Set.ncard_empty (KVert Δ l)
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    have := kArc_step Δ l v u hu
    have := kLevel_le Δ l u
    omega
  by_cases h0 : kLevel Δ l v = 0
  · refine Or.inr (Or.inl ⟨hzero h0, ?_⟩)
    have hsrc : ∃ i, v = .inl (.inl i) := by
      rcases v with (i | j) | ⟨i, j, k⟩
      · exact ⟨i, rfl⟩
      · simp only [kLevel] at h0; omega
      · simp [kLevel] at h0
    obtain ⟨i, rfl⟩ := hsrc
    have sub : {u | kArc Δ l (.inl (.inl i)) u} ⊆ Set.range (fun j : Fin Δ => node Δ l i j 1) := by
      rintro u ⟨i', j', k, hk, hs, rfl⟩
      have h1 := congrArg (kLevel Δ l) hs
      rw [kLevel_node i' j' (by omega)] at h1
      have hk0 : k = 0 := h1.symm
      subst hk0
      simp only [node, dite_eq_left] at hs
      cases hs
      exact ⟨j', rfl⟩
    refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  by_cases h1 : kLevel Δ l v = l
  · refine Or.inr (Or.inr ⟨htop h1, ?_⟩)
    rw [kArc_indeg hΔ hl v h0, ite_eq_left h1]
  · refine Or.inl ⟨by rw [kArc_indeg hΔ hl v h0, ite_eq_right h1], ?_⟩
    rcases v with (i | j) | ⟨i, j, k⟩
    · exact absurd rfl h0
    · exact absurd rfl h1
    · have sub : {u | kArc Δ l (.inr (i, j, k)) u} ⊆ {node Δ l i j (k.val + 2)} := by
        rintro u ⟨i', j', k', hk', hs, rfl⟩
        have h2 := congrArg (kLevel Δ l) hs
        rw [kLevel_node i' j' (by omega)] at h2
        have hkk : k' = k.val + 1 := h2.symm
        subst hkk
        rw [node_mid i' j' (by omega) (by simp only [kLevel] at h1; omega)] at hs
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, _⟩ := hs
        exact rfl
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)

lemma sum_kLevel {Δ l : ℕ} (hΔ : 1 ≤ Δ) (hl : 1 ≤ l) (f : ℕ → ℝ) :
    ∑ v : KVert Δ l, f (kLevel Δ l v) = (Δ : ℝ) ^ 2 * wsum Δ l f := by
  have h1 : ∑ k : Fin (l - 1), f (k.val + 1) = ∑ k ∈ Ico 1 l, f k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), sum_Ico_eq_sum_range]
    simp only [add_comm]
  have hΔ0 : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, wsum_split Δ hl]
  simp only [kLevel, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, h1,
    nsmul_eq_mul]
  field_simp
  ring

/-- **(B)** For the subdivided `K_{Δ,Δ}` with all weights `w`, all damping `d` and `ω = 0`, the norm of
the resolvent is exactly `β_{l,Δ}(w/d)/d`. -/
theorem sharpness_complete_bipartite {Δ l : ℕ} (hΔ : 1 ≤ Δ) (hl : 1 ≤ l) {d w : ℝ} (hd : 0 < d)
    (hw : 0 ≤ w) :
    IsUnit (diagonal (fun _ => (d : ℂ)) - weights (kArc Δ l) w) ∧
      ‖(diagonal (fun _ => (d : ℂ)) - weights (kArc Δ l) w)⁻¹‖ = beta Δ (w / d) l / d := by
  classical
  have hstep := kArc_step Δ l
  have hac : Acyclic (kArc Δ l) := acyclic_of_level _ hstep
  have hupper := gain_bound_of_runs hΔ hac (kArc_inClass hΔ hl) hd hw (one_le_beta Δ (w / d) l)
    (fun n p _ hp h0 hn => by
      have h1 := level_path _ hstep hp.1 n le_rfl
      have hstart : kLevel Δ l (p 0) = 0 := by
        rcases h : p 0 with (i | j) | ⟨i, j, k⟩
        · rfl
        · have : NeZero Δ := ⟨by omega⟩
          refine absurd ?_ (h0 (node Δ l 0 j (l - 1)))
          rw [h]
          exact ⟨0, j, l - 1, by omega, rfl, by rw [show l - 1 + 1 = l by omega, node_end hl]⟩
        · have hk := k.isLt
          refine absurd ?_ (h0 (node Δ l i j k.val))
          rw [h]
          refine ⟨i, j, k.val, by omega, rfl, ?_⟩
          rw [node_mid i j (by omega) (by omega)]
          congr 3
      have hend : kLevel Δ l (p n) = l := by
        rcases h : p n with (i | j) | ⟨i, j, k⟩
        · have : NeZero Δ := ⟨by omega⟩
          refine absurd ?_ (hn (node Δ l i 0 1))
          rw [h]
          exact ⟨i, 0, 0, by omega, by simp [node], rfl⟩
        · rfl
        · have hk := k.isLt
          refine absurd ?_ (hn (node Δ l i j (k.val + 2)))
          rw [h]
          refine ⟨i, j, k.val + 1, by omega, ?_, rfl⟩
          rw [node_mid i j (by omega) (by omega)]
          congr 3
      have : n = l := by omega
      rw [this])
    (supported_weights _ hw) (z := fun _ => (d : ℂ)) (fun _ => by simp [abs_of_pos hd])
  refine ⟨hupper.1, le_antisymm hupper.2 ?_⟩
  rw [div_le_iff₀ hd, mul_comm]
  refine beta_le_of_wsum hΔ _ _ _ (mul_nonneg hd.le (norm_nonneg _)) (fun u => ?_)
  have h := sum_sq_le_of_solution (A := kArc Δ l) hd hupper.1 (fun v => u (kLevel Δ l v))
    (fun v => runT Δ (w / d) l u (kLevel Δ l v))
    (levelled_solution (w / d) (kLevel Δ l) (kLevel_le Δ l) hstep
      (fun v hv => kArc_indeg hΔ hl v hv) u)
  rw [sum_kLevel hΔ hl (fun k => runT Δ (w / d) l u k ^ 2),
    sum_kLevel hΔ hl (fun k => u k ^ 2), mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
                                    positivity)

/-- **(B)** The constant of (A) is attained: for every `Δ ≥ 1` and `L ≥ 1` some digraph of the class,
without directed cycles and with all directed paths of at most `L` arcs, has norm exactly
`(1/d) max_{1 ≤ l ≤ L} β_{l,Δ}(w/d)`. -/
theorem sharpness_max {Δ L : ℕ} (hΔ : 1 ≤ Δ) (hL : 1 ≤ L) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    ∃ l, Acyclic (kArc Δ l) ∧ InClass Δ (kArc Δ l) ∧ PathsAtMost (kArc Δ l) L ∧
      ‖(diagonal (fun _ => (d : ℂ)) - weights (kArc Δ l) w)⁻¹‖ = betaMax Δ (w / d) L / d := by
  obtain ⟨l, ⟨hl1, hl2⟩, he⟩ := (isGreatest_betaMax Δ (w / d) L hL).1
  refine ⟨l, acyclic_of_level _ (kArc_step Δ l), kArc_inClass hΔ hl1, fun n p hp => ?_, ?_⟩
  · exact (pathsAtMost_of_level _ (kLevel_le Δ l) (kArc_step Δ l) n p hp).trans hl2
  · rw [(sharpness_complete_bipartite hΔ hl1 hd hw).2, he]

/-! ### Zigzag paths -/

/-- an orientation of the path `0 - 1 - … - n`: exactly one arc between consecutive vertices, no other -/
def IsOrientedPath {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Prop) : Prop :=
  (∀ p q, A p q ∨ A q p ↔ p.val + 1 = q.val ∨ q.val + 1 = p.val) ∧ (∀ p q, A p q → ¬ A q p)

/-- the zigzag with `2K` runs of `l` arcs, directions alternating, starting and ending at a source -/
def zigArc (K l : ℕ) (p q : Fin (2 * K * l + 1)) : Prop :=
  (q.val = p.val + 1 ∧ Even (p.val / l)) ∨ (p.val = q.val + 1 ∧ ¬ Even (q.val / l))

instance (K l : ℕ) : DecidableRel (zigArc K l) := fun p q => by unfold zigArc; infer_instance

lemma zigArc_orientedPath (K l : ℕ) : IsOrientedPath (zigArc K l) := by
  constructor
  · intro p q
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h.1.symm
      · exact Or.inr h.1.symm
      · exact Or.inr h.1.symm
      · exact Or.inl h.1.symm
    · rintro (h | h)
      · by_cases e : Even (p.val / l)
        · exact Or.inl (Or.inl ⟨h.symm, e⟩)
        · exact Or.inr (Or.inr ⟨h.symm, e⟩)
      · by_cases e : Even (q.val / l)
        · exact Or.inr (Or.inl ⟨h.symm, e⟩)
        · exact Or.inl (Or.inr ⟨h.symm, e⟩)
  · rintro p q (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · omega
    · exact h4 h2
    · exact h2 h4
    · omega

def zigLevel (l p : ℕ) : ℕ := if Even (p / l) then p % l else l - p % l

lemma zigLevel_le {l : ℕ} (hl : 1 ≤ l) (p : ℕ) : zigLevel l p ≤ l := by
  have := Nat.mod_lt p (show 0 < l by omega)
  unfold zigLevel; split_ifs <;> omega

lemma zig_succ {l : ℕ} (hl : 1 ≤ l) (p : ℕ) :
    ((p + 1) / l = p / l ∧ (p + 1) % l = p % l + 1) ∨
      ((p + 1) / l = p / l + 1 ∧ (p + 1) % l = 0 ∧ p % l = l - 1) := by
  have h1 := Nat.mod_lt p (show 0 < l by omega)
  have h2 := Nat.div_add_mod p l
  rcases Nat.lt_or_ge (p % l + 1) l with h | h
  · left
    exact (Nat.div_mod_unique (by omega)).2 ⟨by omega, h⟩
  · right
    have : (p + 1) / l = p / l + 1 ∧ (p + 1) % l = 0 :=
      (Nat.div_mod_unique (by omega)).2 ⟨by rw [Nat.mul_add]; omega, by omega⟩
    exact ⟨this.1, this.2, by omega⟩

lemma zigArc_step {K l : ℕ} (hl : 1 ≤ l) (p q : Fin (2 * K * l + 1)) (h : zigArc K l p q) :
    zigLevel l q.val = zigLevel l p.val + 1 := by
  have hm := Nat.mod_lt p.val (show 0 < l by omega)
  have hm' := Nat.mod_lt q.val (show 0 < l by omega)
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · rw [h]
    unfold zigLevel
    rcases zig_succ hl p.val with ⟨a, b⟩ | ⟨a, b, c⟩
    · rw [a, b, ite_eq_left e, ite_eq_left e]
    · rw [a, b, ite_eq_right (by rw [Nat.even_add_one]; exact not_not_intro e), ite_eq_left e]
      omega
  · rw [h]
    unfold zigLevel
    rcases zig_succ hl q.val with ⟨a, b⟩ | ⟨a, b, c⟩
    · rw [a, b, ite_eq_right e, ite_eq_right e]
      rw [h] at hm
      omega
    · rw [a, b, ite_eq_left (Nat.even_add_one.2 e), ite_eq_right e]
      omega

lemma zigArc_indeg {K l : ℕ} (hl : 1 ≤ l) (v : Fin (2 * K * l + 1)) (hv : zigLevel l v.val ≠ 0) :
    indeg (zigArc K l) v = if zigLevel l v.val = l then 2 else 1 := by
  have hm := Nat.mod_lt v.val (show 0 < l by omega)
  have hv0 : v.val ≠ 0 := by
    intro h
    apply hv
    simp [zigLevel, h]
  obtain ⟨p, hp⟩ : ∃ p, v.val = p + 1 := ⟨v.val - 1, by omega⟩
  have hvlt := v.isLt
  rw [indeg]
  by_cases h0 : v.val % l = 0
  · -- a junction which is not a source: it is a sink with two incoming arcs
    have hodd : ¬ Even (v.val / l) := by
      intro e
      apply hv
      simp [zigLevel, e, h0]
    have hlev : zigLevel l v.val = l := by simp [zigLevel, hodd, h0]
    have hprev : Even (p / l) := by
      rcases zig_succ hl p with ⟨a, b⟩ | ⟨a, b, c⟩
      · rw [← hp] at b; omega
      · rw [← hp] at a
        rw [a, Nat.even_add_one, not_not] at hodd
        exact hodd
    have hlt : v.val + 1 < 2 * K * l + 1 := by
      rcases Nat.lt_or_ge (v.val + 1) (2 * K * l + 1) with h | h
      · exact h
      · have : v.val = 2 * K * l := by omega
        exact absurd (by rw [this, Nat.mul_div_cancel _ (by omega : 0 < l)]; exact even_two_mul K)
          hodd
    rw [ite_eq_left hlev]
    have e : {u | zigArc K l u v}
        = {(⟨p, by omega⟩ : Fin (2 * K * l + 1)), ⟨v.val + 1, hlt⟩} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, zigArc]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · left; omega
        · right; omega
      · rintro (h | h)
        · left; exact ⟨by omega, h ▸ hprev⟩
        · right; exact ⟨h, hodd⟩
    rw [e, Set.ncard_pair]
    simp only [ne_eq, Fin.mk.injEq]
    omega
  · have hdiv : p / l = v.val / l := by
      rcases zig_succ hl p with ⟨a, b⟩ | ⟨a, b, c⟩
      · rw [← hp] at a; exact a.symm
      · rw [← hp] at b; exact absurd b h0
    have hlev : zigLevel l v.val ≠ l := by
      unfold zigLevel; split_ifs <;> omega
    rw [ite_eq_right hlev]
    by_cases hev : Even (v.val / l)
    · have e : {u | zigArc K l u v} = {(⟨p, by omega⟩ : Fin (2 * K * l + 1))} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, zigArc]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · omega
          · exact absurd hev h2
        · intro h
          left
          exact ⟨by omega, by rw [h, hdiv]; exact hev⟩
      rw [e, Set.ncard_singleton]
    · have hlt : v.val + 1 < 2 * K * l + 1 := by
        rcases Nat.lt_or_ge (v.val + 1) (2 * K * l + 1) with h | h
        · exact h
        · have : v.val = 2 * K * l := by omega
          exact absurd (by rw [this]; exact Nat.mul_mod_left _ _) h0
      have e : {u | zigArc K l u v} = {(⟨v.val + 1, hlt⟩ : Fin (2 * K * l + 1))} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, zigArc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · have : u.val = p := by omega
            rw [this, hdiv] at h2
            exact absurd h2 hev
          · exact h1
        · intro h
          right
          exact ⟨h, hev⟩
      rw [e, Set.ncard_singleton]

/-- an orientation of a path is in the class with `Δ = 2` -/
lemma orientedPath_inClass {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Prop}
    (h : IsOrientedPath A) : InClass 2 A := by
  classical
  refine inClass_two_of_degree_le_two A (fun v => ?_)
  have hdis : Disjoint {u | A u v} {u | A v u} :=
    Set.disjoint_left.2 (fun u h1 h2 => h.2 u v h1 h2)
  rw [indeg, outdeg, ← Set.ncard_union_eq hdis]
  have sub : Fin.val '' ({u | A u v} ∪ {u | A v u}) ⊆ {v.val - 1, v.val + 1} := by
    rintro _ ⟨u, hu, rfl⟩
    have := (h.1 u v).1 hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-- an orientation of a path has no directed cycle -/
lemma orientedPath_acyclic {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Prop}
    (h : IsOrientedPath A) : Acyclic A := by
  classical
  intro v hv
  set S := univ.filter (fun u => Relation.TransGen A u u) with hS
  have hne : S.Nonempty := ⟨v, by rw [hS, mem_filter]; exact ⟨mem_univ _, hv⟩⟩
  set m := S.min' hne with hm
  have hmS : Relation.TransGen A m m := (mem_filter.1 (S.min'_mem hne)).2
  have hmin : ∀ u, Relation.TransGen A u u → m ≤ u := fun u hu =>
    S.min'_le u (by rw [hS, mem_filter]; exact ⟨mem_univ _, hu⟩)
  obtain ⟨b, hb1, hb2⟩ := Relation.TransGen.head'_iff.1 hmS
  obtain ⟨c, hc1, hc2⟩ := Relation.TransGen.tail'_iff.1 hmS
  have hb : m ≤ b := hmin b (Relation.TransGen.tail' hb2 hb1)
  have hc : m ≤ c := hmin c (Relation.TransGen.head' hc2 hc1)
  have h1 := (h.1 m b).1 (Or.inl hb1)
  have h2 := (h.1 c m).1 (Or.inl hc2)
  rw [Fin.le_def] at hb hc
  have : b = c := Fin.ext (by omega)
  subst this
  exact h.2 _ _ hb1 hc2

/-- the sum over the zigzag of a function of the level -/
lemma sum_zigLevel {l : ℕ} (hl : 1 ≤ l) (K : ℕ) (f : ℕ → ℝ) :
    ∑ p : Fin (2 * K * l + 1), f (zigLevel l p.val) = 2 * K * wsum 2 l f + f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun p => f (zigLevel l p)), sum_range_succ]
  have hlast : zigLevel l (2 * K * l) = 0 := by
    rw [zigLevel, Nat.mul_div_cancel _ (by omega : 0 < l), ite_eq_left (even_two_mul K),
      Nat.mul_mod_left]
  rw [hlast]
  congr 1
  have h2 : ∑ s ∈ range l, f s + ∑ s ∈ range l, f (l - s) = 2 * wsum 2 l f := by
    have e1 : ∑ s ∈ range l, f s = f 0 + ∑ k ∈ Ico 1 l, f k := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < l), zero_add]
    have e2 : ∑ s ∈ range l, f (l - s) = ∑ k ∈ Ico 1 l, f k + f l := by
      have h1 : ∑ s ∈ range l, f (l - s) = ∑ s ∈ range l, f (s + 1) := by
        rw [← sum_range_reflect (fun s => f (s + 1)) l]
        refine sum_congr rfl (fun s hs => ?_)
        rw [mem_range] at hs
        rw [show l - 1 - s + 1 = l - s by omega]
      have h2 : ∑ s ∈ range l, f (s + 1) = ∑ k ∈ Ico 1 (l + 1), f k := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        simp only [add_comm]
      rw [h1, h2, sum_Ico_succ_top hl]
    rw [e1, e2, wsum_split 2 hl]
    push_cast
    ring
  have key : ∀ K, ∑ p ∈ range (2 * K * l), f (zigLevel l p)
      = K * (∑ s ∈ range l, f s + ∑ s ∈ range l, f (l - s)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have a1 : ∑ s ∈ range l, f (zigLevel l (2 * K * l + s)) = ∑ s ∈ range l, f s := by
        refine sum_congr rfl (fun s hs => ?_)
        rw [mem_range] at hs
        have : (2 * K * l + s) / l = 2 * K ∧ (2 * K * l + s) % l = s :=
          (Nat.div_mod_unique (by omega)).2 ⟨by ring, hs⟩
        rw [zigLevel, this.1, this.2, ite_eq_left (even_two_mul K)]
      have a2 : ∑ s ∈ range l, f (zigLevel l (2 * K * l + l + s))
          = ∑ s ∈ range l, f (l - s) := by
        refine sum_congr rfl (fun s hs => ?_)
        rw [mem_range] at hs
        have : (2 * K * l + l + s) / l = 2 * K + 1 ∧ (2 * K * l + l + s) % l = s :=
          (Nat.div_mod_unique (by omega)).2 ⟨by ring, hs⟩
        rw [zigLevel, this.1, this.2, ite_eq_right (Nat.not_even_two_mul_add_one K)]
      rw [show 2 * (K + 1) * l = 2 * K * l + l + l by ring, sum_range_add, sum_range_add, ih, a1,
        a2]
      push_cast
      ring
  rw [key, h2]
  ring

/-- the matrix `dI - W` of the zigzag with `2K` runs of `l` arcs, all weights `w`, damping `d`,
`ω = 0`; its inverse is the resolvent -/
noncomputable def zigMatrix (K l : ℕ) (d w : ℝ) :
    Matrix (Fin (2 * K * l + 1)) (Fin (2 * K * l + 1)) ℂ :=
  diagonal (fun _ => (d : ℂ)) - weights (zigArc K l) w

lemma zig_upper {K l : ℕ} (hl : 1 ≤ l) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    IsUnit (zigMatrix K l d w) ∧ ‖(zigMatrix K l d w)⁻¹‖ ≤ beta 2 (w / d) l / d := by
  have hop := zigArc_orientedPath K l
  have hstep : ∀ u v, zigArc K l u v → zigLevel l v.val = zigLevel l u.val + 1 :=
    fun u v h => zigArc_step hl u v h
  refine gain_bound_of_runs (by omega : 1 ≤ 2) (orientedPath_acyclic hop)
    (orientedPath_inClass hop) hd hw (one_le_beta 2 (w / d) l) (fun n p hn hp h0 hsink => ?_)
    (supported_weights _ hw) (z := fun _ => (d : ℂ)) (fun _ => by simp [abs_of_pos hd])
  have h1 := level_path (fun v : Fin (2 * K * l + 1) => zigLevel l v.val) hstep hp.1 n le_rfl
  have hm0 := Nat.mod_lt (p 0).val (show 0 < l by omega)
  have hmn := Nat.mod_lt (p n).val (show 0 < l by omega)
  have hstart : zigLevel l (p 0).val = 0 := by
    by_contra hc
    have hdeg := zigArc_indeg hl (p 0) hc
    have hne : (indeg (zigArc K l) (p 0)) ≠ 0 := by rw [hdeg]; split_ifs <;> omega
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact h0 u hu
  have hend : zigLevel l (p n).val = l := by
    have harc : zigArc K l (p (n - 1)) (p n) := by
      have := hp.1 (n - 1) (by omega)
      rwa [show n - 1 + 1 = n by omega] at this
    have hpos : zigLevel l (p n).val ≠ 0 := by rw [hstep _ _ harc]; omega
    by_contra hlt
    have hv0 : (p n).val ≠ 0 := by
      intro h; apply hpos; simp [zigLevel, h]
    have h0' : (p n).val % l ≠ 0 := by
      intro h
      unfold zigLevel at hpos hlt
      split_ifs at hpos hlt <;> omega
    have hlt' : (p n).val + 1 < 2 * K * l + 1 := by
      rcases Nat.lt_or_ge ((p n).val + 1) (2 * K * l + 1) with h | h
      · exact h
      · have : (p n).val = 2 * K * l := by have := (p n).isLt; omega
        exact absurd (by rw [this]; exact Nat.mul_mod_left _ _) h0'
    obtain ⟨q, hq⟩ : ∃ q, (p n).val = q + 1 := ⟨(p n).val - 1, by omega⟩
    have hdiv : q / l = (p n).val / l := by
      rcases zig_succ hl q with ⟨a, _⟩ | ⟨_, b, _⟩
      · rw [← hq] at a; exact a.symm
      · rw [← hq] at b; exact absurd b h0'
    by_cases hev : Even ((p n).val / l)
    · exact hsink ⟨(p n).val + 1, hlt'⟩ (Or.inl ⟨rfl, hev⟩)
    · have hqlt : q < 2 * K * l + 1 := by have := (p n).isLt; omega
      exact hsink ⟨q, hqlt⟩ (Or.inr ⟨hq, by rw [show (⟨q, hqlt⟩ : Fin _).val = q from rfl, hdiv]
                                            exact hev⟩)
  have : n = l := by omega
  rw [this]

/-- **(B), paths.** The zigzags approach `β_{l,2}(w/d)/d`. -/
theorem zigzag_approach {l : ℕ} (hl : 1 ≤ l) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (c : ℝ)
    (hc : c < beta 2 (w / d) l) : ∃ K, 1 ≤ K ∧ c / d < ‖(zigMatrix K l d w)⁻¹‖ := by
  by_contra hcon
  push Not at hcon
  have hc0 : 0 ≤ c := by
    have h1 := (norm_nonneg _).trans (hcon 1 le_rfl)
    have := mul_nonneg h1 hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  refine absurd (beta_le_of_wsum (by omega : 1 ≤ 2) (w / d) l c hc0 (fun u => ?_)) (not_le.2 hc)
  set Z := wsum 2 l (fun k => runT 2 (w / d) l u k ^ 2) with hZ
  set U := wsum 2 l (fun k => u k ^ 2) with hU
  have key : ∀ K : ℕ, 1 ≤ K → 2 * K * Z + u 0 ^ 2 ≤ c ^ 2 * (2 * K * U + u 0 ^ 2) := by
    intro K hK
    have h := sum_sq_le_of_solution (A := zigArc K l) hd (zig_upper hl hd hw).1
      (fun v => u (zigLevel l v.val)) (fun v => runT 2 (w / d) l u (zigLevel l v.val))
      (levelled_solution (w / d) (fun v : Fin (2 * K * l + 1) => zigLevel l v.val)
        (fun v => zigLevel_le hl _) (fun a b h => zigArc_step hl a b h)
        (fun v hv => zigArc_indeg hl v hv) u)
    rw [sum_zigLevel hl K (fun k => runT 2 (w / d) l u k ^ 2),
      sum_zigLevel hl K (fun k => u k ^ 2), runT_zero, ← hZ, ← hU] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mul_nonneg (by positivity) (wsum_nonneg _ _ (fun _ => sq_nonneg _)))
        (sq_nonneg _)))
    refine pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) ?_ 2
    have := hcon K hK
    rw [le_div_iff₀ hd, mul_comm] at this
    exact this
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (c ^ 2 * u 0 ^ 2 / (2 * (Z - c ^ 2 * U))))
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
    exact_mod_cast this.le
  have h2 := (le_max_right _ _).trans_lt hK
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := key K hK1
  nlinarith [sq_nonneg (u 0)]

/-- **(B), paths.** For `Δ = 2` the supremum over zigzag paths alone is `β_{l,2}(w/d)/d`. -/
theorem zigzag_isLUB {l : ℕ} (hl : 1 ≤ l) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    IsLUB (Set.range fun K : ℕ => ‖(zigMatrix (K + 1) l d w)⁻¹‖) (beta 2 (w / d) l / d) := by
  constructor
  · rintro _ ⟨K, rfl⟩
    exact (zig_upper hl hd hw).2
  · intro b hb
    by_contra h
    push Not at h
    rw [lt_div_iff₀ hd] at h
    obtain ⟨K, hK, hlt⟩ := zigzag_approach hl hd hw (b * d) h
    rw [mul_div_cancel_right₀ _ hd.ne'] at hlt
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    exact absurd (hb ⟨j, rfl⟩) (not_le.2 hlt)

/-! ## (C) Monotonicity -/

/-- `β_{l,2}(a) ≤ 1/(1-a)` for `a < 1` -/
theorem beta_two_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {l : ℕ} (hl : 1 ≤ l) :
    beta 2 a l ≤ 1 / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith
  refine beta_le_of_wsum (by omega) a l _ (by positivity) (fun u => ?_)
  set z := runT 2 a l u with hz
  have hZ : wsum 2 l (fun k => z k ^ 2) = ∑ k ∈ range l, (z k ^ 2 + z (k + 1) ^ 2) / 2 := by
    have e1 : ∑ k ∈ range l, z k ^ 2 = z 0 ^ 2 + ∑ k ∈ Ico 1 l, z k ^ 2 := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < l), zero_add]
    have e2 : ∑ k ∈ range l, z (k + 1) ^ 2 = ∑ k ∈ Ico 1 l, z k ^ 2 + z l ^ 2 := by
      rw [← sum_Ico_succ_top hl, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [add_comm]
    rw [← sum_div, sum_add_distrib, e1, e2, wsum_split 2 hl]
    push_cast
    ring
  have hcross : ∑ k ∈ range l, z (k + 1) * z k ≤ wsum 2 l (fun k => z k ^ 2) := by
    rw [hZ]
    exact sum_le_sum (fun k _ => by nlinarith [sq_nonneg (z (k + 1) - z k)])
  have hzu : wsum 2 l (fun k => z k * u k)
      = wsum 2 l (fun k => z k ^ 2) - a * ∑ k ∈ range l, z (k + 1) * z k := by
    have hu : ∀ k < l, u (k + 1) = z (k + 1) - (if k + 1 = l then (2 : ℝ) else 1) * (a * z k) := by
      intro k hk
      rw [hz, runT_succ 2 a u hk]
      push_cast
      ring
    have hu0 : u 0 = z 0 := by rw [hz, runT_zero]
    have e : ∑ k ∈ range l, z (k + 1) * z k
        = ∑ k ∈ Ico 1 l, z k * z (k - 1) + z l * z (l - 1) := by
      rw [← sum_Ico_succ_top hl (fun k => z k * z (k - 1)), sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      exact sum_congr rfl (fun k _ => by rw [add_comm 1 k, Nat.add_sub_cancel])
    have e1 : ∑ k ∈ Ico 1 l, z k * u k
        = ∑ k ∈ Ico 1 l, z k ^ 2 - a * ∑ k ∈ Ico 1 l, z k * z (k - 1) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun k hk => ?_)
      rw [mem_Ico] at hk
      have h := hu (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, ite_eq_right (by omega), one_mul] at h
      rw [h]; ring
    have e2 : u l = z l - 2 * (a * z (l - 1)) := by
      have h := hu (l - 1) (by omega)
      rwa [show l - 1 + 1 = l by omega, ite_eq_left rfl] at h
    rw [wsum_split 2 hl, wsum_split 2 hl, e, e1, e2, hu0]
    push_cast
    ring
  have hyoung : wsum 2 l (fun k => z k * u k) ≤ (1 - a) / 2 * wsum 2 l (fun k => z k ^ 2)
      + 1 / (2 * (1 - a)) * wsum 2 l (fun k => u k ^ 2) := by
    simp only [wsum, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum (fun k _ => ?_)
    have h : z k * u k ≤ (1 - a) / 2 * z k ^ 2 + 1 / (2 * (1 - a)) * u k ^ 2 := by
      have e : (1 - a) / 2 * z k ^ 2 + 1 / (2 * (1 - a)) * u k ^ 2 - z k * u k
          = ((1 - a) * z k - u k) ^ 2 / (2 * (1 - a)) := by
        field_simp
        ring
      have : 0 ≤ ((1 - a) * z k - u k) ^ 2 / (2 * (1 - a)) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h (mu_nonneg 2 l k)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hcross ha
  have h3 : (1 - a) / 2 * wsum 2 l (fun k => z k ^ 2)
      ≤ 1 / (2 * (1 - a)) * wsum 2 l (fun k => u k ^ 2) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / (1 - a) by positivity)
  have e3 : 2 / (1 - a) * ((1 - a) / 2 * wsum 2 l (fun k => z k ^ 2))
      = wsum 2 l (fun k => z k ^ 2) := by field_simp
  have e4 : 2 / (1 - a) * (1 / (2 * (1 - a)) * wsum 2 l (fun k => u k ^ 2))
      = (1 / (1 - a)) ^ 2 * wsum 2 l (fun k => u k ^ 2) := by field_simp
  rwa [e3, e4] at h4

lemma betaMatrix_apply (Δ : ℕ) (a : ℝ) (l : ℕ) (k j : Fin (l + 1)) :
    betaMatrix Δ a l k j = (if k = j then 1 else 0)
      + endC Δ l k * (if (j : ℕ) < k then a ^ ((k : ℕ) - j) else 0) * endC Δ l j := by
  simp [betaMatrix, one_apply, diagonal_mul, mul_diagonal, chainE]

lemma endC_nonneg (Δ l : ℕ) (k : Fin (l + 1)) : 0 ≤ endC Δ l k := by
  unfold endC; split_ifs
  · positivity
  · norm_num

lemma betaMatrix_nonneg (Δ : ℕ) {a : ℝ} (ha : 0 ≤ a) (l : ℕ) (k j : Fin (l + 1)) :
    0 ≤ betaMatrix Δ a l k j := by
  rw [betaMatrix_apply]
  refine add_nonneg (by split_ifs <;> norm_num)
    (mul_nonneg (mul_nonneg (endC_nonneg _ _ _) ?_) (endC_nonneg _ _ _))
  split_ifs
  · positivity
  · exact le_rfl

/-- `β_{l,1} ≤ β_{l+1,1}`: principal submatrix -/
lemma beta_one_mono {a : ℝ} (ha : 0 ≤ a) (l : ℕ) : beta 1 a l ≤ beta 1 a (l + 1) := by
  refine norm_le_of_le_submatrix _ _ Fin.castSucc Fin.castSucc (Fin.castSucc_injective _)
    (Fin.castSucc_injective _) (betaMatrix_nonneg 1 ha l) (fun k j => le_of_eq ?_)
  have e : ∀ (n : ℕ) (i : Fin (n + 1)), endC 1 n i = 1 := fun n i => by
    unfold endC; split_ifs <;> simp
  simp only [betaMatrix_apply, e, one_mul, mul_one, Fin.val_castSucc, Fin.castSucc_inj]

/-- `β_{l,Δ} ≤ β_{l+1,Δ}` for `a ≥ 1`: delete index `1` -/
lemma beta_mono_of_one_le {a : ℝ} (ha : 1 ≤ a) (Δ l : ℕ) :
    beta Δ a l ≤ beta Δ a (l + 1) := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  set f : Fin (l + 1) → Fin (l + 2) := Fin.succAbove 1 with hf
  have finj : Function.Injective f := Fin.succAbove_right_injective
  have fval : ∀ i : Fin (l + 1), (f i : ℕ) = if (i : ℕ) = 0 then 0 else (i : ℕ) + 1 := by
    intro i
    have h1 : ((1 : Fin (l + 2)) : ℕ) = 1 := Fin.val_one _
    split_ifs with h
    · rw [hf, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc, h1]; omega),
        Fin.val_castSucc, h]
    · rw [hf, Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc, h1]; omega),
        Fin.val_succ]
  have fC : ∀ i : Fin (l + 1), endC Δ (l + 1) (f i) = endC Δ l i := by
    intro i
    have : ((f i : ℕ) = 0 ∨ (f i : ℕ) = l + 1) ↔ ((i : ℕ) = 0 ∨ (i : ℕ) = l) := by
      have := i.isLt
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [fval, ite_eq_left h, h]; simp
      · rw [fval, ite_eq_right h.ne']; omega
    simp only [endC, this]
  refine norm_le_of_le_submatrix _ _ f f finj finj (betaMatrix_nonneg Δ ha0 l) (fun k j => ?_)
  simp only [betaMatrix_apply, fC, finj.eq_iff]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (endC_nonneg _ _ _)) (endC_nonneg _ _ _))
  have h1 : (j : ℕ) < k ↔ (f j : ℕ) < f k := by
    rw [fval, fval]; split_ifs <;> omega
  by_cases h : (j : ℕ) < k
  · rw [ite_eq_left h, ite_eq_left (h1.1 h)]
    refine pow_le_pow_right₀ ha ?_
    rw [fval, fval]; split_ifs <;> omega
  · rw [ite_eq_right h, ite_eq_right (mt h1.2 h)]

/-- `β_{l,2} ≤ β_{l+1,2}` for `a < 1` -/
lemma beta_two_mono_of_lt_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {l : ℕ} (hl : 1 ≤ l) :
    beta 2 a l ≤ beta 2 a (l + 1) := by
  refine beta_le_of_wsum (by omega) a l _ (norm_nonneg _) (fun u => ?_)
  set u' : ℕ → ℝ := fun k => if k = 1 then (1 - a) * u 0 else u (k - 1) with hu'
  set z := runT 2 a l u with hz
  have h1a : 0 < 1 - a := by linarith
  have hz' : ∀ k ≤ l + 1, runT 2 a (l + 1) u' k = z (k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp [runT_zero, hz, hu']
    | succ k ih =>
      intro hk
      rw [runT_succ 2 a u' (by omega : k < l + 1), ih (by omega), Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        simp only [zero_add, zero_tsub, hu', ite_true, ite_eq_right (show (1 : ℕ) ≠ l + 1 by omega),
          one_mul, hz, runT_zero]
        ring
      · have hu1 : u' (k + 1) = u k := by
          simp only [hu', ite_eq_right (show k + 1 ≠ 1 by omega), Nat.add_sub_cancel]
        have hrec := runT_succ 2 a u (l := l) (k := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, ← hz] at hrec
        rw [hu1, hrec]
        simp only [show (k + 1 = l + 1) = (k = l) from propext (by omega)]
  have hdup : ∀ f : ℕ → ℝ, wsum 2 (l + 1) (fun k => f (k - 1)) = wsum 2 l f + f 0 := by
    intro f
    have e : ∑ k ∈ Ico 1 (l + 1), f (k - 1) = f 0 + ∑ k ∈ Ico 1 l, f k := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel_left]
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < l), zero_add]
    rw [wsum_split 2 (by omega : 1 ≤ l + 1), wsum_split 2 hl, e]
    simp only [zero_tsub, Nat.add_sub_cancel]
    ring
  have hZ : wsum 2 (l + 1) (fun k => runT 2 a (l + 1) u' k ^ 2)
      = wsum 2 l (fun k => z k ^ 2) + u 0 ^ 2 := by
    have e : wsum 2 (l + 1) (fun k => runT 2 a (l + 1) u' k ^ 2)
        = wsum 2 (l + 1) (fun k => z (k - 1) ^ 2) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [mem_range] at hk
      simp only [hz' k (by omega)]
    rw [e, hdup (fun k => z k ^ 2), hz, runT_zero]
  have hU : wsum 2 (l + 1) (fun k => u' k ^ 2)
      = wsum 2 l (fun k => u k ^ 2) + (1 - a) ^ 2 * u 0 ^ 2 := by
    have e : wsum 2 (l + 1) (fun k => u' k ^ 2)
        = wsum 2 (l + 1) (fun k => u (k - 1) ^ 2) + ((1 - a) ^ 2 - 1) * u 0 ^ 2 := by
      have h1 : ((1 - a) ^ 2 - 1) * u 0 ^ 2 = ∑ k ∈ range (l + 1 + 1),
          if k = 1 then ((1 - a) ^ 2 - 1) * u 0 ^ 2 else 0 := by
        rw [sum_ite_eq' (range (l + 1 + 1)) 1, ite_eq_left (mem_range.2 (by omega))]
      rw [h1, wsum, wsum, ← sum_add_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      by_cases h : k = 1
      · subst h
        have : mu 2 (l + 1) 1 = 1 := by rw [mu, ite_eq_right (by omega)]
        simp only [hu', ite_true, this, Nat.sub_self]
        ring
      · simp only [hu', ite_eq_right h, add_zero]
    rw [e, hdup (fun k => u k ^ 2)]
    ring
  have h := wsum_runT_le (by omega : 1 ≤ 2) a (l + 1) u'
  rw [hZ, hU] at h
  set B := beta 2 a (l + 1) with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  have hB1 : B * (1 - a) ≤ 1 := by
    have := beta_two_le ha ha1 (l := l + 1) (by omega)
    rw [← hB, le_div_iff₀ h1a] at this
    exact this
  have hB2 : (B * (1 - a)) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hB0 h1a.le) hB1
  have := mul_le_mul_of_nonneg_right hB2 (sq_nonneg (u 0))
  nlinarith

/-- **(C)** If `Δ ≤ 2` or `a ≥ 1`, then `β_{l,Δ}(a)` is nondecreasing in `l`. -/
theorem beta_mono {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha : 0 ≤ a) (h : Δ ≤ 2 ∨ 1 ≤ a) {l m : ℕ}
    (hl : 1 ≤ l) (hlm : l ≤ m) : beta Δ a l ≤ beta Δ a m := by
  induction m, hlm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hlm ih =>
    refine ih.trans ?_
    by_cases ha1 : 1 ≤ a
    · exact beta_mono_of_one_le ha1 Δ m
    · have hΔ2 : Δ ≤ 2 := h.resolve_right ha1
      rcases (by omega : Δ = 1 ∨ Δ = 2) with rfl | rfl
      · exact beta_one_mono ha m
      · exact beta_two_mono_of_lt_one ha (not_le.1 ha1) (hl.trans hlm)

/-- **(C)** hence the maximum in (A) is `β_{L,Δ}(a)` -/
theorem betaMax_eq {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha : 0 ≤ a) (h : Δ ≤ 2 ∨ 1 ≤ a) {L : ℕ}
    (hL : 1 ≤ L) : betaMax Δ a L = beta Δ a L := by
  have hg := isGreatest_betaMax Δ a L hL
  obtain ⟨l, hl, e⟩ := hg.1
  refine le_antisymm ?_ (hg.2 ⟨L, ⟨hL, le_rfl⟩, rfl⟩)
  rw [← e]
  exact beta_mono hΔ ha h hl.1 hl.2

/-- **(B), paths.** `β_{L,2}(w/d)/d` is the supremum over all oriented paths whose directed paths
have at most `L` arcs. -/
theorem orientedPaths_isLUB {L : ℕ} (hL : 1 ≤ L) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    IsLUB {x : ℝ | ∃ n, ∃ A : Fin (n + 1) → Fin (n + 1) → Prop, IsOrientedPath A ∧
        PathsAtMost A L ∧ x = ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖}
      (beta 2 (w / d) L / d) := by
  constructor
  · rintro x ⟨n, A, hop, hp, rfl⟩
    have h := (gain_bound (by omega : 1 ≤ 2) hL (orientedPath_acyclic hop)
      (orientedPath_inClass hop) hp hd hw (supported_weights _ hw) (z := fun _ => (d : ℂ))
      (fun _ => by simp [abs_of_pos hd])).2
    rwa [betaMax_eq (by omega : 1 ≤ 2) (div_nonneg hw hd.le) (Or.inl le_rfl) hL] at h
  · intro b hb
    refine (zigzag_isLUB hL hd hw).2 ?_
    rintro _ ⟨K, rfl⟩
    exact hb ⟨2 * (K + 1) * L, zigArc (K + 1) L, zigArc_orientedPath _ _,
      pathsAtMost_of_level (fun v => zigLevel L v.val) (fun v => zigLevel_le hL _)
        (fun a b h => zigArc_step hL a b h), rfl⟩

/-- `β_{1,Δ}` in closed form; for `Δ = 2` it is `a + √(1 + a²)` -/
theorem beta_one_eq {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha : 0 ≤ a) :
    beta Δ a 1 = Δ * a / 2 + √(1 + (Δ * a / 2) ^ 2) := by
  set g : ℝ := Δ * a with hg
  have hg0 : 0 ≤ g := mul_nonneg (Nat.cast_nonneg _) ha
  set q := √(1 + (g / 2) ^ 2) with hq
  have hq2 : q ^ 2 = 1 + (g / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  set t := g / 2 + q with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ^ 2 = 1 + g * t := by rw [ht]; nlinarith
  have hΔ0 : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  have hZ : ∀ u : ℕ → ℝ, wsum Δ 1 (fun k => runT Δ a 1 u k ^ 2)
      = (u 0 ^ 2 + (u 1 + g * u 0) ^ 2) / Δ := by
    intro u
    have e1 : runT Δ a 1 u 1 = u 1 + g * u 0 := by
      rw [runT_succ Δ a u (by omega : 0 < 1), ite_eq_left rfl, runT_zero, hg, mul_assoc]
    rw [wsum_split Δ le_rfl, Ico_self, sum_empty, runT_zero, e1]
    ring
  have hU : ∀ u : ℕ → ℝ, wsum Δ 1 (fun k => u k ^ 2) = (u 0 ^ 2 + u 1 ^ 2) / Δ := by
    intro u
    rw [wsum_split Δ le_rfl, Ico_self, sum_empty]
    ring
  apply le_antisymm
  · refine beta_le_of_wsum hΔ a 1 _ ht0.le (fun u => ?_)
    rw [hZ, hU, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h5 : 0 ≤ g * (u 0 - t * u 1) ^ 2 / t := by positivity
    have h6 : g * (u 0 - t * u 1) ^ 2 / t
        = t ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + (u 1 + g * u 0) ^ 2) := by
      rw [div_eq_iff ht0.ne']
      linear_combination (-((t + g) * u 0 ^ 2) - t * u 1 ^ 2) * ht2
    linarith
  · have h := wsum_runT_le hΔ a 1 (fun k => if k = 0 then t else 1)
    rw [hZ, hU] at h
    simp only [ite_true, one_ne_zero, ite_false] at h
    have e : 1 + g * t = t ^ 2 := ht2.symm
    rw [e, ← mul_div_assoc] at h
    have h1 := (div_le_div_iff_of_pos_right (show (0 : ℝ) < Δ by positivity)).1 h
    have h2 : t ^ 2 ≤ beta Δ a 1 ^ 2 := by
      have h3 : 0 < t ^ 2 + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ h3
      nlinarith
    exact (abs_le_of_sq_le_sq' h2 (norm_nonneg _)).2

/-- monotonicity really fails: `Δ = 10`, `a = 1/20`, lengths `1` and `2` -/
theorem beta_not_monotone : beta 10 (1 / 20) 2 < beta 10 (1 / 20) 1 := by
  have h1 : 5 / 4 ≤ beta 10 (1 / 20) 1 := by
    rw [beta_one_eq (by norm_num) (by norm_num)]
    have : 1 ≤ √(1 + (((10 : ℕ) : ℝ) * (1 / 20) / 2) ^ 2) :=
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
    norm_num at this ⊢
    linarith
  have h2 : beta 10 (1 / 20) 2 ≤ 49 / 40 := by
    refine beta_le_of_wsum (by norm_num) _ _ _ (by norm_num) (fun u => ?_)
    have e1 : runT 10 (1 / 20) 2 u 1 = u 1 + u 0 / 20 := by
      rw [runT_succ 10 _ u (by omega : 0 < 2), ite_eq_right (by omega), runT_zero]; ring
    have e2 : runT 10 (1 / 20) 2 u 2 = u 2 + u 1 / 2 + u 0 / 40 := by
      rw [runT_succ 10 _ u (by omega : 1 < 2), ite_eq_left rfl, e1]; push_cast; ring
    rw [wsum_split 10 (by omega), wsum_split 10 (by omega), runT_zero, e2,
      show Ico 1 2 = {1} from rfl, sum_singleton, sum_singleton, e1]
    push_cast
    nlinarith [sq_nonneg (u 0 - 2 * u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 0 - u 2),
      sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 0 - 4 * u 2),
      sq_nonneg (u 1 - 4 * u 2), sq_nonneg (u 0 - 8 * u 1)]
  linarith

/-! ## (D) Oriented paths -/

/-- the adjacency matrix of the directed chain with `L` arcs: `J k j = 1` iff `k = j + 1` -/
def chainJ (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun k j => if (k : ℕ) = j + 1 then 1 else 0

/-- `M_L = ‖(I - aJ)⁻¹‖` -/
noncomputable def chainGain (a : ℝ) (L : ℕ) : ℝ := ‖(1 - a • chainJ L)⁻¹‖

/-- `M_L` is `β_{L,1}` -/
theorem chainGain_eq_beta (a : ℝ) (L : ℕ) : chainGain a L = beta 1 a L := by
  have e : ∀ i : Fin (L + 1), endC 1 L i = 1 := fun i => by unfold endC; split_ifs <;> simp
  have hb : ∀ k j : Fin (L + 1), betaMatrix 1 a L k j
      = if (j : ℕ) ≤ k then a ^ ((k : ℕ) - j) else 0 := by
    intro k j
    rw [betaMatrix_apply, e, e, one_mul, mul_one]
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · rw [ite_eq_right (by rintro rfl; omega), ite_eq_left h, ite_eq_left h.le, zero_add]
    · have : k = j := Fin.ext h.symm
      subst this
      simp
    · rw [ite_eq_right (by rintro rfl; omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have h : (1 - a • chainJ L) * betaMatrix 1 a L = 1 := by
    ext k j
    rw [sub_mul, one_mul, Matrix.sub_apply, smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.one_apply]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have h0 : ∑ i, chainJ L k i * betaMatrix 1 a L i j = 0 :=
        sum_eq_zero (fun i _ => by
          rw [chainJ, of_apply, ite_eq_right (by omega), zero_mul])
      rw [h0, mul_zero, sub_zero, hb]
      by_cases hkj : k = j
      · subst hkj; simp [hk]
      · have : ¬ (j : ℕ) ≤ k := by
          intro hle; exact hkj (Fin.ext (by omega))
        rw [ite_eq_right this, ite_eq_right hkj]
    · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (L + 1), (i0 : ℕ) + 1 = k :=
        ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
      have h0 : ∑ i, chainJ L k i * betaMatrix 1 a L i j = betaMatrix 1 a L i0 j := by
        rw [sum_eq_single i0]
        · rw [chainJ, of_apply, ite_eq_left hi0.symm, one_mul]
        · intro i _ hi
          rw [chainJ, of_apply, ite_eq_right (fun h => hi (Fin.ext (by omega))), zero_mul]
        · simp
      rw [h0, hb, hb]
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl]
        simp
      rw [ite_eq_right hkj]
      have hne : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
      by_cases hle : (j : ℕ) ≤ k
      · rw [ite_eq_left hle, ite_eq_left (by omega), ← pow_succ',
          show (i0 : ℕ) - j + 1 = (k : ℕ) - j by omega, sub_self]
      · rw [ite_eq_right hle, ite_eq_right (by omega), mul_zero, sub_zero]
  rw [chainGain, inv_eq_right_inv h, beta]

/-- `M_L ≤ β_{L,Δ} ≤ Δ M_L` -/
theorem beta_one_le_beta {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha : 0 ≤ a) (L : ℕ) :
    beta 1 a L ≤ beta Δ a L ∧ beta Δ a L ≤ Δ * beta 1 a L := by
  have e : ∀ i : Fin (L + 1), endC 1 L i = 1 := fun i => by unfold endC; split_ifs <;> simp
  have hC : ∀ i : Fin (L + 1), 1 ≤ endC Δ L i := fun i => by
    unfold endC; split_ifs
    · exact Real.one_le_sqrt.2 (by exact_mod_cast hΔ)
    · exact le_rfl
  have hx : ∀ k j : Fin (L + 1), 0 ≤ (if (j : ℕ) < k then a ^ ((k : ℕ) - j) else 0) := by
    intro k j; split_ifs
    · positivity
    · exact le_rfl
  constructor
  · refine norm_le_of_le_submatrix _ _ id id Function.injective_id Function.injective_id
      (betaMatrix_nonneg 1 ha L) (fun k j => ?_)
    simp only [betaMatrix_apply, e, one_mul, mul_one, id]
    refine add_le_add le_rfl ?_
    calc (if (j : ℕ) < k then a ^ ((k : ℕ) - j) else 0)
        = 1 * (if (j : ℕ) < k then a ^ ((k : ℕ) - j) else 0) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hC k) (hx k j)) (hC j) zero_le_one
          (mul_nonneg (endC_nonneg _ _ _) (hx k j))
  · have h1 : beta Δ a L
        ≤ ‖diagonal (endC Δ L) * betaMatrix 1 a L * diagonal (endC Δ L)‖ := by
      refine norm_le_of_le_submatrix _ _ id id Function.injective_id Function.injective_id
        (betaMatrix_nonneg Δ ha L) (fun k j => ?_)
      simp only [id]
      rw [mul_diagonal, diagonal_mul, betaMatrix_apply, betaMatrix_apply, e, e, one_mul, mul_one,
        mul_add, add_mul]
      refine add_le_add ?_ le_rfl
      split_ifs with h
      · rw [mul_one]
        exact one_le_mul_of_one_le_of_one_le (hC k) (hC j)
      · simp
    have h2 : ‖(diagonal (endC Δ L) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)‖ ≤ √(Δ : ℝ) := by
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
      rw [Real.norm_of_nonneg (endC_nonneg _ _ _)]
      unfold endC; split_ifs
      · exact le_rfl
      · exact Real.one_le_sqrt.2 (by exact_mod_cast hΔ)
    have h3 : ‖betaMatrix 1 a L‖ = beta 1 a L := rfl
    refine h1.trans ?_
    calc ‖diagonal (endC Δ L) * betaMatrix 1 a L * diagonal (endC Δ L)‖
        ≤ ‖diagonal (endC Δ L) * betaMatrix 1 a L‖ * ‖diagonal (endC Δ L)‖ := norm_mul_le _ _
      _ ≤ ‖diagonal (endC Δ L)‖ * ‖betaMatrix 1 a L‖ * ‖diagonal (endC Δ L)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ √(Δ : ℝ) * ‖betaMatrix 1 a L‖ * √(Δ : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = Δ * beta 1 a L := by
          rw [h3, mul_comm (√(Δ : ℝ)), mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _),
            mul_comm]

section PathsD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|W_e| = w` on every arc, and `W` vanishes off the arcs (entry `(i, j)` for the arc `j → i`) -/
def FullWeight (A : V → V → Prop) (w : ℝ) (W : Matrix V V ℂ) : Prop :=
  (∀ i j, A j i → ‖W i j‖ = w) ∧ (∀ i j, ¬ A j i → W i j = 0)

omit [Fintype V] [DecidableEq V] in
lemma FullWeight.supported {A : V → V → Prop} {w : ℝ} {W : Matrix V V ℂ}
    (h : FullWeight A w W) : Supported A w W :=
  ⟨fun i j hij => (h.1 i j hij).le, h.2⟩

omit [DecidableEq V] in
/-- nonnegative solution of `y = x + a N y` for a digraph without directed cycles -/
lemma exists_solution {A : V → V → Prop} [DecidableRel A] (hac : Acyclic A) {a : ℝ} (ha : 0 ≤ a)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    ∃ y : V → ℝ, (∀ v, y v = x v + a * ∑ u with A u v, y u) ∧ ∀ v, 0 ≤ y v := by
  have wf := wf_of_acyclic hac
  set F : ∀ v : V, (∀ u, A u v → ℝ) → ℝ := fun v rec =>
    x v + a * ∑ u : V, if h : A u v then rec u h else 0 with hF
  set y : V → ℝ := wf.fix F with hy
  have hfix : ∀ v, y v = x v + a * ∑ u with A u v, y u := by
    intro v
    rw [sum_filter]
    conv_lhs => rw [hy, wf.fix_eq]
    rfl
  refine ⟨y, hfix, fun v => ?_⟩
  induction v using wf.induction with
  | _ v ih =>
    rw [hfix v]
    exact add_nonneg (hx v)
      (mul_nonneg ha (sum_nonneg (fun u hu => ih u (mem_filter.1 hu).2)))

/-- entrywise domination: the value with `ω = 0` and all weights equal to `w` is the largest -/
theorem resolvent_le_weights {A : V → V → Prop} (hac : Acyclic A) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    (hu : IsUnit (diagonal (fun _ => (d : ℂ)) - weights A w))
    {W : Matrix V V ℂ} (hW : Supported A w W) {z : V → ℂ} (hz : ∀ i, d ≤ ‖z i‖) :
    ‖(diagonal z - W)⁻¹‖ ≤ ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ := by
  classical
  set K := ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ with hK
  refine (inv_bound_of_apriori _ K (norm_nonneg _) (fun y b h => ?_)).2
  obtain ⟨Y, hY, hY0⟩ := exists_solution hac (div_nonneg hw hd.le) (fun v => ‖b v‖ / d)
    (fun v => div_nonneg (norm_nonneg _) hd.le)
  have hle : ∀ v, ‖y v‖ ≤ Y v := by
    intro v
    induction v using (wf_of_acyclic hac).induction with
    | _ v ih =>
      refine (abs_subsolution hd hW hz h v).trans ?_
      rw [hY v]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun u hu => ih u (mem_filter.1 hu).2)) (div_nonneg hw hd.le))
  have h1 := sum_sq_le_of_solution hd hu _ Y hY
  rw [← hK] at h1
  refine (sum_le_sum (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hle v) 2)).trans
    (h1.trans (le_of_eq ?_))
  rw [mul_sum, mul_sum]
  exact sum_congr rfl (fun v _ => by field_simp)

/-- **(D), lower bound.** A directed path with `L` arcs inside the graph forces `M_L/d`. -/
theorem chain_le_resolvent {A : V → V → Prop} (hac : Acyclic A) {d w : ℝ} (hd : 0 < d)
    (hw : 0 ≤ w) (hu : IsUnit (diagonal (fun _ => (d : ℂ)) - weights A w)) {L : ℕ} {p : ℕ → V}
    (hp : IsDiPath A L p) :
    beta 1 (w / d) L / d ≤ ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ := by
  classical
  have ha : 0 ≤ w / d := div_nonneg hw hd.le
  rw [div_le_iff₀ hd, mul_comm]
  refine beta_le_of_wsum le_rfl _ _ _ (mul_nonneg hd.le (norm_nonneg _)) (fun u => ?_)
  have hplain : ∀ f : ℕ → ℝ, wsum 1 L f = ∑ k ∈ range (L + 1), f k := fun f =>
    sum_congr rfl (fun k _ => by
      have : mu 1 L k = 1 := by unfold mu; split_ifs <;> simp
      rw [this, one_mul])
  have hinj : Set.InjOn p (range (L + 1) : Set ℕ) := by
    intro i hi j hj e
    rw [coe_range] at hi hj
    exact hp.2 (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj) e
  set x : V → ℝ := fun v => ∑ k ∈ range (L + 1), if p k = v then |u k| else 0 with hx
  have hx0 : ∀ v, 0 ≤ x v := fun v =>
    sum_nonneg (fun k _ => by split_ifs <;> simp)
  have hxp : ∀ k ∈ range (L + 1), x (p k) = |u k| := by
    intro k hk
    rw [hx]
    refine (sum_eq_single k (fun j hj hne => ?_) (fun h => absurd hk h)).trans (ite_eq_left rfl)
    exact ite_eq_right (fun e => hne (hinj hj hk e))
  have hxout : ∀ v, v ∉ (range (L + 1)).image p → x v = 0 := by
    intro v hv
    refine sum_eq_zero (fun k hk => ite_eq_right (fun e => hv ?_))
    exact mem_image.2 ⟨k, hk, e⟩
  have hxsum : ∑ v, x v ^ 2 = ∑ k ∈ range (L + 1), u k ^ 2 := by
    rw [← sum_subset (subset_univ ((range (L + 1)).image p))
      (fun v _ hv => by rw [hxout v hv]; ring), sum_image hinj]
    exact sum_congr rfl (fun k hk => by rw [hxp k hk, sq_abs])
  obtain ⟨y, hy, hy0⟩ := exists_solution hac ha x hx0
  have hge : ∀ k ≤ L, ∑ j ∈ range (k + 1), (w / d) ^ (k - j) * |u j| ≤ y (p k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hy (p 0), hxp 0 (mem_range.2 (by omega))]
      simp only [zero_add, sum_range_one, Nat.sub_self, pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg ha (sum_nonneg (fun _ _ => hy0 _)))
    | succ k ih =>
      intro hk
      have e : ∑ j ∈ range (k + 1 + 1), (w / d) ^ (k + 1 - j) * |u j|
          = |u (k + 1)| + w / d * ∑ j ∈ range (k + 1), (w / d) ^ (k - j) * |u j| := by
        rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, mul_sum (range (k + 1))]
        congr 1
        refine sum_congr rfl (fun j hj => ?_)
        rw [mem_range] at hj
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
        ring
      rw [e, hy (p (k + 1)), hxp (k + 1) (mem_range.2 (by omega))]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((ih (by omega)).trans ?_) ha)
      exact single_le_sum (f := y) (fun i _ => hy0 i)
        (mem_filter.2 ⟨mem_univ _, hp.1 k (by omega)⟩)
  have hrun : ∀ k ∈ range (L + 1), runT 1 (w / d) L u k ^ 2 ≤ y (p k) ^ 2 := by
    intro k hk
    have hk' : k ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have e : runT 1 (w / d) L u k = ∑ j ∈ range (k + 1), (w / d) ^ (k - j) * u j := by
      rw [runT, Nat.cast_one, ite_self, one_mul, sum_range_succ, Nat.sub_self, pow_zero, one_mul,
        add_comm]
    have h1 : |runT 1 (w / d) L u k| ≤ y (p k) := by
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hge k hk'))
      exact sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg ha _)])
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at this
  have h := sum_sq_le_of_solution hd hu x y hy
  rw [hxsum] at h
  rw [hplain, hplain]
  refine (sum_le_sum hrun).trans (le_trans ?_ h)
  rw [← sum_image (f := fun v => y v ^ 2) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end PathsD

/-- on an oriented path every choice of phases is equivalent to nonnegative weights -/
lemma weights_le_resolvent {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Prop} (hop : IsOrientedPath A)
    {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hW : FullWeight A w W) :
    ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖
      ≤ ‖(diagonal (fun _ => (d : ℂ)) - W)⁻¹‖ := by
  classical
  have hac := orientedPath_acyclic hop
  have hcl := orientedPath_inClass hop
  have hd' : ∀ i : Fin (n + 1), d ≤ ‖(d : ℂ)‖ := fun _ => by simp [abs_of_pos hd]
  have hc : ∀ {W' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}, Supported A w W' →
      IsUnit (diagonal (fun _ => (d : ℂ)) - W') := by
    intro W' hW'
    refine (gain_bound (L := n + 1) (by omega : 1 ≤ 2) (by omega) hac hcl (fun m p hp => ?_)
      hd hw hW' hd').1
    have h1 := Finset.card_le_card_of_injOn (s := range (m + 1))
      (t := (univ : Finset (Fin (n + 1)))) p (fun _ _ => mem_univ _)
      (fun i hi j hj e => by
        rw [coe_range] at hi hj
        exact hp.2 (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj) e)
    rw [card_range, card_univ, Fintype.card_fin] at h1
    omega
  -- the gauge
  obtain ⟨s, hs1, hs⟩ : ∃ s : Fin (n + 1) → ℂ, (∀ i, ‖s i‖ = 1) ∧
      ∀ i j, A j i → W i j * s j = w * s i := by
    rcases hw.eq_or_lt with h0 | hpos
    · refine ⟨fun _ => 1, fun _ => by simp, fun i j h => ?_⟩
      have : W i j = 0 := norm_eq_zero.1 (by rw [hW.1 i j h, ← h0])
      simp [this, ← h0]
    have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hwn : ‖(w : ℂ)‖ = w := by simp [abs_of_pos hpos]
    set W' : ℕ → ℕ → ℂ := fun i j =>
      if h : i < n + 1 ∧ j < n + 1 then W ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with hW'
    set A' : ℕ → ℕ → Prop := fun i j => ∃ h : i < n + 1 ∧ j < n + 1, A ⟨i, h.1⟩ ⟨j, h.2⟩ with hA'
    set s : ℕ → ℂ := fun m => Nat.rec (motive := fun _ => ℂ) 1
      (fun p sp => if A' p (p + 1) then W' (p + 1) p / w * sp else w / W' p (p + 1) * sp) m with hs
    have hsucc : ∀ p, s (p + 1)
        = if A' p (p + 1) then W' (p + 1) p / w * s p else w / W' p (p + 1) * s p := fun p => rfl
    have harc : ∀ p (hp : p < n), (A' p (p + 1) → ‖W' (p + 1) p‖ = w) ∧
        (¬ A' p (p + 1) → ‖W' p (p + 1)‖ = w ∧ A' (p + 1) p) := by
      intro p hp
      have h1 : p < n + 1 := by omega
      have h2 : p + 1 < n + 1 := by omega
      have e1 : W' (p + 1) p = W ⟨p + 1, h2⟩ ⟨p, h1⟩ := dite_eq_left ⟨h2, h1⟩
      have e2 : W' p (p + 1) = W ⟨p, h1⟩ ⟨p + 1, h2⟩ := dite_eq_left ⟨h1, h2⟩
      constructor
      · rintro ⟨_, h⟩
        rw [e1]; exact hW.1 _ _ h
      · intro h
        have h3 : A ⟨p + 1, h2⟩ ⟨p, h1⟩ := by
          rcases (hop.1 ⟨p, h1⟩ ⟨p + 1, h2⟩).2 (Or.inl rfl) with h4 | h4
          · exact absurd ⟨⟨h1, h2⟩, h4⟩ h
          · exact h4
        exact ⟨by rw [e2]; exact hW.1 _ _ h3, ⟨⟨h2, h1⟩, h3⟩⟩
    have hsn : ∀ p ≤ n, ‖s p‖ = 1 := by
      intro p
      induction p with
      | zero => intro _; change ‖(1 : ℂ)‖ = 1; simp
      | succ p ih =>
        intro hp
        rw [hsucc]
        split_ifs with h
        · rw [norm_mul, norm_div, (harc p (by omega)).1 h, hwn, div_self hpos.ne', one_mul,
            ih (by omega)]
        · rw [norm_mul, norm_div, ((harc p (by omega)).2 h).1, hwn, div_self hpos.ne', one_mul,
            ih (by omega)]
    refine ⟨fun i => s i.val, fun i => hsn _ (Nat.lt_succ_iff.1 i.isLt), fun i j h => ?_⟩
    have eW : ∀ a b : Fin (n + 1), W' a.val b.val = W a b := fun a b =>
      dite_eq_left ⟨a.isLt, b.isLt⟩
    rcases (hop.1 j i).1 (Or.inl h) with e | e
    · have hA : A' j.val (j.val + 1) := by
        rw [e]; exact ⟨⟨j.isLt, i.isLt⟩, h⟩
      simp only
      rw [← e, hsucc, ite_eq_left hA, e, eW]
      field_simp
    · have hA : ¬ A' i.val (i.val + 1) := by
        rw [e]
        rintro ⟨_, h'⟩
        exact hop.2 _ _ h h'
      have hne : W i j ≠ 0 := by
        intro h0
        have := hW.1 i j h
        rw [h0, norm_zero] at this
        exact hpos.ne this
      simp only
      rw [← e, hsucc, ite_eq_right hA, e, eW]
      field_simp
  refine (inv_bound_of_apriori _ _ (norm_nonneg _) (fun y b h => ?_)).2
  set M := diagonal (fun _ => (d : ℂ)) - W with hM
  have hMs : M *ᵥ (fun i => s i * y i) = fun i => s i * b i := by
    funext i
    rw [← h, hM, sub_mulVec, sub_mulVec, Pi.sub_apply, Pi.sub_apply, mulVec_diagonal,
      mulVec_diagonal, weights_mulVec, mul_sub]
    congr 1
    · ring
    · rw [mulVec, dotProduct, mul_sum, mul_sum, sum_filter]
      refine sum_congr rfl (fun j _ => ?_)
      split_ifs with hA
      · rw [← mul_assoc, hs i j hA]; ring
      · rw [hW.2 i j hA, zero_mul]
  have hsy : (fun i => s i * y i) = M⁻¹ *ᵥ fun i => s i * b i := by
    rw [← hMs, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 (hc hW.supported)), one_mulVec]
  have h1 := sum_normSq_mulVec_le M⁻¹ (fun i => s i * b i)
  rw [← hsy] at h1
  simpa only [norm_mul, hs1, one_mul] using h1

/-- **(D)** Oriented paths (`Δ = 2`) with `|W_e| = w` and all damping equal to `d`, `L ≥ 1` the number
of arcs of a longest directed path. With `M_L = ‖(I - aJ)⁻¹‖`, `a = w/d`:
the supremum over `ω` is attained at `ω = 0` and equals `‖(dI - |W|)⁻¹‖`, and
`M_L/d ≤ ‖(dI - |W|)⁻¹‖ ≤ β_{L,2}(a)/d ≤ 2 M_L/d`. -/
theorem oriented_path {n L : ℕ} (hL : 1 ≤ L) {A : Fin (n + 1) → Fin (n + 1) → Prop}
    (hop : IsOrientedPath A) (hpaths : PathsAtMost A L) (hex : ∃ p, IsDiPath A L p) {d w : ℝ}
    (hd : 0 < d) (hw : 0 ≤ w) {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hW : FullWeight A w W) :
    (∀ ω : ℝ, IsUnit (diagonal (fun _ => Complex.I * ω + (d : ℂ)) - W)) ∧
    IsUnit (diagonal (fun _ => (d : ℂ)) - weights A w) ∧
    IsGreatest (Set.range fun ω : ℝ =>
        ‖(diagonal (fun _ => Complex.I * ω + (d : ℂ)) - W)⁻¹‖)
      ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ ∧
    chainGain (w / d) L / d ≤ ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ ∧
    ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ ≤ beta 2 (w / d) L / d ∧
    beta 2 (w / d) L / d ≤ 2 * chainGain (w / d) L / d := by
  have hac := orientedPath_acyclic hop
  have hcl := orientedPath_inClass hop
  have ha : 0 ≤ w / d := div_nonneg hw hd.le
  have hdd : ∀ i : Fin (n + 1), d ≤ ‖(d : ℂ)‖ := fun _ => by simp [abs_of_pos hd]
  have hA := gain_bound (by omega : 1 ≤ 2) hL hac hcl hpaths hd hw (supported_weights A hw)
    (z := fun _ => (d : ℂ)) hdd
  have hle : ∀ ω : ℝ, ‖(diagonal (fun _ => Complex.I * ω + (d : ℂ)) - W)⁻¹‖
      ≤ ‖(diagonal (fun _ => (d : ℂ)) - weights A w)⁻¹‖ := by
    intro ω
    refine resolvent_le_weights hac hd hw hA.1 hW.supported (fun i => ?_)
    refine (le_abs_self _).trans ?_
    simpa using Complex.abs_re_le_norm (Complex.I * ω + d)
  have hunit : ∀ ω : ℝ, IsUnit (diagonal (fun _ => Complex.I * ω + (d : ℂ)) - W) := fun ω =>
    (resolvent_bound (by omega : 1 ≤ 2) hL hac hcl hpaths hd hw hW.supported (fun _ => d)
      (fun _ => le_rfl) ω).1
  refine ⟨hunit, hA.1, ⟨⟨0, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · have h0 := hle 0
    simp only [Complex.ofReal_zero, mul_zero, zero_add] at h0 ⊢
    exact le_antisymm h0 (weights_le_resolvent hop hd hw hW)
  · rintro _ ⟨ω, rfl⟩
    exact hle ω
  · obtain ⟨p, hp⟩ := hex
    rw [chainGain_eq_beta]
    exact chain_le_resolvent hac hd hw hA.1 hp
  · rw [← betaMax_eq (by omega : 1 ≤ 2) ha (Or.inl le_rfl) hL]
    exact hA.2
  · rw [chainGain_eq_beta]
    refine div_le_div_of_nonneg_right ?_ hd.le
    exact_mod_cast (beta_one_le_beta (by omega : 1 ≤ 2) ha L).2

/-! ### The ratio `β_{L,2}/M_L` for long chains -/

open Filter Topology

/-- for `0 ≤ a < 1` the ratio `β_{L,2}/M_L` tends to `1` (in the proof both `M_L` and `β_{L,2}` tend
to `1/(1-a)`) -/
theorem ratio_tendsto_of_lt_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun L => beta 2 a L / chainGain a L) atTop (𝓝 1) := by
  have h1a : 0 < 1 - a := by linarith
  set g : ℕ → ℝ := fun k => ((1 - a ^ (k + 1)) / (1 - a)) ^ 2 with hg
  have hglim : Tendsto g atTop (𝓝 ((1 / (1 - a)) ^ 2)) := by
    have h1 : Tendsto (fun k => a ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).comp (tendsto_add_atTop_nat 1)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).div_const (1 - a)
    rw [sub_zero] at h2
    exact h2.pow 2
  have hces := (Filter.Tendsto.cesaro hglim).comp (tendsto_add_atTop_nat 1)
  have hsq : Tendsto (fun L : ℕ => √(((L + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (L + 1), g i)) atTop
      (𝓝 (1 / (1 - a))) := by
    have h2 := hces.sqrt
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hlow : ∀ L, √(((L + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (L + 1), g i) ≤ beta 1 a L := by
    intro L
    have h := wsum_runT_le le_rfl a L (fun _ => 1)
    have hplain : ∀ f : ℕ → ℝ, wsum 1 L f = ∑ k ∈ range (L + 1), f k := fun f =>
      sum_congr rfl (fun k _ => by
        have : mu 1 L k = 1 := by unfold mu; split_ifs <;> simp
        rw [this, one_mul])
    have hr : ∀ k, runT 1 a L (fun _ => 1) k = (1 - a ^ (k + 1)) / (1 - a) := by
      intro k
      have e : runT 1 a L (fun _ => 1) k = ∑ j ∈ range (k + 1), a ^ (k - j) := by
        rw [runT, Nat.cast_one, ite_self, one_mul, sum_range_succ, Nat.sub_self, pow_zero, add_comm]
        simp only [mul_one]
      have e2 : ∑ j ∈ range (k + 1), a ^ (k - j) = ∑ j ∈ range (k + 1), a ^ j := by
        rw [← sum_range_reflect (fun j => a ^ j) (k + 1)]
        simp only [Nat.add_sub_cancel]
      rw [e, e2, geom_sum_eq ha1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hplain, hplain] at h
    simp only [hr, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    have h1 : ((L + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (L + 1), g i ≤ beta 1 a L ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have h1 : Tendsto (fun L => beta 1 a L) atTop (𝓝 (1 / (1 - a))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq tendsto_const_nhds
      (Eventually.of_forall hlow) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (beta_one_le_beta (by omega : 1 ≤ 2) ha L).1.trans (beta_two_le ha ha1 hL)
  have h2 : Tendsto (fun L => beta 2 a L) atTop (𝓝 (1 / (1 - a))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      (Eventually.of_forall (fun L => (beta_one_le_beta (by omega : 1 ≤ 2) ha L).1)) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact beta_two_le ha ha1 hL
  have h3 := h2.div h1 (show (1 / (1 - a)) ≠ 0 by positivity)
  rw [div_self (show (1 / (1 - a)) ≠ 0 by positivity)] at h3
  simp only [chainGain_eq_beta]
  exact h3

/-- the growth rate for `a > 1`: `β_{L,Δ}/a^L → Δ + 1/(a² - 1)` -/
theorem beta_div_pow_tendsto {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun L => beta Δ a L / a ^ L) atTop (𝓝 (Δ + 1 / (a ^ 2 - 1))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  set q : ℝ := (a ^ 2)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (by norm_num))
  -- partial sums
  set T : ℕ → ℝ := fun h => Δ + ∑ j ∈ range h, q ^ (j + 1) with hT
  have hTlim : Tendsto T atTop (𝓝 (Δ + 1 / (a ^ 2 - 1))) := by
    have h1 : HasSum (fun j => q ^ (j + 1)) (1 / (a ^ 2 - 1)) := by
      have h2 := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
      have e : q * (1 - q)⁻¹ = 1 / (a ^ 2 - 1) := by
        have h3 : a ^ 2 - 1 ≠ 0 := by nlinarith
        rw [hq]; field_simp
      rw [e] at h2
      simpa only [pow_succ'] using h2
    exact tendsto_const_nhds.add h1.tendsto_sum_nat
  -- the weights `c_j = C_j a^{-j}`
  have hcsq : ∀ (L : ℕ) (j : Fin (L + 1)),
      (endC Δ L j * (a ^ (j : ℕ))⁻¹) ^ 2 = endC Δ L j ^ 2 * q ^ (j : ℕ) := by
    intro L j
    rw [mul_pow, hq, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ)]
  have hrev : ∀ (L : ℕ) (k : Fin (L + 1)), endC Δ L k = endC Δ L k.rev := by
    intro L k
    have h1 := k.isLt
    have : ((k : ℕ) = 0 ∨ (k : ℕ) = L) ↔ ((k.rev : ℕ) = 0 ∨ (k.rev : ℕ) = L) := by
      rw [Fin.val_rev]; omega
    simp only [endC, this]
  have hpow : ∀ (L : ℕ) (k j : Fin (L + 1)), (j : ℕ) ≤ k →
      a ^ ((k : ℕ) - j) = a ^ L * (a ^ (k.rev : ℕ))⁻¹ * (a ^ (j : ℕ))⁻¹ := by
    intro L k j h
    have h1 := k.isLt
    have e : a ^ L = a ^ ((k : ℕ) - j) * a ^ (k.rev : ℕ) * a ^ (j : ℕ) := by
      rw [← pow_add, ← pow_add, Fin.val_rev]
      congr 1; omega
    rw [e]
    field_simp
  -- upper bound by a rank-one matrix
  have hup : ∀ L, 1 ≤ L → beta Δ a L ≤ a ^ L * (T L + Δ * q ^ L) := by
    intro L hL
    set c : Fin (L + 1) → ℝ := fun j => endC Δ L j * (a ^ (j : ℕ))⁻¹ with hc
    have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg (endC_nonneg _ _ _) (by positivity)
    have hS : ∑ j, c j ^ 2 = T (L - 1) + Δ * q ^ L := by
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have e0 : c 0 ^ 2 = Δ := by
        simp [hc, endC, Real.sq_sqrt (Nat.cast_nonneg _)]
      have e1 : ∀ i : Fin m, c i.castSucc.succ ^ 2 = q ^ ((i : ℕ) + 1) := by
        intro i
        have h1 := i.isLt
        have h2 : endC Δ (m + 1) i.castSucc.succ = 1 := by
          rw [endC, ite_eq_right]
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        rw [hc, hcsq, h2, one_pow, one_mul, Fin.val_succ, Fin.val_castSucc]
      have e2 : c (Fin.last m).succ ^ 2 = Δ * q ^ (m + 1) := by
        have h2 : endC Δ (m + 1) (Fin.last m).succ = √(Δ : ℝ) := by
          rw [endC, ite_eq_left]
          right; simp
        rw [hc, hcsq, h2, Real.sq_sqrt (Nat.cast_nonneg _), Fin.val_succ, Fin.val_last]
      rw [e0, e2, sum_congr rfl (fun i _ => e1 i),
        Fin.sum_univ_eq_sum_range (fun i => q ^ (i + 1)), hT]
      simp only [Nat.add_sub_cancel]
      ring
    have hTmono : T (L - 1) ≤ T L := by
      refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (by omega)) (fun _ _ _ => by positivity))
    have h1 : beta Δ a L ≤ a ^ L * ∑ j, c j ^ 2 := by
      refine le_trans (b := ‖(Matrix.of fun k j : Fin (L + 1) => a ^ L * c k.rev * c j)‖) ?_ ?_
      · refine norm_le_of_le_submatrix _ _ id id Function.injective_id Function.injective_id
          (betaMatrix_nonneg Δ ha0.le L) (fun k j => ?_)
        simp only [id, of_apply]
        have e : a ^ L * c k.rev * c j
            = endC Δ L k * (a ^ L * (a ^ (k.rev : ℕ))⁻¹ * (a ^ (j : ℕ))⁻¹) * endC Δ L j := by
          rw [hc]; simp only []; rw [← hrev]; ring
        rw [e, betaMatrix_apply]
        rcases lt_trichotomy (j : ℕ) k with h | h | h
        · rw [ite_eq_right (by rintro rfl; omega), ite_eq_left h, zero_add, hpow L k j h.le]
        · have : k = j := Fin.ext h.symm
          subst this
          rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), mul_zero, zero_mul, add_zero, ← hpow L k k le_rfl,
            Nat.sub_self, pow_zero, mul_one]
          have h1 : 1 ≤ endC Δ L k := by
            unfold endC; split_ifs
            · exact Real.one_le_sqrt.2 (by exact_mod_cast hΔ)
            · exact le_rfl
          exact one_le_mul_of_one_le_of_one_le h1 h1
        · rw [ite_eq_right (by rintro rfl; omega), ite_eq_right (by omega), mul_zero, zero_mul, add_zero]
          exact mul_nonneg (mul_nonneg (endC_nonneg _ _ _) (by positivity)) (endC_nonneg _ _ _)
      · refine norm_le_of_sum_sq _ _ (by positivity) (fun v => ?_)
        have e : ∀ k, ((Matrix.of fun k j : Fin (L + 1) => a ^ L * c k.rev * c j) *ᵥ v) k
            = a ^ L * c k.rev * ∑ j, c j * v j := by
          intro k
          rw [mulVec, dotProduct, mul_sum]
          exact sum_congr rfl (fun j _ => by rw [of_apply]; ring)
        have hrs : ∑ k : Fin (L + 1), c k.rev ^ 2 = ∑ k, c k ^ 2 :=
          Equiv.sum_comp Fin.revPerm (fun k => c k ^ 2)
        simp only [e, mul_pow]
        rw [← sum_mul, ← mul_sum, hrs]
        have hcs := sum_mul_sq_le_sq_mul_sq univ c v
        have := mul_le_mul_of_nonneg_left hcs
          (show 0 ≤ (a ^ L) ^ 2 * ∑ k, c k ^ 2 from
            mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))
        linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hS]
    linarith
  -- lower bound by testing on the first half
  have hlow : ∀ L, 1 ≤ L → a ^ L * T ((L - 1) / 2) ≤ beta Δ a L := by
    intro L hL
    set h := (L - 1) / 2 with hh
    have hhL : 2 * h < L := by omega
    set c : Fin (L + 1) → ℝ := fun j => endC Δ L j * (a ^ (j : ℕ))⁻¹ with hc
    have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg (endC_nonneg _ _ _) (by positivity)
    set v : Fin (L + 1) → ℝ := fun j => if (j : ℕ) ≤ h then c j else 0 with hv
    have hv2 : ∑ j, v j ^ 2 = T h := by
      have e : ∀ j : Fin (L + 1), v j ^ 2 = (fun j : ℕ => if j ∈ range (h + 1) then
          (if j = 0 then (Δ : ℝ) else q ^ j) else 0) j := by
        intro j
        simp only [hv, mem_range]
        by_cases hj : (j : ℕ) ≤ h
        · rw [ite_eq_left hj, ite_eq_left (by omega), hc, hcsq]
          by_cases h0 : (j : ℕ) = 0
          · rw [ite_eq_left h0, endC, ite_eq_left (Or.inl h0), Real.sq_sqrt (Nat.cast_nonneg _), h0, pow_zero,
              mul_one]
          · rw [ite_eq_right h0, endC, ite_eq_right (by omega), one_pow, one_mul]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
          ring
      rw [sum_congr rfl (fun j _ => e j), Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        if j ∈ range (h + 1) then (if j = 0 then (Δ : ℝ) else q ^ j) else 0),
        sum_ite_mem, inter_eq_right.2 (range_subset_range.2 (by omega)), sum_range_succ']
      simp only [Nat.add_one_ne_zero, ite_false, ite_true, hT]
      rw [add_comm]
    have hT0 : 0 < T h := by
      have h1 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      have h2 : 0 ≤ ∑ j ∈ range h, q ^ (j + 1) := sum_nonneg (fun _ _ => by positivity)
      simp only [hT]; linarith
    have hcomp : ∀ k : Fin (L + 1), a ^ L * T h * v k.rev ≤ (betaMatrix Δ a L *ᵥ v) k := by
      intro k
      simp only [mulVec, dotProduct]
      have hMv : 0 ≤ ∑ j, betaMatrix Δ a L k j * v j := by
        refine sum_nonneg (fun j _ => mul_nonneg (betaMatrix_nonneg Δ ha0.le L k j) ?_)
        simp only [hv]; split_ifs
        exacts [hc0 j, le_rfl]
      by_cases hk : (k.rev : ℕ) ≤ h
      swap
      · simp only [hv, ite_eq_right hk, mul_zero]; exact hMv
      have hvk : v k.rev = c k.rev := by simp only [hv, ite_eq_left hk]
      rw [hvk, ← hv2, mul_sum, sum_mul]
      refine sum_le_sum (fun j _ => ?_)
      by_cases hj : (j : ℕ) ≤ h
      swap
      · have : v j = 0 := by simp only [hv, ite_eq_right hj]
        simp [this]
      have hvj : v j = c j := by simp only [hv, ite_eq_left hj]
      have hjk : (j : ℕ) < k := by
        rw [Fin.val_rev] at hk
        have := k.isLt
        omega
      rw [hvj]
      have e : a ^ L * c j ^ 2 * c k.rev
          = endC Δ L k * a ^ ((k : ℕ) - j) * endC Δ L j * c j := by
        rw [hpow L k j hjk.le, hc]
        simp only []
        rw [← hrev]
        ring
      rw [e, betaMatrix_apply, ite_eq_left hjk, ite_eq_right (by rintro rfl; omega), zero_add]
    have h1 := sum_sq_mulVec_le (betaMatrix Δ a L) v
    have h2 : (a ^ L * T h) ^ 2 * T h ≤ ∑ k, (betaMatrix Δ a L *ᵥ v) k ^ 2 := by
      have h3 : ∑ k : Fin (L + 1), v k.rev ^ 2 = T h := by
        rw [← hv2]; exact Equiv.sum_comp Fin.revPerm (fun k => v k ^ 2)
      calc (a ^ L * T h) ^ 2 * T h = ∑ k : Fin (L + 1), (a ^ L * T h * v k.rev) ^ 2 := by
            simp only [mul_pow (a ^ L * T h)]
            rw [← mul_sum univ (fun k : Fin (L + 1) => v k.rev ^ 2), h3]
        _ ≤ _ := by
            refine sum_le_sum (fun k _ => pow_le_pow_left₀ ?_ (hcomp k) 2)
            refine mul_nonneg (mul_nonneg (by positivity) hT0.le) ?_
            simp only [hv]; split_ifs
            exacts [hc0 _, le_rfl]
    rw [hv2] at h1
    have h4 : (a ^ L * T h) ^ 2 ≤ beta Δ a L ^ 2 := le_of_mul_le_mul_right (h2.trans h1) hT0
    exact (abs_le_of_sq_le_sq' h4 (norm_nonneg _)).2
  have hhalf : Tendsto (fun L : ℕ => (L - 1) / 2) atTop atTop := by
    refine tendsto_atTop_atTop.2 (fun b => ⟨2 * b + 1, fun L hL => ?_⟩)
    omega
  have hupl : Tendsto (fun L => T L + Δ * q ^ L) atTop (𝓝 (Δ + 1 / (a ^ 2 - 1))) := by
    have := hTlim.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (Δ : ℝ))
    rwa [mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hTlim.comp hhalf) hupl ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    rw [Function.comp_apply, le_div_iff₀ (pow_pos ha0 L), mul_comm]
    exact hlow L hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    rw [div_le_iff₀ (pow_pos ha0 L), mul_comm]
    exact hup L hL

/-- for `a > 1` the ratio `β_{L,2}/M_L` tends to `2 - 1/a²` -/
theorem ratio_tendsto_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun L => beta 2 a L / chainGain a L) atTop (𝓝 (2 - 1 / a ^ 2)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h3 : 0 < a ^ 2 - 1 := by nlinarith
  have h1 := beta_div_pow_tendsto (Δ := 1) le_rfl ha
  have h2 := beta_div_pow_tendsto (Δ := 2) (by omega) ha
  have h4 := h2.div h1 (by positivity)
  have e : (((2 : ℕ) : ℝ) + 1 / (a ^ 2 - 1)) / (((1 : ℕ) : ℝ) + 1 / (a ^ 2 - 1))
      = 2 - 1 / a ^ 2 := by
    have h5 : a ^ 2 - 1 + 1 ≠ 0 := by rw [sub_add_cancel]; positivity
    push_cast
    field_simp
    ring
  rw [e] at h4
  refine h4.congr (fun L => ?_)
  rw [Pi.div_apply, chainGain_eq_beta, div_div_div_cancel_right₀ (pow_ne_zero L ha0.ne')]

/-- **(D)** The factor `2` cannot be lowered, already among oriented paths with `L = 1`. -/
theorem factor_two_sharp (c : ℝ) (hc : c < 2) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ K, 1 ≤ K ∧ c * chainGain a 1 < ‖(zigMatrix K 1 1 a)⁻¹‖ := by
  have h2c : 0 < 2 - c := by linarith
  set a : ℝ := |c / (2 - c)| + 2 with ha
  have ha2 : 2 ≤ a := by rw [ha]; linarith [abs_nonneg (c / (2 - c))]
  have ha0 : 0 ≤ a := by linarith
  have haa : c < a ^ 2 * (2 - c) := by
    have h1 : c / (2 - c) < a ^ 2 := by
      have h2 := le_abs_self (c / (2 - c))
      nlinarith
    rwa [div_lt_iff₀ h2c] at h1
  refine ⟨a, ha0, ?_⟩
  have hb2 : 2 * a ≤ beta 2 a 1 := by
    rw [beta_one_eq (by norm_num) ha0]
    have h1 : a ≤ √(1 + (((2 : ℕ) : ℝ) * a / 2) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      nlinarith
    push_cast at h1 ⊢
    linarith
  have hb1 : chainGain a 1 ≤ a + 1 / a := by
    rw [chainGain_eq_beta, beta_one_eq le_rfl ha0]
    have h1 : √(1 + (((1 : ℕ) : ℝ) * a / 2) ^ 2) ≤ a / 2 + 1 / a := by
      rw [Real.sqrt_le_left (by positivity), Nat.cast_one, one_mul]
      have e : (a / 2 + 1 / a) ^ 2 = (a / 2) ^ 2 + 1 + (1 / a) ^ 2 := by
        have : a ≠ 0 := by positivity
        field_simp
        ring
      nlinarith [sq_nonneg (1 / a)]
    push_cast at h1 ⊢
    linarith
  have hlt : c * chainGain a 1 < beta 2 a 1 := by
    have hM : 0 ≤ chainGain a 1 := norm_nonneg _
    rcases le_or_gt c 0 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h hM
      linarith
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb1 h.le) (lt_of_lt_of_le ?_ hb2)
      have ha' : 0 < a := by linarith
      rw [show c * (a + 1 / a) = c * (a ^ 2 + 1) / a by field_simp, div_lt_iff₀ ha']
      nlinarith
  have := zigzag_approach (l := 1) le_rfl (d := 1) (w := a) one_pos ha0 (c * chainGain a 1)
    (by rwa [div_one])
  simpa only [div_one] using this

end AppliedTheorems.OrientedGain
