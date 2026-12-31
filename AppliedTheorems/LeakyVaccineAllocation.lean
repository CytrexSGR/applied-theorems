import Mathlib

/-!
# Greedy vaccination by exposure index is exactly optimal at high reproduction numbers

## Source
N. Gavish and G. Katriel, "Optimal vaccination at high reproductive numbers: sharp transitions and
counter-intuitive allocations", arXiv:2202.03909v1, Conjecture 1 (section 2). Journal version:
Proc. R. Soc. B 289:20221525 (2022), where it is Conjecture 5.1 and the allocation is formula (3.3).
Equation numbers below are those of arXiv v1. Theorem 1 of v1 gives near-optimality of the greedy
allocation `v*` of formula (3), Theorem 2 gives exact optimality for two homogeneously mixing
groups, and Conjecture 1 asserts exact optimality in general. The source orders the groups by
`e 1 <= e 2 <= ... <= e n`; the journal version (Theorem 3.1) has the same non-strict ordering.

## The model
There are `n` groups with population fractions `N j > 0` summing to 1, mean contact numbers
`C j k >= 0`, susceptibilities `sigma j > 0` and infectivities `eta k > 0`. Put
`D j k = sigma j * eta k * C j k / N k` and `e j = sigma j * sum_k C j k * eta k` (exposure index).
A vaccine is leaky: it multiplies susceptibility by `eps` with `0 < eps < 1`. An allocation `v` with
coverage `c` satisfies `0 <= v j <= N j` and `sum v = c`. The attack sizes `z j > 0` solve the final
size equations (12) with `r = beta / gamma`, and `Z = sum z`. The reproduction number is proportional
to `beta`, so "for sufficiently large R0" is read as "for all sufficiently large beta". The greedy
allocation fills the groups in the order of their labels until the vaccine is used up. The source
normalises `sigma 1 = eta 1 = 1`; this is not used here, and neither is reciprocity of contacts.

The assumption `0 < e j` is added. Without it a positive final size solution does not exist. The
conjecture itself also needs it: a group with `e j = 0` is never infected, but the greedy allocation
serves it first and can waste doses there (a direct argument, not formalised here).

## What is proved
* `conjecture1_distinct`: assume `0 < e j` and `e` strictly increasing (pairwise distinct exposure
  indices, labelled in increasing order). For every `gamma > 0` and `0 < eps < 1` there is `beta0`,
  the same for all coverages `c` in `[0, 1]`, such that for all `beta >= beta0`: every feasible
  allocation has exactly one positive final size solution, `v*` is feasible, and `Z(v*) < Z(v)` for
  every other feasible `v`. So `v*` is the unique minimiser. This holds for any number of groups and
  any nonnegative contact matrix with `e j > 0`.
* `optimal_of_separated`: assume `0 < e j`. For every `gamma > 0` and `0 < eps < 1` there is `beta0`
  such that for all `beta >= beta0` every allocation with `0 <= v <= N` has exactly one positive
  final size solution, and every allocation `g` in which each group receiving vaccine is strictly
  less exposed than each other group that is not fully vaccinated (`Separated`) is the unique
  minimiser among the allocations with the same coverage. So ties between exposure indices are
  harmless when they do not straddle the boundary between vaccinated and not fully vaccinated groups.

## What is refuted
The statement with the source's non-strict ordering `e 1 <= e 2 <= ...` is false. Distinct exposure
indices, or at least no tie across the boundary, are needed. Whether the authors meant to include
ties is not known to us.
* `conjecture1_false_with_ties`: it is not true that for all models with `0 < e j` and `e` non-
  decreasing, all `gamma > 0`, `0 < eps < 1`, there is `beta0` beyond which `v*` has an attack rate
  no larger than that of any feasible allocation.
* `tie_counterexample` (with `tie_properties`): two groups, `N = (3/5, 2/5)`,
  `C = [[9/5, 1/5], [3/10, 17/10]]`, `sigma = eta = 1`, all contacts positive and reciprocal,
  `e = (2, 2)`, `eps = 1/2`, coverage `1/5`. For all large `beta` the allocation `(0, 1/5)` has a
  strictly smaller attack rate than `v* = (1/5, 0)`. This refutes one of the two orders of the tie.
* `symmetric_tie_counterexample` (with `sym_counterexample`, `sym_properties`, `sym_swap`): two
  groups, `N = (1/2, 1/2)`, `C = [[1/2, 3/2], [3/2, 1/2]]`, `sigma = eta = 1`, `e = (2, 2)`,
  `eps = 1/2`, coverage `1/5`. For all large `beta` the even split `(1/10, 1/10)` has a strictly
  smaller attack rate than both `(1/5, 0)` and `(0, 1/5)`, which are the greedy allocations under
  the two labellings. So here no way of breaking the tie makes formula (3) optimal.

## What is not proved
No explicit value of `beta0` is given. With ties across the boundary no optimal allocation is
identified in general. The proportionality of the reproduction number (a spectral radius) to `beta`
and the differential equations behind (12) are not formalised.

## Proof idea
Write `w j = N j - z j`. For large `r` there is a solution `w` in the small box
`0 <= w j <= N j * exp (- eps r m / 2)`, found by monotone iteration from 0, where `m > 0` is a lower
bound of the exposure indices. Positive solutions are unique by strict concavity, for every `r > 0`.
To compare `g` with `v`, split `w(g) - w(v)` into the direct effect `(g j - v j) * a j`, where
`a j = exp (- eps r L j) - exp (- r L j)` is evaluated at `w(v)`, and a feedback term through the
exposures `L j`. Since `sum (g - v) = 0` and `a i >= 4 a j` whenever `e i < e j` and `r` is large,
the direct effect is positive and at least a third of its absolute sum, while the feedback is small
compared with that sum. No derivatives and no compactness argument are needed.
The counterexamples compare second order terms `r x^2 v^T D v / 2` with `x = exp (-r)`.

## Known before
* The source proves near-optimality (Theorem 1) for general `n`, and exact optimality for two
  homogeneously mixing groups (Theorem 2). The journal version still states the general case as a
  conjecture.
* E. Kisdi, J. Theor. Biol. 594 (2024) 111899, doi:10.1016/j.jtbi.2024.111899, section 3, determines
  the exact optimum for every reproduction number in a well-mixed population with any number of
  groups that differ in susceptibility. For large reproduction numbers this is `v*`. So the case
  `C j k = c * N k` with constant `eta`, for any number of groups, was known. General contact
  matrices and infectivities are not covered there.
* The repository google-deepmind/formal-papers-2022, folder arxiv/2202.03909, defines the conjecture
  as a predicate; its README reports a proof only for two-group homogeneous mixing.
* A limited search (which also looked at Penn and Donnelly, Bull. Math. Biol. 2023, and parts of
  Lin and Stone, 2026) found no proof or refutation for a general contact matrix. Some citing works
  and fields were not examined, so no claim of priority is made.
-/

namespace AppliedTheorems.LeakyVaccineAllocation

open Finset Filter Topology Real

/-- Data of the `n` group model of arXiv 2202.03909, section 5. -/
structure Model (n : ℕ) where
  N : Fin n → ℝ
  C : Fin n → Fin n → ℝ
  sigma : Fin n → ℝ
  eta : Fin n → ℝ
  N_pos : ∀ j, 0 < N j
  N_sum : ∑ j, N j = 1
  C_nonneg : ∀ j k, 0 ≤ C j k
  sigma_pos : ∀ j, 0 < sigma j
  eta_pos : ∀ k, 0 < eta k

variable {n : ℕ} (M : Model n)

/-- `D j k = sigma_j eta_k C_jk / N_k`. -/
noncomputable def Model.D (j k : Fin n) : ℝ := M.sigma j * M.eta k * M.C j k / M.N k

/-- Exposure index, formula (1) of the source. -/
noncomputable def Model.e (j : Fin n) : ℝ := M.sigma j * ∑ k, M.C j k * M.eta k

lemma Model.D_nonneg (j k : Fin n) : 0 ≤ M.D j k :=
  div_nonneg (mul_nonneg (mul_nonneg (M.sigma_pos j).le (M.eta_pos k).le) (M.C_nonneg j k))
    (M.N_pos k).le

lemma Model.sum_D_N (j : Fin n) : ∑ k, M.D j k * M.N k = M.e j := by
  unfold Model.e Model.D
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := (M.N_pos k).ne'
  field_simp

/-- Feasible allocations with coverage `c`, the set `V` of formula (21). -/
def Feasible (c : ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ v j ∧ v j ≤ M.N j) ∧ ∑ j, v j = c

/-- `z` is a positive solution of the final size equations (12), with `r = beta / gamma`. -/
def IsFinalSize (r eps : ℝ) (v z : Fin n → ℝ) : Prop :=
  (∀ j, 0 < z j) ∧ ∀ j, M.N j - z j =
    (M.N j - v j) * exp (-(r * ∑ k, M.D j k * z k))
      + v j * exp (-(eps * r * ∑ k, M.D j k * z k))

/-- Population in the groups with index below `m`. -/
def Model.pre (m : ℕ) : ℝ := ∑ k ∈ univ.filter (fun k : Fin n => k.val < m), M.N k

/-- The allocation of formula (3): fill the groups in the order of their index. -/
def Model.greedy (c : ℝ) (j : Fin n) : ℝ := max 0 (min (M.N j) (c - M.pre j.val))

lemma Model.pre_succ (j : Fin n) : M.pre (j.val + 1) = M.pre j.val + M.N j := by
  unfold Model.pre
  have h : univ.filter (fun k : Fin n => k.val < j.val + 1)
      = insert j (univ.filter (fun k : Fin n => k.val < j.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [h, sum_insert (by simp), add_comm]

lemma Model.pre_mono {a b : ℕ} (h : a ≤ b) : M.pre a ≤ M.pre b := by
  unfold Model.pre
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => (M.N_pos k).le)
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  omega

lemma Model.greedy_feasible {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Feasible M c (M.greedy c) := by
  refine ⟨fun j => ⟨le_max_left _ _, max_le (M.N_pos j).le (min_le_left _ _)⟩, ?_⟩
  have key : ∀ j : Fin n, M.greedy c j
      = min c (M.pre (j.val + 1)) - min c (M.pre j.val) := by
    intro j
    have hN := (M.N_pos j).le
    rw [M.pre_succ]
    unfold Model.greedy
    rcases le_total c (M.pre j.val) with h | h
    · rw [min_eq_left h, min_eq_left (show c ≤ M.pre j.val + M.N j by linarith), sub_self]
      exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    · rw [min_eq_right h]
      rcases le_total c (M.pre j.val + M.N j) with h' | h'
      · rw [min_eq_left h', min_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right h', min_eq_left (by linarith), max_eq_right hN]
        ring
  have h0 : M.pre 0 = 0 := by simp [Model.pre]
  have hn : M.pre n = 1 := by
    unfold Model.pre
    rw [filter_true_of_mem (fun k _ => k.isLt), M.N_sum]
  rw [sum_congr rfl fun j _ => key j,
    Fin.sum_univ_eq_sum_range (fun i => min c (M.pre (i + 1)) - min c (M.pre i)),
    sum_range_sub (fun i => min c (M.pre i)), h0, hn, min_eq_left hc1, min_eq_right hc0, sub_zero]

lemma Model.greedy_after {c : ℝ} {i j : Fin n} (hij : i < j) (hi : M.greedy c i < M.N i) :
    M.greedy c j = 0 := by
  have h1 : c - M.pre i.val < M.N i := by
    by_contra h
    rw [not_lt] at h
    unfold Model.greedy at hi
    rw [min_eq_left h, max_eq_right (M.N_pos i).le] at hi
    exact lt_irrefl _ hi
  have h2 : M.pre (i.val + 1) ≤ M.pre j.val := M.pre_mono (by exact hij)
  rw [M.pre_succ] at h2
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

/-! ### Uniqueness of the positive final size solution -/

lemma one_sub_exp_scale {t a : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha : 0 < a) :
    t * (1 - exp (-a)) < 1 - exp (-(t * a)) := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (0 : ℝ))
    (by linarith : (-a) ≠ 0) ht0 (by linarith : (0:ℝ) < 1 - t) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [mul_neg] at h
  linarith

lemma finalSize_le {r eps : ℝ} (hr : 0 < r) (he0 : 0 < eps) {v z z' : Fin n → ℝ}
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j) (hz : IsFinalSize M r eps v z)
    (hz' : IsFinalSize M r eps v z') : ∀ j, z' j ≤ z j := by
  intro j0
  obtain ⟨j, -, hmin⟩ := exists_min_image univ (fun k => z k / z' k) ⟨j0, mem_univ _⟩
  set t := z j / z' j with ht
  suffices h : 1 ≤ t by
    have := le_trans h (hmin j0 (mem_univ _))
    rwa [one_le_div (hz'.1 j0)] at this
  by_contra hlt
  rw [not_le] at hlt
  have ht0 : 0 < t := div_pos (hz.1 j) (hz'.1 j)
  have htz : ∀ k, t * z' k ≤ z k := fun k => by
    have := hmin k (mem_univ _)
    rwa [le_div_iff₀ (hz'.1 k)] at this
  have hzj : t * z' j = z j := by rw [ht, div_mul_cancel₀ _ (hz'.1 j).ne']
  set L := ∑ k, M.D j k * z k with hL
  set L' := ∑ k, M.D j k * z' k with hL'
  have hL'0 : 0 ≤ L' := sum_nonneg fun k _ => mul_nonneg (M.D_nonneg j k) (hz'.1 k).le
  have htL : t * L' ≤ L := by
    rw [hL, hL', mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (htz k) (M.D_nonneg j k)
  have E1 := hz.2 j
  have E2 := hz'.2 j
  rw [← hL] at E1
  rw [← hL'] at E2
  have hL'pos : 0 < L' := by
    rcases hL'0.lt_or_eq with h | h
    · exact h
    · rw [← h] at E2
      simp at E2
      linarith [hz'.1 j]
  have hvj := hv j
  have A : t * (1 - exp (-(r * L'))) < 1 - exp (-(r * L)) := by
    refine lt_of_lt_of_le (one_sub_exp_scale ht0 hlt (mul_pos hr hL'pos)) ?_
    have : t * (r * L') ≤ r * L := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left htL hr.le
    have := exp_le_exp.2 (neg_le_neg this)
    linarith
  have B : t * (1 - exp (-(eps * r * L'))) < 1 - exp (-(eps * r * L)) := by
    refine lt_of_lt_of_le (one_sub_exp_scale ht0 hlt (mul_pos (mul_pos he0 hr) hL'pos)) ?_
    have : t * (eps * r * L') ≤ eps * r * L := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left htL (mul_pos he0 hr).le
    have := exp_le_exp.2 (neg_le_neg this)
    linarith
  have key : t * z' j < z j := by
    have e1 : z j = (M.N j - v j) * (1 - exp (-(r * L))) + v j * (1 - exp (-(eps * r * L))) := by
      linear_combination -E1
    have e2 : z' j = (M.N j - v j) * (1 - exp (-(r * L')))
        + v j * (1 - exp (-(eps * r * L'))) := by
      linear_combination -E2
    rw [e1, e2, mul_add, mul_left_comm, mul_left_comm t (v j)]
    rcases hvj.1.lt_or_eq with h | h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left A.le (by linarith [hvj.2]))
        (mul_lt_mul_of_pos_left B h)
    · rw [← h]
      simp only [sub_zero, zero_mul, add_zero]
      exact mul_lt_mul_of_pos_left A (M.N_pos j)
  exact (lt_irrefl _) (hzj ▸ key)

lemma finalSize_unique {r eps : ℝ} (hr : 0 < r) (he0 : 0 < eps) {v z z' : Fin n → ℝ}
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j) (hz : IsFinalSize M r eps v z)
    (hz' : IsFinalSize M r eps v z') : z = z' :=
  funext fun j => le_antisymm (finalSize_le M hr he0 hv hz' hz j)
    (finalSize_le M hr he0 hv hz hz' j)

/-! ### Existence: escapees `w = N - z` as a fixed point in a small box -/

/-- Exposure of group `j` when the escapees are `w`. -/
noncomputable def Model.L (w : Fin n → ℝ) (j : Fin n) : ℝ := M.e j - ∑ k, M.D j k * w k

noncomputable def Model.F (r eps : ℝ) (v w : Fin n → ℝ) (j : Fin n) : ℝ :=
  (M.N j - v j) * exp (-(r * M.L w j)) + v j * exp (-(eps * r * M.L w j))

/-- The conditions on `r` (and the lower bound `m` of the exposure indices) used below. -/
structure Large (r eps m : ℝ) : Prop where
  r_pos : 0 < r
  eps_pos : 0 < eps
  eps_lt : eps < 1
  m_pos : 0 < m
  m_le : ∀ j, m ≤ M.e j
  half : exp (-(eps * r * (m / 2))) ≤ 1 / 2
  contr : (∑ j, ∑ k, M.N j * M.D j k) * (r * exp (-(eps * r * (m / 2)))) ≤ 1 / 6
  half' : exp (-((1 - eps) * r * (m / 2))) ≤ 1 / 2
  shift : ∀ j, eps * (r * exp (-(eps * r * (m / 2)))) * M.e j ≤ 1
  gap : ∀ i j, M.e i < M.e j → 4 ≤ eps * r * (M.e j - M.e i)

/-- The box `0 <= w <= N * exp (- eps r m / 2)`. -/
def Box (r eps m : ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ w j ∧ w j ≤ M.N j * exp (-(eps * r * (m / 2)))

variable {M} {r eps m : ℝ}

lemma L_bounds (h : Large M r eps m) {w : Fin n → ℝ} (hw : Box M r eps m w) (j : Fin n) :
    M.e j * (1 - exp (-(eps * r * (m / 2)))) ≤ M.L w j ∧ M.L w j ≤ M.e j ∧ m / 2 ≤ M.L w j := by
  set E := exp (-(eps * r * (m / 2))) with hE
  have h1 : ∑ k, M.D j k * w k ≤ M.e j * E := by
    rw [← M.sum_D_N j, sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw k).2 (M.D_nonneg j k)
  have h0 : 0 ≤ ∑ k, M.D j k * w k := sum_nonneg fun k _ => mul_nonneg (M.D_nonneg j k) (hw k).1
  have hej : 0 < M.e j := lt_of_lt_of_le h.m_pos (h.m_le j)
  have h2 : M.e j * E ≤ M.e j * (1 / 2) := mul_le_mul_of_nonneg_left h.half hej.le
  unfold Model.L
  refine ⟨by linarith, by linarith, by linarith [h.m_le j]⟩

lemma exps_le (h : Large M r eps m) {w : Fin n → ℝ} (hw : Box M r eps m w) (j : Fin n) :
    exp (-(r * M.L w j)) ≤ exp (-(eps * r * M.L w j)) ∧
      exp (-(eps * r * M.L w j)) ≤ exp (-(eps * r * (m / 2))) := by
  have hL := (L_bounds h hw j).2.2
  have hr := h.r_pos
  have hm := h.m_pos
  have he := h.eps_pos
  refine ⟨exp_le_exp.2 (neg_le_neg ?_), exp_le_exp.2 (neg_le_neg ?_)⟩
  · have : 0 ≤ r * M.L w j := mul_nonneg hr.le (by linarith)
    rw [mul_assoc]
    exact mul_le_of_le_one_left this h.eps_lt.le
  · exact mul_le_mul_of_nonneg_left hL (mul_pos he hr).le

lemma F_box (h : Large M r eps m) {v w : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j)
    (hw : Box M r eps m w) : Box M r eps m (M.F r eps v w) := by
  intro j
  have h1 := exps_le h hw j
  have hvj := hv j
  refine ⟨add_nonneg (mul_nonneg (by linarith) (exp_pos _).le)
    (mul_nonneg hvj.1 (exp_pos _).le), ?_⟩
  have A := mul_le_mul_of_nonneg_left (h1.1.trans h1.2) (show 0 ≤ M.N j - v j by linarith)
  have B := mul_le_mul_of_nonneg_left h1.2 hvj.1
  calc M.F r eps v w j ≤ (M.N j - v j) * exp (-(eps * r * (m / 2)))
        + v j * exp (-(eps * r * (m / 2))) := add_le_add A B
    _ = M.N j * exp (-(eps * r * (m / 2))) := by ring

lemma F_mono (h : Large M r eps m) {v w w' : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j)
    (hw : ∀ j, w j ≤ w' j) (j : Fin n) : M.F r eps v w j ≤ M.F r eps v w' j := by
  have hr := h.r_pos
  have he := h.eps_pos
  have hL : M.L w' j ≤ M.L w j := by
    unfold Model.L
    have := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_left (hw k) (M.D_nonneg j k)
    linarith
  have hvj := hv j
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by linarith))
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hvj.1)
  · exact mul_le_mul_of_nonneg_left hL hr.le
  · exact mul_le_mul_of_nonneg_left hL (mul_pos he hr).le

lemma F_continuous (r eps : ℝ) (v : Fin n → ℝ) : Continuous (M.F r eps v) := by
  refine continuous_pi fun j => ?_
  unfold Model.F Model.L
  fun_prop

lemma exists_fixed (h : Large M r eps m) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j) :
    ∃ w, Box M r eps m w ∧ M.F r eps v w = w := by
  set s : ℕ → Fin n → ℝ := fun k => (M.F r eps v)^[k] 0 with hs
  have hsucc : ∀ k, s (k + 1) = M.F r eps v (s k) := fun k => by
    simp only [hs, Function.iterate_succ_apply']
  have hbox : ∀ k, Box M r eps m (s k) := by
    intro k
    induction k with
    | zero =>
      intro j
      exact ⟨le_refl _, mul_nonneg (M.N_pos j).le (exp_pos _).le⟩
    | succ k ih => rw [hsucc]; exact F_box h hv ih
  have hmono : ∀ k j, s k j ≤ s (k + 1) j := by
    intro k
    induction k with
    | zero =>
      intro j
      exact (hbox 1 j).1
    | succ k ih =>
      intro j
      rw [hsucc k, hsucc (k+1)]
      exact F_mono h hv ih j
  have hlim : ∀ j, Tendsto (fun k => s k j) atTop (𝓝 (⨆ k, s k j)) := fun j =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hmono k j)
      ⟨M.N j * exp (-(eps * r * (m / 2))), by
        rintro x ⟨k, rfl⟩; exact (hbox k j).2⟩
  set w : Fin n → ℝ := fun j => ⨆ k, s k j with hw
  have ht : Tendsto s atTop (𝓝 w) := tendsto_pi_nhds.2 hlim
  refine ⟨w, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ge_of_tendsto' (hlim j) fun k => (hbox k j).1
  · exact le_of_tendsto' (hlim j) fun k => (hbox k j).2
  · have h1 : Tendsto (fun k => s (k + 1)) atTop (𝓝 w) := ht.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => s (k + 1)) atTop (𝓝 (M.F r eps v w)) := by
      simp only [hsucc]
      exact ((F_continuous r eps v).tendsto w).comp ht
    exact tendsto_nhds_unique h2 h1

lemma finalSize_of_fixed (h : Large M r eps m) {v w : Fin n → ℝ} (hw : Box M r eps m w)
    (hfix : M.F r eps v w = w) : IsFinalSize M r eps v (fun j => M.N j - w j) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have h1 := (hw j).2
    have h2 := mul_le_mul_of_nonneg_left h.half (M.N_pos j).le
    have := M.N_pos j
    linarith
  · have hL : ∑ k, M.D j k * (M.N k - w k) = M.L w j := by
      unfold Model.L
      rw [← M.sum_D_N j, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hL, sub_sub_cancel]
    exact (congrFun hfix j).symm

/-! ### The comparison with the greedy allocation -/

/-- Gain in escapees per unit of vaccine moved into group `j`. -/
noncomputable def Model.gain (M : Model n) (r eps : ℝ) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  exp (-(eps * r * M.L w j)) - exp (-(r * M.L w j))

lemma gain_bounds (h : Large M r eps m) {w : Fin n → ℝ} (hw : Box M r eps m w) (j : Fin n) :
    exp (-(eps * r * M.e j)) / 2 ≤ M.gain r eps w j ∧
      M.gain r eps w j ≤ exp (-(eps * r * (M.e j * (1 - exp (-(eps * r * (m / 2))))))) := by
  have hL := L_bounds h hw j
  have hr := h.r_pos
  have he := h.eps_pos
  have h1e : 0 ≤ 1 - eps := by linarith [h.eps_lt]
  unfold Model.gain
  constructor
  · have hsplit : exp (-(r * M.L w j))
        = exp (-(eps * r * M.L w j)) * exp (-((1 - eps) * r * M.L w j)) := by
      rw [← exp_add]; ring_nf
    have hhalf : exp (-((1 - eps) * r * M.L w j)) ≤ 1 / 2 :=
      le_trans (exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left hL.2.2 (mul_nonneg h1e hr.le)))) h.half'
    have hmono : exp (-(eps * r * M.e j)) ≤ exp (-(eps * r * M.L w j)) :=
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hL.2.1 (mul_pos he hr).le))
    have := mul_le_mul_of_nonneg_left hhalf (exp_pos (-(eps * r * M.L w j))).le
    rw [hsplit]
    linarith
  · have : exp (-(eps * r * M.L w j))
        ≤ exp (-(eps * r * (M.e j * (1 - exp (-(eps * r * (m / 2))))))) :=
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hL.1 (mul_pos he hr).le))
    linarith [exp_pos (-(r * M.L w j))]

lemma gain_pos (h : Large M r eps m) {w : Fin n → ℝ} (hw : Box M r eps m w) (j : Fin n) :
    0 < M.gain r eps w j :=
  lt_of_lt_of_le (div_pos (exp_pos _) two_pos) (gain_bounds h hw j).1

lemma gain_sep (h : Large M r eps m) {w : Fin n → ℝ} (hw : Box M r eps m w) {i j : Fin n}
    (hij : M.e i < M.e j) : 4 * M.gain r eps w j ≤ M.gain r eps w i := by
  have hi := (gain_bounds h hw i).1
  have hj := (gain_bounds h hw j).2
  have hgap := h.gap i j hij
  have hshift := h.shift j
  set E := exp (-(eps * r * (m / 2))) with hE
  have key : exp (-(eps * r * (M.e j * (1 - E)))) * 8 ≤ exp (-(eps * r * M.e i)) := by
    have h8 : (8:ℝ) ≤ exp 3 := by
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    refine le_trans (mul_le_mul_of_nonneg_left h8 (exp_pos _).le) ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have : eps * r * (M.e j * E) = eps * (r * E) * M.e j := by ring
    nlinarith
  linarith

lemma exp_lip {a b B : ℝ} (ha : exp a ≤ B) (hb : exp b ≤ B) :
    |exp a - exp b| ≤ B * |a - b| := by
  have main : ∀ x y : ℝ, y ≤ x → exp x - exp y ≤ exp x * (x - y) := by
    intro x y _
    have h1 := add_one_le_exp (y - x)
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at h2
    nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact le_trans (main a b h) (mul_le_mul_of_nonneg_right ha (sub_nonneg.2 h))
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact le_trans (main b a h) (mul_le_mul_of_nonneg_right hb (sub_nonneg.2 h))

/-- Effect of the change in exposure, summed over all groups. -/
lemma feedback (h : Large M r eps m) {v w w' : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j)
    (hw : Box M r eps m w) (hw' : Box M r eps m w') :
    ∑ j, |M.F r eps v w' j - M.F r eps v w j| ≤ (∑ k, |w' k - w k|) / 6 := by
  set E := exp (-(eps * r * (m / 2))) with hE
  have hr := h.r_pos
  have he := h.eps_pos
  have one : ∀ j, |M.F r eps v w' j - M.F r eps v w j|
      ≤ M.N j * (E * r) * ∑ k, M.D j k * |w' k - w k| := by
    intro j
    have hvj := hv j
    set S := ∑ k, M.D j k * |w' k - w k| with hS
    have hLd : |M.L w' j - M.L w j| ≤ S := by
      have : M.L w' j - M.L w j = -∑ k, M.D j k * (w' k - w k) := by
        unfold Model.L
        simp only [mul_sub, sum_sub_distrib]
        ring
      rw [this, abs_neg]
      refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl fun k _ => ?_))
      rw [abs_mul, abs_of_nonneg (M.D_nonneg j k)]
    have lip : ∀ q, 0 ≤ q → q ≤ r → exp (-(q * M.L w' j)) ≤ E → exp (-(q * M.L w j)) ≤ E →
        |exp (-(q * M.L w' j)) - exp (-(q * M.L w j))| ≤ E * r * S := by
      intro q hq0 hqr h1 h2
      refine le_trans (exp_lip h1 h2) ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have : -(q * M.L w' j) - -(q * M.L w j) = -(q * (M.L w' j - M.L w j)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul hqr hLd (abs_nonneg _) hr.le
    have a := exps_le h hw j
    have b := exps_le h hw' j
    have A := lip r hr.le le_rfl (b.1.trans b.2) (a.1.trans a.2)
    have B := lip (eps * r) (mul_pos he hr).le (mul_le_of_le_one_left hr.le h.eps_lt.le) b.2 a.2
    have split : M.F r eps v w' j - M.F r eps v w j
        = (M.N j - v j) * (exp (-(r * M.L w' j)) - exp (-(r * M.L w j)))
          + v j * (exp (-(eps * r * M.L w' j)) - exp (-(eps * r * M.L w j))) := by
      unfold Model.F; ring
    rw [split]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ M.N j - v j), abs_of_nonneg hvj.1]
    calc _ ≤ (M.N j - v j) * (E * r * S) + v j * (E * r * S) :=
          add_le_add (mul_le_mul_of_nonneg_left A (by linarith))
            (mul_le_mul_of_nonneg_left B hvj.1)
      _ = M.N j * (E * r) * S := by ring
  refine le_trans (sum_le_sum fun j _ => one j) ?_
  have swap : ∑ j, M.N j * (E * r) * ∑ k, M.D j k * |w' k - w k|
      = (E * r) * ∑ k, (∑ j, M.N j * M.D j k) * |w' k - w k| := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [swap]
  set K := ∑ j, ∑ k, M.N j * M.D j k with hK
  have hcol : ∀ k, ∑ j, M.N j * M.D j k ≤ K := fun k => by
    refine sum_le_sum fun j _ => ?_
    exact single_le_sum (f := fun k => M.N j * M.D j k)
      (fun k _ => mul_nonneg (M.N_pos j).le (M.D_nonneg j k)) (mem_univ k)
  have h1 : ∑ k, (∑ j, M.N j * M.D j k) * |w' k - w k| ≤ K * ∑ k, |w' k - w k| := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcol k) (abs_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left h1 (mul_pos (exp_pos _) hr).le) ?_
  have hc := h.contr
  rw [← hK, ← hE] at hc
  have := mul_le_mul_of_nonneg_right hc (sum_nonneg (s := univ) fun k _ => abs_nonneg (w' k - w k))
  linarith

lemma first_order {d a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (hd : ∑ j, d j = 0)
    (hne : ∃ j, d j ≠ 0) (hsep : ∀ i j, 0 < d i → d j < 0 → 4 * a j ≤ a i) :
    ∑ j, |d j| * a j ≤ 3 * ∑ j, d j * a j := by
  have hQ : (univ.filter fun j => d j < 0).Nonempty := by
    rw [filter_nonempty_iff]
    by_contra hcon
    have h0 : ∀ j ∈ univ, 0 ≤ d j := fun j _ => not_lt.1 fun hlt => hcon ⟨j, mem_univ _, hlt⟩
    obtain ⟨j, hj⟩ := hne
    exact hj ((sum_eq_zero_iff_of_nonneg h0).1 hd j (mem_univ _))
  obtain ⟨q, hq, hmax⟩ := exists_max_image _ a hQ
  have hqd : d q < 0 := (mem_filter.1 hq).2
  have key : ∀ j, |d j| * a j ≤ 3 * (d j * a j) - 4 * a q * d j := by
    intro j
    rcases lt_trichotomy (d j) 0 with h | h | h
    · have hj := hmax j (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [abs_of_neg h]
      have := mul_le_mul_of_nonpos_left (show a j ≤ a q from hj) h.le
      linarith
    · simp [h]
    · have h4 := hsep j q h hqd
      rw [abs_of_pos h]
      have := mul_le_mul_of_nonneg_left (show 4 * a q ≤ 2 * a j by linarith [ha j]) h.le
      linarith
  refine (sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hd, mul_zero, sub_zero]

/-- `g` puts vaccine only into groups that are strictly less exposed than every other group which
still has unvaccinated members. -/
def Separated (M : Model n) (g : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < g i → g j < M.N j → M.e i < M.e j

lemma separated_better (h : Large M r eps m) {g v w ws : Fin n → ℝ}
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ M.N j) (hsep : Separated M g) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M.N j)
    (hsum : ∑ j, v j = ∑ j, g j) (hne : v ≠ g)
    (hw : Box M r eps m w) (hfix : M.F r eps v w = w)
    (hws : Box M r eps m ws) (hfixs : M.F r eps g ws = ws) :
    ∑ j, w j < ∑ j, ws j := by
  set d : Fin n → ℝ := fun j => g j - v j with hd
  set a : Fin n → ℝ := M.gain r eps w with haa
  have ha : ∀ j, 0 < a j := gain_pos h hw
  have hdsum : ∑ j, d j = 0 := by simp only [hd, sum_sub_distrib, hsum, sub_self]
  have hdne : ∃ j, d j ≠ 0 := by
    by_contra hcon
    apply hne
    funext j
    by_contra hj
    exact hcon ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
  have h1 : ∑ j, |d j| * a j ≤ 3 * ∑ j, d j * a j := by
    refine first_order ha hdsum hdne fun i j hi hj => gain_sep h hw (hsep i j ?_ ?_ ?_)
    · rintro rfl; linarith
    · simp only [hd] at hi; linarith [(hv i).1]
    · simp only [hd] at hj; linarith [(hv j).2]
  have hpos : 0 < ∑ j, |d j| * a j := by
    obtain ⟨j, hj⟩ := hdne
    exact sum_pos' (fun k _ => mul_nonneg (abs_nonneg _) (ha k).le)
      ⟨j, mem_univ _, mul_pos (abs_pos.2 hj) (ha j)⟩
  set T : Fin n → ℝ := fun j => M.F r eps g ws j - M.F r eps g w j with hT
  have hdecomp : ∀ j, ws j - w j = T j + d j * a j := by
    intro j
    have h1 := congrFun hfix j
    have h2 := congrFun hfixs j
    have h3 : M.F r eps g w j - M.F r eps v w j = d j * a j := by
      simp only [Model.F, hd, haa, Model.gain]; ring
    simp only [hT]
    linarith
  have hfb : ∑ j, |T j| ≤ (∑ k, |ws k - w k|) / 6 := feedback h hg hw hws
  have habs : ∑ k, |ws k - w k| ≤ ∑ j, |T j| + ∑ j, |d j| * a j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [hdecomp j]
    refine le_trans (abs_add_le _ _) (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (ha j)]
  have htot : ∑ j, ws j - ∑ j, w j = ∑ j, T j + ∑ j, d j * a j := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hdecomp j
  have hTlow : -(∑ j, |T j|) ≤ ∑ j, T j := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j _ => neg_abs_le _
  linarith

/-! ### All large `beta` satisfy the conditions -/

lemma eventually_large (M : Model n) (he : ∀ j, 0 < M.e j) {eps : ℝ} (he0 : 0 < eps)
    (he1 : eps < 1) : ∃ m, ∀ᶠ r in atTop, Large M r eps m := by
  obtain ⟨m, hm, hme⟩ : ∃ m > 0, ∀ j, m ≤ M.e j := by
    rcases (univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun j => absurd (mem_univ j) (by rw [h]; simp)⟩
    · obtain ⟨i, -, hi⟩ := exists_min_image univ M.e h
      exact ⟨M.e i, he i, fun j => hi j (mem_univ _)⟩
  refine ⟨m, ?_⟩
  have hk : 0 < eps * (m / 2) := mul_pos he0 (by linarith)
  have hk' : 0 < (1 - eps) * (m / 2) := mul_pos (by linarith) (by linarith)
  have lin : ∀ k : ℝ, 0 < k → Tendsto (fun r => k * r) atTop atTop := fun k hk =>
    Tendsto.const_mul_atTop hk tendsto_id
  have hE : Tendsto (fun r => exp (-(eps * r * (m / 2)))) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp (lin _ hk)).congr fun r => ?_
    simp only [Function.comp]; ring_nf
  have hE' : Tendsto (fun r => exp (-((1 - eps) * r * (m / 2)))) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp (lin _ hk')).congr fun r => ?_
    simp only [Function.comp]; ring_nf
  have hrE : Tendsto (fun r => r * exp (-(eps * r * (m / 2)))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (lin _ hk)).const_mul
      (eps * (m / 2))⁻¹
    rw [mul_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp, pow_one]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    ring_nf
  have small : ∀ {f : ℝ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ (A B : ℝ), 0 < B →
      ∀ᶠ r in atTop, A * f r ≤ B := by
    intro f hf A B hB
    have := hf.const_mul A
    rw [mul_zero] at this
    exact (this.eventually_lt_const hB).mono fun _ h => h.le
  have h1 := small hE 1 (1 / 2) (by norm_num)
  have h2 := small hrE (∑ j, ∑ k, M.N j * M.D j k) (1 / 6) (by norm_num)
  have h3 := small hE' 1 (1 / 2) (by norm_num)
  have h4 : ∀ᶠ r in atTop, ∀ j, eps * (r * exp (-(eps * r * (m / 2)))) * M.e j ≤ 1 := by
    refine eventually_all.2 fun j => ?_
    refine (small hrE (eps * M.e j) 1 one_pos).mono fun r h => ?_
    linarith
  have h5 : ∀ᶠ r in atTop, ∀ i j, M.e i < M.e j → 4 ≤ eps * r * (M.e j - M.e i) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : M.e i < M.e j
    · have hp : 0 < eps * (M.e j - M.e i) := mul_pos he0 (sub_pos.2 hij)
      refine ((lin _ hp).eventually_ge_atTop 4).mono fun r h _ => ?_
      linarith
    · exact Eventually.of_forall fun r h => absurd h hij
  filter_upwards [eventually_gt_atTop 0, h1, h2, h3, h4, h5] with r r0 h1 h2 h3 h4 h5
  exact ⟨r0, he0, he1, hm, hme, by linarith, h2, by linarith, h4, h5⟩

/-! ### Main theorems -/

/-- Exact optimality at high `beta`, for `0 < e j`. There is a threshold `beta0`, independent of the
coverage, such
that for all `beta >= beta0` every allocation with `0 <= v <= N` has exactly one positive final size
solution, and every `Separated` allocation `g` has a strictly smaller attack rate than every other
allocation with the same coverage. Ties between exposure indices are allowed as long as they do not
straddle the boundary between vaccinated and not fully vaccinated groups. -/
theorem optimal_of_separated (M : Model n) (he : ∀ j, 0 < M.e j)
    (gamma : ℝ) (hgamma : 0 < gamma) (eps : ℝ) (he0 : 0 < eps) (he1 : eps < 1) :
    ∃ beta0 : ℝ, ∀ beta ≥ beta0,
      (∀ v, (∀ j, 0 ≤ v j ∧ v j ≤ M.N j) → ∃! z, IsFinalSize M (beta / gamma) eps v z) ∧
      ∀ c g, Feasible M c g → Separated M g → ∀ v zv zg, Feasible M c v → v ≠ g →
        IsFinalSize M (beta / gamma) eps v zv → IsFinalSize M (beta / gamma) eps g zg →
        ∑ j, zg j < ∑ j, zv j := by
  obtain ⟨m, hm⟩ := eventually_large M he he0 he1
  have hdiv : Tendsto (fun b : ℝ => b / gamma) atTop atTop := tendsto_id.atTop_div_const hgamma
  obtain ⟨b0, hb0⟩ := eventually_atTop.1 (hdiv.eventually hm)
  refine ⟨b0, fun beta hbeta => ?_⟩
  have h := hb0 beta hbeta
  refine ⟨fun v hv => ?_, fun c g hg hsep v zv zg hv hne hzv hzg => ?_⟩
  · obtain ⟨w, hw, hfix⟩ := exists_fixed h hv
    exact ⟨_, finalSize_of_fixed h hw hfix,
      fun z' hz' => finalSize_unique M h.r_pos he0 hv hz' (finalSize_of_fixed h hw hfix)⟩
  · obtain ⟨w, hw, hfix⟩ := exists_fixed h hv.1
    obtain ⟨ws, hws, hfixs⟩ := exists_fixed h hg.1
    rw [finalSize_unique M h.r_pos he0 hv.1 hzv (finalSize_of_fixed h hw hfix),
      finalSize_unique M h.r_pos he0 hg.1 hzg (finalSize_of_fixed h hws hfixs),
      sum_sub_distrib, sum_sub_distrib]
    have := separated_better h hg.1 hsep hv.1 (hv.2.trans hg.2.symm) hne hw hfix hws hfixs
    linarith

lemma greedy_separated (M : Model n) (hmono : StrictMono M.e) (c : ℝ) :
    Separated M (M.greedy c) := by
  intro i j hij hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hmono h
  · exact absurd (M.greedy_after h hj) hi.ne'

/-- Conjecture 1 of Gavish and Katriel for positive, strictly increasing exposure indices. There is
a
threshold `beta0` such that for all `beta >= beta0` and all coverages `c`: every feasible
allocation has exactly one positive final size solution, the greedy allocation of formula (3) is
feasible, and every other feasible allocation gives a strictly larger attack rate. -/
theorem conjecture1_distinct (M : Model n) (he : ∀ j, 0 < M.e j) (hmono : StrictMono M.e)
    (gamma : ℝ) (hgamma : 0 < gamma) (eps : ℝ) (he0 : 0 < eps) (he1 : eps < 1) :
    ∃ beta0 : ℝ, ∀ beta ≥ beta0, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      (∀ v, Feasible M c v → ∃! z, IsFinalSize M (beta / gamma) eps v z) ∧
      Feasible M c (M.greedy c) ∧
      ∀ v zv zg, Feasible M c v → v ≠ M.greedy c →
        IsFinalSize M (beta / gamma) eps v zv →
        IsFinalSize M (beta / gamma) eps (M.greedy c) zg →
        ∑ j, zg j < ∑ j, zv j := by
  obtain ⟨b0, hb0⟩ := optimal_of_separated M he gamma hgamma eps he0 he1
  refine ⟨b0, fun beta hbeta c hc0 hc1 => ?_⟩
  have hg := M.greedy_feasible hc0 hc1
  exact ⟨fun v hv => (hb0 beta hbeta).1 v hv.1, hg,
    (hb0 beta hbeta).2 c _ hg (greedy_separated M hmono c)⟩

/-- The hypotheses of `conjecture1_distinct` can be met: two groups with exposure indices 1, 2. -/
example : ∃ M : Model 2, (∀ j, 0 < M.e j) ∧ StrictMono M.e := by
  let M : Model 2 :=
    { N := ![1/2, 1/2], C := !![1/2, 1/2; 1, 1], sigma := fun _ => 1, eta := fun _ => 1
      N_pos := by intro j; fin_cases j <;> norm_num
      N_sum := by norm_num [Fin.sum_univ_two]
      C_nonneg := by intro j k; fin_cases j <;> fin_cases k <;> norm_num
      sigma_pos := fun _ => one_pos, eta_pos := fun _ => one_pos }
  have h0 : M.e 0 = 1 := by norm_num [M, Model.e, Fin.sum_univ_two]
  have h1 : M.e 1 = 2 := by norm_num [M, Model.e, Fin.sum_univ_two]
  refine ⟨M, fun j => ?_, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩
  · fin_cases j
    · exact h0 ▸ one_pos
    · exact h1 ▸ two_pos
  · fin_cases i
    show M.e 0 < M.e 1
    rw [h0, h1]; norm_num

/-! ### Ties: formula (3) with a non-strict order can fail -/

/-- Two groups with all contacts positive, reciprocal (`N_0 C_01 = N_1 C_10`), equal
susceptibility and infectivity, and equal exposure index 2. -/
noncomputable def tieModel : Model 2 where
  N := ![3/5, 2/5]
  C := !![9/5, 1/5; 3/10, 17/10]
  sigma := fun _ => 1
  eta := fun _ => 1
  N_pos := by intro j; fin_cases j <;> norm_num
  N_sum := by norm_num [Fin.sum_univ_two]
  C_nonneg := by intro j k; fin_cases j <;> fin_cases k <;> norm_num
  sigma_pos := fun _ => one_pos
  eta_pos := fun _ => one_pos

lemma tie_e (j : Fin 2) : tieModel.e j = 2 := by
  fin_cases j <;> norm_num [tieModel, Model.e, Fin.sum_univ_two]

lemma tie_D : tieModel.D 0 0 = 3 ∧ tieModel.D 0 1 = 1/2 ∧ tieModel.D 1 0 = 1/2 ∧
    tieModel.D 1 1 = 17/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [tieModel, Model.D]

lemma tie_greedy : tieModel.greedy (1/5) = ![1/5, 0] := by
  have h0 : tieModel.pre 0 = 0 := by simp [Model.pre]
  have h1 : tieModel.pre 1 = 3/5 := by
    have := tieModel.pre_succ 0
    simp only [Fin.val_zero, zero_add] at this
    rw [this, h0]; norm_num [tieModel]
  funext j
  fin_cases j
  · simp only [Model.greedy, Fin.zero_eta, h0]
    norm_num [tieModel]
  · simp only [Model.greedy, Fin.mk_one, h1]
    norm_num [tieModel]

/-- Second order expansion of the escapees of `tieModel` for `eps = 1/2`, with `x = exp (-r)`. -/
lemma tie_expand {r m : ℝ} (h : Large tieModel r (1/2) m) (hr1 : 1 ≤ r) {v w : Fin 2 → ℝ}
    (hv0 : 0 ≤ v 0 ∧ v 0 ≤ 1/5) (hv1 : 0 ≤ v 1 ∧ v 1 ≤ 1/5) (hsum : v 0 + v 1 = 1/5)
    (hw : Box tieModel r (1/2) m w) (hfix : tieModel.F r (1/2) v w = w)
    (hsmall : r * exp (-r) ≤ 1/3000) :
    let x := exp (-r)
    let q := 3 * v 0 ^ 2 + v 0 * v 1 + 17/4 * v 1 ^ 2
    4/5 * x^2 + x/5 + r * x^2 * q / 2 ≤ w 0 + w 1 ∧
      (v 1 = 0 → w 0 + w 1 ≤ 4/5 * x^2 + x/5 + r * x^2 * q / 2 + 60 * r^2 * x^3) := by
  intro x q
  have hxdef : x = exp (-r) := rfl
  have hqdef : q = 3 * v 0 ^ 2 + v 0 * v 1 + 17/4 * v 1 ^ 2 := rfl
  clear_value x q
  obtain ⟨D00, D01, D10, D11⟩ := tie_D
  have hr : 0 < r := h.r_pos
  have hx : 0 < x := hxdef ▸ exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hxdef, ← exp_zero]; exact exp_le_exp.2 (by linarith)
  have hrx : r * x ≤ 1/3000 := hxdef ▸ hsmall
  set E := exp (-(1/2 * r * (m / 2))) with hE
  have hE0 : 0 < E := exp_pos _
  have hrE : r * E ≤ 1/24 := by
    have hc := h.contr
    have hK : ∑ j, ∑ k, tieModel.N j * tieModel.D j k = 4 := by
      simp only [Fin.sum_univ_two, D00, D01, D10, D11]
      norm_num [tieModel]
    rw [hK, ← hE] at hc
    linarith
  clear_value E
  set t : Fin 2 → ℝ := fun j => r * (∑ k, tieModel.D j k * w k) / 2 with ht
  set X : Fin 2 → ℝ := fun j => x * exp (t j) with hX
  have hN0 : tieModel.N 0 = 3/5 := by norm_num [tieModel]
  have hN1 : tieModel.N 1 = 2/5 := by norm_num [tieModel]
  have hw0 := hw 0
  have hw1 := hw 1
  rw [hN0, ← hE] at hw0
  rw [hN1, ← hE] at hw1
  have ht0 : t 0 = r * (3 * w 0 + 1/2 * w 1) / 2 := by
    simp only [ht, Fin.sum_univ_two, D00, D01]
  have ht1 : t 1 = r * (1/2 * w 0 + 17/4 * w 1) / 2 := by
    simp only [ht, Fin.sum_univ_two, D10, D11]
  have htnn : ∀ j, 0 ≤ t j := by
    intro j
    exact div_nonneg (mul_nonneg hr.le (sum_nonneg fun k _ =>
      mul_nonneg (tieModel.D_nonneg j k) (hw k).1)) two_pos.le
  have htE : ∀ j, t j ≤ 1/24 := by
    intro j
    refine le_trans ?_ hrE
    have : ∑ k, tieModel.D j k * w k ≤ 2 * E := by
      rw [← tie_e j, ← tieModel.sum_D_N j, sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [mul_assoc]
      have hk := (hw k).2
      rw [← hE] at hk
      exact mul_le_mul_of_nonneg_left hk (tieModel.D_nonneg j k)
    have := mul_le_mul_of_nonneg_left this hr.le
    simp only [ht]
    linarith only [this]
  have heq : ∀ j, w j = (tieModel.N j - v j) * X j ^ 2 + v j * X j := by
    intro j
    have h1 := congrFun hfix j
    have hL : tieModel.L w j = 2 - ∑ k, tieModel.D j k * w k := by
      unfold Model.L; rw [tie_e]
    have A : exp (-(1/2 * r * tieModel.L w j)) = X j := by
      simp only [hX, ht, hxdef, ← exp_add, hL]; ring_nf
    have B : exp (-(r * tieModel.L w j)) = X j ^ 2 := by
      rw [← A, ← exp_nat_mul]; ring_nf
    unfold Model.F at h1
    rw [A, B] at h1
    exact h1.symm
  have e0 := heq 0
  have e1 := heq 1
  rw [hN0] at e0
  rw [hN1] at e1
  have hXdef : ∀ j, X j = x * exp (t j) := fun j => by rw [hX]
  clear_value t X
  have Xlo : ∀ j, x * (1 + t j) ≤ X j := fun j => by
    rw [hXdef]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (t j)]) hx.le
  have Xx : ∀ j, x ≤ X j := fun j =>
    le_trans (le_mul_of_one_le_right hx.le (by linarith [htnn j])) (Xlo j)
  have expq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp s ≤ 1 + s + s^2 := by
    intro s hs0 hs1
    have := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
    have := (abs_le.1 this).2
    linarith
  have Xhi : ∀ j, X j ≤ x * (1 + t j + t j ^ 2) := fun j => by
    rw [hXdef]
    exact mul_le_mul_of_nonneg_left (expq _ (htnn j) (by linarith only [htE j])) hx.le
  have X2x : ∀ j, X j ≤ 2 * x := by
    intro j
    refine le_trans (Xhi j) ?_
    have h1 := htE j
    have h2 := htnn j
    have : t j ^ 2 ≤ t j := by nlinarith only [h1, h2]
    have := mul_le_mul_of_nonneg_left (show 1 + t j + t j ^ 2 ≤ 2 by linarith only [this, h1]) hx.le
    linarith only [this]
  have Xsqlo : ∀ j, x^2 ≤ X j ^ 2 := fun j => pow_le_pow_left₀ hx.le (Xx j) 2
  have Xsq4 : ∀ j, X j ^ 2 ≤ 4 * x^2 := by
    intro j
    have := pow_le_pow_left₀ (le_trans hx.le (Xx j)) (X2x j) 2
    linarith
  have n0 : 0 ≤ 3/5 - v 0 := by linarith [hv0.2]
  have n1 : 0 ≤ 2/5 - v 1 := by linarith [hv1.2]
  have wlo0 : v 0 * x ≤ w 0 := by
    have := mul_le_mul_of_nonneg_left (Xx 0) hv0.1
    have := mul_nonneg n0 (sq_nonneg (X 0))
    linarith
  have wlo1 : v 1 * x ≤ w 1 := by
    have := mul_le_mul_of_nonneg_left (Xx 1) hv1.1
    have := mul_nonneg n1 (sq_nonneg (X 1))
    linarith
  have tlo0 : r * x * (3 * v 0 + 1/2 * v 1) / 2 ≤ t 0 := by
    rw [ht0]
    have := mul_le_mul_of_nonneg_left (show x * (3 * v 0 + 1/2 * v 1) ≤ 3 * w 0 + 1/2 * w 1 by
      linarith) hr.le
    linarith
  have tlo1 : r * x * (1/2 * v 0 + 17/4 * v 1) / 2 ≤ t 1 := by
    rw [ht1]
    have := mul_le_mul_of_nonneg_left (show x * (1/2 * v 0 + 17/4 * v 1) ≤ 1/2 * w 0 + 17/4 * w 1 by
      linarith) hr.le
    linarith
  refine ⟨?_, fun hv10 => ?_⟩
  · have a0 := mul_le_mul_of_nonneg_left (Xsqlo 0) n0
    have a1 := mul_le_mul_of_nonneg_left (Xsqlo 1) n1
    have b0 := mul_le_mul_of_nonneg_left (Xlo 0) hv0.1
    have b1 := mul_le_mul_of_nonneg_left (Xlo 1) hv1.1
    have c0 := mul_le_mul_of_nonneg_left tlo0 (mul_nonneg hv0.1 hx.le)
    have c1 := mul_le_mul_of_nonneg_left tlo1 (mul_nonneg hv1.1 hx.le)
    have s1 : (3/5 - v 0) * x^2 + (2/5 - v 1) * x^2 = 4/5 * x^2 := by
      linear_combination (-x^2) * hsum
    have s2 : v 0 * x + v 1 * x = x / 5 := by linear_combination x * hsum
    have s3 : r * x^2 * q / 2 = v 0 * x * (r * x * (3 * v 0 + 1/2 * v 1) / 2)
        + v 1 * x * (r * x * (1/2 * v 0 + 17/4 * v 1) / 2) := by
      rw [hqdef]; ring
    linarith
  · have hv00 : v 0 = 1/5 := by linarith
    have hq : q = 3/25 := by rw [hqdef, hv00, hv10]; norm_num
    have t10 : ∀ j, t j ≤ 10 * (r * x) := by
      intro j
      have W : ∀ k, w k ≤ 4 * x * tieModel.N k := by
        intro k
        have key : ∀ N u : ℝ, 0 ≤ u → u ≤ N → (N - u) * X k ^ 2 + u * X k ≤ 4 * x * N := by
          intro N u hu huN
          have h1 : X k ^ 2 ≤ 4 * x :=
            le_trans (Xsq4 k) (by
              have : x * x ≤ 1 * x := mul_le_mul_of_nonneg_right hx1 hx.le
              rw [sq]; linarith only [this])
          have h2 : X k ≤ 4 * x := le_trans (X2x k) (by linarith)
          have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 huN)
          have := mul_le_mul_of_nonneg_left h2 hu
          linarith
        rw [heq k]
        refine key _ _ ?_ ?_
        · fin_cases k
          exacts [hv0.1, hv1.1]
        · fin_cases k
          · show v 0 ≤ tieModel.N 0
            rw [hN0]; linarith [hv0.2]
          · show v 1 ≤ tieModel.N 1
            rw [hN1]; linarith [hv1.2]
      have hS : ∑ k, tieModel.D j k * w k ≤ 4 * x * 2 := by
        rw [← tie_e j, ← tieModel.sum_D_N j, mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (W k) (tieModel.D_nonneg j k)
      have := mul_le_mul_of_nonneg_left hS hr.le
      have h0 := mul_pos hr hx
      simp only [ht]
      linarith only [this, h0]
    have t1' : ∀ j, t j ≤ 1 := fun j => le_trans (htE j) (by norm_num)
    have wup0 : w 0 ≤ v 0 * x + 8 * r * x^2 := by
      have h1 : X 0 ≤ x * (1 + 2 * t 0) := by
        refine le_trans (Xhi 0) (mul_le_mul_of_nonneg_left ?_ hx.le)
        have : t 0 ^ 2 ≤ t 0 := by nlinarith only [htnn 0, t1' 0]
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left h1 hv0.1
      have h3 := mul_le_mul_of_nonneg_left (Xsq4 0) n0
      have h4 := mul_le_mul_of_nonneg_left (t10 0) (mul_nonneg hv0.1 hx.le)
      have h5 : x^2 ≤ r * x^2 := le_mul_of_one_le_left (sq_nonneg _) hr1
      rw [hv00] at h2 h3 h4 e0 ⊢
      have h6 : 0 ≤ r * x^2 := mul_nonneg hr.le (sq_nonneg _)
      linarith only [e0, h2, h3, h4, h5, h6]
    have wup1 : w 1 ≤ 8 * r * x^2 := by
      rw [e1, hv10]
      have h3 := Xsq4 1
      have h5 : x^2 ≤ r * x^2 := le_mul_of_one_le_left (sq_nonneg _) hr1
      have h6 : 0 ≤ r * x^2 := mul_nonneg hr.le (sq_nonneg _)
      linarith only [h3, h5, h6]
    have tup0 : t 0 ≤ r * (3/5 * x + 28 * r * x^2) / 2 := by
      rw [ht0]
      have := mul_le_mul_of_nonneg_left
        (show 3 * w 0 + 1/2 * w 1 ≤ 3/5 * x + 28 * r * x^2 by rw [hv00] at wup0; linarith) hr.le
      linarith
    have sq : ∀ j, X j ^ 2 ≤ x^2 * (1 + 40 * (r * x)) := by
      intro j
      have h1 : X j ^ 2 = x^2 * exp (2 * t j) := by
        rw [hXdef, mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 := expq (2 * t j) (by linarith [htnn j]) (by linarith [htE j])
      have h3 : t j ^ 2 ≤ t j / 2 := by nlinarith only [htnn j, htE j]
      linarith only [h2, h3, t10 j]
    have a0 := mul_le_mul_of_nonneg_left (sq 0) n0
    have a1 := mul_le_mul_of_nonneg_left (sq 1) n1
    have b0 := mul_le_mul_of_nonneg_left (Xhi 0) hv0.1
    have c2 : t 0 ^ 2 ≤ (10 * (r * x))^2 := pow_le_pow_left₀ (htnn 0) (t10 0) 2
    rw [hq]
    rw [hv00] at a0 b0 e0
    rw [hv10] at a1 e1
    have d0 := mul_le_mul_of_nonneg_left tup0 hx.le
    have d1 := mul_le_mul_of_nonneg_left c2 hx.le
    have h3 : 0 ≤ r * x^3 := mul_nonneg hr.le (pow_nonneg hx.le 3)
    have h4 : r * x^3 ≤ r^2 * x^3 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 two_ne_zero) (pow_nonneg hx.le 3)
    have d2 := mul_le_mul_of_nonneg_left (t10 0) (mul_nonneg hr.le (sq_nonneg x))
    nlinarith only [a0, a1, b0, d0, d1, d2, h3, h4, e0, e1]

/-- The counterexample has positive, reciprocal contacts and a non-decreasing exposure index. -/
lemma tie_properties : (∀ j k, 0 < tieModel.C j k) ∧
    (∀ j k, tieModel.N j * tieModel.C j k = tieModel.N k * tieModel.C k j) ∧
    Monotone tieModel.e := by
  refine ⟨fun j k => ?_, fun j k => ?_, fun a b _ => by rw [tie_e, tie_e]⟩
  · fin_cases j <;> fin_cases k <;> norm_num [tieModel]
  · fin_cases j <;> fin_cases k <;> norm_num [tieModel]

/-- With equal exposure indices, formula (3) need not be optimal: in `tieModel` (all contacts
positive and reciprocal, `e = (2, 2)`, so the given order is non-decreasing), with `eps = 1/2` and
coverage `1/5`, the allocation `(0, 1/5)` gives a strictly smaller attack rate than
`v* = (1/5, 0)` for every large `beta`. -/
theorem tie_counterexample :
    ∃ beta0 : ℝ, ∀ beta ≥ beta0,
      Feasible tieModel (1/5) ![0, 1/5] ∧
      (∃ zv, IsFinalSize tieModel (beta / 1) (1/2) ![0, 1/5] zv) ∧
      (∃ zg, IsFinalSize tieModel (beta / 1) (1/2) (tieModel.greedy (1/5)) zg) ∧
      ∀ zv zg, IsFinalSize tieModel (beta / 1) (1/2) ![0, 1/5] zv →
        IsFinalSize tieModel (beta / 1) (1/2) (tieModel.greedy (1/5)) zg →
        ∑ j, zv j < ∑ j, zg j := by
  have he : ∀ j, 0 < tieModel.e j := fun j => by rw [tie_e]; exact two_pos
  obtain ⟨m, hm⟩ := eventually_large tieModel he (eps := 1/2) (by norm_num) (by norm_num)
  have hx : ∀ᶠ r : ℝ in atTop, r * exp (-r) ≤ 1/3000 := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually_lt_const
      (show (0:ℝ) < 1/3000 by norm_num)
    exact this.mono fun r h => by rw [pow_one] at h; exact h.le
  obtain ⟨b0, hb0⟩ := eventually_atTop.1 (hm.and (hx.and (eventually_ge_atTop 1)))
  refine ⟨b0, fun beta hbeta => ?_⟩
  obtain ⟨h, hsmall, hr1⟩ := hb0 beta hbeta
  rw [div_one, tie_greedy]
  have hN0 : tieModel.N 0 = 3/5 := by norm_num [tieModel]
  have hN1 : tieModel.N 1 = 2/5 := by norm_num [tieModel]
  have hfv : Feasible tieModel (1/5) ![0, 1/5] := by
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by simp [Fin.sum_univ_two]⟩
    · rw [hN0]; norm_num
    · rw [hN1]; norm_num
  have hfg : Feasible tieModel (1/5) ![1/5, 0] := by
    rw [← tie_greedy]; exact tieModel.greedy_feasible (by norm_num) (by norm_num)
  obtain ⟨w, hw, hfix⟩ := exists_fixed h hfv.1
  obtain ⟨ws, hws, hfixs⟩ := exists_fixed h hfg.1
  have zv0 := finalSize_of_fixed h hw hfix
  have zg0 := finalSize_of_fixed h hws hfixs
  refine ⟨hfv, ⟨_, zv0⟩, ⟨_, zg0⟩, fun zv zg hzv hzg => ?_⟩
  rw [finalSize_unique tieModel h.r_pos (by norm_num) hfv.1 hzv zv0,
    finalSize_unique tieModel h.r_pos (by norm_num) hfg.1 hzg zg0,
    sum_sub_distrib, sum_sub_distrib]
  have A := (tie_expand h hr1 (v := ![0, 1/5]) (by norm_num) (by norm_num) (by norm_num)
    hw hfix hsmall).1
  have B := (tie_expand h hr1 (v := ![1/5, 0]) (by norm_num) (by norm_num) (by norm_num)
    hws hfixs hsmall).2 (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at A B
  simp only [Fin.sum_univ_two]
  have key : 60 * beta^2 * exp (-beta)^3 < beta * exp (-beta)^2 / 40 := by
    have h1 : 0 < beta * exp (-beta)^2 := mul_pos h.r_pos (pow_pos (exp_pos _) 2)
    have h2 := mul_le_mul_of_nonneg_left hsmall h1.le
    nlinarith
  linarith

/-! ### A symmetric tie: no tie-breaking rule saves formula (3) -/

noncomputable def symModel : Model 2 where
  N := ![1/2, 1/2]
  C := !![1/2, 3/2; 3/2, 1/2]
  sigma := fun _ => 1
  eta := fun _ => 1
  N_pos := by intro j; fin_cases j <;> norm_num
  N_sum := by norm_num [Fin.sum_univ_two]
  C_nonneg := by intro j k; fin_cases j <;> fin_cases k <;> norm_num
  sigma_pos := fun _ => one_pos
  eta_pos := fun _ => one_pos

lemma sym_e (j : Fin 2) : symModel.e j = 2 := by
  fin_cases j <;> norm_num [symModel, Model.e, Fin.sum_univ_two]

lemma sym_D : symModel.D 0 0 = 1 ∧ symModel.D 0 1 = 3 ∧ symModel.D 1 0 = 3 ∧
    symModel.D 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [symModel, Model.D]

/-- Second order expansion of the escapees of `symModel` for `eps = 1/2`, with `x = exp (-r)`. -/
lemma sym_expand {r m : ℝ} (h : Large symModel r (1/2) m) (hr1 : 1 ≤ r) {v w : Fin 2 → ℝ}
    (hv0 : 0 ≤ v 0 ∧ v 0 ≤ 1/5) (hv1 : 0 ≤ v 1 ∧ v 1 ≤ 1/5) (hsum : v 0 + v 1 = 1/5)
    (hw : Box symModel r (1/2) m w) (hfix : symModel.F r (1/2) v w = w)
    (hsmall : r * exp (-r) ≤ 1/3000) :
    let x := exp (-r)
    let q := v 0 ^ 2 + 6 * (v 0 * v 1) + v 1 ^ 2
    4/5 * x^2 + x/5 + r * x^2 * q / 2 ≤ w 0 + w 1 ∧
      (v 1 = 0 → w 0 + w 1 ≤ 4/5 * x^2 + x/5 + r * x^2 * q / 2 + 60 * r^2 * x^3) := by
  intro x q
  have hxdef : x = exp (-r) := rfl
  have hqdef : q = v 0 ^ 2 + 6 * (v 0 * v 1) + v 1 ^ 2 := rfl
  clear_value x q
  obtain ⟨D00, D01, D10, D11⟩ := sym_D
  have hr : 0 < r := h.r_pos
  have hx : 0 < x := hxdef ▸ exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hxdef, ← exp_zero]; exact exp_le_exp.2 (by linarith)
  have hrx : r * x ≤ 1/3000 := hxdef ▸ hsmall
  set E := exp (-(1/2 * r * (m / 2))) with hE
  have hE0 : 0 < E := exp_pos _
  have hrE : r * E ≤ 1/24 := by
    have hc := h.contr
    have hK : ∑ j, ∑ k, symModel.N j * symModel.D j k = 4 := by
      simp only [Fin.sum_univ_two, D00, D01, D10, D11]
      norm_num [symModel]
    rw [hK, ← hE] at hc
    linarith
  clear_value E
  set t : Fin 2 → ℝ := fun j => r * (∑ k, symModel.D j k * w k) / 2 with ht
  set X : Fin 2 → ℝ := fun j => x * exp (t j) with hX
  have hN0 : symModel.N 0 = 1/2 := by norm_num [symModel]
  have hN1 : symModel.N 1 = 1/2 := by norm_num [symModel]
  have hw0 := hw 0
  have hw1 := hw 1
  rw [hN0, ← hE] at hw0
  rw [hN1, ← hE] at hw1
  have ht0 : t 0 = r * (1 * w 0 + 3 * w 1) / 2 := by
    simp only [ht, Fin.sum_univ_two, D00, D01]
  have ht1 : t 1 = r * (3 * w 0 + 1 * w 1) / 2 := by
    simp only [ht, Fin.sum_univ_two, D10, D11]
  have htnn : ∀ j, 0 ≤ t j := by
    intro j
    exact div_nonneg (mul_nonneg hr.le (sum_nonneg fun k _ =>
      mul_nonneg (symModel.D_nonneg j k) (hw k).1)) two_pos.le
  have htE : ∀ j, t j ≤ 1/24 := by
    intro j
    refine le_trans ?_ hrE
    have : ∑ k, symModel.D j k * w k ≤ 2 * E := by
      rw [← sym_e j, ← symModel.sum_D_N j, sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [mul_assoc]
      have hk := (hw k).2
      rw [← hE] at hk
      exact mul_le_mul_of_nonneg_left hk (symModel.D_nonneg j k)
    have := mul_le_mul_of_nonneg_left this hr.le
    simp only [ht]
    linarith only [this]
  have heq : ∀ j, w j = (symModel.N j - v j) * X j ^ 2 + v j * X j := by
    intro j
    have h1 := congrFun hfix j
    have hL : symModel.L w j = 2 - ∑ k, symModel.D j k * w k := by
      unfold Model.L; rw [sym_e]
    have A : exp (-(1/2 * r * symModel.L w j)) = X j := by
      simp only [hX, ht, hxdef, ← exp_add, hL]; ring_nf
    have B : exp (-(r * symModel.L w j)) = X j ^ 2 := by
      rw [← A, ← exp_nat_mul]; ring_nf
    unfold Model.F at h1
    rw [A, B] at h1
    exact h1.symm
  have e0 := heq 0
  have e1 := heq 1
  rw [hN0] at e0
  rw [hN1] at e1
  have hXdef : ∀ j, X j = x * exp (t j) := fun j => by rw [hX]
  clear_value t X
  have Xlo : ∀ j, x * (1 + t j) ≤ X j := fun j => by
    rw [hXdef]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (t j)]) hx.le
  have Xx : ∀ j, x ≤ X j := fun j =>
    le_trans (le_mul_of_one_le_right hx.le (by linarith [htnn j])) (Xlo j)
  have expq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp s ≤ 1 + s + s^2 := by
    intro s hs0 hs1
    have := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
    have := (abs_le.1 this).2
    linarith
  have Xhi : ∀ j, X j ≤ x * (1 + t j + t j ^ 2) := fun j => by
    rw [hXdef]
    exact mul_le_mul_of_nonneg_left (expq _ (htnn j) (by linarith only [htE j])) hx.le
  have X2x : ∀ j, X j ≤ 2 * x := by
    intro j
    refine le_trans (Xhi j) ?_
    have h1 := htE j
    have h2 := htnn j
    have : t j ^ 2 ≤ t j := by nlinarith only [h1, h2]
    have := mul_le_mul_of_nonneg_left (show 1 + t j + t j ^ 2 ≤ 2 by linarith only [this, h1]) hx.le
    linarith only [this]
  have Xsqlo : ∀ j, x^2 ≤ X j ^ 2 := fun j => pow_le_pow_left₀ hx.le (Xx j) 2
  have Xsq4 : ∀ j, X j ^ 2 ≤ 4 * x^2 := by
    intro j
    have := pow_le_pow_left₀ (le_trans hx.le (Xx j)) (X2x j) 2
    linarith
  have n0 : 0 ≤ 1/2 - v 0 := by linarith [hv0.2]
  have n1 : 0 ≤ 1/2 - v 1 := by linarith [hv1.2]
  have wlo0 : v 0 * x ≤ w 0 := by
    have := mul_le_mul_of_nonneg_left (Xx 0) hv0.1
    have := mul_nonneg n0 (sq_nonneg (X 0))
    linarith
  have wlo1 : v 1 * x ≤ w 1 := by
    have := mul_le_mul_of_nonneg_left (Xx 1) hv1.1
    have := mul_nonneg n1 (sq_nonneg (X 1))
    linarith
  have tlo0 : r * x * (1 * v 0 + 3 * v 1) / 2 ≤ t 0 := by
    rw [ht0]
    have := mul_le_mul_of_nonneg_left (show x * (1 * v 0 + 3 * v 1) ≤ 1 * w 0 + 3 * w 1 by
      linarith) hr.le
    linarith
  have tlo1 : r * x * (3 * v 0 + 1 * v 1) / 2 ≤ t 1 := by
    rw [ht1]
    have := mul_le_mul_of_nonneg_left (show x * (3 * v 0 + 1 * v 1) ≤ 3 * w 0 + 1 * w 1 by
      linarith) hr.le
    linarith
  refine ⟨?_, fun hv10 => ?_⟩
  · have a0 := mul_le_mul_of_nonneg_left (Xsqlo 0) n0
    have a1 := mul_le_mul_of_nonneg_left (Xsqlo 1) n1
    have b0 := mul_le_mul_of_nonneg_left (Xlo 0) hv0.1
    have b1 := mul_le_mul_of_nonneg_left (Xlo 1) hv1.1
    have c0 := mul_le_mul_of_nonneg_left tlo0 (mul_nonneg hv0.1 hx.le)
    have c1 := mul_le_mul_of_nonneg_left tlo1 (mul_nonneg hv1.1 hx.le)
    have s1 : (1/2 - v 0) * x^2 + (1/2 - v 1) * x^2 = 4/5 * x^2 := by
      linear_combination (-x^2) * hsum
    have s2 : v 0 * x + v 1 * x = x / 5 := by linear_combination x * hsum
    have s3 : r * x^2 * q / 2 = v 0 * x * (r * x * (1 * v 0 + 3 * v 1) / 2)
        + v 1 * x * (r * x * (3 * v 0 + 1 * v 1) / 2) := by
      rw [hqdef]; ring
    linarith
  · have hv00 : v 0 = 1/5 := by linarith
    have hq : q = 1/25 := by rw [hqdef, hv00, hv10]; norm_num
    have t10 : ∀ j, t j ≤ 10 * (r * x) := by
      intro j
      have W : ∀ k, w k ≤ 4 * x * symModel.N k := by
        intro k
        have key : ∀ N u : ℝ, 0 ≤ u → u ≤ N → (N - u) * X k ^ 2 + u * X k ≤ 4 * x * N := by
          intro N u hu huN
          have h1 : X k ^ 2 ≤ 4 * x :=
            le_trans (Xsq4 k) (by
              have : x * x ≤ 1 * x := mul_le_mul_of_nonneg_right hx1 hx.le
              rw [sq]; linarith only [this])
          have h2 : X k ≤ 4 * x := le_trans (X2x k) (by linarith)
          have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 huN)
          have := mul_le_mul_of_nonneg_left h2 hu
          linarith
        rw [heq k]
        refine key _ _ ?_ ?_
        · fin_cases k
          exacts [hv0.1, hv1.1]
        · fin_cases k
          · show v 0 ≤ symModel.N 0
            rw [hN0]; linarith [hv0.2]
          · show v 1 ≤ symModel.N 1
            rw [hN1]; linarith [hv1.2]
      have hS : ∑ k, symModel.D j k * w k ≤ 4 * x * 2 := by
        rw [← sym_e j, ← symModel.sum_D_N j, mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (W k) (symModel.D_nonneg j k)
      have := mul_le_mul_of_nonneg_left hS hr.le
      have h0 := mul_pos hr hx
      simp only [ht]
      linarith only [this, h0]
    have t1' : ∀ j, t j ≤ 1 := fun j => le_trans (htE j) (by norm_num)
    have wup0 : w 0 ≤ v 0 * x + 8 * r * x^2 := by
      have h1 : X 0 ≤ x * (1 + 2 * t 0) := by
        refine le_trans (Xhi 0) (mul_le_mul_of_nonneg_left ?_ hx.le)
        have : t 0 ^ 2 ≤ t 0 := by nlinarith only [htnn 0, t1' 0]
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left h1 hv0.1
      have h3 := mul_le_mul_of_nonneg_left (Xsq4 0) n0
      have h4 := mul_le_mul_of_nonneg_left (t10 0) (mul_nonneg hv0.1 hx.le)
      have h5 : x^2 ≤ r * x^2 := le_mul_of_one_le_left (sq_nonneg _) hr1
      rw [hv00] at h2 h3 h4 e0 ⊢
      have h6 : 0 ≤ r * x^2 := mul_nonneg hr.le (sq_nonneg _)
      linarith only [e0, h2, h3, h4, h5, h6]
    have wup1 : w 1 ≤ 8 * r * x^2 := by
      rw [e1, hv10]
      have h3 := Xsq4 1
      have h5 : x^2 ≤ r * x^2 := le_mul_of_one_le_left (sq_nonneg _) hr1
      have h6 : 0 ≤ r * x^2 := mul_nonneg hr.le (sq_nonneg _)
      linarith only [h3, h5, h6]
    have tup0 : t 0 ≤ r * (1/5 * x + 32 * r * x^2) / 2 := by
      rw [ht0]
      have := mul_le_mul_of_nonneg_left
        (show 1 * w 0 + 3 * w 1 ≤ 1/5 * x + 32 * r * x^2 by rw [hv00] at wup0; linarith) hr.le
      linarith
    have sq : ∀ j, X j ^ 2 ≤ x^2 * (1 + 40 * (r * x)) := by
      intro j
      have h1 : X j ^ 2 = x^2 * exp (2 * t j) := by
        rw [hXdef, mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 := expq (2 * t j) (by linarith [htnn j]) (by linarith [htE j])
      have h3 : t j ^ 2 ≤ t j / 2 := by nlinarith only [htnn j, htE j]
      linarith only [h2, h3, t10 j]
    have a0 := mul_le_mul_of_nonneg_left (sq 0) n0
    have a1 := mul_le_mul_of_nonneg_left (sq 1) n1
    have b0 := mul_le_mul_of_nonneg_left (Xhi 0) hv0.1
    have c2 : t 0 ^ 2 ≤ (10 * (r * x))^2 := pow_le_pow_left₀ (htnn 0) (t10 0) 2
    rw [hq]
    rw [hv00] at a0 b0 e0
    rw [hv10] at a1 e1
    have d0 := mul_le_mul_of_nonneg_left tup0 hx.le
    have d1 := mul_le_mul_of_nonneg_left c2 hx.le
    have h3 : 0 ≤ r * x^3 := mul_nonneg hr.le (pow_nonneg hx.le 3)
    have h4 : r * x^3 ≤ r^2 * x^3 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 two_ne_zero) (pow_nonneg hx.le 3)
    have d2 := mul_le_mul_of_nonneg_left (t10 0) (mul_nonneg hr.le (sq_nonneg x))
    nlinarith only [a0, a1, b0, d0, d1, d2, h3, h4, e0, e1]

/-- Coverage 1/5: the even split beats BOTH single-group allocations, i.e. formula (3) under
either labelling of the two tied groups. -/
theorem sym_counterexample :
    ∃ beta0 : ℝ, ∀ beta ≥ beta0, ∀ zm z1 z2,
      IsFinalSize symModel beta (1/2) ![1/10, 1/10] zm →
      IsFinalSize symModel beta (1/2) ![1/5, 0] z1 →
      IsFinalSize symModel beta (1/2) ![0, 1/5] z2 →
      ∑ j, zm j < ∑ j, z1 j ∧ ∑ j, zm j < ∑ j, z2 j := by
  have he : ∀ j, 0 < symModel.e j := fun j => by rw [sym_e]; exact two_pos
  obtain ⟨m, hm⟩ := eventually_large symModel he (eps := 1/2) (by norm_num) (by norm_num)
  have hx : ∀ᶠ r : ℝ in atTop, r * exp (-r) ≤ 1/3000 := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually_lt_const
      (show (0:ℝ) < 1/3000 by norm_num)
    exact this.mono fun r h => by rw [pow_one] at h; exact h.le
  have hx' : ∀ᶠ r : ℝ in atTop, r * exp (-r) ≤ 1/10000 := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually_lt_const
      (show (0:ℝ) < 1/10000 by norm_num)
    exact this.mono fun r h => by rw [pow_one] at h; exact h.le
  obtain ⟨b0, hb0⟩ := eventually_atTop.1 (hm.and (hx.and (hx'.and (eventually_ge_atTop 1))))
  refine ⟨b0, fun beta hbeta zm z1 z2 hzm hz1 hz2 => ?_⟩
  obtain ⟨h, hsmall, hsmall', hr1⟩ := hb0 beta hbeta
  have hN0 : symModel.N 0 = 1/2 := by norm_num [symModel]
  have hN1 : symModel.N 1 = 1/2 := by norm_num [symModel]
  have hfm : ∀ j : Fin 2, 0 ≤ (![1/10, 1/10] : Fin 2 → ℝ) j ∧ (![1/10, 1/10] : Fin 2 → ℝ) j ≤ symModel.N j :=
    Fin.forall_fin_two.2 ⟨by rw [hN0]; norm_num, by rw [hN1]; norm_num⟩
  have hfg : ∀ j : Fin 2, 0 ≤ (![1/5, 0] : Fin 2 → ℝ) j ∧ (![1/5, 0] : Fin 2 → ℝ) j ≤ symModel.N j :=
    Fin.forall_fin_two.2 ⟨by rw [hN0]; norm_num, by rw [hN1]; norm_num⟩
  have hf2 : ∀ j : Fin 2, 0 ≤ (![0, 1/5] : Fin 2 → ℝ) j ∧ (![0, 1/5] : Fin 2 → ℝ) j ≤ symModel.N j :=
    Fin.forall_fin_two.2 ⟨by rw [hN0]; norm_num, by rw [hN1]; norm_num⟩
  obtain ⟨w, hw, hfix⟩ := exists_fixed h hfm
  obtain ⟨ws, hws, hfixs⟩ := exists_fixed h hfg
  have zm0 := finalSize_of_fixed h hw hfix
  have zg0 := finalSize_of_fixed h hws hfixs
  have hswap : IsFinalSize symModel beta (1/2) ![1/5, 0] (fun j => z2 (Equiv.swap 0 1 j)) := by
    obtain ⟨D00, D01, D10, D11⟩ := sym_D
    refine ⟨fun j => hz2.1 _, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · have := hz2.2 1
      simp only [Fin.sum_univ_two, D00, D01, D10, D11, hN0, hN1, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
      rw [this]; ring_nf
    · have := hz2.2 0
      simp only [Fin.sum_univ_two, D00, D01, D10, D11, hN0, hN1, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
      rw [this]; ring_nf
  have h12 : ∑ j, z2 j = ∑ j, z1 j := by
    rw [finalSize_unique symModel h.r_pos (by norm_num) hfg hz1 hswap]
    exact (Equiv.sum_comp (Equiv.swap 0 1) z2).symm
  rw [h12, and_self,
    finalSize_unique symModel h.r_pos (by norm_num) hfm hzm zm0,
    finalSize_unique symModel h.r_pos (by norm_num) hfg hz1 zg0,
    sum_sub_distrib, sum_sub_distrib]
  have A := (sym_expand h hr1 (v := ![1/10, 1/10]) (by norm_num) (by norm_num) (by norm_num)
    hw hfix hsmall).1
  have B := (sym_expand h hr1 (v := ![1/5, 0]) (by norm_num) (by norm_num) (by norm_num)
    hws hfixs hsmall).2 (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at A B
  simp only [Fin.sum_univ_two]
  have key : 60 * beta^2 * exp (-beta)^3 < beta * exp (-beta)^2 / 100 := by
    have h1 : 0 < beta * exp (-beta)^2 := mul_pos h.r_pos (pow_pos (exp_pos _) 2)
    have h2 := mul_le_mul_of_nonneg_left hsmall' h1.le
    nlinarith
  have qa : beta * exp (-beta) ^ 2 * ((1/10:ℝ) ^ 2 + 6 * (1/10 * (1/10)) + (1/10) ^ 2) / 2
      = beta * exp (-beta) ^ 2 / 25 := by ring
  have qb : beta * exp (-beta) ^ 2 * ((1/5:ℝ) ^ 2 + 6 * (1/5 * 0) + 0 ^ 2) / 2
      = beta * exp (-beta) ^ 2 / 50 := by ring
  rw [qa] at A
  rw [qb] at B
  have h1 : 0 < beta * exp (-beta)^2 := mul_pos h.r_pos (pow_pos (exp_pos _) 2)
  linarith

/-- `symModel` has positive, reciprocal contacts and a non-decreasing exposure index. -/
lemma sym_properties : (∀ j k, 0 < symModel.C j k) ∧
    (∀ j k, symModel.N j * symModel.C j k = symModel.N k * symModel.C k j) ∧
    Monotone symModel.e := by
  refine ⟨fun j k => ?_, fun j k => ?_, fun a b _ => by rw [sym_e, sym_e]⟩
  · fin_cases j <;> fin_cases k <;> norm_num [symModel]
  · fin_cases j <;> fin_cases k <;> norm_num [symModel]

/-- Swapping the two labels leaves `symModel` unchanged, so `(0, 1/5)` is formula (3) for the
other order of the tied groups. -/
lemma sym_swap :
    (∀ j, symModel.N (Equiv.swap 0 1 j) = symModel.N j) ∧
    (∀ j k, symModel.C (Equiv.swap 0 1 j) (Equiv.swap 0 1 k) = symModel.C j k) ∧
    (∀ j, symModel.sigma (Equiv.swap 0 1 j) = symModel.sigma j) ∧
    (∀ j, symModel.eta (Equiv.swap 0 1 j) = symModel.eta j) := by
  refine ⟨fun j => ?_, fun j k => ?_, fun _ => rfl, fun _ => rfl⟩
  · fin_cases j <;> simp [symModel]
  · fin_cases j <;> fin_cases k <;> simp [symModel]

lemma sym_greedy : symModel.greedy (1/5) = ![1/5, 0] := by
  have h0 : symModel.pre 0 = 0 := by simp [Model.pre]
  have h1 : symModel.pre 1 = 1/2 := by
    have := symModel.pre_succ 0
    simp only [Fin.val_zero, zero_add] at this
    rw [this, h0]; norm_num [symModel]
  funext j
  fin_cases j
  · simp only [Model.greedy, Fin.zero_eta, h0]
    norm_num [symModel]
  · simp only [Model.greedy, Fin.mk_one, h1]
    norm_num [symModel]

/-- `sym_counterexample` with the existence of the three positive final size solutions. -/
theorem symmetric_tie_counterexample :
    ∃ beta0 : ℝ, ∀ beta ≥ beta0,
      Feasible symModel (1/5) ![1/10, 1/10] ∧
      Feasible symModel (1/5) (symModel.greedy (1/5)) ∧
      Feasible symModel (1/5) ![0, 1/5] ∧
      (∃ zm, IsFinalSize symModel beta (1/2) ![1/10, 1/10] zm) ∧
      (∃ z1, IsFinalSize symModel beta (1/2) (symModel.greedy (1/5)) z1) ∧
      (∃ z2, IsFinalSize symModel beta (1/2) ![0, 1/5] z2) ∧
      ∀ zm z1 z2,
        IsFinalSize symModel beta (1/2) ![1/10, 1/10] zm →
        IsFinalSize symModel beta (1/2) (symModel.greedy (1/5)) z1 →
        IsFinalSize symModel beta (1/2) ![0, 1/5] z2 →
        ∑ j, zm j < ∑ j, z1 j ∧ ∑ j, zm j < ∑ j, z2 j := by
  have he : ∀ j, 0 < symModel.e j := fun j => by rw [sym_e]; exact two_pos
  obtain ⟨b1, h1⟩ := optimal_of_separated symModel he 1 one_pos (1/2) (by norm_num) (by norm_num)
  obtain ⟨b2, h2⟩ := sym_counterexample
  have hN0 : symModel.N 0 = 1/2 := by norm_num [symModel]
  have hN1 : symModel.N 1 = 1/2 := by norm_num [symModel]
  have fm : Feasible symModel (1/5) ![1/10, 1/10] := by
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by norm_num [Fin.sum_univ_two]⟩
    · rw [hN0]; norm_num
    · rw [hN1]; norm_num
  have fg : Feasible symModel (1/5) (symModel.greedy (1/5)) :=
    symModel.greedy_feasible (by norm_num) (by norm_num)
  have f2 : Feasible symModel (1/5) ![0, 1/5] := by
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by simp [Fin.sum_univ_two]⟩
    · rw [hN0]; norm_num
    · rw [hN1]; norm_num
  refine ⟨max b1 b2, fun beta hbeta => ?_⟩
  have ex := (h1 beta (le_trans (le_max_left _ _) hbeta)).1
  rw [div_one] at ex
  refine ⟨fm, fg, f2, (ex _ fm.1).exists, (ex _ fg.1).exists, (ex _ f2.1).exists, ?_⟩
  intro zm z1 z2 hm hg h2'
  rw [sym_greedy] at hg
  exact h2 beta (le_trans (le_max_right _ _) hbeta) zm z1 z2 hm hg h2'

/-- Conjecture 1 as worded, with a non-decreasing exposure index, is false (even if only
`Z(v*) <= Z(v)` is asked). -/
theorem conjecture1_false_with_ties :
    ¬ ∀ (n : ℕ) (M : Model n), (∀ j, 0 < M.e j) → Monotone M.e →
      ∀ gamma : ℝ, 0 < gamma → ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ beta0 : ℝ, ∀ beta ≥ beta0, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        ∀ v zv zg, Feasible M c v →
          IsFinalSize M (beta / gamma) eps v zv →
          IsFinalSize M (beta / gamma) eps (M.greedy c) zg →
          ∑ j, zg j ≤ ∑ j, zv j := by
  intro H
  have he : ∀ j, 0 < tieModel.e j := fun j => by rw [tie_e]; exact two_pos
  obtain ⟨b1, h1⟩ := H 2 tieModel he tie_properties.2.2 1 one_pos (1/2) (by norm_num) (by norm_num)
  obtain ⟨b2, h2⟩ := tie_counterexample
  obtain ⟨hf, ⟨zv, hzv⟩, ⟨zg, hzg⟩, hlt⟩ := h2 (max b1 b2) (le_max_right _ _)
  exact absurd (h1 (max b1 b2) (le_max_left _ _) (1/5) (by norm_num) (by norm_num)
    _ zv zg hf hzv hzg) (not_le.2 (hlt zv zg hzv hzg))

end AppliedTheorems.LeakyVaccineAllocation
