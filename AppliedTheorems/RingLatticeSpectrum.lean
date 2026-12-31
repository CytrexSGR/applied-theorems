import Mathlib

/-!
# Regular ring lattices: an upper bound for the index of the Laplacian spectral radius

## Source
Marco Fabris, "On the Characterization of Regular Ring Lattices and their Relation with the
Dirichlet Kernel", arXiv:2304.11602, Conjecture 1, equation (35). Journal version: Italian Journal
of Pure and Applied Mathematics 51 (2024), 137-160, where the conjecture is still stated as
Conjecture 1.

## The model
`N ≥ 4` vertices sit on a ring and each is joined to its `m` nearest neighbours on both sides, where
`1 ≤ m ≤ n - 1` and `n = N / 2` (rounded down). The Laplacian eigenvalue of index `j` is
`1 + 2 * (m - D m (2 * π * j / N))` with the Dirichlet kernel
`D m x = sin ((m + 1/2) x) / (2 sin (x/2))`. The paper's `j⋆` (the "principal minimiser") is the
smallest index in `{2, ..., n}` that minimises `D m (2 * π * j / N)`, that is, the first index in
that range with the largest eigenvalue. The conjecture says `j⋆ ≤ J = ⌈3N/(4m+2) - 1/2⌉`.

## What is proved
In all statements `N ≥ 4` and `1 ≤ m ≤ N/2 - 1`, unless said otherwise.
* `fabris_conjecture_1`: a principal minimiser exists, and every `j` that is a principal minimiser
  satisfies `j ≤ J`. This is Conjecture 1.
* `isPrincipalMin_unique`: there is at most one principal minimiser (no hypotheses on `N`, `m`).
* `bound_mem`: `J` lies in `{2, ..., N/2}`.
* `value_at_bound_le`: for `J < j ≤ N/2`, the kernel at `J` is at most its value at `j`.
* `eigenvalue_at_bound_ge`: for `J < j ≤ N/2`, the eigenvalue sum at `j` is at most the one at `J`.
* `laplacian_eigenvalue`: if `sin (x/2) ≠ 0`, then
  `∑_{k=1}^m (2 - 2 cos (k x)) = 1 + 2 (m - D m x)`.
* `principal_index_le_ceil`: the conjecture written with eigenvalue sums only and the integer
  ceiling: if `j` in `{2, ..., N/2}` has the largest sum `∑_{k=1}^m (2 - 2 cos (2πjk/N))` over that
  range and is the first index that does, then `j ≤ ⌈3N/(4m+2) - 1/2⌉`.
* `larger_minimiser_exceeds_bound`: at `(N, m) = (8, 3)` one has `J = 2`, the index `2` minimises
  the kernel, and the index `4` has the same value. So the bound holds for the smallest minimiser
  and not for every minimiser.

## What is refuted
Nothing new. The last theorem above only shows why the word "principal" in the conjecture is needed.

## What is not proved
* Conjecture 2 of the paper (the index of the essential spectral radius) is not treated.
* The spectrum of circulant matrices (the paper's Theorem 1) is not reproved: the eigenvalue of
  index `j` is taken to be the sum `∑_{k=1}^m (2 - 2 cos (2πjk/N))`.
* It is not reproved that the largest eigenvalue over all indices is attained in `{2, ..., N/2}`
  (the paper derives this from symmetry and from its Theorem 4).
* No claim is made about when the bound is attained.

## Proof idea
Put `a = 2m+1`, `t = π/N`. Then `2 D m (2 t j) = sin (a t j) / sin (t j)`. At `j = J` the angle
`a t J` is `3π/2 + d` with `|d| ≤ a t / 2`, so the value there is `-cos d / sin (t J)`. A larger `j`
with `-sin (a t j) ≤ cos d` cannot go lower. This settles `a t j < 2π`, and also
`2π ≤ a t j ≤ 3π`, used for `a < 3N/5`. Three ranges remain: `2a ≤ N` and `N/2 < a < 3N/5`, both
with `a t j > 3π` and hence `a ≥ 7`, and `a ≥ 3N/5`. In the last one `J = 2`, and one passes to
`k = N - a` and the ratio `sin (k t j) / sin (t j)`.

## Known before
Parts of the statement were known.
* The source states that the bound is valid for `m = 1` and for `m = 2`, `N ≥ 6` (Remark 4, items 2
  and 3; Remark 4.1 in the journal). The justification for `m = 2` is brief, and the formula printed
  there, `⌈(3N-5)/2⌉`, evidently means `⌈(3N-5)/10⌉`.
* For `m = n - 1` the source proves `j⋆ = 2` (Theorem 5, item 1(f); Theorem 3.3 in the journal), so
  the bound follows. The source also asserts `2 ≤ J ≤ n`.
* The source proves the lower bound `1 + ⌊N/(2m+1)⌋ ≤ j⋆`, gives closed forms or brackets for
  `m ≤ 5`, and reports numerical tests of the upper bound for `N ≤ 10000`. It leaves the general
  upper bound as a conjecture.
* J. Gancio and N. Rubido, "Critical parameters of the synchronisation's stability for coupled maps
  in regular graphs", Chaos, Solitons and Fractals 158 (2022) 112001, arXiv:2201.07633, asserted
  (equations (15) and (36) of the arXiv version) that the largest eigenvalue sits at the floor or
  the ceiling of `3N/(4m+2)`. Their argument is heuristic; apart from the convention at half
  integers, the integer it singles out is `J`. Fabris shows that the two-sided claim is false at
  `(N, m) = (67, 2)`, where `j⋆ = 19`. The theorem here is a one-sided statement,
  `j⋆ ≤ ⌈3N/(4m+2) - 1/2⌉`.
* Also looked at, with no proof of the conjecture found: later work of Gancio and Rubido on
  Lyapunov exponents (keyword search only); G. Baggio and M. Fabris, arXiv:2507.06389 (keyword search
  only); two AI-written notes on frames that cite the source (github.com/oamd-org/research,
  OAMD-2026-0009 and -0043; their summaries were read). The citation indexes of Semantic Scholar and
  OpenAlex listed no papers citing the source.

No proof of the general case was found. The search was not exhaustive: Google Scholar and
MathSciNet were not searched, and an older statement under another name cannot be ruled out.
-/

namespace AppliedTheorems.RingLatticeSpectrum

open Real

/-- The Dirichlet kernel of order `m`, as in the paper. -/
noncomputable def D (m : ℕ) (x : ℝ) : ℝ := sin ((m + 1 / 2) * x) / (2 * sin (x / 2))

/-- The conjectured bound, equation (35). -/
noncomputable def bound (N m : ℕ) : ℕ := ⌈(3 * N : ℝ) / (4 * m + 2) - 1 / 2⌉₊

/-- `j` is the principal (smallest) minimiser of `D m (2πj/N)` over `{2, ..., N/2}`. -/
def IsPrincipalMin (N m j : ℕ) : Prop :=
  j ∈ Finset.Icc 2 (N / 2) ∧
  (∀ i ∈ Finset.Icc 2 (N / 2), D m (2 * π * j / N) ≤ D m (2 * π * i / N)) ∧
  (∀ i ∈ Finset.Icc 2 (N / 2), D m (2 * π * i / N) ≤ D m (2 * π * j / N) → j ≤ i)

/-! ### The Laplacian eigenvalues -/

lemma sum_cos_mul (m : ℕ) (x : ℝ) :
    2 * sin (x / 2) * ∑ k ∈ Finset.Icc 1 m, cos (k * x)
      = sin ((m + 1 / 2) * x) - sin (x / 2) := by
  induction m with
  | zero => simp [inv_mul_eq_div]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x + x / 2 := by ring
    have h2 : ((m : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x - x / 2 := by push_cast; ring
    rw [h1, h2, sin_add, sin_sub]; ring

/-- The eigenvalue `∑_{k=1}^m (2 - 2 cos (k x))` of the ring lattice equals `1 + 2 (m - D m x)`
when `sin (x/2) ≠ 0`. -/
theorem laplacian_eigenvalue (m : ℕ) (x : ℝ) (hx : sin (x / 2) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (k * x)) = 1 + 2 * (m - D m x) := by
  have h := sum_cos_mul m x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, D]
  field_simp
  have e : x * ((m : ℝ) * 2 + 1) / 2 = (m + 1 / 2) * x := by ring
  rw [e]
  linear_combination (-1) * h

/-! ### Trigonometric lemmas -/

lemma sin_le_sin' {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) : sin x ≤ sin y :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy

/-- `sin (k y) = sin y * ∑_{i<k} cos ((k-1-2i) y)`. -/
lemma sin_nat_mul_eq (k : ℕ) (y : ℝ) :
    sin (k * y) = sin y * ∑ i ∈ Finset.range k, cos (((k : ℝ) - 1 - 2 * i) * y) := by
  have key : ∀ i : ℕ, sin y * cos (((k : ℝ) - 1 - 2 * i) * y)
      = sin (((k : ℝ) - 2 * i) * y) / 2 - sin (((k : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * y) / 2 := by
    intro i
    have h1 : ((k : ℝ) - 2 * i) * y = ((k : ℝ) - 1 - 2 * i) * y + y := by ring
    have h2 : ((k : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * y = ((k : ℝ) - 1 - 2 * i) * y - y := by
      push_cast; ring
    rw [h1, h2, sin_add, sin_sub]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_range_sub' (fun i : ℕ => sin (((k : ℝ) - 2 * i) * y) / 2)]
  have h3 : ((k : ℝ) - 2 * k) * y = -(k * y) := by ring
  simp only [Nat.cast_zero, mul_zero, sub_zero, h3, sin_neg]
  ring

/-- `sin (k y) / sin y` decreases on `(0, π/k]`. -/
lemma ratio_antitone (k : ℕ) {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hz : k * z ≤ π)
    (hz' : z < π) : sin (k * z) / sin z ≤ sin (k * y) / sin y := by
  have sy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz : 0 < sin z := sin_pos_of_pos_of_lt_pi (by linarith) hz'
  rw [sin_nat_mul_eq k y, sin_nat_mul_eq k z, mul_div_cancel_left₀ _ sz.ne',
    mul_div_cancel_left₀ _ sy.ne']
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  set c : ℝ := (k : ℝ) - 1 - 2 * i with hc
  have hck : |c| ≤ k := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : ∀ w : ℝ, 0 ≤ w → cos (c * w) = cos (|c| * w) := by
    intro w hw
    rw [← cos_abs (c * w), abs_mul, abs_of_nonneg hw]
  rw [habs y hy.le, habs z (by linarith)]
  refine cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hy.le) ?_
    (mul_le_mul_of_nonneg_left hyz (abs_nonneg _))
  exact le_trans (mul_le_mul_of_nonneg_right hck (by linarith)) hz

lemma sin_pi_div_five_ge : (0.58 : ℝ) ≤ sin (π / 5) := by
  have h5 : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have h5' : √5 ≤ 2.24 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 ≤ sin (π / 5) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have h := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at h
  nlinarith

/-- `sin (π/5) sin (5x) ≥ sin (2x)` for `0 ≤ x ≤ π/10`; equality at `x = π/10`. -/
lemma five_two {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ π / 10) :
    sin (2 * x) ≤ sin (π / 5) * sin (5 * x) := by
  have five : ∀ w : ℝ, sin (5 * w) = sin w * (16 * cos w ^ 4 - 12 * cos w ^ 2 + 1) := by
    intro w
    have h : (5 : ℝ) * w = 3 * w + 2 * w := by ring
    rw [h, sin_add, sin_three_mul, cos_three_mul, sin_two_mul, cos_two_mul]
    have hs : sin w ^ 2 = 1 - cos w ^ 2 := sin_sq w
    have hs3 : sin w ^ 3 = sin w * (1 - cos w ^ 2) := by rw [← hs]; ring
    rw [hs3]; ring
  have hp := pi_pos
  have hp4 := pi_lt_d2
  set c := cos x with hc
  set c0 := cos (π / 10) with hc0
  have hcc : c0 ≤ c := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hx
  have hc09 : 0.9 ≤ c0 := by
    have := one_sub_sq_div_two_le_cos (x := π / 10)
    nlinarith
  have hs := sin_pi_div_five_ge
  have h1 : 1 = sin (π / 10) * (16 * c0 ^ 4 - 12 * c0 ^ 2 + 1) := by
    rw [hc0, ← five]
    rw [show 5 * (π / 10) = π / 2 by ring, sin_pi_div_two]
  have h2 : sin (π / 5) = 2 * sin (π / 10) * c0 := by
    rw [hc0, ← sin_two_mul]; congr 1; ring
  have h3 : sin (π / 5) * (16 * c0 ^ 4 - 12 * c0 ^ 2 + 1) = 2 * c0 := by
    rw [h2]; linear_combination (-2 * c0) * h1
  have h4 : 2 * c ≤ sin (π / 5) * (16 * c ^ 4 - 12 * c ^ 2 + 1) := by
    have hfac : sin (π / 5) * (16 * c ^ 4 - 12 * c ^ 2 + 1) - 2 * c
        = (c - c0) * (sin (π / 5) * ((c + c0) * (16 * (c ^ 2 + c0 ^ 2) - 12)) - 2) := by
      linear_combination h3
    have hA : 1.8 ≤ c + c0 := by linarith
    have hB : 13 ≤ 16 * (c ^ 2 + c0 ^ 2) - 12 := by nlinarith
    have hAB : 23 ≤ (c + c0) * (16 * (c ^ 2 + c0 ^ 2) - 12) := by
      nlinarith [mul_le_mul hA hB (by norm_num) (by linarith)]
    have : 0 ≤ sin (π / 5) * ((c + c0) * (16 * (c ^ 2 + c0 ^ 2) - 12)) - 2 := by
      nlinarith [mul_le_mul hs hAB (by norm_num) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcc) this]
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  rw [five, sin_two_mul, ← hc]
  nlinarith [mul_le_mul_of_nonneg_left h4 hsx]

/-- The inequality needed for `a ≥ 9`, `2a ≤ N`. -/
lemma nine_up {a : ℝ} (ha : a = 9 ∨ 11 ≤ a) :
    sin (7 * π / (4 * a)) ≤ cos (π / 4) * sin (3 * π / a) := by
  have hp := pi_pos
  have hp4 := pi_lt_d4
  rw [cos_pi_div_four]
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h2l : 1.414 ≤ √2 := by
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  rcases ha with rfl | ha
  · rw [show 3 * π / 9 = π / 3 by ring, sin_pi_div_three]
    have h3 : 1.732 ≤ √3 := by
      rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have := sin_le (x := 7 * π / (4 * 9)) (by positivity)
    nlinarith [mul_le_mul h2l h3 (by norm_num) (by positivity)]
  · have ha0 : 0 < a := by linarith
    set w := 7 * π / (4 * a) with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 0.5 := by
      rw [hw, div_le_iff₀ (by positivity)]; linarith
    have hx : 3 * π / a = 12 / 7 * w := by rw [hw]; field_simp; ring
    rw [hx]
    have hs := sin_le (x := w) hw0.le
    have hb := sin_bound (x := 12 / 7 * w) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ 12 / 7 * w by positivity)] at hb
    have hb' := (abs_le.mp hb).1
    have hw2 : w ^ 2 ≤ 0.25 := by nlinarith
    have hw3 : w ^ 3 ≤ 0.25 * w := by nlinarith [mul_le_mul_of_nonneg_left hw2 hw0.le]
    have hw4 : w ^ 4 ≤ 0.125 * w := by nlinarith [mul_le_mul_of_nonneg_left hw3 hw0.le]
    have hlow : 1.43 * w ≤ sin (12 / 7 * w) := by nlinarith
    nlinarith [mul_le_mul h2l hlow (by positivity) (by positivity)]

/-- The inequality needed for `a = 7`, `N ≥ 15`. -/
lemma seven_num : sin (26 * π / 105) ≤ cos (7 * π / 30) * sin (3 * π / 7) := by
  have hp := pi_pos
  have hp4 := pi_lt_d4
  have h1 : sin (26 * π / 105) ≤ √2 / 2 := by
    rw [← sin_pi_div_four]
    exact sin_le_sin' (by positivity) (by linarith) (by linarith)
  have h2 : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h3 : 0.73 ≤ cos (7 * π / 30) := by
    have := one_sub_sq_div_two_le_cos (x := 7 * π / 30)
    nlinarith
  have h4 : 0.97 ≤ sin (3 * π / 7) := by
    rw [← cos_pi_div_two_sub, show π / 2 - 3 * π / 7 = π / 14 by ring]
    have := one_sub_sq_div_two_le_cos (x := π / 14)
    nlinarith
  nlinarith [mul_le_mul h3 h4 (by norm_num) (by linarith)]

/-! ### Comparison of the ratio `sin (a t j) / sin (t j)` -/

/-- If `-sin v ≤ c`, the value at `(v, y)` is at least `-c / sin z` when `z ≤ y`. -/
lemma cmp {v y z c : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hy : y ≤ π / 2) (hc : 0 ≤ c)
    (h : -sin v ≤ c) : -c / sin z ≤ sin v / sin y := by
  have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz (by linarith [pi_pos])
  have hle : sin z ≤ sin y := sin_le_sin' hz.le hzy hy
  have hsy : 0 < sin y := lt_of_lt_of_le hsz hle
  rw [div_le_div_iff₀ hsz hsy]
  nlinarith [mul_le_mul_of_nonneg_left hle hc, mul_le_mul_of_nonneg_right h hsz.le]

/-- If `|value| ≤ 1 / sin w`, `w ≤ y`, and `sin z ≤ c sin w`, then `-c / sin z` is below. -/
lemma cmp_far {v y z w c : ℝ} (hz : 0 < z) (hz2 : z < π) (hw : 0 < w) (hwy : w ≤ y)
    (hy : y ≤ π / 2) (h : sin z ≤ c * sin w) : -c / sin z ≤ sin v / sin y := by
  have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz hz2
  have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw (by linarith [pi_pos])
  have hle : sin w ≤ sin y := sin_le_sin' hw.le hwy hy
  have hsy : 0 < sin y := lt_of_lt_of_le hsw hle
  have hc : 0 ≤ c := by
    by_contra hc
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hc) hsw]
  rw [div_le_div_iff₀ hsz hsy]
  nlinarith [mul_le_mul_of_nonneg_left hle hc, mul_le_mul_of_nonneg_right
    (neg_one_le_sin v) hsz.le]

/-! ### The three ranges for `a t j ≥ 2π` and the case `J = 2` -/

/-- Range `2a ≤ N`. -/
lemma range_one {N a J j : ℕ} (ha7 : 7 ≤ a) (hodd : Odd a) (haN : 2 * a ≤ N) (hJ2 : 2 ≤ J)
    (hlo : 3 * N ≤ 2 * a * J + a) (hhi : 2 * a * J < 3 * N + a) (hJj : J < j) (hj : 2 * j ≤ N)
    {d : ℝ} (hd : a * (π / N * J) = 3 * π / 2 + d) (hd2 : |d| ≤ a * π / (2 * N))
    (hv : 3 * π < a * (π / N * j)) :
    -cos d / sin (π / N * J) ≤ sin (a * (π / N * j)) / sin (π / N * j) := by
  have hp := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ha7' : (7 : ℝ) ≤ a := by exact_mod_cast ha7
  have haN' : 2 * (a : ℝ) ≤ N := by exact_mod_cast haN
  set t : ℝ := π / N with ht
  have ht0 : 0 < t := by positivity
  have htN : t * N = π := by rw [ht]; field_simp
  have hz0 : 0 < t * J := by
    have : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    positivity
  have hy : t * j ≤ π / 2 := by
    have : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
  have hzy : t * J ≤ t * j :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hJj.le) ht0.le
  have hw : 3 * π / a ≤ t * j := by
    rw [div_le_iff₀ ha0]; nlinarith
  have hw0 : (0 : ℝ) < 3 * π / a := by positivity
  have hd4 : |d| ≤ π / 4 := by
    refine hd2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left haN' hp.le]
  have hz : t * J = (3 * π / 2 + d) / a := by
    rw [eq_div_iff ha0.ne', ← hd]; ring
  have hz2 : t * J < π := by linarith
  refine cmp_far hz0 hz2 hw0 hw hy ?_
  have hcosd : cos |d| = cos d := cos_abs d
  by_cases h7 : a = 7
  · subst h7
    by_cases h14 : N = 14
    · subst h14
      have hJ3 : J = 3 := by omega
      subst hJ3
      have hd0 : d = 0 := by
        have : ((7 : ℕ) : ℝ) * (t * ((3 : ℕ) : ℝ)) = 3 * π / 2 := by
          rw [ht]; push_cast; ring
        linarith
      rw [hd0, cos_zero, one_mul]
      apply sin_le_sin' hz0.le
      · rw [ht]; push_cast; linarith
      · push_cast; linarith
    · have h15 : (15 : ℝ) ≤ N := by exact_mod_cast (show 15 ≤ N by omega)
      have hd7 : |d| ≤ 7 * π / 30 := by
        refine hd2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h15 hp.le]
      have hdu := (abs_le.mp hd7).2
      have hc : cos (7 * π / 30) ≤ cos d := by
        rw [← hcosd]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith) hd7
      have h1 : sin (t * J) ≤ sin (26 * π / 105) := by
        apply sin_le_sin' hz0.le
        · rw [hz]; push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
        · linarith
      have h2 : 0 ≤ sin (3 * π / 7) :=
        sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      push_cast
      exact h1.trans (seven_num.trans (mul_le_mul_of_nonneg_right hc h2))
  · have h9 : a = 9 ∨ 11 ≤ a := by
      obtain ⟨r, hr⟩ := hodd
      omega
    have h9' : (a : ℝ) = 9 ∨ (11 : ℝ) ≤ a := by
      rcases h9 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have ha9 : (9 : ℝ) ≤ a := by rcases h9' with h | h <;> linarith
    have hc : cos (π / 4) ≤ cos d := by
      rw [← hcosd]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith) hd4
    have h1 : sin (t * J) ≤ sin (7 * π / (4 * a)) := by
      apply sin_le_sin' hz0.le
      · have e : 7 * π / (4 * a) = (7 * π / 4) / a := by field_simp
        rw [hz, e]
        apply div_le_div_of_nonneg_right _ ha0.le
        linarith [(abs_le.mp hd4).2]
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 0 ≤ sin (3 * π / a) := by
      apply sin_nonneg_of_nonneg_of_le_pi hw0.le
      rw [div_le_iff₀ ha0]; nlinarith
    exact h1.trans ((nine_up h9').trans (mul_le_mul_of_nonneg_right hc h2))

/-- Range `N < 2a`, `5a < 3N`; then `J = 3`. -/
lemma range_two {N a j : ℕ} (hodd : Odd a) (ha7 : 7 ≤ a) (haN : N < 2 * a) (ha5 : 5 * a < 3 * N)
    (hj6 : 6 ≤ j) (hj : 2 * j ≤ N)
    {d : ℝ} (hd : a * (π / N * 3) = 3 * π / 2 + d) (hd2 : |d| ≤ a * π / (2 * N)) :
    -cos d / sin (π / N * 3) ≤ sin (a * (π / N * j)) / sin (π / N * j) := by
  have hp := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast (show 12 ≤ N by omega)
  have ha5' : 5 * (a : ℝ) < 3 * N := by exact_mod_cast ha5
  set t : ℝ := π / N with ht
  have ht0 : 0 < t := by positivity
  have htN : t * N = π := by rw [ht]; field_simp
  have h3t : 3 * t ≤ π / 4 := by nlinarith [mul_le_mul_of_nonneg_left hN12 ht0.le]
  have hy : t * j ≤ π / 2 := by
    have : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
  have hw : 6 * t ≤ t * j := by
    have : (6 : ℝ) ≤ j := by exact_mod_cast hj6
    nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
  refine cmp_far (w := 6 * t) (by linarith) (by linarith) (by linarith) hw hy ?_
  rw [mul_comm t 3]
  have hs : 0 ≤ sin (3 * t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h6 : sin (6 * t) = 2 * sin (3 * t) * cos (3 * t) := by
    rw [← sin_two_mul]; congr 1; ring
  have hcosd : cos |d| = cos d := cos_abs d
  have key : 1 ≤ 2 * cos d * cos (3 * t) := by
    by_cases h18 : 18 ≤ N
    · have h18' : (18 : ℝ) ≤ N := by exact_mod_cast h18
      have hd3 : |d| ≤ 3 * π / 10 := by
        refine hd2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left ha5'.le hp.le]
      have hc1 : cos (3 * π / 10) ≤ cos d := by
        rw [← hcosd]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith) hd3
      have hc2 : 0.58 ≤ cos (3 * π / 10) := by
        rw [← sin_pi_div_two_sub, show π / 2 - 3 * π / 10 = π / 5 by ring]
        exact sin_pi_div_five_ge
      have h3t6 : 3 * t ≤ π / 6 := by nlinarith [mul_le_mul_of_nonneg_left h18' ht0.le]
      have hc3 : cos (π / 6) ≤ cos (3 * t) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h3t6
      rw [cos_pi_div_six] at hc3
      have h3 : 1.732 ≤ √3 := by
        rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hcd : 0.58 ≤ cos d := hc2.trans hc1
      have hct : 0.866 ≤ cos (3 * t) := by linarith
      nlinarith [mul_le_mul hcd hct (by norm_num) (by linarith)]
    · have h12a : 12 * a ≤ 7 * N := by
        obtain ⟨r, hr⟩ := hodd
        have hN17 : N ≤ 17 := by omega
        have hN12' : 12 ≤ N := by omega
        interval_cases N <;> omega
      have h12a' : 12 * (a : ℝ) ≤ 7 * N := by exact_mod_cast h12a
      have hd4 : |d| ≤ π / 4 := by
        have e : d = π * (6 * a - 3 * N) / (2 * N) := by
          have : d = a * (t * 3) - 3 * π / 2 := by linarith
          rw [this, ht]; field_simp; ring
        rw [e, abs_le]
        constructor
        · rw [le_div_iff₀ (by positivity)]
          have : -(N : ℝ) / 2 ≤ 6 * a - 3 * N := by
            have : (N : ℝ) < 2 * a := by exact_mod_cast haN
            linarith
          nlinarith [mul_le_mul_of_nonneg_left this hp.le]
        · rw [div_le_iff₀ (by positivity)]
          have : 6 * (a : ℝ) - 3 * N ≤ N / 2 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left this hp.le]
      have hc1 : cos (π / 4) ≤ cos d := by
        rw [← hcosd]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith) hd4
      have hc3 : cos (π / 4) ≤ cos (3 * t) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h3t
      rw [cos_pi_div_four] at hc1 hc3
      have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      have h20 : (0 : ℝ) ≤ √2 / 2 := by positivity
      nlinarith [mul_le_mul hc1 hc3 h20 (h20.trans hc1)]
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_left key hs]

/-- Range `5a ≥ 3N`, written with `k = N - a`; then `J = 2`. -/
lemma range_three {N k j : ℕ} (hk : 1 ≤ k) (hk5 : 5 * k ≤ 2 * N) (hj3 : 3 ≤ j) (hj : 2 * j ≤ N) :
    (-1 : ℝ) ^ j * (sin (k * (π / N * j)) / sin (π / N * j))
      ≤ sin (k * (π / N * 2)) / sin (π / N * 2) := by
  have hp := pi_pos
  have hp4 := pi_le_four
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast (show 6 ≤ N by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5' : 5 * (k : ℝ) ≤ 2 * N := by exact_mod_cast hk5
  have hj3' : (3 : ℝ) ≤ j := by exact_mod_cast hj3
  have hj' : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj
  set t : ℝ := π / N with ht
  have ht0 : 0 < t := by positivity
  have htN : t * N = π := by rw [ht]; field_simp
  have hy : t * j ≤ π / 2 := by nlinarith [mul_le_mul_of_nonneg_left hj' ht0.le]
  have h2y : t * 2 ≤ t * j := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have h3y : t * 3 ≤ t * j := mul_le_mul_of_nonneg_left hj3' ht0.le
  have hs2 : 0 < sin (t * 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsj : 0 < sin (t * j) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsign : ∀ x : ℝ, (-1 : ℝ) ^ j * x ≤ |x| := by
    intro x
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_pow]; simp
  by_cases hkj : k * j ≤ N
  · have hkj' : (k : ℝ) * j ≤ N := by exact_mod_cast hkj
    have hz : (k : ℝ) * (t * j) ≤ π := by nlinarith [mul_le_mul_of_nonneg_left hkj' ht0.le]
    have h0 : 0 ≤ sin (k * (t * j)) / sin (t * j) :=
      div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hz) hsj.le
    refine (hsign _).trans ?_
    rw [abs_of_nonneg h0]
    exact ratio_antitone k (by positivity) h2y hz (by linarith)
  · have hkj' : (N : ℝ) < k * j := by exact_mod_cast (not_le.mp hkj)
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      omega
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hπ : π < k * (t * j) := by nlinarith [mul_lt_mul_of_pos_left hkj' ht0]
    by_cases hk4 : 4 * k ≤ N
    · have hk4' : 4 * (k : ℝ) ≤ N := by exact_mod_cast hk4
      have h2kt : k * (t * 2) ≤ π / 2 := by nlinarith [mul_le_mul_of_nonneg_left hk4' ht0.le]
      have g2 : (k : ℝ) / 2 ≤ sin (k * (t * 2)) / sin (t * 2) := by
        rw [le_div_iff₀ hs2]
        have h1 := mul_le_sin (x := k * (t * 2)) (by positivity) h2kt
        have h2 := sin_le (x := t * 2) (by positivity)
        have h3 : (k : ℝ) * (t * 2) / 2 ≤ 2 / π * (k * (t * 2)) := by
          have : (1 : ℝ) / 2 ≤ 2 / π := by
            rw [div_le_div_iff₀ (by norm_num) hp]; linarith
          nlinarith [mul_le_mul_of_nonneg_right this
            (show 0 ≤ (k : ℝ) * (t * 2) by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ k / 2 by positivity)]
      have hkpi : π / k ≤ π / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) hk2'
      have hyk : π / k ≤ t * j := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hsk : 2 / (k : ℝ) ≤ sin (π / k) := by
        have h := mul_le_sin (x := π / k) (by positivity) hkpi
        have e : 2 / π * (π / k) = 2 / (k : ℝ) := by field_simp
        linarith
      have hsin : 2 / (k : ℝ) ≤ sin (t * j) :=
        hsk.trans (sin_le_sin' (by positivity) hyk hy)
      have hb : |sin (k * (t * j)) / sin (t * j)| ≤ k / 2 := by
        rw [abs_div, abs_of_pos hsj, div_le_iff₀ hsj]
        refine (abs_sin_le_one _).trans ?_
        have e : (k : ℝ) / 2 * (2 / k) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hsin (show (0 : ℝ) ≤ k / 2 by positivity)]
      exact (hsign _).trans (hb.trans g2)
    · have hk4' : (N : ℝ) < 4 * k := by exact_mod_cast (not_le.mp hk4)
      have h2kt1 : π / 2 < k * (t * 2) := by nlinarith [mul_lt_mul_of_pos_left hk4' ht0]
      have h2kt2 : k * (t * 2) ≤ 4 * π / 5 := by
        nlinarith [mul_le_mul_of_nonneg_left hk5' ht0.le]
      have g2n : sin (π / 5) ≤ sin (k * (t * 2)) := by
        rw [← sin_pi_sub (k * (t * 2))]
        exact sin_le_sin' (by positivity) (by linarith) (by linarith)
      have hs5 := sin_pi_div_five_ge
      by_cases h3 : j = 3
      · subst h3
        have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [e3] at hπ hsj ⊢
        have h3kt : k * (t * 3) ≤ 6 * π / 5 := by
          nlinarith [mul_le_mul_of_nonneg_left hk5' ht0.le]
        have hn : |sin (k * (t * 3))| ≤ sin (π / 5) := by
          have e : sin (k * (t * 3)) = -sin (k * (t * 3) - π) := by
            rw [sin_sub_pi, neg_neg]
          rw [e, abs_neg, abs_of_nonneg
            (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
          exact sin_le_sin' (by linarith) (by linarith) (by linarith)
        have h23 : sin (t * 2) ≤ sin (t * 3) := by
          apply sin_le_sin' (by positivity) (by linarith)
          rw [e3] at hy; exact hy
        refine (hsign _).trans ?_
        rw [abs_div, abs_of_pos hsj]
        exact div_le_div₀ (by linarith) (hn.trans g2n) hs2 h23
      · have g2pos : 0 ≤ sin (k * (t * 2)) / sin (t * 2) :=
          div_nonneg (by linarith) hs2.le
        by_cases h4 : j = 4
        · subst h4
          have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
          rw [e4] at hπ hsj ⊢
          have h4kt : k * (t * 4) ≤ 8 * π / 5 := by
            nlinarith [mul_le_mul_of_nonneg_left hk5' ht0.le]
          have hn : sin (k * (t * 4)) ≤ 0 := by
            have e : sin (k * (t * 4)) = -sin (k * (t * 4) - π) := by
              rw [sin_sub_pi, neg_neg]
            rw [e, neg_nonpos]
            exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Even.neg_one_pow (by decide), one_mul]
          exact (div_nonpos_of_nonpos_of_nonneg hn hsj.le).trans g2pos
        · have hj5 : 5 ≤ j := by omega
          have hj5' : (5 : ℝ) ≤ j := by exact_mod_cast hj5
          have hN10 : (10 : ℝ) ≤ N := by linarith
          have ht10 : t ≤ π / 10 := by nlinarith [mul_le_mul_of_nonneg_left hN10 ht0.le]
          have h52 := five_two ht0.le ht10
          have h5y : 5 * t ≤ t * j := by
            rw [mul_comm 5 t]; exact mul_le_mul_of_nonneg_left hj5' ht0.le
          have hs5t : 0 < sin (5 * t) :=
            sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
          have hsin : sin (5 * t) ≤ sin (t * j) := sin_le_sin' (by positivity) h5y hy
          have h22 : sin (t * 2) = sin (2 * t) := by rw [mul_comm]
          have hb : |sin (k * (t * j)) / sin (t * j)| ≤ 1 / sin (5 * t) := by
            rw [abs_div, abs_of_pos hsj]
            exact div_le_div₀ (by norm_num) (abs_sin_le_one _) hs5t hsin
          refine (hsign _).trans (hb.trans ?_)
          rw [div_le_div_iff₀ hs5t hs2, one_mul, h22]
          exact h52.trans (mul_le_mul_of_nonneg_right g2n hs5t.le)

/-! ### The main theorem -/

/-- The statement in terms of `a = 2m+1` and `f j = sin (a t j) / sin (t j)`. -/
lemma main {N a J j : ℕ} (hodd : Odd a) (ha3 : 3 ≤ a) (haN : a + 1 ≤ N) (hJ2 : 2 ≤ J)
    (hlo : 3 * N ≤ 2 * a * J + a) (hhi : 2 * a * J < 3 * N + a) (hJj : J < j) (hj : 2 * j ≤ N) :
    sin (a * (π / N * J)) / sin (π / N * J) ≤ sin (a * (π / N * j)) / sin (π / N * j) := by
  have hp := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have haN' : (a : ℝ) < N := by exact_mod_cast (show a < N by omega)
  have hlo' : 3 * (N : ℝ) ≤ 2 * a * J + a := by exact_mod_cast hlo
  have hhi' : 2 * (a : ℝ) * J < 3 * N + a := by exact_mod_cast hhi
  have hJj' : (J : ℝ) + 1 ≤ j := by exact_mod_cast hJj
  have hj' : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  obtain ⟨d, hd⟩ : ∃ d, (a : ℝ) * (π / N * J) = 3 * π / 2 + d :=
    ⟨(a : ℝ) * (π / N * J) - 3 * π / 2, by ring⟩
  have ed : d = π * (2 * a * J - 3 * N) / (2 * N) := by
    have : d = a * (π / N * J) - 3 * π / 2 := by linarith
    rw [this]; field_simp
  have hd2 : |d| ≤ a * π / (2 * N) := by
    rw [ed, abs_div, abs_of_pos (show (0 : ℝ) < 2 * N by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_mul, abs_of_pos hp, mul_comm (a : ℝ) π]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [abs_le]; constructor <;> linarith
  have hd2' : |d| < π / 2 := by
    refine lt_of_le_of_lt hd2 ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left haN' hp]
  have hcos : 0 ≤ cos d :=
    cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp hd2').1], by linarith [(abs_lt.mp hd2').2]⟩
  have hfJ : sin (a * (π / N * J)) = -cos d := by
    have e : 3 * π / 2 + d = (d + π / 2) + π := by ring
    rw [hd, e, sin_add_pi, sin_add_pi_div_two]
  rw [hfJ]
  set t : ℝ := π / N with ht
  have ht0 : 0 < t := by positivity
  have htN : t * N = π := by rw [ht]; field_simp
  have hz0 : 0 < t * J := by positivity
  have hy : t * j ≤ π / 2 := by nlinarith [mul_le_mul_of_nonneg_left hj' ht0.le]
  have hzy : t * J ≤ t * j := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have htj : 0 < t * j := lt_of_lt_of_le hz0 hzy
  have of_cmp : -sin (a * (t * j)) ≤ cos d →
      -cos d / sin (t * J) ≤ sin (a * (t * j)) / sin (t * j) :=
    fun h => cmp hz0 hzy hy hcos h
  by_cases h2π : a * (t * j) < 2 * π
  · -- first range: `a t j < 2π`
    apply of_cmp
    have hstep : (a : ℝ) * t / 2 ≥ |d| := by
      have e : (a : ℝ) * t / 2 = a * π / (2 * N) := by rw [ht]; field_simp
      linarith
    have hat : a * (t * J) + a * t ≤ a * (t * j) := by
      have := mul_le_mul_of_nonneg_left hJj' (mul_nonneg ha0.le ht0.le)
      linarith
    have h1 : |d| ≤ a * (t * j) - 3 * π / 2 := by
      have hat0 : 0 ≤ (a : ℝ) * t := by positivity
      linarith [neg_abs_le d]
    have h2 : a * (t * j) - 3 * π / 2 ≤ π := by linarith
    have e : -sin (a * (t * j)) = cos (a * (t * j) - 3 * π / 2) := by
      have e' : a * (t * j) = (a * (t * j) - 3 * π / 2 + π / 2) + π := by ring
      conv_lhs => rw [e']
      rw [sin_add_pi, sin_add_pi_div_two, neg_neg]
    rw [e, ← cos_abs d]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) h2 h1
  · have h2π' : 2 * π ≤ a * (t * j) := not_lt.mp h2π
    by_cases h5 : 5 * a < 3 * N
    · by_cases h3π : a * (t * j) ≤ 3 * π
      · apply of_cmp
        have : 0 ≤ sin (a * (t * j)) := by
          rw [← sin_sub_two_pi]
          exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have h3π' : 3 * π < a * (t * j) := not_le.mp h3π
      have h6 : 6 < a := by
        have : (6 : ℝ) < a := by
          by_contra h
          have := mul_le_mul (not_lt.mp h) hy htj.le (by norm_num : (0 : ℝ) ≤ 6)
          linarith
        exact_mod_cast this
      by_cases h2a : 2 * a ≤ N
      · exact range_one (by omega) hodd h2a hJ2 hlo hhi hJj hj hd hd2 h3π'
      · have hJ3 : J = 3 := by
          have h1 : 2 < J := by
            by_contra h
            have : 2 * a * J ≤ 2 * a * 2 := Nat.mul_le_mul_left _ (by omega)
            omega
          have h2 : J < 4 := by
            by_contra h
            have : 2 * a * 4 ≤ 2 * a * J := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        subst hJ3
        have hj5 : 5 < j := by
          have hjN : 3 * N < a * j := by
            have : 3 * (N : ℝ) < a * j := by
              have h := mul_lt_mul_of_pos_right h3π' hN
              have e : (a : ℝ) * (t * j) * N = a * j * π := by rw [← htN]; ring
              rw [e] at h
              exact lt_of_mul_lt_mul_right (by linarith) hp.le
            exact_mod_cast this
          by_contra h
          have : a * j ≤ a * 5 := Nat.mul_le_mul_left _ (by omega)
          omega
        have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [e3] at hd ⊢
        exact range_two hodd (by omega) (by omega) h5 hj5 hj hd hd2
    · -- `a ≥ 3N/5`, so `J = 2`
      have hJ' : J = 2 := by
        have : J < 3 := by
          by_contra h
          have : 2 * a * 3 ≤ 2 * a * J := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      subst hJ'
      obtain ⟨k, hk⟩ : ∃ k, N = a + k := ⟨N - a, by omega⟩
      have hflip : ∀ i : ℕ, sin (a * (t * i)) = -((-1) ^ i * sin (k * (t * i))) := by
        intro i
        have hNak : (N : ℝ) = a + k := by exact_mod_cast hk
        have e : (a : ℝ) * (t * i) = i * π - k * (t * i) := by
          rw [← htN, hNak]; ring
        rw [e, sin_nat_mul_pi_sub]
      have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have h3 := range_three (N := N) (k := k) (j := j) (by omega) (by omega) (by omega) hj
      rw [← ht] at h3
      rw [← hfJ, hflip 2, hflip j]
      have : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [this, e2, one_mul, neg_div, neg_div, neg_le_neg_iff, mul_div_assoc]
      exact h3

/-- Arithmetic facts about the bound, with `a = 2m+1`. -/
lemma bound_facts {N m : ℕ} (_hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N / 2 - 1) :
    3 * N ≤ 2 * (2 * m + 1) * bound N m + (2 * m + 1) ∧
    2 * (2 * m + 1) * bound N m < 3 * N + (2 * m + 1) ∧
    2 ≤ bound N m ∧ bound N m ≤ N / 2 := by
  have hD : (0 : ℝ) < 4 * m + 2 := by positivity
  have hpos : (0 : ℝ) ≤ (3 * N : ℝ) / (4 * m + 2) - 1 / 2 := by
    have : (1 : ℝ) / 2 ≤ (3 * N : ℝ) / (4 * m + 2) := by
      rw [div_le_div_iff₀ (by norm_num) hD]
      have : 2 * m + 1 ≤ 3 * N := by omega
      have : 2 * (m : ℝ) + 1 ≤ 3 * N := by exact_mod_cast this
      linarith
    linarith
  have h1 : (3 * N : ℝ) / (4 * m + 2) - 1 / 2 ≤ bound N m := Nat.le_ceil _
  have h2 : (bound N m : ℝ) < (3 * N : ℝ) / (4 * m + 2) - 1 / 2 + 1 := Nat.ceil_lt_add_one hpos
  have e : (3 * N : ℝ) / (4 * m + 2) * (4 * m + 2) = 3 * N := div_mul_cancel₀ _ hD.ne'
  have A : 3 * N ≤ 2 * (2 * m + 1) * bound N m + (2 * m + 1) := by
    have : (3 * N : ℝ) ≤ 2 * (2 * m + 1) * bound N m + (2 * m + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hD.le]
    exact_mod_cast this
  have B : 2 * (2 * m + 1) * bound N m < 3 * N + (2 * m + 1) := by
    have : 2 * (2 * (m : ℝ) + 1) * bound N m < 3 * N + (2 * m + 1) := by
      nlinarith [mul_lt_mul_of_pos_right h2 hD]
    exact_mod_cast this
  refine ⟨A, B, ?_, ?_⟩
  · by_contra h
    have : 2 * (2 * m + 1) * bound N m ≤ 2 * (2 * m + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · by_contra h
    have h3 : (2 * m + 1) * (N + 1) ≤ (2 * m + 1) * (2 * bound N m) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : 3 * N ≤ (2 * m + 1) * N := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- `J = ⌈3N/(4m+2) - 1/2⌉` is an admissible index. -/
theorem bound_mem {N m : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N / 2 - 1) :
    bound N m ∈ Finset.Icc 2 (N / 2) :=
  Finset.mem_Icc.mpr ⟨(bound_facts hN hm hmn).2.2.1, (bound_facts hN hm hmn).2.2.2⟩

lemma D_eq (N m j : ℕ) :
    D m (2 * π * j / N)
      = sin (((2 * m + 1 : ℕ) : ℝ) * (π / N * j)) / sin (π / N * j) / 2 := by
  unfold D
  rw [show ((m : ℝ) + 1 / 2) * (2 * π * j / N) = ((2 * m + 1 : ℕ) : ℝ) * (π / N * j) by
    push_cast; ring, show 2 * π * (j : ℝ) / N / 2 = π / N * j by ring, div_div, mul_comm]
  ring

/-- No index above `J` gives a smaller value of the Dirichlet kernel. -/
theorem value_at_bound_le {N m j : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N / 2 - 1)
    (hj : bound N m < j) (hjn : j ≤ N / 2) :
    D m (2 * π * bound N m / N) ≤ D m (2 * π * j / N) := by
  obtain ⟨A, B, C, _⟩ := bound_facts hN hm hmn
  rw [D_eq, D_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  exact main (odd_two_mul_add_one m) (by omega) (by omega) C A B hj (by omega)

/-- **Fabris, Conjecture 1.** The principal minimiser exists and is at most
`⌈3N/(4m+2) - 1/2⌉`. -/
theorem fabris_conjecture_1 (N m : ℕ) (hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N / 2 - 1) :
    (∃ j, IsPrincipalMin N m j) ∧ ∀ j, IsPrincipalMin N m j → j ≤ bound N m := by
  constructor
  · set f : ℕ → ℝ := fun j => D m (2 * π * j / N) with hf
    have hne : (Finset.Icc 2 (N / 2)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ f hne
    set S := (Finset.Icc 2 (N / 2)).filter (fun i => f i ≤ f j0) with hS
    have hSne : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0, le_rfl⟩⟩
    have hmem := Finset.mem_filter.mp (S.min'_mem hSne)
    refine ⟨S.min' hSne, hmem.1, fun i hi => hmem.2.trans (hmin i hi), fun i hi hle => ?_⟩
    exact S.min'_le i (Finset.mem_filter.mpr ⟨hi, hle.trans hmem.2⟩)
  · rintro j ⟨hj, hmin, hfirst⟩
    by_contra h
    have hlt : bound N m < j := not_le.mp h
    have hle := value_at_bound_le hN hm hmn hlt (Finset.mem_Icc.mp hj).2
    exact h (hfirst _ (bound_mem hN hm hmn) hle)

/-- The same bound read on the Laplacian eigenvalues themselves: no index `j` in `(J, n]` has a
larger eigenvalue than the index `J`. -/
theorem eigenvalue_at_bound_ge {N m j : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N / 2 - 1)
    (hj : bound N m < j) (hjn : j ≤ N / 2) :
    ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (k * (2 * π * j / N)))
      ≤ ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (k * (2 * π * bound N m / N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsin : ∀ i : ℕ, 1 ≤ i → i ≤ N / 2 → sin (2 * π * i / N / 2) ≠ 0 := by
    intro i hi hin
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    have hiN : (i : ℝ) < N := by exact_mod_cast (show i < N by omega)
    have e : 2 * π * (i : ℝ) / N / 2 = π * i / N := by ring
    rw [e]
    refine (sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity) ?_).ne'
    rw [div_lt_iff₀ hN0]
    exact mul_lt_mul_of_pos_left hiN pi_pos
  have hb := Finset.mem_Icc.mp (bound_mem hN hm hmn)
  rw [laplacian_eigenvalue m _ (hsin j (by omega) hjn),
    laplacian_eigenvalue m _ (hsin _ (by omega) hb.2)]
  have := value_at_bound_le hN hm hmn hj hjn
  linarith

/-- The hypotheses can be met: the smallest case and the paper's example `(N, m) = (67, 2)`. -/
example : (∃ j, IsPrincipalMin 4 1 j) ∧ (∃ j, IsPrincipalMin 67 2 j) :=
  ⟨(fabris_conjecture_1 4 1 (by norm_num) (by norm_num) (by norm_num)).1,
    (fabris_conjecture_1 67 2 (by norm_num) (by norm_num) (by norm_num)).1⟩

/-- There is at most one principal minimiser. -/
theorem isPrincipalMin_unique {N m j k : ℕ} (hj : IsPrincipalMin N m j)
    (hk : IsPrincipalMin N m k) : j = k :=
  le_antisymm (hj.2.2 k hk.1 (hk.2.1 j hj.1)) (hk.2.2 j hj.1 (hj.2.1 k hk.1))

/-- The conjecture written with the Laplacian eigenvalues only, with the integer ceiling and
`m < N/2`: the first index in `{2, ..., N/2}` with the largest eigenvalue is at most
`⌈3N/(4m+2) - 1/2⌉`. -/
theorem principal_index_le_ceil (N m j : ℕ) (hN : 4 ≤ N) (hm : 1 ≤ m) (hmn : m < N / 2)
    (hj : j ∈ Finset.Icc 2 (N / 2))
    (hmax : ∀ i ∈ Finset.Icc 2 (N / 2),
      ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (2 * π * i * k / N))
        ≤ ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (2 * π * j * k / N)))
    (hfirst : ∀ i ∈ Finset.Icc 2 (N / 2),
      ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (2 * π * j * k / N))
        ≤ ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (2 * π * i * k / N)) → j ≤ i) :
    (j : ℤ) ≤ ⌈(3 * (N:ℝ)) / (4 * (m:ℝ) + 2) - (1:ℝ) / 2⌉ := by
  have hm' : m ≤ N / 2 - 1 := by omega
  have key : ∀ i ∈ Finset.Icc 2 (N / 2),
      ∑ k ∈ Finset.Icc 1 m, (2 - 2 * cos (2 * π * i * k / N))
        = 1 + 2 * (m - D m (2 * π * i / N)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hs : sin (2 * π * i / N / 2) ≠ 0 := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hiN : (i : ℝ) < N := by exact_mod_cast (show i < N by omega)
      rw [show 2 * π * (i : ℝ) / N / 2 = π * i / N by ring]
      refine (sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity) ?_).ne'
      rw [div_lt_iff₀ hN0]
      exact mul_lt_mul_of_pos_left hiN pi_pos
    rw [← laplacian_eigenvalue m _ hs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 3; ring
  have h := (fabris_conjecture_1 N m hN hm hm').2 j ⟨hj, fun i hi => by
      have := hmax i hi; rw [key i hi, key j hj] at this; linarith,
    fun i hi hle => hfirst i hi (by rw [key i hi, key j hj]; linarith)⟩
  have hb : (bound N m : ℤ) = ⌈(3 * (N:ℝ)) / (4 * (m:ℝ) + 2) - (1:ℝ) / 2⌉ := by
    unfold bound
    refine Int.natCast_ceil_eq_ceil ?_
    have h1 : (1 : ℝ) / 2 ≤ (3 * N : ℝ) / (4 * m + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 2 * (m : ℝ) + 1 ≤ 3 * N := by exact_mod_cast (show 2 * m + 1 ≤ 3 * N by omega)
      linarith
    linarith
  rw [← hb]; exact_mod_cast h

/-- Larger minimisers can exceed the bound. For `(N, m) = (8, 3)` the bound is `2`, the index `2`
minimises the kernel, and the index `4` has the same value. -/
theorem larger_minimiser_exceeds_bound :
    bound 8 3 = 2 ∧
    (∀ i ∈ Finset.Icc (2 : ℕ) (8 / 2), D 3 (2 * π * (2 : ℕ) / (8 : ℕ)) ≤ D 3 (2 * π * i / (8 : ℕ))) ∧
    D 3 (2 * π * (4 : ℕ) / (8 : ℕ)) = D 3 (2 * π * (2 : ℕ) / (8 : ℕ)) := by
  have hb : bound 8 3 = 2 := by
    unfold bound; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have h24 : D 3 (2 * π * (4 : ℕ) / (8 : ℕ)) = D 3 (2 * π * (2 : ℕ) / (8 : ℕ)) := by
    have e4 : 2 * π * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π := by push_cast; ring
    have e2 : 2 * π * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 2 := by push_cast; ring
    have a4 : (((3 : ℕ) : ℝ) + 1 / 2) * π = (π / 2 + π) + 2 * π := by push_cast; ring
    have a2 : (((3 : ℕ) : ℝ) + 1 / 2) * (π / 2) = 2 * π - π / 4 := by push_cast; ring
    have b2 : π / 2 / 2 = π / 4 := by ring
    have hs : sin (π / 4) ≠ 0 := by
      rw [sin_pi_div_four]; positivity
    rw [e4, e2]
    unfold D
    rw [a4, a2, b2, sin_add_two_pi, sin_add_pi, sin_two_pi_sub, sin_pi_div_two]
    field_simp
  refine ⟨hb, ?_, h24⟩
  intro i hi
  have h := value_at_bound_le (N := 8) (m := 3) (j := i) (by norm_num) (by norm_num)
    (by norm_num)
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with h2 | h2
  · subst h2; exact le_rfl
  · rw [hb] at h
    exact h h2 (Finset.mem_Icc.mp hi).2

/-- Values of the bound: the paper's example and two small cases. -/
example : bound 67 2 = 20 := by unfold bound; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
example : bound 9 2 = 3 := by unfold bound; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
example : bound 100 1 = 50 := by unfold bound; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

end AppliedTheorems.RingLatticeSpectrum
