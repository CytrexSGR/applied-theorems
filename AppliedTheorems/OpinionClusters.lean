import Mathlib

/-!
# Opinion clusters: a published formula for the mean cluster spacing fails

## Source
P. S. Dey, S. R. Etesami, A. S. Gopalan, "The 2R-Conjecture for the Hegselmann-Krause model: a proof
in expectation and new directions", arXiv:2508.08299v1, Theorem 3.2 ("Weak 2R-Conjecture").

## The model
Agents sit on the real line. At every step each agent moves to the average of all agents within
distance `R = 1`, itself included. The source starts from a stationary renewal process of intensity
`l` whose gap law has a density, and lets time go to infinity. Theorem 3.2 there says that for every
`l > 0` the final clusters have intensity `l / (2 l + 1)`, so that the mean spacing of neighbouring
clusters tends to 2 as `l → ∞`.

## What is proved here
* `Separated.iterate`, `far_forever`: groups of agents that start more than 1 apart stay more than 1
  apart at every time. There may be infinitely many agents; each group is finite.
* `far_in_limit`: the same for the limit positions, if the agents converge. So every group leaves at
  least one cluster of its own.
* `poisson_exceeds`: `l / (2 l + 1) < l * exp (-l)` for `0 < l ≤ 5/4`.
* `renewal_exceeds`: for `l > 1` and `0 < e < 1/l`, take gaps uniform on `(0, e)` with probability
  `1 - p` and on `(1, 1 + e)` with probability `p = 1/l - e/2`. Then the mean gap is `1/l` and
  `l / (2 l + 1) < l * p`; `p` is the probability of a gap above 1.
* `renewal_intensity_tendsto`: `l * p → 1` as `e → 0`.

## What is not proved here
The step from groups to intensities. In words: a new group starts exactly at a gap above 1, so by
the law of large numbers the groups have intensity `l * P(gap > 1)`, and the clusters have at least
this intensity. For a Poisson start `P(gap > 1) = exp (-l)`. With `poisson_exceeds` the published value
fails for a Poisson start with `0 < l ≤ 5/4`, and with `renewal_exceeds` it fails for a suitable renewal
start for every `l > 1`. Clusters are more than 1 apart, so for `e` small compared with `1/l` the mean
spacing in the second example tends to 1, not to 2.

Convergence of the agents is not proved either; `far_in_limit` assumes it. Each group evolves on its
own as a finite system, and such systems are known to stop after finitely many steps.

Nothing is claimed about a Poisson start with `l → ∞`, nor about the "Strong 2R-Conjecture" of the
source, which assumes a regular start that the second example does not satisfy.
-/

open Finset Filter Topology

namespace AppliedTheorems.OpinionClusters

variable {ι κ : Type*}

/-- The agents within distance 1 of agent `i`, the agent itself included. -/
def nbr (x : ι → ℝ) (i : ι) : Set ι := {j | |x j - x i| ≤ 1}

/-- One synchronous step: every agent moves to the average of its neighbours. -/
noncomputable def step (x : ι → ℝ) (i : ι) : ℝ := (∑ᶠ j ∈ nbr x i, x j) / (nbr x i).ncard

/-- Agent `i` belongs to the group `c i`. Groups are finite, group `k` lies in `[lo k, hi k]`, and the
intervals of different groups are more than 1 apart. -/
structure Separated (c : ι → κ) (lo hi : κ → ℝ) (x : ι → ℝ) : Prop where
  fin : ∀ k, {i | c i = k}.Finite
  mem : ∀ i, lo (c i) ≤ x i ∧ x i ≤ hi (c i)
  far : ∀ u v, u ≠ v → hi u + 1 < lo v ∨ hi v + 1 < lo u

variable {c : ι → κ} {lo hi : κ → ℝ} {x : ι → ℝ}

theorem Separated.step (h : Separated c lo hi x) : Separated c lo hi (step x) := by
  refine ⟨h.fin, fun i => ?_, h.far⟩
  have same : ∀ j ∈ nbr x i, c j = c i := by
    intro j hj
    have hd := abs_le.mp (show |x j - x i| ≤ 1 from hj)
    by_contra hne
    have hi' := h.mem i
    have hj' := h.mem j
    rcases h.far _ _ hne with f | f <;> linarith [hd.1, hd.2, hi'.1, hi'.2, hj'.1, hj'.2]
  have fin : (nbr x i).Finite := (h.fin (c i)).subset same
  have self : i ∈ nbr x i := by simp [nbr]
  have pos : (0 : ℝ) < fin.toFinset.card := by
    exact_mod_cast card_pos.mpr ⟨i, fin.mem_toFinset.mpr self⟩
  have e : OpinionClusters.step x i = (∑ j ∈ fin.toFinset, x j) / fin.toFinset.card := by
    rw [OpinionClusters.step, finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card _ fin]
  rw [e]
  constructor
  · rw [le_div_iff₀ pos]
    calc lo (c i) * fin.toFinset.card = ∑ _j ∈ fin.toFinset, lo (c i) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => by
        have := (h.mem j).1; rwa [same j (fin.mem_toFinset.mp hj)] at this
  · rw [div_le_iff₀ pos]
    calc ∑ j ∈ fin.toFinset, x j ≤ ∑ _j ∈ fin.toFinset, hi (c i) := sum_le_sum fun j hj => by
          have := (h.mem j).2; rwa [same j (fin.mem_toFinset.mp hj)] at this
      _ = _ := by simp [mul_comm]

/-- The groups stay in their intervals at every time. -/
theorem Separated.iterate (h : Separated c lo hi x) (t : ℕ) :
    Separated c lo hi (OpinionClusters.step^[t] x) := by
  induction t with
  | zero => simpa using h
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.step

theorem Separated.dist (h : Separated c lo hi x) {i j : ι} (hij : c i ≠ c j) : 1 < |x i - x j| := by
  have hi' := h.mem i
  have hj' := h.mem j
  rw [lt_abs]
  rcases h.far _ _ hij with f | f
  · right; linarith [hi'.2, hj'.1]
  · left; linarith [hi'.1, hj'.2]

/-- Agents of different groups are more than 1 apart at every time. -/
theorem far_forever (h : Separated c lo hi x) (t : ℕ) {i j : ι} (hij : c i ≠ c j) :
    1 < |OpinionClusters.step^[t] x i - OpinionClusters.step^[t] x j| := (h.iterate t).dist hij

/-- Agents of different groups have limit positions more than 1 apart, so they never share a cluster. -/
theorem far_in_limit (h : Separated c lo hi x) {y : ι → ℝ}
    (hy : ∀ i, Tendsto (fun t => OpinionClusters.step^[t] x i) atTop (𝓝 (y i)))
    {i j : ι} (hij : c i ≠ c j) : 1 < |y i - y j| := by
  have hS : Separated c lo hi y := ⟨h.fin, fun i =>
    ⟨ge_of_tendsto' (hy i) fun t => ((h.iterate t).mem i).1,
      le_of_tendsto' (hy i) fun t => ((h.iterate t).mem i).2⟩, h.far⟩
  exact hS.dist hij

/-- The published intensity lies below `l * exp (-l)` for `0 < l ≤ 5/4`. -/
theorem poisson_exceeds {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 5 / 4) :
    l / (2 * l + 1) < l * Real.exp (-l) := by
  have e5 : Real.exp (5 / 4) < 7 / 2 := by
    have h4 : Real.exp (5 / 4) ^ 4 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hb : Real.exp 1 ^ 5 < (7 / 2 : ℝ) ^ 4 :=
      calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        _ < _ := by norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (h4 ▸ hb)
  have key : Real.exp l < 2 * l + 1 := by
    have cv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (5 / 4 : ℝ))
      (show (0 : ℝ) ≤ 1 - l / (5 / 4) by rw [sub_nonneg, div_le_one (by norm_num)]; exact h1)
      (show (0 : ℝ) ≤ l / (5 / 4) by positivity) (by ring)
    have a : (1 - l / (5 / 4)) • (0 : ℝ) + (l / (5 / 4)) • (5 / 4 : ℝ) = l := by
      simp only [smul_eq_mul]; ring
    rw [a] at cv
    simp only [smul_eq_mul, Real.exp_zero] at cv
    have : l / (5 / 4) * Real.exp (5 / 4) < l / (5 / 4) * (7 / 2) :=
      mul_lt_mul_of_pos_left e5 (by positivity)
    have e : l / (5 / 4) * (7 / 2) = l * (14 / 5) := by ring
    have e' : l / (5 / 4) = l * (4 / 5) := by ring
    linarith
  rw [Real.exp_neg, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by linarith) (Real.exp_pos l)).mpr key) h0

/-- Gaps uniform on `(0, e)` with probability `1 - p` and on `(1, 1 + e)` with probability
`p = 1/l - e/2`: the weights are valid, the mean gap is `1/l`, and `l * p = 1 - l e / 2` exceeds the
published intensity. -/
theorem renewal_exceeds {l e : ℝ} (h1 : 1 < l) (h0 : 0 < e) (he : e < 1 / l) :
    let p := 1 / l - e / 2
    0 < p ∧ p < 1 ∧ (1 - p) * (e / 2) + p * (1 + e / 2) = 1 / l ∧
      l / (2 * l + 1) < l * p ∧ l * p = 1 - l * e / 2 := by
  have hl : 0 < l := by linarith
  have hle : l * e < 1 := by rw [lt_div_iff₀ hl] at he; linarith
  have hl1 : 1 / l < 1 := by rw [div_lt_one hl]; exact h1
  have hp : l * (1 / l - e / 2) = 1 - l * e / 2 := by field_simp
  refine ⟨by linarith, by linarith, by ring, ?_, hp⟩
  rw [hp, div_lt_iff₀ (by linarith)]
  nlinarith

/-- In the example above `l * p` tends to 1 as `e → 0`. -/
theorem renewal_intensity_tendsto {l : ℝ} (hl : 0 < l) :
    Tendsto (fun e : ℝ => l * (1 / l - e / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun e : ℝ => l * (1 / l - e / 2) := by fun_prop
  have := hc.tendsto 0
  simp only [zero_div, sub_zero, mul_one_div_cancel hl.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

end AppliedTheorems.OpinionClusters
