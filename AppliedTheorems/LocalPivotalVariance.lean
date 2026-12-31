import Mathlib

/-!
# The local pivotal method against sampling with replacement: the sharp constant is 2

## Setting

Units carry inclusion probabilities `π i ∈ [0,1]` with integer sum `n` (and `y i = 0` if
`π i = 0`). A *pivotal design* (Deville and Tillé) starts at `p = π` and repeatedly picks two
undecided units `a`, `b` (those with `0 < p < 1`). If `p a + p b ≤ 1`, one of them receives the
sum and the other `0` (`a` with probability `p a / (p a + p b)`). Otherwise one receives `1` and
the other `p a + p b - 1` (`a` receives `1` with probability `(1 - p b) / (2 - p a - p b)`).
The sample `S` consists of the units that end with `p = 1`.

The pair may depend on the whole past. In the code a `Rule` returns the probability of each
ordered pair given the list of all states so far, so it cannot depend on the coin of the current
step. A design that uses additional independent randomness has such conditional probabilities.

`z i = y i / π i`, `Yhat = ∑_{i ∈ S} z i`, `V = Var(Yhat)`, `Y = ∑ y i`, and
`V_WR = ∑ π i (z i - Y/n)^2`, the variance under multinomial (with replacement) sampling.
`v_HH = ∑_{k ∈ S} (n z k - Yhat)^2 / (n (n-1))`.

* LPM2 (`lpm false d`): pick an undecided unit uniformly, take its nearest undecided neighbour
  (ties split uniformly), update the pair.
* LPM1 (`lpm true d`): the same, but update only if the two are mutual nearest neighbours.
  A rejected proposal changes nothing and a new one is drawn, so the pair that is updated next has
  the proposal law normalised over the accepted pairs.

## What is proved

Background, not claimed as new (see Sources). For every pivotal design:
`joint_inclusion_le` (`π_ij ≤ π_i π_j`), `var_le` (`V ≤ 2 ∑ π (1-π) (z - c)^2` for all `c`),
`var_le_two_Vwr` (`V ≤ 2 V_WR`), `Ex_vHH` (`E v_HH = (n V_WR - V)/(n-1)` for `n ≥ 2`) and
`var_le_Ex_vstar` (`2 (n-1)/(n-2) v_HH` is conservative in expectation for `n ≥ 3`).

Main results.
* `two_class_bounds`, `two_class_lower`, `exists_config`: take `2M` points `a_i`, `b_j` in
  `R^(2M-1)` with squared distance `1` inside a class and `1 - 1/(4M) + (i+j)/(16 M^2)` between
  `a_i` and `b_j`, all `π = 1/K`, `n K = 2M`, and `z = +1` on the `a`, `-1` on the `b`. Then
  `V_WR = n` and `2 (1-1/K) (n - 2 sqrt n - 2) ≤ V ≤ 2 (1-1/K) n`. In fact
  `V ≥ 2 (1-1/K) n - 2 sqrt (2 (1-1/K) n)`.
  This holds for LPM1 **and for LPM2**.
* `isLUB_ratios`: the supremum of `V / V_WR` over finite populations, inclusion probabilities,
  point configurations in any dimension (unstandardised Euclidean distance) and responses is `2`,
  for LPM1 and for LPM2.
* `vHH_ratio_limit`, `vHH_understates`: along these populations `E v_HH / V` tends to
  `1 / (2 (1-1/K))`, so the with replacement estimator can understate the variance by a factor
  approaching `2`.
* `planar_lpm1`, `planar_lpm2`: seven points in the plane with `n = 3`. LPM1 has `V = 5/4`,
  `V_WR = 1`, `E v_HH = 7/8`; LPM2 (other `y`) has `V = 25195/24192 > V_WR = 1`.
* `copies_lpm1`, `copies_lpm2`: widely separated copies keep `V / V_WR` for arbitrarily large
  populations. They do not keep `E v_HH / V`.

## What is not proved

* Nothing about sharpness of `2` in a fixed dimension. The construction needs dimension `N - 1`.
  In the plane only the ratios of the examples above are shown.
* Nothing for standardised or other distances, and nothing about spatially smooth responses: `y`
  is chosen adversarially. This is a statement about guarantees that hold for every response.

## Proof idea

One update changes `Yhat`'s conditional mean by a mean zero amount of variance
`m (z a - z b)^2`, where `m = p a p b` or `(1 - p a)(1 - p b)`, and lowers `∑ p (1-p)` by `2m`.
This gives the background bounds by induction along the process.

For the lower bound, in the two class populations the nearest neighbour of a unit is in the other
class as long as that class has undecided units, so both methods pair opposite classes. Let
`Q = ∑ p (1-p)` and `L = ∑ z p (1-p)`. For an opposite pair `L` is a martingale with step
variance at most `4m`, while the energy `4m` is added to the variance. Hence for every `t > 0`
`2 Q - V(p) ≤ (L^2 + V(p) + t^2) / t` (`cross_potential`); at exhaustion of one class
`Q = |L|` and `V = 0`. At the start `L = 0`, and `t = sqrt (2Q)` gives the bound.

The planar values are checked by the kernel against a table of all reachable states
(`decide +kernel`, rational arithmetic).

## Sources

* J.-C. Deville, Y. Tillé, Unequal probability sampling without replacement through a splitting
  method, Biometrika 1998 (pivotal method).
* A. Grafström, N. Lundström, L. Schelin, Spatially balanced sampling through the pivotal method,
  Biometrics 2012 (LPM1, LPM2).
* A. Shimizu, X. Cheng, C. Musco, J. Weare, Improved active learning via dependent leverage score
  sampling, arXiv:2310.04966 (ICLR 2024), Appendix B: negative correlation and fixed size give the
  factor `2` variance bound. Equivalently, negatively correlated fixed size laws are 2-spectrally
  independent. The background bounds above are therefore known; the shift by `c` and the factor
  `2 (n-1)/(n-2)` are routine consequences.
* M. Greene, S. Dasgupta, arXiv:2610.05464, state `π_ij ≤ π_i π_j` for the local pivotal methods.
* G. Chauvet, A. Ruiz-Gazen, arXiv:1609.02688: ordered and random order pivotal sampling are more
  accurate than multinomial sampling. Their theorem does not cover orders that depend on outcomes,
  as in the local pivotal method. The phrase "any implementation of pivotal sampling" in their
  abstract does not extend to that method (`planar_lpm1`, `planar_lpm2`).
* That the factor `2` is attained by *some* negatively correlated fixed size design is immediate
  already for `n = 2`. The point here is that the local pivotal method itself approaches it.
* A statement of the failure of the with replacement guarantee for the local pivotal method was
  not found in a literature search, which was not exhaustive (several full texts were not read).
-/

namespace AppliedTheorems.LocalPivotalVariance

open Finset

/-! ### Pivotal sampling -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The units that are still undecided in the state `p`. -/
noncomputable def undecided (p : ι → ℝ) : Finset ι := {i | 0 < p i ∧ p i < 1}

/-- The units with `p i = 1`. In a final state this is the sample. -/
noncomputable def sample (p : ι → ℝ) : Finset ι := {i | p i = 1}

/-- New values of the two units of a pair with values `u`, `v`; `t` is the result of the coin. -/
noncomputable def newPair (u v : ℝ) (t : Bool) : ℝ × ℝ :=
  if u + v ≤ 1 then (if t then (u + v, 0) else (0, u + v))
  else (if t then (1, u + v - 1) else (u + v - 1, 1))

/-- Probabilities of the coin in the Deville-Tille update. -/
noncomputable def coinProb (u v : ℝ) (t : Bool) : ℝ :=
  if u + v ≤ 1 then (if t then u / (u + v) else v / (u + v))
  else (if t then (1 - v) / (2 - (u + v)) else (1 - u) / (2 - (u + v)))

/-- The state after updating the pair `a`, `b` with coin result `t`. -/
noncomputable def coinNext (p : ι → ℝ) (a b : ι) (t : Bool) : ι → ℝ :=
  Function.update (Function.update p a (newPair (p a) (p b) t).1) b (newPair (p a) (p b) t).2

/-- Expectation of `g` of the next state, over the coin of one Deville-Tille update. -/
noncomputable def coinStep (p : ι → ℝ) (a b : ι) (g : (ι → ℝ) → ℝ) : ℝ :=
  ∑ t : Bool, coinProb (p a) (p b) t * g (coinNext p a b t)

/-- A rule for choosing the pair. It sees the list of all states so far, the current one first,
and returns the probability of each ordered pair. -/
abbrev Rule (ι : Type*) := List (ι → ℝ) → ι × ι → ℝ

/-- `w` is a probability distribution on pairs of distinct undecided units of `p`. -/
structure IsPairLaw (p : ι → ℝ) (w : ι × ι → ℝ) : Prop where
  nonneg : ∀ ab, 0 ≤ w ab
  sum_one : ∑ ab, w ab = 1
  support : ∀ a b, w (a, b) ≠ 0 → a ∈ undecided p ∧ b ∈ undecided p ∧ a ≠ b

/-- A pivotal design: whenever two units are undecided, the rule picks a pair of them. -/
def IsPivotal (q : Rule ι) : Prop :=
  ∀ p h, 2 ≤ #(undecided p) → IsPairLaw p (q (p :: h))

/-- Expectation of `f (final sample)` for the process started at `p` with history `h`, running
for at most `k` updates. -/
noncomputable def run (q : Rule ι) (f : Finset ι → ℝ) : ℕ → List (ι → ℝ) → (ι → ℝ) → ℝ
  | 0, _, p => f (sample p)
  | k + 1, h, p =>
    if #(undecided p) < 2 then f (sample p)
    else ∑ ab, q (p :: h) ab * coinStep p ab.1 ab.2 (run q f k (p :: h))

/-- Expectation of `f (S)`, where `S` is the sample drawn with inclusion probabilities `π`. -/
noncomputable def Ex (q : Rule ι) (π : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  run q f (Fintype.card ι) [] π

/-- The estimator `Yhat`: the sum of `z` over the sample. -/
def Yhat (z : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, z i

/-- The design variance `V = Var(Yhat)`. -/
noncomputable def Var (q : Rule ι) (π z : ι → ℝ) : ℝ :=
  Ex q π (fun S => (Yhat z S - Ex q π (Yhat z)) ^ 2)

/-- The variance `V_WR` of multinomial (with replacement) sampling. -/
noncomputable def Vwr (π y : ι → ℝ) : ℝ :=
  ∑ i, π i * (y i / π i - (∑ j, y j) / (∑ j, π j)) ^ 2

/-- The with-replacement (Hansen-Hurwitz) variance estimator `v_HH` for sample size `n`. -/
noncomputable def vHH (n : ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ k ∈ S, (n * z k - Yhat z S) ^ 2) / (n * (n - 1))

/-! #### One update -/

/-- The factor `m` of one update: the variance of the change of `p a`. -/
noncomputable def pairVar (u v : ℝ) : ℝ := if u + v ≤ 1 then u * v else (1 - u) * (1 - v)

section Scalar

variable {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
include hu hu1 hv hv1

lemma coinProb_nonneg (t : Bool) : 0 ≤ coinProb u v t := by
  unfold coinProb
  split_ifs <;> apply div_nonneg <;> linarith

lemma coinProb_sum : ∑ t, coinProb u v t = 1 := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : 2 - (u + v) ≠ 0 := by linarith
  unfold coinProb
  split_ifs <;> simp [Fintype.sum_bool] <;> field_simp
  ring

lemma newPair_spec (t : Bool) :
    (0 ≤ (newPair u v t).1 ∧ (newPair u v t).1 ≤ 1) ∧
    (0 ≤ (newPair u v t).2 ∧ (newPair u v t).2 ≤ 1) ∧
    (newPair u v t).1 + (newPair u v t).2 = u + v ∧
    (¬ (0 < (newPair u v t).1 ∧ (newPair u v t).1 < 1) ∨
      ¬ (0 < (newPair u v t).2 ∧ (newPair u v t).2 < 1)) := by
  unfold newPair
  split_ifs with h <;> dsimp only
  · refine ⟨⟨by linarith, h⟩, by norm_num, by ring, Or.inr (by norm_num)⟩
  · refine ⟨by norm_num, ⟨by linarith, h⟩, by ring, Or.inl (by norm_num)⟩
  · refine ⟨by norm_num, ⟨by linarith, by linarith⟩, by ring, Or.inl (by norm_num)⟩
  · refine ⟨⟨by linarith, by linarith⟩, by norm_num, by ring, Or.inr (by norm_num)⟩

lemma coin_mean : ∑ t, coinProb u v t * (newPair u v t).1 = u := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : 2 - (u + v) ≠ 0 := by linarith
  unfold coinProb newPair
  split_ifs <;> simp [Fintype.sum_bool] <;> field_simp
  ring

lemma coin_sq : ∑ t, coinProb u v t * ((newPair u v t).1 - u) ^ 2 = pairVar u v := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : 2 - (u + v) ≠ 0 := by linarith
  unfold coinProb newPair pairVar
  split_ifs <;> simp [Fintype.sum_bool] <;> field_simp <;> ring

lemma pairVar_nonneg : 0 ≤ pairVar u v := by
  unfold pairVar
  split_ifs
  · positivity
  · apply mul_nonneg <;> linarith

/-- Second moment of the change of `u(1-u) - v(1-v)` in one update. -/
lemma coin_signed_sq :
    ∑ t, coinProb u v t *
      (((newPair u v t).1 * (1 - (newPair u v t).1)
          - (newPair u v t).2 * (1 - (newPair u v t).2))
        - (u * (1 - u) - v * (1 - v))) ^ 2 ≤ 4 * pairVar u v := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : 2 - (u + v) ≠ 0 := by linarith
  have hm := pairVar_nonneg hu hu1 hv hv1
  by_cases h : u + v ≤ 1
  · have e : ∑ t, coinProb u v t *
        (((newPair u v t).1 * (1 - (newPair u v t).1)
            - (newPair u v t).2 * (1 - (newPair u v t).2))
          - (u * (1 - u) - v * (1 - v))) ^ 2 = 4 * pairVar u v * (1 - (u + v)) ^ 2 := by
      simp only [coinProb, newPair, pairVar, ite_eq_left h, Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false]
      field_simp
      ring
    rw [e]
    have : (1 - (u + v)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
    nlinarith
  · have e : ∑ t, coinProb u v t *
        (((newPair u v t).1 * (1 - (newPair u v t).1)
            - (newPair u v t).2 * (1 - (newPair u v t).2))
          - (u * (1 - u) - v * (1 - v))) ^ 2 = 4 * pairVar u v * (u + v - 1) ^ 2 := by
      simp only [coinProb, newPair, pairVar, ite_eq_right h, Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false]
      field_simp
      ring
    rw [e]
    have : (u + v - 1) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
    nlinarith

end Scalar

/-- The hypotheses of one update: two distinct undecided units. -/
structure Valid (p : ι → ℝ) (a b : ι) : Prop where
  ha : a ∈ undecided p
  hb : b ∈ undecided p
  ne : a ≠ b

lemma mem_undecided {p : ι → ℝ} {i : ι} : i ∈ undecided p ↔ 0 < p i ∧ p i < 1 := by
  simp [undecided]

lemma IsPairLaw.valid {p : ι → ℝ} {w} (hw : IsPairLaw p w) {a b : ι} (h : w (a, b) ≠ 0) :
    Valid p a b :=
  let ⟨h1, h2, h3⟩ := hw.support a b h
  ⟨h1, h2, h3⟩

variable {p : ι → ℝ} {a b : ι}

lemma coinNext_apply (hv : Valid p a b) (t : Bool) (i : ι) :
    coinNext p a b t i = p i + ((newPair (p a) (p b) t).1 - p a) *
      ((if i = a then 1 else 0) - (if i = b then 1 else 0)) := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  have hs := (newPair_spec ha.1 ha.2 hb.1 hb.2 t).2.2.1
  have hab := hv.ne
  unfold coinNext
  by_cases hib : i = b
  · subst hib
    rw [Function.update_self, ite_eq_right hab.symm, ite_eq_left rfl]
    linarith
  · rw [Function.update_of_ne hib, ite_eq_right hib]
    by_cases hia : i = a
    · subst hia; rw [Function.update_self, ite_eq_left rfl]; ring
    · rw [Function.update_of_ne hia, ite_eq_right hia]; ring

lemma coinNext_left (hv : Valid p a b) (t : Bool) :
    coinNext p a b t a = (newPair (p a) (p b) t).1 := by
  rw [coinNext_apply hv, ite_eq_left rfl, ite_eq_right hv.ne]; ring

lemma coinNext_right (t : Bool) : coinNext p a b t b = (newPair (p a) (p b) t).2 := by
  simp [coinNext]

lemma coinNext_other (t : Bool) {i : ι} (ha : i ≠ a) (hb : i ≠ b) : coinNext p a b t i = p i := by
  simp [coinNext, Function.update_of_ne, ha, hb]

/-- A sum over all units changes only through the two units of the pair. -/
lemma sum_coinNext (hv : Valid p a b) (t : Bool) (F : ι → ℝ → ℝ) :
    ∑ i, F i (coinNext p a b t i) = ∑ i, F i (p i)
      + (F a (newPair (p a) (p b) t).1 - F a (p a))
      + (F b (newPair (p a) (p b) t).2 - F b (p b)) := by
  have h : ∑ i, (F i (coinNext p a b t i) - F i (p i))
      = ∑ i ∈ {a, b}, (F i (coinNext p a b t i) - F i (p i)) := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [coinNext_other t hi.1 hi.2, sub_self]
  rw [sum_pair hv.ne, sum_sub_distrib, coinNext_left hv, coinNext_right] at h
  linarith

lemma coinStep_congr {g g' : (ι → ℝ) → ℝ} (h : ∀ t, g (coinNext p a b t) = g' (coinNext p a b t)) :
    coinStep p a b g = coinStep p a b g' := by
  simp only [coinStep, h]

lemma coinStep_add (g g' : (ι → ℝ) → ℝ) :
    coinStep p a b (fun x => g x + g' x) = coinStep p a b g + coinStep p a b g' := by
  simp only [coinStep, mul_add, sum_add_distrib]

lemma coinStep_sub (g g' : (ι → ℝ) → ℝ) :
    coinStep p a b (fun x => g x - g' x) = coinStep p a b g - coinStep p a b g' := by
  simp only [coinStep, mul_sub, sum_sub_distrib]

lemma coinStep_const_mul (c : ℝ) (g : (ι → ℝ) → ℝ) :
    coinStep p a b (fun x => c * g x) = c * coinStep p a b g := by
  simp only [coinStep, mul_sum, mul_left_comm]

lemma coinStep_const (hv : Valid p a b) (c : ℝ) : coinStep p a b (fun _ => c) = c := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  rw [coinStep, ← sum_mul, coinProb_sum ha.1 ha.2 hb.1 hb.2, one_mul]

lemma coinStep_mono (hv : Valid p a b) {g g' : (ι → ℝ) → ℝ}
    (h : ∀ t, g (coinNext p a b t) ≤ g' (coinNext p a b t)) :
    coinStep p a b g ≤ coinStep p a b g' := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (coinProb_nonneg ha.1 ha.2 hb.1 hb.2 t)

/-! #### Averages over the pair -/

/-- Average of `F` over the pair with law `w`. -/
noncomputable def avg (w : ι × ι → ℝ) (F : ι → ι → ℝ) : ℝ := ∑ ab, w ab * F ab.1 ab.2

omit [DecidableEq ι] in
lemma avg_congr {w : ι × ι → ℝ} {F G : ι → ι → ℝ} (h : ∀ a b, w (a, b) ≠ 0 → F a b = G a b) :
    avg w F = avg w G := by
  refine sum_congr rfl fun ab _ => ?_
  by_cases h0 : w ab = 0
  · simp [h0]
  · rw [h ab.1 ab.2 h0]

lemma avg_le {w : ι × ι → ℝ} (hw : IsPairLaw p w) {F G : ι → ι → ℝ}
    (h : ∀ a b, w (a, b) ≠ 0 → F a b ≤ G a b) : avg w F ≤ avg w G := by
  refine sum_le_sum fun ab _ => ?_
  by_cases h0 : w ab = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h ab.1 ab.2 h0) (hw.nonneg ab)

lemma avg_const {w : ι × ι → ℝ} (hw : IsPairLaw p w) (c : ℝ) : avg w (fun _ _ => c) = c := by
  rw [avg, ← sum_mul, hw.sum_one, one_mul]

omit [DecidableEq ι] in
lemma avg_add (w : ι × ι → ℝ) (F G : ι → ι → ℝ) :
    avg w (fun a b => F a b + G a b) = avg w F + avg w G := by
  simp only [avg, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
lemma avg_sub (w : ι × ι → ℝ) (F G : ι → ι → ℝ) :
    avg w (fun a b => F a b - G a b) = avg w F - avg w G := by
  simp only [avg, mul_sub, sum_sub_distrib]

omit [DecidableEq ι] in
lemma avg_const_mul (w : ι × ι → ℝ) (c : ℝ) (F : ι → ι → ℝ) :
    avg w (fun a b => c * F a b) = c * avg w F := by
  simp only [avg, mul_sum, mul_left_comm]

/-! #### States that can occur -/

/-- Values in `[0, 1]` with an integer sum. -/
structure Adm (p : ι → ℝ) : Prop where
  mem : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  int : ∃ n : ℕ, ∑ i, p i = n

lemma decided_val (hp : Adm p) {i : ι} (hi : i ∉ undecided p) :
    p i = if i ∈ sample p then 1 else 0 := by
  have h := hp.mem i
  simp only [undecided, mem_filter, mem_univ, true_and, not_and, not_lt] at hi
  simp only [sample, mem_filter, mem_univ, true_and]
  split_ifs with h1
  · exact h1
  · by_contra h0
    exact h1 (le_antisymm h.2 (hi (lt_of_le_of_ne h.1 (Ne.symm h0))))

/-- With an integer sum there is never exactly one undecided unit. -/
lemma card_ne_one (hp : Adm p) : #(undecided p) ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  obtain ⟨n, hn⟩ := hp.int
  have hrest : ∀ i ∈ univ.erase a, p i = if i ∈ sample p then 1 else 0 := by
    intro i hi
    apply decided_val hp
    rw [ha, mem_singleton]
    exact (mem_erase.1 hi).1
  have hpa := mem_undecided.1 (show a ∈ undecided p by simp [ha])
  rw [← add_sum_erase _ _ (mem_univ a), sum_congr rfl hrest, sum_boole] at hn
  set m := #({i ∈ univ.erase a | i ∈ sample p}) with hm
  have h1 : (m : ℝ) < n := by linarith
  have h2 : (n : ℝ) < m + 1 := by linarith
  have h1' : m < n := by exact_mod_cast h1
  have h2' : n < m + 1 := by exact_mod_cast h2
  omega

lemma sum_eq_sample (hp : Adm p) (h : undecided p = ∅) (z : ι → ℝ) :
    ∑ i ∈ sample p, z i = ∑ i, p i * z i := by
  have : ∀ i, p i * z i = if i ∈ sample p then z i else 0 := by
    intro i
    rw [decided_val hp (i := i) (by simp [h])]
    split_ifs <;> simp
  simp only [this, sum_ite_mem, univ_inter]

lemma next_spec (hp : Adm p) (hv : Valid p a b) (t : Bool) :
    Adm (coinNext p a b t) ∧ ∑ i, coinNext p a b t i = ∑ i, p i ∧
      #(undecided (coinNext p a b t)) < #(undecided p) := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  obtain ⟨h1, h2, h3, h4⟩ := newPair_spec ha.1 ha.2 hb.1 hb.2 t
  have hsum : ∑ i, coinNext p a b t i = ∑ i, p i := by
    have := sum_coinNext hv t (fun _ x => x)
    linarith
  refine ⟨⟨fun i => ?_, ?_⟩, hsum, ?_⟩
  · by_cases hib : i = b
    · subst hib; rw [coinNext_right]; exact h2
    by_cases hia : i = a
    · subst hia; rw [coinNext_left hv]; exact h1
    rw [coinNext_other t hia hib]; exact hp.mem i
  · rw [hsum]; exact hp.int
  · apply card_lt_card
    have hsub : undecided (coinNext p a b t) ⊆ undecided p := by
      intro i hi
      by_cases hib : i = b
      · subst hib; exact hv.hb
      by_cases hia : i = a
      · subst hia; exact hv.ha
      rw [mem_undecided, coinNext_other t hia hib] at hi
      exact mem_undecided.2 hi
    rw [ssubset_iff_of_subset hsub]
    rcases h4 with h4 | h4
    · exact ⟨a, hv.ha, fun h => h4 (by rw [← coinNext_left hv]; exact mem_undecided.1 h)⟩
    · refine ⟨b, hv.hb, fun h => h4 ?_⟩
      rw [mem_undecided, coinNext_right] at h
      exact h

/-! #### The process -/

lemma run_done (q : Rule ι) (f : Finset ι → ℝ) (k : ℕ) (h) (hp : #(undecided p) < 2) :
    run q f k h p = f (sample p) := by
  cases k with
  | zero => rfl
  | succ k => rw [run, ite_eq_left hp]

lemma run_step (q : Rule ι) (f : Finset ι → ℝ) (k : ℕ) (h) (hp : 2 ≤ #(undecided p)) :
    run q f (k + 1) h p =
      avg (q (p :: h)) (fun a b => coinStep p a b (run q f k (p :: h))) := by
  rw [run, ite_eq_right (not_lt.2 hp)]; rfl

/-- Induction along the process. -/
lemma state_induction {P : ℕ → List (ι → ℝ) → (ι → ℝ) → Prop}
    (done : ∀ k h p, Adm p → undecided p = ∅ → P k h p)
    (step : ∀ k h p, Adm p → 2 ≤ #(undecided p) → #(undecided p) ≤ k + 1 →
      (∀ a b, Valid p a b → ∀ t, Adm (coinNext p a b t) ∧
        #(undecided (coinNext p a b t)) ≤ k ∧ P k (p :: h) (coinNext p a b t)) →
      P (k + 1) h p) :
    ∀ k h p, Adm p → #(undecided p) ≤ k → P k h p := by
  intro k
  induction k with
  | zero => exact fun h p hp hk => done _ _ _ hp (card_eq_zero.1 (Nat.le_zero.1 hk))
  | succ k ih =>
    intro h p hp hk
    by_cases h2 : 2 ≤ #(undecided p)
    · refine step k h p hp h2 hk fun a b hv t => ?_
      obtain ⟨hA, -, hlt⟩ := next_spec hp hv t
      have : #(undecided (coinNext p a b t)) ≤ k := by omega
      exact ⟨hA, this, ih _ _ hA this⟩
    · have := card_ne_one hp
      exact done _ _ _ hp (card_eq_zero.1 (by omega))

variable {q : Rule ι}

lemma run_add (hq : IsPivotal q) (f g : Finset ι → ℝ) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    run q (fun S => f S + g S) k h p = run q f k h p + run q g k h p := by
  refine state_induction (P := fun k h p => run q (fun S => f S + g S) k h p
    = run q f k h p + run q g k h p) ?_ ?_ k h p hp hk
  · intro k h p _ h0
    simp only [run_done q _ k h (p := p) (by simp [h0])]
  · intro k h p _ h2 _ ih
    simp only [run_step q _ k h h2]
    rw [← avg_add]
    refine avg_congr fun a b hw => ?_
    rw [← coinStep_add]
    exact coinStep_congr fun t => (ih a b ((hq p h h2).valid hw) t).2.2

lemma run_const_mul (hq : IsPivotal q) (c : ℝ) (f : Finset ι → ℝ) {k h} (hp : Adm p)
    (hk : #(undecided p) ≤ k) : run q (fun S => c * f S) k h p = c * run q f k h p := by
  refine state_induction (P := fun k h p => run q (fun S => c * f S) k h p = c * run q f k h p)
    ?_ ?_ k h p hp hk
  · intro k h p _ h0
    simp only [run_done q _ k h (p := p) (by simp [h0])]
  · intro k h p _ h2 _ ih
    simp only [run_step q _ k h h2]
    rw [← avg_const_mul]
    refine avg_congr fun a b hw => ?_
    rw [← coinStep_const_mul]
    exact coinStep_congr fun t => (ih a b ((hq p h h2).valid hw) t).2.2

lemma run_const (hq : IsPivotal q) (c : ℝ) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    run q (fun _ => c) k h p = c := by
  refine state_induction (P := fun k h p => run q (fun _ => c) k h p = c) ?_ ?_ k h p hp hk
  · intro k h p _ h0
    rw [run_done q _ k h (p := p) (by simp [h0])]
  · intro k h p _ h2 _ ih
    rw [run_step q _ k h h2]
    conv_rhs => rw [← avg_const (hq p h h2) c]
    refine avg_congr fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    conv_rhs => rw [← coinStep_const hv c]
    exact coinStep_congr fun t => (ih a b hv t).2.2

lemma run_mono (hq : IsPivotal q) {f g : Finset ι → ℝ} (hfg : ∀ S, f S ≤ g S) {k h} (hp : Adm p)
    (hk : #(undecided p) ≤ k) : run q f k h p ≤ run q g k h p := by
  refine state_induction (P := fun k h p => run q f k h p ≤ run q g k h p) ?_ ?_ k h p hp hk
  · intro k h p _ h0
    simp only [run_done q _ k h (p := p) (by simp [h0])]
    exact hfg _
  · intro k h p _ h2 _ ih
    simp only [run_step q _ k h h2]
    refine avg_le (hq p h h2) fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    exact coinStep_mono hv fun t => (ih a b hv t).2.2

/-- The sample has size `sum p` in every outcome. -/
lemma run_congr_card (hq : IsPivotal q) {f g : Finset ι → ℝ} {k h} (hp : Adm p)
    (hk : #(undecided p) ≤ k) (hfg : ∀ S : Finset ι, (#S : ℝ) = ∑ i, p i → f S = g S) :
    run q f k h p = run q g k h p := by
  refine state_induction (P := fun k h p =>
    (∀ S : Finset ι, (#S : ℝ) = ∑ i, p i → f S = g S) → run q f k h p = run q g k h p)
    ?_ ?_ k h p hp hk hfg
  · intro k h p hp h0 hfg
    simp only [run_done q _ k h (p := p) (by simp [h0])]
    apply hfg
    have := sum_eq_sample hp h0 (fun _ => 1)
    simpa using this
  · intro k h p hp h2 _ ih hfg
    simp only [run_step q _ k h h2]
    refine avg_congr fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    refine coinStep_congr fun t => (ih a b hv t).2.2 fun S hS => hfg S ?_
    rw [hS, (next_spec hp hv t).2.1]

/-- `sum p_i z_i`, the conditional expectation of `Yhat` in state `p`. -/
noncomputable def center (z p : ι → ℝ) : ℝ := ∑ i, p i * z i

lemma center_next {z : ι → ℝ} (hv : Valid p a b) (t : Bool) :
    center z (coinNext p a b t) = center z p + ((newPair (p a) (p b) t).1 - p a) * (z a - z b) := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  have hs := (newPair_spec ha.1 ha.2 hb.1 hb.2 t).2.2.1
  have := sum_coinNext hv t (fun i x => x * z i)
  have h2 : (newPair (p a) (p b) t).2 = p a + p b - (newPair (p a) (p b) t).1 := by linarith
  unfold center
  rw [this, h2]
  ring

/-- Mean and second moment of the change of `p a` in one update. -/
lemma coinStep_delta (hv : Valid p a b) (c d e : ℝ) :
    ∑ t, coinProb (p a) (p b) t *
        (c + d * ((newPair (p a) (p b) t).1 - p a) + e * ((newPair (p a) (p b) t).1 - p a) ^ 2)
      = c + e * pairVar (p a) (p b) := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  have h1 := coinProb_sum ha.1 ha.2 hb.1 hb.2
  have h2 := coin_mean ha.1 ha.2 hb.1 hb.2
  have h3 := coin_sq ha.1 ha.2 hb.1 hb.2
  simp only [Fintype.sum_bool] at h1 h2 h3 ⊢
  linear_combination (c - d * p a) * h1 + d * h2 + e * h3

lemma coinStep_center {z : ι → ℝ} (hv : Valid p a b) :
    coinStep p a b (center z) = center z p := by
  have := coinStep_delta hv (center z p) (z a - z b) 0
  rw [zero_mul, add_zero] at this
  conv_rhs => rw [← this]
  refine sum_congr rfl fun t _ => ?_
  rw [center_next hv]; ring

lemma coinStep_center_sq {z : ι → ℝ} (hv : Valid p a b) :
    coinStep p a b (fun x => (center z x - center z p) ^ 2)
      = pairVar (p a) (p b) * (z a - z b) ^ 2 := by
  have := coinStep_delta hv 0 0 ((z a - z b) ^ 2)
  rw [zero_add, mul_comm] at this
  rw [← this]
  refine sum_congr rfl fun t _ => ?_
  dsimp only; rw [center_next hv]; ring

/-- `Yhat` is conditionally unbiased. -/
lemma run_sum (hq : IsPivotal q) (z : ι → ℝ) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    run q (fun S => ∑ i ∈ S, z i) k h p = center z p := by
  refine state_induction (P := fun k h p => run q (fun S => ∑ i ∈ S, z i) k h p = center z p)
    ?_ ?_ k h p hp hk
  · intro k h p hp h0
    rw [run_done q _ k h (p := p) (by simp [h0])]
    exact sum_eq_sample hp h0 z
  · intro k h p _ h2 _ ih
    rw [run_step q _ k h h2]
    conv_rhs => rw [← avg_const (hq p h h2) (center z p)]
    refine avg_congr fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    conv_rhs => rw [← coinStep_center (z := z) hv]
    exact coinStep_congr fun t => (ih a b hv t).2.2

/-- Conditional variance of `Yhat` in state `p`. -/
noncomputable def spread (q : Rule ι) (z : ι → ℝ) (k : ℕ) (h : List (ι → ℝ)) (p : ι → ℝ) : ℝ :=
  run q (fun S => (∑ i ∈ S, z i - center z p) ^ 2) k h p

lemma run_sq (hq : IsPivotal q) (z : ι → ℝ) (c : ℝ) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    run q (fun S => (∑ i ∈ S, z i - c) ^ 2) k h p = spread q z k h p + (center z p - c) ^ 2 := by
  set m := center z p with hm
  have e : (fun S : Finset ι => (∑ i ∈ S, z i - c) ^ 2) = fun S =>
      (∑ i ∈ S, z i - m) ^ 2 + (2 * (m - c) * ∑ i ∈ S, z i + ((m - c) ^ 2 - 2 * (m - c) * m)) := by
    funext S; ring
  rw [e, run_add hq _ _ hp hk, run_add hq _ _ hp hk, run_const_mul hq _ _ hp hk,
    run_sum hq z hp hk, run_const hq _ hp hk, spread, ← hm]
  ring

lemma spread_done (q : Rule ι) (z : ι → ℝ) (k : ℕ) (h) (hp : Adm p) (h0 : #(undecided p) < 2) :
    spread q z k h p = 0 := by
  have : undecided p = ∅ := card_eq_zero.1 (by have := card_ne_one hp; omega)
  rw [spread, run_done q _ k h h0, sum_eq_sample hp this, center, sub_self]
  ring

/-- One step of the variance: `V = E [m (z_a - z_b)^2 + V(next state)]`. -/
lemma spread_step (hq : IsPivotal q) (z : ι → ℝ) {k h} (hp : Adm p) (h2 : 2 ≤ #(undecided p))
    (hk : #(undecided p) ≤ k + 1) :
    spread q z (k + 1) h p = avg (q (p :: h)) (fun a b =>
      pairVar (p a) (p b) * (z a - z b) ^ 2 + coinStep p a b (spread q z k (p :: h))) := by
  rw [spread, run_step q _ k h h2]
  refine avg_congr fun a b hw => ?_
  have hv := (hq p h h2).valid hw
  rw [← coinStep_center_sq hv, add_comm, ← coinStep_add]
  refine coinStep_congr fun t => ?_
  obtain ⟨hA, -, hlt⟩ := next_spec hp hv t
  exact run_sq hq z _ hA (by omega)

lemma spread_nonneg (hq : IsPivotal q) (z : ι → ℝ) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    0 ≤ spread q z k h p := by
  have := run_mono (h := h) hq (f := fun _ => 0)
    (g := fun S => (∑ i ∈ S, z i - center z p) ^ 2) (fun S => sq_nonneg _) hp hk
  rwa [run_const hq 0 hp hk] at this

lemma coinStep_weighted (hv : Valid p a b) (c : ι → ℝ) :
    coinStep p a b (fun x => ∑ i, x i * (1 - x i) * c i)
      = ∑ i, p i * (1 - p i) * c i - pairVar (p a) (p b) * (c a + c b) := by
  have ha := mem_undecided.1 hv.ha
  have hb := mem_undecided.1 hv.hb
  have := coinStep_delta hv (∑ i, p i * (1 - p i) * c i)
    ((1 - 2 * p a) * c a - (1 - 2 * p b) * c b) (-(c a + c b))
  rw [neg_mul, ← sub_eq_add_neg, mul_comm (c a + c b)] at this
  rw [← this]
  refine sum_congr rfl fun t _ => ?_
  have hs := (newPair_spec ha.1 ha.2 hb.1 hb.2 t).2.2.1
  have h2 : (newPair (p a) (p b) t).2 = p a + p b - (newPair (p a) (p b) t).1 := by linarith
  dsimp only
  rw [sum_coinNext hv t (fun i x => x * (1 - x) * c i), h2]
  ring

/-- The upper bound in conditional form. -/
lemma spread_le (hq : IsPivotal q) (z : ι → ℝ) (c : ℝ) {k h} (hp : Adm p)
    (hk : #(undecided p) ≤ k) :
    spread q z k h p ≤ 2 * ∑ i, p i * (1 - p i) * (z i - c) ^ 2 := by
  refine state_induction (P := fun k h p =>
    spread q z k h p ≤ 2 * ∑ i, p i * (1 - p i) * (z i - c) ^ 2) ?_ ?_ k h p hp hk
  · intro k h p hp h0
    rw [spread_done q z k h hp (by simp [h0])]
    refine mul_nonneg zero_le_two (sum_nonneg fun i _ => ?_)
    have := hp.mem i
    exact mul_nonneg (mul_nonneg this.1 (by linarith)) (sq_nonneg _)
  · intro k h p hp h2 hk ih
    rw [spread_step hq z hp h2 hk]
    conv_rhs => rw [← avg_const (hq p h h2) (2 * ∑ i, p i * (1 - p i) * (z i - c) ^ 2)]
    refine avg_le (hq p h h2) fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    have h1 := coinStep_mono hv (g := spread q z k (p :: h))
      (g' := fun x => 2 * ∑ i, x i * (1 - x i) * (z i - c) ^ 2) fun t => (ih a b hv t).2.2
    rw [coinStep_const_mul, coinStep_weighted hv] at h1
    have ha := mem_undecided.1 hv.ha
    have hb := mem_undecided.1 hv.hb
    have hm := pairVar_nonneg ha.1 ha.2 hb.1 hb.2
    have hz : (z a - z b) ^ 2 ≤ 2 * ((z a - c) ^ 2 + (z b - c) ^ 2) := by
      nlinarith [sq_nonneg (z a + z b - 2 * c)]
    nlinarith [mul_le_mul_of_nonneg_left hz hm]

/-! #### Statements about the design -/

omit [DecidableEq ι] in
lemma card_undecided_le (p : ι → ℝ) : #(undecided p) ≤ Fintype.card ι := card_le_univ _

theorem Ex_Yhat (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) (z : ι → ℝ) :
    Ex q π (Yhat z) = ∑ i, π i * z i :=
  run_sum hq z hπ (card_undecided_le _)

lemma Var_eq_spread (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) (z : ι → ℝ) :
    Var q π z = spread q z (Fintype.card ι) [] π := by
  unfold Var
  rw [Ex_Yhat hq hπ]
  rfl

/-- The first order inclusion probabilities are the prescribed ones. -/
theorem inclusion_prob (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) (i : ι) :
    Ex q π (fun S => if i ∈ S then 1 else 0) = π i := by
  have h := Ex_Yhat hq hπ (fun j => if j = i then 1 else 0)
  have e : (Yhat fun j => if j = i then (1 : ℝ) else 0) = fun S => if i ∈ S then 1 else 0 := by
    funext S; simp [Yhat]
  rw [e] at h
  simpa using h

/-- **Background.** Negative correlation of every pair: `π_ij ≤ π_i π_j`. -/
theorem joint_inclusion_le (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) {i j : ι} (hij : i ≠ j) :
    Ex q π (fun S => if i ∈ S ∧ j ∈ S then 1 else 0) ≤ π i * π j := by
  refine state_induction (P := fun k h p =>
    run q (fun S => if i ∈ S ∧ j ∈ S then 1 else 0) k h p ≤ p i * p j)
    ?_ ?_ _ [] π hπ (card_undecided_le _)
  · intro k h p hp h0
    rw [run_done q _ k h (p := p) (by simp [h0])]
    rw [decided_val hp (i := i) (by simp [h0]), decided_val hp (i := j) (by simp [h0])]
    split_ifs <;> simp_all
  · intro k h p hp h2 _ ih
    rw [run_step q _ k h h2]
    conv_rhs => rw [← avg_const (hq p h h2) (p i * p j)]
    refine avg_le (hq p h h2) fun a b hw => ?_
    have hv := (hq p h h2).valid hw
    refine (coinStep_mono hv (g' := fun x => x i * x j) fun t => (ih a b hv t).2.2).trans ?_
    set di : ℝ := (if i = a then 1 else 0) - (if i = b then 1 else 0) with hdi
    set dj : ℝ := (if j = a then 1 else 0) - (if j = b then 1 else 0) with hdj
    have hd : di * dj ≤ 0 := by
      have hab := hv.ne
      rw [hdi, hdj]
      split_ifs <;> first | (subst_vars; contradiction) | norm_num
    have ha := mem_undecided.1 hv.ha
    have hb := mem_undecided.1 hv.hb
    have hm := pairVar_nonneg ha.1 ha.2 hb.1 hb.2
    have e : coinStep p a b (fun x => x i * x j) = p i * p j + di * dj * pairVar (p a) (p b) := by
      rw [← coinStep_delta hv (p i * p j) (p i * dj + p j * di) (di * dj)]
      refine sum_congr rfl fun t _ => ?_
      dsimp only
      rw [coinNext_apply hv, coinNext_apply hv, ← hdi, ← hdj]
      ring
    rw [e]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hd hm]

/-- **Background.** `V ≤ 2 sum π_i (1 - π_i) (z_i - c)^2` for every `c`. -/
theorem var_le (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) (z : ι → ℝ) (c : ℝ) :
    Var q π z ≤ 2 * ∑ i, π i * (1 - π i) * (z i - c) ^ 2 := by
  rw [Var_eq_spread hq hπ]
  exact spread_le hq z c hπ (card_undecided_le _)

/-- The bound of `var_le` at `c = Y / n` is at most `2 V_WR`. -/
theorem weighted_le_Vwr {π : ι → ℝ} (hπ : Adm π) (y : ι → ℝ) :
    2 * ∑ i, π i * (1 - π i) * (y i / π i - (∑ j, y j) / (∑ j, π j)) ^ 2 ≤ 2 * Vwr π y := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) zero_le_two
  have := hπ.mem i
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith

/-- **Background.** `V ≤ 2 V_WR`. -/
theorem var_le_two_Vwr (hq : IsPivotal q) {π : ι → ℝ} (hπ : Adm π) (y : ι → ℝ) :
    Var q π (fun i => y i / π i) ≤ 2 * Vwr π y :=
  (var_le hq hπ _ ((∑ j, y j) / (∑ j, π j))).trans (weighted_le_Vwr hπ y)

/-- Expectation of the with-replacement estimator: `E v_HH = (n V_WR - V) / (n - 1)`. -/
theorem Ex_vHH (hq : IsPivotal q) {π y : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1)
    (hy : ∀ i, π i = 0 → y i = 0) {n : ℕ} (hn : ∑ i, π i = n) (h2 : 2 ≤ n) :
    Ex q π (vHH n (fun i => y i / π i))
      = (n * Vwr π y - Var q π (fun i => y i / π i)) / (n - 1) := by
  have hA : Adm π := ⟨hπ, n, hn⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  set z := fun i => y i / π i with hz
  have hk := card_undecided_le π
  have e1 : Ex q π (vHH n z) = Ex q π (fun S => (n - 1 : ℝ)⁻¹ *
      (n * (∑ i ∈ S, z i ^ 2) + (-1) * (∑ i ∈ S, z i - 0) ^ 2)) := by
    refine run_congr_card hq hA hk fun S hS => ?_
    rw [hn] at hS
    have : ∑ k ∈ S, ((n : ℝ) * z k - Yhat z S) ^ 2
        = n ^ 2 * (∑ i ∈ S, z i ^ 2) - 2 * n * Yhat z S * (∑ i ∈ S, z i) + #S * Yhat z S ^ 2 := by
      rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [vHH, this, hS, Yhat]
    field_simp
    ring
  have hY : ∑ j, y j = center z π := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h0 : π i = 0
    · simp [h0, hy i h0]
    · simp only [hz]; field_simp
  have hW : Vwr π y = center (fun i => z i ^ 2) π - center z π ^ 2 / n := by
    have : ∀ i, π i * (y i / π i - (∑ j, y j) / (∑ j, π j)) ^ 2
        = π i * z i ^ 2 - 2 * (center z π / n) * (π i * z i) + (center z π / n) ^ 2 * π i := by
      intro i; rw [hY, hn]; simp only [hz]; ring
    rw [Vwr, sum_congr rfl fun i _ => this i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, hn]
    change center (fun i => z i ^ 2) π - 2 * (center z π / n) * center z π
      + (center z π / n) ^ 2 * n = _
    field_simp
    ring
  rw [e1, Ex, run_const_mul hq _ _ hA hk, run_add hq _ _ hA hk, run_const_mul hq _ _ hA hk,
    run_const_mul hq _ _ hA hk, run_sum hq _ hA hk, run_sq hq z 0 hA hk, hW,
    Var_eq_spread hq hA]
  field_simp
  ring

/-- **Background.** `v* = 2 (n-1)/(n-2) v_HH` is conservative in expectation for `n ≥ 3`. -/
theorem var_le_Ex_vstar (hq : IsPivotal q) {π y : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1)
    (hy : ∀ i, π i = 0 → y i = 0) {n : ℕ} (hn : ∑ i, π i = n) (h3 : 3 ≤ n) :
    Var q π (fun i => y i / π i)
      ≤ Ex q π (fun S => 2 * (n - 1) / (n - 2) * vHH n (fun i => y i / π i) S) := by
  have hA : Adm π := ⟨hπ, n, hn⟩
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  rw [Ex, run_const_mul hq _ _ hA (card_undecided_le _), ← Ex, Ex_vHH hq hπ hy hn (by omega)]
  have h := var_le_two_Vwr hq hA y
  set V := Var q π fun i => y i / π i
  have e : 2 * ((n : ℝ) - 1) / (n - 2) * ((n * Vwr π y - V) / (n - 1))
      = 2 * (n * Vwr π y - V) / (n - 2) := by field_simp
  rw [e, le_div_iff₀ hn2]
  nlinarith

/-! #### Rules that pair opposite signs first -/

/-- While units of both signs are undecided, the rule only pairs opposite signs. -/
def CrossFirst (q : Rule ι) (z : ι → ℝ) : Prop :=
  ∀ p h a b, q (p :: h) (a, b) ≠ 0 → (∃ u ∈ undecided p, z u = 1) →
    (∃ v ∈ undecided p, z v = -1) → z a ≠ z b

/-- The key inequality: a potential function for `2 sum p(1-p) - V`. -/
lemma cross_potential (hq : IsPivotal q) {z : ι → ℝ} (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hc : CrossFirst q z) {t : ℝ} (ht : 0 < t) {k h} (hp : Adm p) (hk : #(undecided p) ≤ k) :
    2 * (∑ i, p i * (1 - p i) * 1) - spread q z k h p
      ≤ ((∑ i, p i * (1 - p i) * z i) ^ 2 + spread q z k h p + t ^ 2) / t := by
  -- states in which all undecided units have the same sign
  have mono : ∀ (k : ℕ) h (p : ι → ℝ), Adm p → #(undecided p) ≤ k → ∀ s : ℝ, s ^ 2 = 1 →
      (∀ i ∈ undecided p, z i = s) →
      2 * (∑ i, p i * (1 - p i) * 1) - spread q z k h p
        ≤ ((∑ i, p i * (1 - p i) * z i) ^ 2 + spread q z k h p + t ^ 2) / t := by
    intro k h p hp hk s hs hall
    have hd : ∀ i, i ∉ undecided p → p i * (1 - p i) = 0 := by
      intro i hi
      rw [decided_val hp hi]; split_ifs <;> ring
    have h0 : spread q z k h p = 0 := by
      refine le_antisymm ((spread_le hq z s hp hk).trans (le_of_eq ?_)) (spread_nonneg hq z hp hk)
      rw [sum_eq_zero, mul_zero]
      intro i _
      by_cases hi : i ∈ undecided p
      · rw [hall i hi, sub_self]; ring
      · rw [hd i hi, zero_mul]
    have hL : ∑ i, p i * (1 - p i) * z i = s * ∑ i, p i * (1 - p i) * 1 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ undecided p
      · rw [hall i hi]; ring
      · rw [hd i hi]; ring
    rw [h0, hL, mul_pow, hs, one_mul, sub_zero, add_zero, le_div_iff₀ ht]
    nlinarith [sq_nonneg ((∑ i, p i * (1 - p i) * 1) - t)]
  refine state_induction (P := fun k h p =>
    2 * (∑ i, p i * (1 - p i) * 1) - spread q z k h p
      ≤ ((∑ i, p i * (1 - p i) * z i) ^ 2 + spread q z k h p + t ^ 2) / t) ?_ ?_ k h p hp hk
  · intro k h p hp h0
    exact mono k h p hp (by simp [h0]) 1 (one_pow 2) (by simp [h0])
  · intro k h p hp h2 hk ih
    by_cases hboth : (∃ u ∈ undecided p, z u = 1) ∧ (∃ v ∈ undecided p, z v = -1)
    swap
    · rcases not_and_or.1 hboth with hne | hne
      · refine mono _ h p hp hk (-1) (by norm_num) fun i hi => ?_
        exact (hz i).resolve_left fun h1 => hne ⟨i, hi, h1⟩
      · refine mono _ h p hp hk 1 (one_pow 2) fun i hi => ?_
        exact (hz i).resolve_right fun h1 => hne ⟨i, hi, h1⟩
    set w := q (p :: h) with hw
    have hwl : IsPairLaw p w := hq p h h2
    set Q := ∑ i, p i * (1 - p i) * 1 with hQ
    set L := ∑ i, p i * (1 - p i) * z i with hL
    set G := spread q z (k + 1) h p with hG
    have hGs : G = avg w (fun a b =>
        pairVar (p a) (p b) * (z a - z b) ^ 2 + coinStep p a b (spread q z k (p :: h))) :=
      spread_step hq z hp h2 hk
    -- the three facts about one update of an opposite pair
    have key : ∀ a b, w (a, b) ≠ 0 →
        pairVar (p a) (p b) * (z a - z b) ^ 2 = 4 * pairVar (p a) (p b) ∧
        coinStep p a b (fun x => ∑ i, x i * (1 - x i) * 1) = Q - 2 * pairVar (p a) (p b) ∧
        coinStep p a b (fun x => (∑ i, x i * (1 - x i) * z i) ^ 2)
          ≤ L ^ 2 + 4 * pairVar (p a) (p b) := by
      intro a b hab
      have hv := hwl.valid hab
      have hne : z a ≠ z b := hc p h a b hab hboth.1 hboth.2
      have hzb : z b = -z a := by
        rcases hz a with h1 | h1 <;> rcases hz b with h3 | h3 <;> rw [h1, h3] at hne ⊢ <;>
          first | exact absurd rfl hne | norm_num
      have hza : z a ^ 2 = 1 := by rcases hz a with h1 | h1 <;> rw [h1] <;> norm_num
      have ha := mem_undecided.1 hv.ha
      have hb := mem_undecided.1 hv.hb
      refine ⟨?_, ?_, ?_⟩
      · rw [hzb]; linear_combination 4 * pairVar (p a) (p b) * hza
      · rw [coinStep_weighted hv (fun _ => 1), ← hQ]; ring
      · have hsum : ∀ t, ∑ i, coinNext p a b t i * (1 - coinNext p a b t i) * z i
            = L + z a * (((newPair (p a) (p b) t).1 * (1 - (newPair (p a) (p b) t).1)
              - (newPair (p a) (p b) t).2 * (1 - (newPair (p a) (p b) t).2))
              - (p a * (1 - p a) - p b * (1 - p b))) := by
          intro t
          rw [sum_coinNext hv t (fun i x => x * (1 - x) * z i), ← hL, hzb]; ring
        have hmean : coinStep p a b (fun x => ∑ i, x i * (1 - x i) * z i) = L := by
          rw [coinStep_weighted hv z, ← hL, hzb]; ring
        have hcp := coinProb_sum ha.1 ha.2 hb.1 hb.2
        have hsq := coin_signed_sq ha.1 ha.2 hb.1 hb.2
        simp only [coinStep, Fintype.sum_bool] at hmean hcp hsq ⊢
        rw [hsum true, hsum false] at hmean ⊢
        set A := ((newPair (p a) (p b) true).1 * (1 - (newPair (p a) (p b) true).1)
          - (newPair (p a) (p b) true).2 * (1 - (newPair (p a) (p b) true).2))
          - (p a * (1 - p a) - p b * (1 - p b))
        set B := ((newPair (p a) (p b) false).1 * (1 - (newPair (p a) (p b) false).1)
          - (newPair (p a) (p b) false).2 * (1 - (newPair (p a) (p b) false).2))
          - (p a * (1 - p a) - p b * (1 - p b))
        have e : coinProb (p a) (p b) true * (L + z a * A) ^ 2
              + coinProb (p a) (p b) false * (L + z a * B) ^ 2
            = L ^ 2 + (coinProb (p a) (p b) true * A ^ 2
              + coinProb (p a) (p b) false * B ^ 2) := by
          linear_combination (2 * L) * hmean - L ^ 2 * hcp
            + (coinProb (p a) (p b) true * A ^ 2 + coinProb (p a) (p b) false * B ^ 2) * hza
        rw [e]
        linarith
    have h1 : 2 * Q - G = avg w (fun a b => coinStep p a b
        (fun x => 2 * (∑ i, x i * (1 - x i) * 1) - spread q z k (p :: h) x)) := by
      rw [hGs]
      conv_lhs => rw [← avg_const hwl (2 * Q)]
      rw [← avg_sub]
      refine avg_congr fun a b hab => ?_
      obtain ⟨e1, e2, -⟩ := key a b hab
      rw [coinStep_sub, coinStep_const_mul, e1, e2]; ring
    have h3 : avg w (fun a b => coinStep p a b
        (fun x => (∑ i, x i * (1 - x i) * z i) ^ 2 + spread q z k (p :: h) x)) ≤ L ^ 2 + G := by
      rw [hGs]
      conv_rhs => rw [← avg_const hwl (L ^ 2), ← avg_add]
      refine avg_le hwl fun a b hab => ?_
      obtain ⟨e1, -, e3⟩ := key a b hab
      rw [coinStep_add, e1]; linarith
    have h4 : avg w (fun a b => coinStep p a b
          (fun x => 2 * (∑ i, x i * (1 - x i) * 1) - spread q z k (p :: h) x))
        ≤ avg w (fun a b => t⁻¹ * coinStep p a b
          (fun x => (∑ i, x i * (1 - x i) * z i) ^ 2 + spread q z k (p :: h) x) + t) := by
      refine avg_le hwl fun a b hab => ?_
      have hv := hwl.valid hab
      conv_rhs => arg 2; rw [← coinStep_const (p := p) (a := a) (b := b) hv t]
      rw [← coinStep_const_mul, ← coinStep_add]
      refine coinStep_mono hv fun s => ?_
      refine (ih a b hv s).2.2.trans (le_of_eq ?_)
      field_simp
    rw [avg_add, avg_const_mul, avg_const hwl] at h4
    have h5 : t⁻¹ * avg w (fun a b => coinStep p a b
        (fun x => (∑ i, x i * (1 - x i) * z i) ^ 2 + spread q z k (p :: h) x))
        ≤ t⁻¹ * (L ^ 2 + G) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ht.le)
    have e : (L ^ 2 + G + t ^ 2) / t = t⁻¹ * (L ^ 2 + G) + t := by field_simp
    rw [h1, e]
    linarith

/-- Lower bound for rules that pair opposite signs first, for `z = ± 1`. -/
theorem var_ge_of_crossFirst (hq : IsPivotal q) {π z : ι → ℝ} (hπ : Adm π)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hc : CrossFirst q z) :
    2 * (∑ i, π i * (1 - π i))
        - 2 * Real.sqrt (2 * (∑ i, π i * (1 - π i)) + (∑ i, π i * (1 - π i) * z i) ^ 2)
      ≤ Var q π z := by
  have hk := card_undecided_le π
  rw [Var_eq_spread hq hπ]
  set G := spread q z (Fintype.card ι) [] π with hG
  set L := ∑ i, π i * (1 - π i) * z i with hL
  set H := 2 * ∑ i, π i * (1 - π i) with hH
  have hG0 : 0 ≤ G := spread_nonneg hq z hπ hk
  have hGH : G ≤ H := by
    refine (spread_le hq z 0 hπ hk).trans (le_of_eq ?_)
    rw [hH]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have : z i ^ 2 = 1 := by rcases hz i with h | h <;> rw [h] <;> norm_num
    rw [sub_zero, this, mul_one]
  have hH0 : 0 ≤ H := hG0.trans hGH
  rcases (add_nonneg hH0 (sq_nonneg L)).eq_or_lt with h0 | h0
  · have : H = 0 := by nlinarith [sq_nonneg L]
    rw [← h0, Real.sqrt_zero]; linarith
  · set t := Real.sqrt (H + L ^ 2) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have htt : t ^ 2 = H + L ^ 2 := Real.sq_sqrt h0.le
    have h := cross_potential hq hz hc ht0 (h := []) hπ hk
    simp only [mul_one] at h
    rw [← hH, ← hG, ← hL, le_div_iff₀ ht0] at h
    nlinarith

end General

/-! ### The local pivotal methods -/

section LPM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nearest undecided neighbours of `a`: the units of `U` other than `a` at minimal `d`. -/
noncomputable def nearest (d : ι → ι → ℝ) (U : Finset ι) (a : ι) : Finset ι :=
  {b ∈ U.erase a | ∀ c ∈ U.erase a, d a b ≤ d a c}

/-- Weight of the ordered pair `(a, b)`: pick `a` uniformly among the undecided units, then `b`
uniformly among its nearest undecided neighbours. With `test = true` the proposal only counts
if `a` is also a nearest undecided neighbour of `b`. -/
noncomputable def proposal (test : Bool) (d : ι → ι → ℝ) (U : Finset ι) (ab : ι × ι) : ℝ :=
  if ab.1 ∈ U ∧ ab.2 ∈ nearest d U ab.1 ∧ (test = true → ab.1 ∈ nearest d U ab.2) then
    (#U : ℝ)⁻¹ * (#(nearest d U ab.1) : ℝ)⁻¹
  else 0

/-- Law of the pair that is actually updated. A rejected proposal changes nothing and a new one is
drawn, so the law of the next updated pair is the proposal law normalised to total mass one. -/
noncomputable def lpmLaw (test : Bool) (d : ι → ι → ℝ) (p : ι → ℝ) (ab : ι × ι) : ℝ :=
  proposal test d (undecided p) ab / ∑ cd, proposal test d (undecided p) cd

/-- The rule that only looks at the current state. -/
def stationary (w : (ι → ℝ) → ι × ι → ℝ) : Rule ι := fun h ab =>
  match h with
  | [] => 0
  | p :: _ => w p ab

/-- The local pivotal method with dissimilarity `d`: `lpm true d` is LPM1 (only mutual nearest
neighbours are updated), `lpm false d` is LPM2. -/
noncomputable def lpm (test : Bool) (d : ι → ι → ℝ) : Rule ι := stationary (lpmLaw test d)

lemma proposal_nonneg (test d) (U : Finset ι) (ab) : 0 ≤ proposal test d U ab := by
  unfold proposal; split_ifs <;> positivity

lemma mem_nearest {d : ι → ι → ℝ} {U : Finset ι} {a b : ι} :
    b ∈ nearest d U a ↔ (b ≠ a ∧ b ∈ U) ∧ ∀ c, c ≠ a → c ∈ U → d a b ≤ d a c := by
  simp [nearest]

lemma proposal_support {test d} {U : Finset ι} {a b : ι} (h : proposal test d U (a, b) ≠ 0) :
    a ∈ U ∧ b ∈ nearest d U a ∧ (test = true → a ∈ nearest d U b) := by
  by_contra h'
  exact h (by unfold proposal; exact ite_eq_right h')

/-- The closest pair of undecided units is a mutual nearest neighbour pair. -/
lemma proposal_total_pos (test : Bool) (d : ι → ι → ℝ) (hd : test = true → ∀ a b, d a b = d b a)
    (U : Finset ι) (hU : 2 ≤ #U) : 0 < ∑ cd, proposal test d U cd := by
  have hne : U.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hU
    exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := exists_min_image U.offDiag (fun ab => d ab.1 ab.2) hne
  obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
  have h1 : b ∈ nearest d U a := mem_nearest.2 ⟨⟨hne.symm, hb⟩, fun c hc hcU =>
    hmin (a, c) (mem_offDiag.2 ⟨ha, hcU, hc.symm⟩)⟩
  have h2 : test = true → a ∈ nearest d U b := fun hm =>
    mem_nearest.2 ⟨⟨hne, ha⟩, fun c hc hcU => by
      rw [hd hm b a]; exact hmin (b, c) (mem_offDiag.2 ⟨hb, hcU, hc.symm⟩)⟩
  refine sum_pos' (fun cd _ => proposal_nonneg _ _ _ _) ⟨(a, b), mem_univ _, ?_⟩
  rw [proposal, ite_eq_left ⟨ha, h1, h2⟩]
  have : 0 < #(nearest d U a) := card_pos.2 ⟨b, h1⟩
  have : 0 < #U := by omega
  positivity

lemma lpmLaw_isPairLaw (test : Bool) (d : ι → ι → ℝ) (hd : test = true → ∀ a b, d a b = d b a)
    (p : ι → ℝ) (h2 : 2 ≤ #(undecided p)) : IsPairLaw p (lpmLaw test d p) := by
  have hpos := proposal_total_pos test d hd _ h2
  refine ⟨fun ab => div_nonneg (proposal_nonneg _ _ _ _) hpos.le, ?_, fun a b h => ?_⟩
  · unfold lpmLaw
    rw [← sum_div, div_self hpos.ne']
  · have h' : proposal test d (undecided p) (a, b) ≠ 0 := fun h0 => h (by simp [lpmLaw, h0])
    obtain ⟨ha, hb, -⟩ := proposal_support h'
    rw [mem_nearest] at hb
    exact ⟨ha, hb.1.2, hb.1.1.symm⟩

theorem lpm_isPivotal (test : Bool) (d : ι → ι → ℝ) (hd : test = true → ∀ a b, d a b = d b a) :
    IsPivotal (lpm test d) :=
  fun p _ h2 => lpmLaw_isPairLaw test d hd p h2

/-- If units of the other sign are always closer than units of the same sign, both local pivotal
methods pair opposite signs while both signs are undecided. -/
lemma lpm_crossFirst (test : Bool) (d : ι → ι → ℝ) (z : ι → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hd : ∀ a b c, a ≠ b → z b = z a → z c ≠ z a → d a c < d a b) :
    CrossFirst (lpm test d) z := by
  intro p h a b hab hu hv hzab
  have h' : proposal test d (undecided p) (a, b) ≠ 0 := fun h0 =>
    hab (by simp [lpm, stationary, lpmLaw, h0])
  obtain ⟨-, hb, -⟩ := proposal_support h'
  rw [mem_nearest] at hb
  obtain ⟨c, hcU, hc⟩ : ∃ c ∈ undecided p, z c ≠ z a := by
    obtain ⟨u, huU, hu⟩ := hu
    obtain ⟨v, hvU, hv⟩ := hv
    rcases hz a with h1 | h1
    · exact ⟨v, hvU, by rw [hv, h1]; norm_num⟩
    · exact ⟨u, huU, by rw [hu, h1]; norm_num⟩
  have h1 := hb.2 c (fun h => hc (by rw [h])) hcU
  exact absurd (hd a b c hb.1.1.symm hzab.symm hc) (not_lt.2 h1)

/-- The value `V` of a rule that only looks at the current state is determined by the one step
recursion on any set of states that is closed under the updates. -/
lemma value_unique {w : (ι → ℝ) → ι × ι → ℝ} (hq : IsPivotal (stationary w)) (z : ι → ℝ)
    (S : (ι → ℝ) → Prop) (F : (ι → ℝ) → ℝ) (hA : ∀ p, S p → Adm p)
    (hdone : ∀ p, S p → #(undecided p) < 2 → F p = 0)
    (hstep : ∀ p, S p → 2 ≤ #(undecided p) →
      (∀ a b, w p (a, b) ≠ 0 → ∀ t, S (coinNext p a b t)) ∧
      F p = avg (w p) (fun a b =>
        pairVar (p a) (p b) * (z a - z b) ^ 2 + coinStep p a b F)) :
    ∀ k h p, S p → #(undecided p) ≤ k → spread (stationary w) z k h p = F p := by
  intro k
  induction k with
  | zero =>
    intro h p hp hk
    rw [spread_done _ z 0 h (hA p hp) (by omega), hdone p hp (by omega)]
  | succ k ih =>
    intro h p hp hk
    by_cases h2 : 2 ≤ #(undecided p)
    swap
    · rw [spread_done _ z _ h (hA p hp) (by omega), hdone p hp (by omega)]
    obtain ⟨hS, hF⟩ := hstep p hp h2
    rw [spread_step hq z (hA p hp) h2 hk, hF]
    refine avg_congr fun a b hab => ?_
    have hv := (hq p h h2).valid hab
    congr 1
    refine coinStep_congr fun t => ih _ _ (hS a b hab t) ?_
    have := (next_spec (hA p hp) hv t).2.2
    omega

end LPM

/-! ### Two classes in which the other class is always closer -/

section TwoClass

variable {M : ℕ}

/-- `+1` on the `a` units, `-1` on the `b` units. -/
def sgn : Fin M ⊕ Fin M → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The squared distance between `a_(i+1)` and `b_(j+1)`. -/
noncomputable def crossSq (M : ℕ) (i j : Fin M) : ℝ :=
  1 - 1 / (4 * M) + (((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ)) / (16 * M ^ 2)

/-- The prescribed squared distances: `1` within a class, `crossSq` between the classes. -/
noncomputable def sqDist (M : ℕ) : Fin M ⊕ Fin M → Fin M ⊕ Fin M → ℝ
  | .inl i, .inl j => if i = j then 0 else 1
  | .inr i, .inr j => if i = j then 0 else 1
  | .inl i, .inr j => crossSq M i j
  | .inr j, .inl i => crossSq M i j

/-- The points `x` realise the prescribed squared Euclidean distances. -/
def IsConfig {E : Type*} [PseudoMetricSpace E] (x : Fin M ⊕ Fin M → E) : Prop :=
  ∀ u v, dist (x u) (x v) ^ 2 = sqDist M u v

lemma crossSq_bounds (i j : Fin M) :
    1 - 1 / (4 * M) ≤ crossSq M i j ∧ crossSq M i j ≤ 1 - 1 / (8 * M) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  have hM : (0 : ℝ) < M := by
    have := i.pos
    exact_mod_cast this
  unfold crossSq
  constructor
  · have : 0 ≤ (((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ)) / (16 * M ^ 2) := by positivity
    linarith
  · have h : (((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ)) / (16 * M ^ 2) ≤ 1 / (8 * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e : (1 : ℝ) / (4 * M) = 1 / (8 * M) + 1 / (8 * M) := by field_simp; ring
    linarith

lemma sgn_cases (u : Fin M ⊕ Fin M) : sgn u = 1 ∨ sgn u = -1 := by
  cases u <;> simp [sgn]

lemma config_crossFirst {E : Type*} [PseudoMetricSpace E] {x : Fin M ⊕ Fin M → E} (hx : IsConfig x)
    (test : Bool) : CrossFirst (lpm test (fun u v => dist (x u) (x v))) sgn := by
  refine lpm_crossFirst _ _ _ sgn_cases fun a b c hab hb hc => ?_
  have key : sqDist M a c < sqDist M a b := by
    have hlt : ∀ i j : Fin M, crossSq M i j < 1 := by
      intro i j
      have hM : (0 : ℝ) < M := by exact_mod_cast i.pos
      have : (0 : ℝ) < 1 / (8 * M) := by positivity
      linarith [(crossSq_bounds i j).2]
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    all_goals simp only [sgn, Sum.elim_inl, Sum.elim_inr] at hb hc
    all_goals try exact absurd rfl hc
    all_goals try (norm_num at hb; done)
    all_goals
      have hne : a ≠ b := fun h => hab (by rw [h])
      simp only [sqDist, ite_eq_right hne]
      exact hlt _ _
  rw [← hx, ← hx] at key
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg key

lemma dist_symm_fun {E : Type*} [PseudoMetricSpace E] {κ : Type*} (x : κ → E) :
    ∀ a b, (fun u v => dist (x u) (x v)) a b = (fun u v => dist (x u) (x v)) b a :=
  fun _ _ => dist_comm _ _

lemma config_isPivotal {E : Type*} [PseudoMetricSpace E] (x : Fin M ⊕ Fin M → E) (test : Bool) :
    IsPivotal (lpm test (fun u v => dist (x u) (x v))) :=
  lpm_isPivotal _ _ fun _ => dist_symm_fun x

/-- **Main theorem.** `N = 2 M` units in two classes, every inclusion probability `1/K`, sample
size `n` with `n K = 2 M`. For LPM1 (`test = true`) and for LPM2 (`test = false`):
`V_WR = n` and `2 (1-1/K) n - 2 sqrt (2 (1-1/K) n) ≤ V ≤ 2 (1-1/K) n`. -/
theorem two_class_bounds {E : Type*} [PseudoMetricSpace E] (K n : ℕ) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (hn : n * K = 2 * M) (x : Fin M ⊕ Fin M → E) (hx : IsConfig x) (test : Bool)
    (π y : Fin M ⊕ Fin M → ℝ) (hπ : ∀ u, π u = 1 / K) (hy : ∀ u, y u = sgn u / K) :
    let V := Var (lpm test (fun u v => dist (x u) (x v))) π (fun u => y u / π u)
    ∑ u, π u = n ∧ Vwr π y = n ∧
      2 * (1 - 1 / K) * n - 2 * Real.sqrt (2 * (1 - 1 / K) * n) ≤ V ∧
      V ≤ 2 * (1 - 1 / K) * n := by
  intro V
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hnM : (n : ℝ) * K = M + M := by
    have : n * K = M + M := by omega
    exact_mod_cast this
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hn; omega
    positivity
  have hzeq : (fun u => y u / π u) = sgn := by
    funext u; rw [hy, hπ]; field_simp
  have hsum : ∑ u, π u = n := by
    simp only [hπ, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← hnM]
    field_simp
  have hA : Adm π := by
    refine ⟨fun u => ?_, n, hsum⟩
    rw [hπ]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; exact hK1
  have hsgn0 : ∑ u : Fin M ⊕ Fin M, sgn u = 0 := by
    simp [sgn, Fintype.sum_sum_type]
  have hy0 : ∑ u, y u = 0 := by
    simp only [hy, ← sum_div, hsgn0, zero_div]
  have hsq : ∀ u : Fin M ⊕ Fin M, sgn u ^ 2 = 1 := fun u => by
    rcases sgn_cases u with h | h <;> rw [h] <;> norm_num
  have hW : Vwr π y = n := by
    rw [← hsum]
    refine sum_congr rfl fun u _ => ?_
    have := congrFun hzeq u
    rw [this, hy0, zero_div, sub_zero, hsq, mul_one]
  have hH : 2 * ∑ u, π u * (1 - π u) = 2 * (1 - 1 / K) * n := by
    have : ∀ u, π u * (1 - π u) = π u * (1 - 1 / K) := fun u => by rw [hπ]
    rw [sum_congr rfl fun u _ => this u, ← sum_mul, hsum]; ring
  have hq := config_isPivotal x test
  have hL : ∑ u, π u * (1 - π u) * sgn u = 0 := by
    simp only [hπ, ← mul_sum, hsgn0, mul_zero]
  refine ⟨hsum, hW, ?_, ?_⟩
  · have h := var_ge_of_crossFirst hq hA sgn_cases (config_crossFirst hx test)
    rw [hH, hL] at h
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, V, hzeq] using h
  · have h := var_le hq hA sgn 0
    have e : ∑ u, π u * (1 - π u) * (sgn u - 0) ^ 2 = ∑ u, π u * (1 - π u) :=
      sum_congr rfl fun u _ => by rw [sub_zero, hsq, mul_one]
    rw [e, hH] at h
    simpa only [V, hzeq] using h

/-- The lower bound in the form `2 (1-1/K) (n - 2 sqrt n - 2)`. -/
lemma sqrt_bound {K n : ℝ} (hK : 2 ≤ K) (hn : 0 ≤ n) :
    2 * (1 - 1 / K) * (n - 2 * Real.sqrt n - 2)
      ≤ 2 * (1 - 1 / K) * n - 2 * Real.sqrt (2 * (1 - 1 / K) * n) := by
  set c := 1 - 1 / K with hc
  have hc1 : 1 / 2 ≤ c := by
    have : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hK
    linarith
  have hs := Real.sq_sqrt hn
  have hs0 := Real.sqrt_nonneg n
  have h : Real.sqrt (2 * c * n) ≤ 2 * c * (Real.sqrt n + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 * c * n ≤ (2 * c) ^ 2 * n := by
      refine mul_le_mul_of_nonneg_right ?_ hn
      nlinarith
    have h3 : n ≤ (Real.sqrt n + 1) ^ 2 := by nlinarith
    rw [mul_pow]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  nlinarith

theorem two_class_lower {E : Type*} [PseudoMetricSpace E] (K n : ℕ) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (hn : n * K = 2 * M) (x : Fin M ⊕ Fin M → E) (hx : IsConfig x) (test : Bool)
    (π y : Fin M ⊕ Fin M → ℝ) (hπ : ∀ u, π u = 1 / K) (hy : ∀ u, y u = sgn u / K) :
    2 * (1 - 1 / K) * (n - 2 * Real.sqrt n - 2)
      ≤ Var (lpm test (fun u v => dist (x u) (x v))) π (fun u => y u / π u) :=
  (sqrt_bound (by exact_mod_cast hK) n.cast_nonneg).trans
    (two_class_bounds K n hK hM hn x hx test π y hπ hy).2.2.1

/-! #### The points exist in `R^(2M-1)` -/

/-- The quadratic form of the prescribed squared distances is nonpositive on vectors with sum
zero. -/
lemma sqDist_form_nonpos (hM : 1 ≤ M) (c : Fin M ⊕ Fin M → ℝ) (hc : ∑ u, c u = 0) :
    ∑ u, ∑ v, c u * c v * sqDist M u v ≤ 0 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set α : Fin M → ℝ := fun i => c (.inl i) with hα
  set β : Fin M → ℝ := fun i => c (.inr i) with hβ
  have hsplit : ∑ u, c u = ∑ i, α i + ∑ j, β j := Fintype.sum_sum_type _
  have hwithin : ∀ γ : Fin M → ℝ,
      ∑ i, ∑ j, γ i * γ j * (if i = j then (0 : ℝ) else 1) = (∑ i, γ i) ^ 2 - ∑ i, γ i ^ 2 := by
    intro γ
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ j, γ i * γ j * (if i = j then (0 : ℝ) else 1)
        = γ i * γ j - (if i = j then γ i * γ j else 0) := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← sq]
  set X := ∑ i, ∑ j, α i * β j * (crossSq M i j - 1) with hX
  have hcross : ∑ i, ∑ j, α i * β j * crossSq M i j = X + (∑ i, α i) * (∑ j, β j) := by
    rw [hX, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hcross' : ∑ j, ∑ i, β j * α i * crossSq M i j = X + (∑ i, α i) * (∑ j, β j) := by
    rw [sum_comm, ← hcross]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have htotal : ∑ u, ∑ v, c u * c v * sqDist M u v
      = 2 * X - (∑ i, α i ^ 2 + ∑ j, β j ^ 2) := by
    simp only [Fintype.sum_sum_type, sqDist, sum_add_distrib]
    change (∑ i, ∑ j, α i * α j * (if i = j then (0 : ℝ) else 1))
          + (∑ j, ∑ i, β j * α i * crossSq M i j)
          + ((∑ i, ∑ j, α i * β j * crossSq M i j)
          + ∑ i, ∑ j, β i * β j * (if i = j then (0 : ℝ) else 1)) = _
    rw [hwithin α, hwithin β, hcross, hcross']
    linear_combination ((∑ i, α i) + ∑ j, β j) * (hsplit.symm.trans hc)
  have hXle : X ≤ (∑ i, |α i|) * (∑ j, |β j|) * (1 / (4 * M)) := by
    rw [hX, sum_mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := crossSq_bounds i j
    have : (0 : ℝ) ≤ 1 / (8 * M) := by positivity
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, show (0 : ℝ) ≤ 1 / (4 * M) by positivity]
  have hCS : ∀ γ : Fin M → ℝ, (∑ i, |γ i|) ^ 2 ≤ M * ∑ i, γ i ^ 2 := by
    intro γ
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |γ i|)
    simpa only [card_univ, Fintype.card_fin, sq_abs] using this
  have hprod : (∑ i, |α i|) * (∑ j, |β j|) ≤ M * (∑ i, α i ^ 2 + ∑ j, β j ^ 2) / 2 := by
    nlinarith [hCS α, hCS β, sq_nonneg ((∑ i, |α i|) - ∑ j, |β j|)]
  have h1 : X ≤ (∑ i, α i ^ 2 + ∑ j, β j ^ 2) / 8 := by
    refine hXle.trans ((mul_le_mul_of_nonneg_right hprod (by positivity)).trans (le_of_eq ?_))
    field_simp
    ring
  have h2 : 0 ≤ ∑ i, α i ^ 2 + ∑ j, β j ^ 2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [htotal]
  linarith

open Matrix in
open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite real matrix is a Gram matrix of vectors in Euclidean space. -/
lemma exists_gram {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℝ) (hH : H.PosSemidef) :
    ∃ v : m → EuclideanSpace ℝ m, ∀ k l, dist (v k) (v l) ^ 2 = H k k - 2 * H k l + H l l ∧
      dist (v k) 0 ^ 2 = H k k := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  have hBk : ∀ k l, H k l = ∑ r, B r k * B r l := by
    intro k l
    rw [hB, mul_apply]
    exact sum_congr rfl fun r _ => by simp
  refine ⟨fun k => WithLp.toLp 2 (fun r => B r k), fun k l => ⟨?_, ?_⟩⟩
  · rw [EuclideanSpace.dist_sq_eq, hBk, hBk, hBk, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [Real.dist_eq, sq_abs]
    ring
  · rw [EuclideanSpace.dist_sq_eq, hBk]
    refine sum_congr rfl fun r _ => ?_
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs, sq_abs]
    ring

open Matrix in
/-- There are points in `R^(2M-1)` with the prescribed squared distances. -/
theorem exists_config (M : ℕ) (hM : 1 ≤ M) :
    ∃ x : Fin M ⊕ Fin M → EuclideanSpace ℝ (Fin (2 * M - 1)), IsConfig x := by
  obtain ⟨e⟩ : Nonempty (Fin M ⊕ Fin M ≃ Option (Fin (2 * M - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  set D : Option (Fin (2 * M - 1)) → Option (Fin (2 * M - 1)) → ℝ :=
    fun a b => sqDist M (e.symm a) (e.symm b) with hD
  have hDsymm : ∀ a b, D a b = D b a := by
    intro a b
    simp only [hD]
    rcases e.symm a with i | i <;> rcases e.symm b with j | j <;> simp [sqDist, eq_comm]
  have hDself : ∀ a, D a a = 0 := by
    intro a
    simp only [hD]
    rcases e.symm a with i | i <;> simp [sqDist]
  set H : Matrix (Fin (2 * M - 1)) (Fin (2 * M - 1)) ℝ :=
    fun k l => (D (some k) none + D (some l) none - D (some k) (some l)) / 2 with hHdef
  have hH : H.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · refine Matrix.IsHermitian.ext fun k l => ?_
      simp only [hHdef, star_trivial]
      rw [hDsymm (some l) (some k), add_comm]
    set c' : Option (Fin (2 * M - 1)) → ℝ := fun a => a.elim (-∑ k, v k) v with hc'
    have hform : ∑ a, ∑ b, c' a * c' b * D a b ≤ 0 := by
      have hsum : ∑ u, c' (e u) = 0 := by
        rw [e.sum_comp c', Fintype.sum_option]
        simp [hc']
      have := sqDist_form_nonpos hM (fun u => c' (e u)) hsum
      have e2 : ∑ u, ∑ w, c' (e u) * c' (e w) * sqDist M u w = ∑ a, ∑ b, c' a * c' b * D a b := by
        rw [← e.sum_comp (fun a => ∑ b, c' a * c' b * D a b)]
        refine sum_congr rfl fun u _ => ?_
        rw [← e.sum_comp (fun b => c' (e u) * c' b * D (e u) b)]
        refine sum_congr rfl fun w _ => ?_
        simp [hD]
      rwa [e2] at this
    have hquad : star v ⬝ᵥ H *ᵥ v = -(∑ a, ∑ b, c' a * c' b * D a b) / 2 := by
      set s := ∑ k, v k with hs
      set t := ∑ k, v k * D (some k) none with ht
      set Q := ∑ k, ∑ l, v k * v l * D (some k) (some l) with hQ
      have lhs : star v ⬝ᵥ H *ᵥ v = s * t - Q / 2 := by
        have : ∀ k, v k * ∑ l, H k l * v l
            = (v k * D (some k) none) * s / 2 + v k * t / 2
              - (∑ l, v k * v l * D (some k) (some l)) / 2 := by
          intro k
          simp only [hs, ht, mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun l _ => by simp only [hHdef]; ring
        simp only [dotProduct, mulVec, star_trivial]
        rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, sum_add_distrib]
        simp only [← sum_div, ← sum_mul]
        rw [← hs, ← ht, ← hQ]; ring
      have rhs : ∑ a, ∑ b, c' a * c' b * D a b = Q - 2 * s * t := by
        simp only [Fintype.sum_option, sum_add_distrib]
        simp only [hc', Option.elim_none, Option.elim_some, hDself, mul_zero, zero_add]
        rw [← hQ]
        have h1 : ∑ x, -s * v x * D none (some x) = -s * t := by
          rw [ht, mul_sum]
          exact sum_congr rfl fun k _ => by rw [hDsymm]; ring
        have h2 : ∑ x, v x * -s * D (some x) none = -s * t := by
          rw [ht, mul_sum]
          exact sum_congr rfl fun k _ => by ring
        rw [h1, h2]; ring
      rw [lhs, rhs]; ring
    rw [hquad]; linarith
  obtain ⟨v, hv⟩ := exists_gram H hH
  set x' : Option (Fin (2 * M - 1)) → EuclideanSpace ℝ (Fin (2 * M - 1)) :=
    fun a => a.elim 0 v with hx'
  have key : ∀ a b, dist (x' a) (x' b) ^ 2 = D a b := by
    have hkk : ∀ k, H k k = D (some k) none := fun k => by
      simp only [hHdef, hDself]; ring
    intro a b
    rcases a with _ | k <;> rcases b with _ | l <;> simp only [hx', Option.elim_none,
      Option.elim_some]
    · rw [dist_self, hDself]; ring
    · rw [dist_comm, (hv l l).2, hkk, hDsymm]
    · rw [(hv k k).2, hkk]
    · rw [(hv k l).1, hkk, hkk]; simp only [hHdef]; ring
  refine ⟨fun u => x' (e u), fun u w => ?_⟩
  rw [key]; simp [hD]

end TwoClass

/-! ### The sharp constant and the with-replacement estimator -/

/-- All ratios `V / V_WR` of the local pivotal method (`test = true`: LPM1) over finite
populations, inclusion probabilities in `(0, 1]` with integer sum, points in a Euclidean space of
any dimension, and responses `y`. -/
def ratios (test : Bool) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (dim : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin dim)) (π y : ι → ℝ),
    (∀ i, 0 < π i ∧ π i ≤ 1) ∧ (∃ n : ℕ, ∑ i, π i = n) ∧ 0 < Vwr π y ∧
      r = Var (lpm test (fun i j => dist (x i) (x j))) π (fun i => y i / π i) / Vwr π y}

/-- **The constant 2 is sharp**, for LPM1 (`test = true`) and for LPM2 (`test = false`). -/
theorem isLUB_ratios (test : Bool) : IsLUB (ratios test) 2 := by
  constructor
  · rintro r ⟨ι, _, _, dim, x, π, y, hπ, hn, hW, rfl⟩
    have hq := lpm_isPivotal test (fun i j => dist (x i) (x j)) (fun _ => dist_symm_fun x)
    have hA : Adm π := ⟨fun i => ⟨(hπ i).1.le, (hπ i).2⟩, hn⟩
    rw [div_le_iff₀ hW]
    exact var_le_two_Vwr hq hA y
  · intro b hb
    by_contra hlt
    rw [not_le] at hlt
    set δ := 2 - b with hδ
    have hδ0 : 0 < δ := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ + 2)
    have h4 : (0 : ℝ) < 4 / δ := by positivity
    have hK2 : 2 ≤ K := by
      have : (2 : ℝ) < K := by linarith
      exact_mod_cast this.le
    have h8δ : (0 : ℝ) < 8 / δ := by positivity
    obtain ⟨t, ht⟩ := exists_nat_gt ((8 / δ) ^ 2 + 1)
    have ht1 : (1 : ℝ) < t := by nlinarith
    have ht1' : 1 ≤ t := by exact_mod_cast ht1.le
    set M := K * t with hM
    set n := 2 * t with hn
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hnK : n * K = 2 * M := by rw [hn, hM]; ring
    obtain ⟨x, hx⟩ := exists_config M hM1
    set π : Fin M ⊕ Fin M → ℝ := fun _ => 1 / K with hπ
    set y : Fin M ⊕ Fin M → ℝ := fun u => sgn u / K with hy
    obtain ⟨hsum, hW, hlow, -⟩ := two_class_bounds K n hK2 hM1 hnK x hx test π y
      (fun _ => rfl) (fun _ => rfl)
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hK0 : (0 : ℝ) < K := by positivity
    set V := Var (lpm test fun u v => dist (x u) (x v)) π (fun u => y u / π u) with hV
    have hmem : V / Vwr π y ∈ ratios test := by
      refine ⟨Fin M ⊕ Fin M, inferInstance, inferInstance, _, x, π, y, fun u => ?_, ⟨n, hsum⟩,
        by rw [hW]; exact hn0, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [hπ]; dsimp only
      rw [div_le_one hK0]
      exact_mod_cast (by omega : 1 ≤ K)
    have h1 := hb hmem
    rw [hW, div_le_iff₀ hn0] at h1
    -- the lower bound exceeds `b n`
    have h2 : 2 / (K : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ hK0 two_pos]
      have : 4 / δ < K := by linarith
      rw [div_lt_iff₀ hδ0] at this
      linarith
    have h3 : 8 / δ < Real.sqrt n := by
      rw [Real.lt_sqrt h8δ.le]
      have : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
      linarith
    set s := Real.sqrt n with hs
    have hss : s ^ 2 = n := Real.sq_sqrt hn0.le
    have hs0 : 0 < s := h8δ.trans h3
    have h5 : Real.sqrt (2 * (1 - 1 / (K : ℝ)) * n) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hss]
      have : (0 : ℝ) ≤ 1 / K := by positivity
      nlinarith
    have h6 : 8 < δ * s := by
      rw [div_lt_iff₀ hδ0] at h3; linarith
    have h7 : 2 * (1 - 1 / (K : ℝ)) * n = 2 * n - (2 / K) * n := by ring
    have h8 : (2 / (K : ℝ)) * n < δ / 2 * n := mul_lt_mul_of_pos_right h2 hn0
    have h9 : 8 * s < δ * n := by
      rw [← hss, sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h6 hs0
    have hbn : b * n = 2 * n - δ * n := by rw [hδ]; ring
    linarith

/-- **The with-replacement estimator.** For fixed `K`, along the two class populations,
`E v_HH / V` tends to `1 / (2 (1 - 1/K))`. -/
theorem vHH_ratio_limit (K : ℕ) (hK : 2 ≤ K) (test : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ M n : ℕ, n₀ ≤ n → n * K = 2 * M →
      ∀ x : Fin M ⊕ Fin M → EuclideanSpace ℝ (Fin (2 * M - 1)), IsConfig x →
      ∀ π y : Fin M ⊕ Fin M → ℝ, (∀ u, π u = 1 / K) → (∀ u, y u = sgn u / K) →
        |Ex (lpm test (fun u v => dist (x u) (x v))) π (vHH n (fun u => y u / π u))
            / Var (lpm test (fun u v => dist (x u) (x v))) π (fun u => y u / π u)
          - 1 / (2 * (1 - 1 / (K : ℝ)))| < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((40 / ε) ^ 2)
  refine ⟨max 16 m, fun M n hn hnK x hx π y hπ hy => ?_⟩
  have h16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hM1 : 1 ≤ M := by
    have : 16 * 2 ≤ n * K := Nat.mul_le_mul h16 hK
    omega
  obtain ⟨hsum, hW, hlow, hup⟩ := two_class_bounds K n hK hM1 hnK x hx test π y hπ hy
  have hq := config_isPivotal x test
  have hK0 : (0 : ℝ) < K := by positivity
  have hπ01 : ∀ u, 0 ≤ π u ∧ π u ≤ 1 := by
    intro u
    rw [hπ]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hK0]
    exact_mod_cast (by omega : 1 ≤ K)
  have hy0 : ∀ u, π u = 0 → y u = 0 := by
    intro u h
    rw [hπ, div_eq_zero_iff] at h
    rcases h with h | h
    · norm_num at h
    · exact absurd h hK0.ne'
  rw [Ex_vHH hq hπ01 hy0 hsum (by omega), hW]
  set V := Var (lpm test fun u v => dist (x u) (x v)) π (fun u => y u / π u) with hV
  set c := 2 * (1 - 1 / (K : ℝ)) with hc
  have hc1 : 1 ≤ c := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hK)
    linarith
  have hc2 : c ≤ 2 := by
    have : (0 : ℝ) ≤ 1 / K := by positivity
    linarith
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
  have hn0 : (0 : ℝ) < n := by linarith
  set s := Real.sqrt n with hs
  have hss : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs4 : 4 ≤ s := by
    rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
  have h5 : Real.sqrt (c * n) ≤ 3 / 2 * s := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hss]
    nlinarith
  set r := V / n with hr
  have hVr : V = r * n := by rw [hr]; field_simp
  have hr1 : r ≤ c := by rw [hr, div_le_iff₀ hn0]; linarith
  have hr2 : c * n - 3 * s ≤ r * n := by rw [← hVr]; linarith
  have hr3 : 1 / 4 ≤ r := by
    have : n * (1 / 4) ≤ n * r := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hc0 : 0 < c := by linarith
  have e : (n * (n : ℝ) - V) / (n - 1) / V - 1 / c = (n * (c - r) + r * (1 - c)) / ((n - 1) * r * c) := by
    rw [hVr]; field_simp; ring
  rw [e, abs_div, abs_of_pos (show 0 < (n - 1) * r * c by positivity), div_lt_iff₀ (by positivity)]
  have hnum : |n * (c - r) + r * (1 - c)| ≤ 5 * s := by
    have h1 : 0 ≤ n * (c - r) := mul_nonneg hn0.le (by linarith)
    have h2 : n * (c - r) ≤ 3 * s := by nlinarith
    have h3 : |r * (1 - c)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hr0]
      have : |1 - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc r * |1 - c| ≤ 2 * 1 := mul_le_mul (by linarith) this (abs_nonneg _) (by norm_num)
        _ = 2 := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h1]
    linarith
  have hden : (n : ℝ) / 8 ≤ (n - 1) * r * c := by
    have h1 : (n : ℝ) / 2 * (1 / 4) ≤ (n - 1) * r :=
      mul_le_mul (by linarith) hr3 (by norm_num) hn1.le
    have h2 : (n - 1) * r * 1 ≤ (n - 1) * r * c :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    linarith
  have hsε : 40 / ε < s := by
    rw [Real.lt_sqrt (by positivity)]
    refine hm.trans_le ?_
    exact_mod_cast le_trans (le_max_right _ _) hn
  have h40 : 40 < ε * s := by
    rw [div_lt_iff₀ hε] at hsε; linarith
  have hfinal : 5 * s < ε * (n / 8) := by
    have : 40 * s < ε * s * s := mul_lt_mul_of_pos_right h40 (by linarith)
    rw [mul_assoc, ← sq, hss] at this
    linarith
  exact hnum.trans_lt (hfinal.trans_le (mul_le_mul_of_nonneg_left hden hε.le))

/-- **The estimator can understate the variance by a factor approaching 2** (LPM1 and LPM2). -/
theorem vHH_understates (test : Bool) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M n K : ℕ) (x : Fin M ⊕ Fin M → EuclideanSpace ℝ (Fin (2 * M - 1)))
      (π y : Fin M ⊕ Fin M → ℝ), IsConfig x ∧ (∀ u, π u = 1 / K) ∧ (∀ u, y u = sgn u / K) ∧
      ∑ u, π u = n ∧ 2 ≤ n ∧
      0 < Var (lpm test (fun u v => dist (x u) (x v))) π (fun u => y u / π u) ∧
      Ex (lpm test (fun u v => dist (x u) (x v))) π (vHH n (fun u => y u / π u))
        < (1 / 2 + δ) * Var (lpm test (fun u v => dist (x u) (x v))) π (fun u => y u / π u) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ + 2)
  have h1δ : (0 : ℝ) < 1 / δ := by positivity
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) < K := by linarith
    exact_mod_cast this.le
  have hK0 : (0 : ℝ) < K := by positivity
  obtain ⟨n₀, h⟩ := vHH_ratio_limit K hK2 test (δ / 2) (by positivity)
  set t := n₀ + 16 with ht
  set M := K * t with hM
  set n := 2 * t with hn
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hnK : n * K = 2 * M := by rw [hn, hM]; ring
  obtain ⟨x, hx⟩ := exists_config M hM1
  set π : Fin M ⊕ Fin M → ℝ := fun _ => 1 / K with hπ
  set y : Fin M ⊕ Fin M → ℝ := fun u => sgn u / K with hy
  obtain ⟨hsum, -, hlow, -⟩ := two_class_bounds K n hK2 hM1 hnK x hx test π y
    (fun _ => rfl) (fun _ => rfl)
  have h2 := h M n (by omega) hnK x hx π y (fun _ => rfl) (fun _ => rfl)
  set V := Var (lpm test fun u v => dist (x u) (x v)) π (fun u => y u / π u) with hV
  have hV0 : 0 < V := by
    have hn32 : (32 : ℝ) ≤ n := by exact_mod_cast (by omega : 32 ≤ n)
    set c := 2 * (1 - 1 / (K : ℝ)) with hc
    have hc1 : 1 ≤ c := by
      have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hK2)
      linarith
    have hcn : 32 ≤ c * n := by nlinarith
    have hs : Real.sqrt (c * n) < c * n / 2 := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  refine ⟨M, n, K, x, π, y, hx, fun _ => rfl, fun _ => rfl, hsum, by omega, hV0, ?_⟩
  have h3 : 1 / (2 * (1 - 1 / (K : ℝ))) ≤ 1 / 2 + δ / 2 := by
    have h4 : 1 / δ < K - 1 := by linarith
    have h5 : 1 < δ * (K - 1) := by
      rw [div_lt_iff₀ hδ] at h4; linarith
    have h6 : (0 : ℝ) < K - 1 := h1δ.trans h4
    have e : 1 / (2 * (1 - 1 / (K : ℝ))) = 1 / 2 + 1 / (2 * (K - 1)) := by
      have : (K : ℝ) - 1 ≠ 0 := h6.ne'
      field_simp
      ring
    rw [e, add_le_add_iff_left, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [← div_lt_iff₀ hV0]
  have := (abs_lt.1 h2).2
  linarith

/-! ### Stationary rules and independent clusters -/

section Clusters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : (ι → ℝ) → ι × ι → ℝ}

/-- For a rule that only looks at the current state the variance does not depend on the history. -/
lemma spread_indep (hq : IsPivotal (stationary w)) (z : ι → ℝ) :
    ∀ (k k' : ℕ) h h' (p : ι → ℝ), Adm p → #(undecided p) ≤ k → #(undecided p) ≤ k' →
      spread (stationary w) z k h p = spread (stationary w) z k' h' p := by
  intro k
  induction k with
  | zero =>
    intro k' h h' p hp hk _
    rw [spread_done _ z 0 h hp (by omega), spread_done _ z k' h' hp (by omega)]
  | succ k ih =>
    intro k' h h' p hp hk hk'
    by_cases h2 : 2 ≤ #(undecided p)
    swap
    · rw [spread_done _ z _ h hp (by omega), spread_done _ z _ h' hp (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    rw [spread_step hq z hp h2 hk, spread_step hq z hp h2 hk']
    refine avg_congr fun a b hab => ?_
    have hv := (hq p h h2).valid hab
    congr 1
    refine coinStep_congr fun t => ?_
    obtain ⟨hA, -, hlt⟩ := next_spec hp hv t
    exact ih j _ _ _ hA (by omega) (by omega)

/-- The one step recursion for the value of a rule that only looks at the current state. -/
lemma value_rec (hq : IsPivotal (stationary w)) (z : ι → ℝ) {p : ι → ℝ} (hp : Adm p)
    (h2 : 2 ≤ #(undecided p)) :
    spread (stationary w) z (Fintype.card ι) [] p = avg (w p) (fun a b =>
      pairVar (p a) (p b) * (z a - z b) ^ 2
        + coinStep p a b (spread (stationary w) z (Fintype.card ι) [])) := by
  have hc := card_undecided_le p
  rw [spread_indep hq z _ (Fintype.card ι + 1) [] [] p hp hc (by omega),
    spread_step hq z hp h2 (by omega)]
  refine avg_congr fun a b hab => ?_
  have hv := (hq p [] h2).valid hab
  congr 1
  refine coinStep_congr fun t => ?_
  obtain ⟨hA, -, hlt⟩ := next_spec hp hv t
  exact spread_indep hq z _ _ _ _ _ hA (by omega) (by omega)

variable {m : ℕ}

/-- The state of cluster `c`. -/
def fibre (p : Fin m × ι → ℝ) (c : Fin m) : ι → ℝ := fun i => p (c, i)

lemma mem_undecided_fibre {p : Fin m × ι → ℝ} {c : Fin m} {i : ι} :
    (c, i) ∈ undecided p ↔ i ∈ undecided (fibre p c) := by
  simp [mem_undecided, fibre]

lemma fibre_coinNext_same (p : Fin m × ι → ℝ) (c : Fin m) (a b : ι) (t : Bool) :
    fibre (coinNext p (c, a) (c, b) t) c = coinNext (fibre p c) a b t := by
  funext i
  simp [fibre, coinNext, Function.update_apply]

lemma fibre_coinNext_other (p : Fin m × ι → ℝ) {c e : Fin m} (h : e ≠ c) (a b : ι) (t : Bool) :
    fibre (coinNext p (c, a) (c, b) t) e = fibre p e := by
  funext i
  simp [fibre, coinNext, Function.update_apply, h]

variable {d : Fin m × ι → Fin m × ι → ℝ} {d₁ : ι → ι → ℝ}

/-- Inside a cluster with two undecided units the nearest neighbours stay in the cluster. -/
lemma nearest_cluster (hin : ∀ c i j, d (c, i) (c, j) = d₁ i j)
    (hfar : ∀ c e i j k, c ≠ e → d₁ i k < d (c, i) (e, j))
    {p : Fin m × ι → ℝ} {c : Fin m} {i : ι} (h2 : 2 ≤ #(undecided (fibre p c))) :
    nearest d (undecided p) (c, i) = (nearest d₁ (undecided (fibre p c)) i).image (Prod.mk c) := by
  obtain ⟨k, hk, hki⟩ := exists_mem_ne h2 i
  ext ⟨e, j⟩
  simp only [mem_image, Prod.mk.injEq]
  constructor
  · intro h
    rw [mem_nearest] at h
    have hce : c = e := by
      by_contra hne
      have h1 := h.2 (c, k) (by simpa using hki) (mem_undecided_fibre.2 hk)
      rw [hin] at h1
      exact absurd h1 (not_le.2 (hfar c e i j k hne))
    subst hce
    refine ⟨j, mem_nearest.2 ⟨⟨?_, mem_undecided_fibre.1 h.1.2⟩, fun l hl hlU => ?_⟩, rfl, rfl⟩
    · simpa using h.1.1
    · have h1 := h.2 (c, l) (by simpa using hl) (mem_undecided_fibre.2 hlU)
      rwa [hin, hin] at h1
  · rintro ⟨l, hl, rfl, rfl⟩
    rw [mem_nearest] at hl
    refine mem_nearest.2 ⟨⟨by simpa using hl.1.1, mem_undecided_fibre.2 hl.1.2⟩,
      fun ⟨f, x⟩ hx hxU => ?_⟩
    by_cases hf : f = c
    · subst hf
      rw [hin, hin]
      exact hl.2 x (by simpa using hx) (mem_undecided_fibre.1 hxU)
    · rw [hin]
      exact (hfar c f i x l (Ne.symm hf)).le

lemma proposal_cluster (test : Bool) (hin : ∀ c i j, d (c, i) (c, j) = d₁ i j)
    (hfar : ∀ c e i j k, c ≠ e → d₁ i k < d (c, i) (e, j))
    {p : Fin m × ι → ℝ} (hp : ∀ c, Adm (fibre p c)) (c e : Fin m) (a b : ι) :
    proposal test d (undecided p) ((c, a), (e, b)) =
      if c = e then (#(undecided (fibre p c)) : ℝ) / #(undecided p)
        * proposal test d₁ (undecided (fibre p c)) (a, b) else 0 := by
  by_cases ha : a ∈ undecided (fibre p c)
  swap
  · have h1 : (c, a) ∉ undecided p := fun h => ha (mem_undecided_fibre.1 h)
    simp [proposal, ha, h1]
  have h2 : 2 ≤ #(undecided (fibre p c)) := by
    have := card_ne_one (hp c)
    have : 0 < #(undecided (fibre p c)) := card_pos.2 ⟨a, ha⟩
    omega
  have hmem : (e, b) ∈ nearest d (undecided p) (c, a)
      ↔ c = e ∧ b ∈ nearest d₁ (undecided (fibre p c)) a := by
    rw [nearest_cluster hin hfar h2, mem_image]
    constructor
    · rintro ⟨l, hl, h⟩
      rw [Prod.mk.injEq] at h
      exact ⟨h.1, h.2 ▸ hl⟩
    · rintro ⟨rfl, h⟩
      exact ⟨b, h, rfl⟩
  by_cases hce : c = e
  swap
  · rw [ite_eq_right hce, proposal, ite_eq_right]
    exact fun h => hce (hmem.1 h.2.1).1
  subst hce
  rw [ite_eq_left rfl]
  have hcard : #(nearest d (undecided p) (c, a))
      = #(nearest d₁ (undecided (fibre p c)) a) := by
    rw [nearest_cluster hin hfar h2, card_image_of_injective _ (Prod.mk_right_injective c)]
  have hback : b ∈ undecided (fibre p c) → ((c, a) ∈ nearest d (undecided p) (c, b)
      ↔ a ∈ nearest d₁ (undecided (fibre p c)) b) := by
    intro _
    rw [nearest_cluster hin hfar h2]
    exact (Prod.mk_right_injective c).mem_finset_image
  have hcond : ((c, a) ∈ undecided p ∧ (c, b) ∈ nearest d (undecided p) (c, a) ∧
        (test = true → (c, a) ∈ nearest d (undecided p) (c, b)))
      ↔ (a ∈ undecided (fibre p c) ∧ b ∈ nearest d₁ (undecided (fibre p c)) a ∧
        (test = true → a ∈ nearest d₁ (undecided (fibre p c)) b)) := by
    rw [mem_undecided_fibre, hmem]
    simp only [true_and]
    refine and_congr_right fun _ => and_congr_right fun hb => ?_
    rw [hback (mem_nearest.1 hb).1.2]
  unfold proposal
  dsimp only
  simp only [hcond, hcard]
  split_ifs with h
  · have : (#(undecided (fibre p c)) : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [mul_zero]

/-- **Independent clusters.** If the inclusion probabilities of every cluster have an integer sum
and
units of other clusters are always farther away than every unit of the own cluster, the variance of
the local pivotal method is the sum of the variances of the clusters, each run on its own. -/
theorem var_clusters (test : Bool) (hin : ∀ c i j, d (c, i) (c, j) = d₁ i j)
    (hfar : ∀ c e i j k, c ≠ e → d₁ i k < d (c, i) (e, j))
    (hd : ∀ u v, d u v = d v u) (hd₁ : ∀ i j, d₁ i j = d₁ j i)
    (π z : Fin m × ι → ℝ) (hπ : ∀ c, Adm (fibre π c)) :
    Var (lpm test d) π z = ∑ c, Var (lpm test d₁) (fibre π c) (fun i => z (c, i)) := by
  have hq : IsPivotal (lpm test d) := lpm_isPivotal _ _ fun _ => hd
  have hq₁ : IsPivotal (lpm test d₁) := lpm_isPivotal _ _ fun _ => hd₁
  have adm : ∀ p : Fin m × ι → ℝ, (∀ c, Adm (fibre p c)) → Adm p := by
    intro p hp
    refine ⟨fun u => (hp u.1).mem u.2, ?_⟩
    choose n hn using fun c => (hp c).int
    refine ⟨∑ c, n c, ?_⟩
    rw [Fintype.sum_prod_type, Nat.cast_sum]
    exact sum_congr rfl fun c _ => hn c
  set W : Fin m → (ι → ℝ) → ℝ := fun c =>
    spread (lpm test d₁) (fun i => z (c, i)) (Fintype.card ι) [] with hW
  have main := value_unique (w := lpmLaw test d) hq z (fun p => ∀ c, Adm (fibre p c))
    (fun p => ∑ c, W c (fibre p c)) adm ?_ ?_ (Fintype.card (Fin m × ι)) [] π hπ
    (card_undecided_le _)
  · rw [Var_eq_spread hq (adm π hπ)]
    refine main.trans (sum_congr rfl fun c _ => ?_)
    rw [Var_eq_spread hq₁ (hπ c)]
  · intro p hp h2
    refine sum_eq_zero fun c _ => spread_done _ _ _ _ (hp c) ?_
    have : #(undecided (fibre p c)) ≤ #(undecided p) :=
      card_le_card_of_injOn (Prod.mk c) (fun i hi => mem_undecided_fibre.2 hi)
        (Prod.mk_right_injective c).injOn
    omega
  · intro p hp h2
    -- every updated pair lies in one cluster
    have same : ∀ c e a b, lpmLaw test d p ((c, a), (e, b)) ≠ 0 →
        c = e ∧ Valid (fibre p c) a b := by
      intro c e a b h
      have h' : proposal test d (undecided p) ((c, a), (e, b)) ≠ 0 :=
        fun h0 => h (by simp [lpmLaw, h0])
      rw [proposal_cluster test hin hfar hp] at h'
      split_ifs at h' with hce
      · obtain ⟨ha, hb, -⟩ := proposal_support (right_ne_zero_of_mul h')
        rw [mem_nearest] at hb
        exact ⟨hce, ha, hb.1.2, hb.1.1.symm⟩
      · exact absurd rfl h'
    refine ⟨fun u v h t c => ?_, ?_⟩
    · obtain ⟨e, a⟩ := u
      obtain ⟨f, b⟩ := v
      obtain ⟨rfl, hv⟩ := same _ _ _ _ h
      by_cases hc : c = e
      · subst hc
        rw [fibre_coinNext_same]
        exact (next_spec (hp c) hv t).1
      · rw [fibre_coinNext_other p hc]
        exact hp c
    set T := ∑ uv, proposal test d (undecided p) uv with hT
    have hT0 : 0 < T := proposal_total_pos test d (fun _ => hd) _ h2
    have hU0 : (#(undecided p) : ℝ) ≠ 0 := by
      have : 0 < #(undecided p) := by omega
      positivity
    set r : Fin m → ℝ := fun c => (#(undecided (fibre p c)) : ℝ) / #(undecided p) / T with hr
    have split : ∀ F : Fin m × ι → Fin m × ι → ℝ, avg (lpmLaw test d p) F
        = ∑ c, r c * ∑ ab : ι × ι, proposal test d₁ (undecided (fibre p c)) ab
            * F (c, ab.1) (c, ab.2) := by
      intro F
      have inner : ∀ c a, (∑ v : Fin m × ι, lpmLaw test d p ((c, a), v) * F (c, a) v)
          = ∑ b, r c * (proposal test d₁ (undecided (fibre p c)) (a, b) * F (c, a) (c, b)) := by
        intro c a
        rw [Fintype.sum_prod_type, sum_eq_single c]
        · refine sum_congr rfl fun b _ => ?_
          rw [lpmLaw, proposal_cluster test hin hfar hp, ite_eq_left rfl, ← hT]
          simp only [hr]
          ring
        · intro e _ hec
          refine sum_eq_zero fun b _ => ?_
          rw [lpmLaw, proposal_cluster test hin hfar hp, ite_eq_right (Ne.symm hec), zero_div, zero_mul]
        · exact fun h => absurd (mem_univ c) h
      rw [avg, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [inner, mul_sum]
    have mass : ∑ c, r c * ∑ ab : ι × ι, proposal test d₁ (undecided (fibre p c)) ab = 1 := by
      have h1 := split (fun _ _ => 1)
      rw [avg_const (lpmLaw_isPairLaw test d (fun _ => hd) p h2)] at h1
      simpa only [mul_one] using h1.symm
    set Φ := ∑ c, W c (fibre p c) with hΦ
    rw [split]
    have each : ∀ c, r c * (∑ ab : ι × ι, proposal test d₁ (undecided (fibre p c)) ab
          * (pairVar (p (c, ab.1)) (p (c, ab.2)) * (z (c, ab.1) - z (c, ab.2)) ^ 2
            + coinStep p (c, ab.1) (c, ab.2) (fun x => ∑ e, W e (fibre x e))))
        = (r c * ∑ ab : ι × ι, proposal test d₁ (undecided (fibre p c)) ab) * Φ := by
      intro c
      by_cases h0 : #(undecided (fibre p c)) = 0
      · simp [hr, h0]
      have h2c : 2 ≤ #(undecided (fibre p c)) := by
        have := card_ne_one (hp c); omega
      rw [mul_assoc, sum_mul]
      congr 1
      set Tc := ∑ ab, proposal test d₁ (undecided (fibre p c)) ab with hTc
      have hTc0 : 0 < Tc := proposal_total_pos test d₁ (fun _ => hd₁) _ h2c
      have hlaw := lpmLaw_isPairLaw test d₁ (fun _ => hd₁) (fibre p c) h2c
      have hrec : W c (fibre p c) = avg (lpmLaw test d₁ (fibre p c)) (fun a b =>
          pairVar (p (c, a)) (p (c, b)) * (z (c, a) - z (c, b)) ^ 2
            + coinStep (fibre p c) a b (W c)) :=
        value_rec (w := lpmLaw test d₁) hq₁ (fun i => z (c, i)) (hp c) h2c
      have step : avg (lpmLaw test d₁ (fibre p c)) (fun a b =>
          pairVar (p (c, a)) (p (c, b)) * (z (c, a) - z (c, b)) ^ 2
            + coinStep p (c, a) (c, b) (fun x => ∑ e, W e (fibre x e))) = Φ := by
        have : Φ = avg (lpmLaw test d₁ (fibre p c)) (fun a b =>
            (pairVar (p (c, a)) (p (c, b)) * (z (c, a) - z (c, b)) ^ 2
              + coinStep (fibre p c) a b (W c)) + (Φ - W c (fibre p c))) := by
          rw [avg_add, avg_const hlaw, ← hrec]; ring
        conv_rhs => rw [this]
        refine avg_congr fun a b hab => ?_
        have hv := hlaw.valid hab
        rw [add_assoc]
        congr 1
        rw [← coinStep_const (p := fibre p c) (a := a) (b := b) hv (Φ - W c (fibre p c)),
          ← coinStep_add]
        refine sum_congr rfl fun t _ => ?_
        have hsum : ∑ e, W e (fibre (coinNext p (c, a) (c, b) t) e)
            = W c (coinNext (fibre p c) a b t) + (Φ - W c (fibre p c)) := by
          rw [hΦ, ← add_sum_erase _ _ (mem_univ c),
            ← add_sum_erase (f := fun e => W e (fibre p e)) _ (mem_univ c),
            fibre_coinNext_same, add_sub_cancel_left]
          congr 1
          exact sum_congr rfl fun e he => by
            rw [fibre_coinNext_other p (mem_erase.1 he).1]
        exact congrArg (coinProb (p (c, a)) (p (c, b)) t * ·) hsum
      have : avg (lpmLaw test d₁ (fibre p c)) (fun a b =>
            pairVar (p (c, a)) (p (c, b)) * (z (c, a) - z (c, b)) ^ 2
              + coinStep p (c, a) (c, b) (fun x => ∑ e, W e (fibre x e)))
          = (∑ ab : ι × ι, proposal test d₁ (undecided (fibre p c)) ab
            * (pairVar (p (c, ab.1)) (p (c, ab.2)) * (z (c, ab.1) - z (c, ab.2)) ^ 2
              + coinStep p (c, ab.1) (c, ab.2) (fun x => ∑ e, W e (fibre x e)))) / Tc := by
        rw [avg, sum_div]
        refine sum_congr rfl fun ab _ => ?_
        rw [lpmLaw, ← hTc]; ring
      rw [this, div_eq_iff hTc0.ne'] at step
      rw [step]
      exact (mul_comm _ _).trans (sum_mul _ _ _)
    rw [sum_congr rfl fun c _ => each c, ← sum_mul, mass, one_mul]

end Clusters

/-! ### The planar examples -/

section Planar

/-- First coordinates of the seven points. -/
def px : Fin 7 → ℤ := ![82, 96, 79, 71, 86, 96, 51]

/-- Second coordinates of the seven points. -/
def py : Fin 7 → ℤ := ![64, 49, 84, 58, 36, 6, 74]

/-- The seven points in the plane. -/
noncomputable def point (i : Fin 7) : EuclideanSpace ℝ (Fin 2) := !₂[(px i : ℝ), (py i : ℝ)]

/-- Four times the inclusion probabilities. -/
def quarters : Fin 7 → ℕ := ![1, 3, 1, 1, 2, 3, 1]

/-- The inclusion probabilities `(1,3,1,1,2,3,1)/4`. -/
noncomputable def planarPi : Fin 7 → ℝ := fun i => quarters i / 4

/-- The response of the LPM1 example. -/
noncomputable def planarY1 : Fin 7 → ℝ := ![0, -3/4, -1/2, -1/2, -1/2, -3/4, 0]

/-- The response of the LPM2 example. -/
noncomputable def planarY2 : Fin 7 → ℝ := ![-1/2, -3/4, 0, 0, -1/2, -3/4, -1/2]

/-! The computation is done with masses counted in quarters and rational values, and checked by
the kernel against a table of all reachable states. -/

/-- Squared distance of two of the points. -/
def sqd (a b : Fin 7) : ℤ := (px a - px b) ^ 2 + (py a - py b) ^ 2

/-- Undecided units. -/
def cU (s : Fin 7 → ℕ) : List (Fin 7) := (List.finRange 7).filter fun i => 0 < s i ∧ s i < 4

/-- The nearest undecided neighbour (`a` itself if there is none). -/
def cNN (s : Fin 7 → ℕ) (a : Fin 7) : Fin 7 :=
  ((cU s).filter fun b => b ≠ a).foldl (fun m b => if m = a ∨ sqd a b < sqd a m then b else m) a

/-- The units whose proposal is accepted. -/
def cOk (test : Bool) (s : Fin 7 → ℕ) : List (Fin 7) :=
  (cU s).filter fun a => !test || cNN s (cNN s a) == a

/-- State after the update. -/
def cNext (s : Fin 7 → ℕ) (a b : Fin 7) (t : Bool) : Fin 7 → ℕ :=
  let u := s a + s b
  let new : ℕ × ℕ :=
    if u ≤ 4 then (if t then (u, 0) else (0, u)) else (if t then (4, u - 4) else (u - 4, 4))
  Function.update (Function.update s a new.1) b new.2

/-- Coin probabilities. -/
def cProb (u v : ℕ) (t : Bool) : ℚ :=
  if u + v ≤ 4 then (if t then (u : ℚ) / (u + v : ℕ) else (v : ℚ) / (u + v : ℕ))
  else (if t then ((4 - v : ℕ) : ℚ) / (8 - (u + v) : ℕ) else ((4 - u : ℕ) : ℚ) / (8 - (u + v) : ℕ))

/-- The factor `m` of one update. -/
def cVar (u v : ℕ) : ℚ :=
  if u + v ≤ 4 then (u * v : ℕ) / 16 else ((4 - u) * (4 - v) : ℕ) / 16

/-- Code of a state. -/
def code (s : Fin 7 → ℕ) : ℕ :=
  s 0 + 5 * (s 1 + 5 * (s 2 + 5 * (s 3 + 5 * (s 4 + 5 * (s 5 + 5 * s 6)))))

/-- The state with a given code. -/
def decode (n : ℕ) : Fin 7 → ℕ := fun i => n / 5 ^ (i : ℕ) % 5

/-- A search tree from state codes to values. -/
inductive Table where
  | leaf : Table
  | node : Table → ℕ → ℚ → Table → Table

/-- Look up a state code. -/
def Table.find : Table → ℕ → Option ℚ
  | .leaf, _ => none
  | .node l k v r, n => if n < k then l.find n else if k < n then r.find n else some v

/-- Check a property of all entries. -/
def Table.all (f : ℕ → ℚ → Bool) : Table → Bool
  | .leaf => true
  | .node l k v r => f k v && l.all f && r.all f

lemma Table.all_find {f : ℕ → ℚ → Bool} {T : Table} (h : T.all f = true) {n : ℕ} {v : ℚ}
    (hn : T.find n = some v) : f n v = true := by
  induction T with
  | leaf => simp [Table.find] at hn
  | node l k w r ihl ihr =>
    simp only [Table.all, Bool.and_eq_true] at h
    simp only [Table.find] at hn
    split_ifs at hn with h1 h2
    · exact ihl h.1.2 hn
    · exact ihr h.2 hn
    · obtain rfl : n = k := by omega
      obtain rfl := Option.some.inj hn
      exact h.1.1

/-- The entry `(n, v)` satisfies the one step recursion and its successors are in the table. -/
def check (test : Bool) (z : Fin 7 → ℚ) (T : Table) (n : ℕ) (v : ℚ) : Bool :=
  let s := decode n
  if (cU s).length < 2 then v == 0
  else
    ((cOk test s).all fun a =>
      (T.find (code (cNext s a (cNN s a) true))).isSome &&
      (T.find (code (cNext s a (cNN s a) false))).isSome) &&
    decide ((cOk test s).length ≠ 0) &&
    decide (v = (((cOk test s).map fun a =>
      let b := cNN s a
      cVar (s a) (s b) * (z a - z b) ^ 2
        + cProb (s a) (s b) true * (T.find (code (cNext s a b true))).getD 0
        + cProb (s a) (s b) false * (T.find (code (cNext s a b false))).getD 0).sum)
      / (cOk test s).length)
/-- Value of every state reachable under LPM1. -/
def table1 : Table :=
  .node (.node (.node (.node (.node (.node .leaf 620 (0) .leaf) 2620 (0) (.node .leaf 3100 (0)
    .leaf)) 9920 (3/16) (.node (.node .leaf 10120 (0) .leaf) 10420 (3/8) .leaf)) 10740 (0) (.node
    (.node (.node .leaf 11040 (3/8) .leaf) 11920 (3/16) (.node .leaf 11980 (0) .leaf)) 12280 (3/8)
    (.node (.node .leaf 12400 (3/16) .leaf) 12524 (0) .leaf))) 12620 (0) (.node (.node (.node (.node
    .leaf 13020 (0) .leaf) 15004 (0) (.node .leaf 15020 (0) .leaf)) 15100 (0) (.node (.node .leaf
    15500 (0) .leaf) 18220 (3/4) .leaf)) 25024 (3/16) (.node (.node (.node .leaf 25648 (3/8) .leaf)
    25672 (1) .leaf) 25720 (3/4) (.node (.node .leaf 25796 (5/4) .leaf) 25920 (1) .leaf)))) 26268
    (3/8) (.node (.node (.node (.node (.node .leaf 26292 (1) .leaf) 26340 (3/4) (.node .leaf 26416
    (5/4) .leaf)) 26540 (1) (.node (.node .leaf 27504 (3/16) .leaf) 27508 (3/8) .leaf)) 27520 (3/16)
    (.node (.node (.node .leaf 27532 (1) .leaf) 27580 (3/4) .leaf) 27656 (5/4) (.node (.node .leaf
    27780 (1) .leaf) 28220 (3/4) .leaf))) 49420 (3/4) (.node (.node (.node (.node .leaf 56920 (3/4)
    .leaf) 57540 (3/4) (.node .leaf 58780 (3/4) .leaf)) 59420 (3/4) (.node (.node .leaf 62524 (0)
    .leaf) 65004 (0) .leaf)) 65020 (0) (.node (.node (.node .leaf 72520 (0) .leaf) 73140 (0) .leaf)
    74380 (0) (.node (.node .leaf 75020 (0) .leaf) 77500 (0) .leaf))))

/-- Value of every state reachable under LPM2. -/
def table2 : Table :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 124 (0) .leaf) 524 (0) (.node
    .leaf 548 (3/4) .leaf)) 572 (1) (.node (.node .leaf 620 (0) .leaf) 2524 (0) (.node .leaf 2544
    (3/16) .leaf))) 2548 (3/4) (.node (.node (.node .leaf 2564 (1/4) .leaf) 2572 (1) (.node .leaf
    2596 (3/4) .leaf)) 2604 (0) (.node (.node .leaf 2620 (0) .leaf) 2764 (1/4) (.node .leaf 2772 (1)
    .leaf)))) 2796 (3/4) (.node (.node (.node (.node .leaf 2820 (0) .leaf) 2896 (3/4) (.node .leaf
    2904 (0) .leaf)) 2920 (0) (.node (.node .leaf 3004 (0) .leaf) 3020 (0) (.node .leaf 3028 (3/4)
    .leaf))) 3040 (3/16) (.node (.node (.node .leaf 3052 (1) .leaf) 3060 (1/4) (.node .leaf 3100 (0)
    .leaf)) 3224 (3/16) (.node (.node .leaf 3648 (3/16) .leaf) 3696 (11/16) .leaf)))) 3720 (3/16)
    (.node (.node (.node (.node (.node .leaf 5644 (0) .leaf) 5648 (3/16) (.node .leaf 5664 (3/16)
    .leaf)) 5668 (11/16) (.node (.node .leaf 5672 (11/16) .leaf) 5684 (1/4) (.node .leaf 5692
    (11/12) .leaf))) 5696 (11/16) (.node (.node (.node .leaf 5704 (3/16) .leaf) 5716 (21/32) (.node
    .leaf 5720 (3/16) .leaf)) 5740 (0) (.node (.node .leaf 5820 (3/16) .leaf) 5884 (1/4) .leaf)))
    5892 (11/12) (.node (.node (.node (.node .leaf 5896 (11/16) .leaf) 5904 (3/16) (.node .leaf 5916
    (17/24) .leaf)) 5920 (3/16) (.node (.node .leaf 5940 (1/6) .leaf) 6004 (3/16) (.node .leaf 6020
    (3/16) .leaf))) 6040 (1/8) (.node (.node (.node .leaf 6128 (3/16) .leaf) 6140 (0) (.node .leaf
    6152 (11/16) .leaf)) 6160 (3/16) (.node (.node .leaf 6180 (1/4) .leaf) 6200 (3/16) .leaf)))))
    6324 (1/4) (.node (.node (.node (.node (.node (.node .leaf 6772 (1/4) .leaf) 6796 (1/2) (.node
    .leaf 6820 (1/4) .leaf)) 8772 (1/4) (.node (.node .leaf 8796 (1/2) .leaf) 8804 (1/4) (.node
    .leaf 8820 (1/4) .leaf))) 9004 (1/4) (.node (.node (.node .leaf 9020 (1/4) .leaf) 9300 (1/4)
    (.node .leaf 9424 (3/16) .leaf)) 9448 (11/16) (.node (.node .leaf 9472 (11/16) .leaf) 9496
    (3/16) .leaf))) 9524 (3/16) (.node (.node (.node (.node .leaf 9620 (3/16) .leaf) 9772 (11/16)
    (.node .leaf 9796 (13/16) .leaf)) 9820 (3/16) (.node (.node .leaf 9896 (3/16) .leaf) 9920 (3/16)
    (.node .leaf 9940 (1/4) .leaf))) 9980 (0) (.node (.node (.node .leaf 10024 (0) .leaf) 10048
    (21/32) (.node .leaf 10072 (11/12) .leaf)) 10096 (11/16) (.node (.node .leaf 10120 (0) .leaf)
    10272 (11/12) .leaf)))) 10296 (389/480) (.node (.node (.node (.node (.node .leaf 10320 (1/6)
    .leaf) 10420 (3/16) (.node .leaf 10520 (0) .leaf)) 10600 (0) (.node (.node .leaf 10644 (0)
    .leaf) 10648 (3/16) (.node .leaf 10668 (17/24) .leaf))) 10692 (173/180) (.node (.node (.node
    .leaf 10696 (31/48) .leaf) 10716 (23/32) (.node .leaf 10720 (3/16) .leaf)) 10740 (0) (.node
    (.node .leaf 10820 (13/48) .leaf) 10892 (173/180) .leaf))) 10916 (583/720) (.node (.node (.node
    (.node .leaf 10920 (5/16) .leaf) 10940 (1/6) (.node .leaf 11020 (3/16) .leaf)) 11040 (37/240)
    (.node (.node .leaf 11140 (0) .leaf) 11160 (3/16) (.node .leaf 11180 (1/4) .leaf))) 11200 (3/16)
    (.node (.node (.node .leaf 11272 (1/4) .leaf) 11296 (15/32) (.node .leaf 11320 (1/4) .leaf))
    11800 (1/4) (.node (.node .leaf 11884 (0) .leaf) 11896 (3/16) .leaf)))))) 11904 (3/16) (.node
    (.node (.node (.node (.node (.node (.node .leaf 11908 (21/32) .leaf) 11920 (3/16) (.node .leaf
    11928 (11/16) .leaf)) 11932 (11/12) (.node (.node .leaf 11940 (1/4) .leaf) 11952 (11/16) (.node
    .leaf 11956 (11/16) .leaf))) 11960 (3/16) (.node (.node (.node .leaf 11976 (3/16) .leaf) 11980
    (0) (.node .leaf 12004 (3/16) .leaf)) 12020 (3/16) (.node (.node .leaf 12100 (3/16) .leaf) 12128
    (11/16) .leaf))) 12132 (11/12) (.node (.node (.node (.node .leaf 12140 (1/4) .leaf) 12152
    (53/48) (.node .leaf 12156 (4/5) .leaf)) 12160 (5/16) (.node (.node .leaf 12180 (1/6) .leaf)
    12200 (3/16) (.node .leaf 12260 (3/16) .leaf))) 12280 (3/16) (.node (.node (.node .leaf 12300
    (3/16) .leaf) 12376 (3/16) (.node .leaf 12380 (0) .leaf)) 12400 (3/16) (.node (.node .leaf 12524
    (0) .leaf) 12548 (3/4) .leaf)))) 12572 (1) (.node (.node (.node (.node (.node .leaf 12596 (3/4)
    .leaf) 12620 (0) (.node .leaf 12772 (1) .leaf)) 12796 (3/4) (.node (.node .leaf 12820 (0) .leaf)
    12920 (0) (.node .leaf 13020 (0) .leaf))) 13040 (3/16) (.node (.node (.node .leaf 13060 (1/4)
    .leaf) 13100 (0) (.node .leaf 13144 (0) .leaf)) 13148 (3/16) (.node (.node .leaf 13168 (3/4)
    .leaf) 13192 (1) .leaf))) 13196 (11/16) (.node (.node (.node (.node .leaf 13216 (3/4) .leaf)
    13220 (3/16) (.node .leaf 13240 (0) .leaf)) 13320 (3/16) (.node (.node .leaf 13392 (1) .leaf)
    13416 (31/40) (.node .leaf 13420 (3/16) .leaf))) 13440 (1/12) (.node (.node (.node .leaf 13520
    (3/16) .leaf) 13540 (1/16) (.node .leaf 13640 (0) .leaf)) 13660 (3/16) (.node (.node .leaf 13680
    (1/4) .leaf) 13700 (3/16) .leaf))))) 13772 (1/4) (.node (.node (.node (.node (.node (.node .leaf
    13796 (1/2) .leaf) 13820 (1/4) (.node .leaf 14300 (1/4) .leaf)) 14420 (3/16) (.node (.node .leaf
    14900 (3/16) .leaf) 15004 (0) (.node .leaf 15020 (0) .leaf))) 15028 (3/4) (.node (.node (.node
    .leaf 15040 (3/16) .leaf) 15052 (1) (.node .leaf 15060 (1/4) .leaf)) 15076 (3/4) (.node (.node
    .leaf 15080 (3/16) .leaf) 15100 (0) .leaf))) 15128 (3/4) (.node (.node (.node (.node .leaf 15152
    (1) .leaf) 15200 (0) (.node .leaf 15252 (1) .leaf)) 15260 (1/4) (.node (.node .leaf 15276 (3/4)
    .leaf) 15280 (3/16) (.node .leaf 15300 (0) .leaf))) 15380 (3/16) (.node (.node (.node .leaf
    15400 (0) .leaf) 15500 (0) (.node .leaf 15724 (3/4) .leaf)) 16148 (0) (.node (.node .leaf 16172
    (3/4) .leaf) 16220 (3/4) .leaf)))) 18144 (3/16) (.node (.node (.node (.node (.node .leaf 18148
    (0) .leaf) 18164 (1/2) (.node .leaf 18172 (3/4) .leaf)) 18204 (3/4) (.node (.node .leaf 18220
    (3/4) .leaf) 18240 (3/16) (.node .leaf 18264 (1/2) .leaf))) 18272 (3/4) (.node (.node (.node
    .leaf 18296 (1) .leaf) 18320 (3/4) (.node .leaf 18396 (1) .leaf)) 18404 (3/4) (.node (.node
    .leaf 18420 (3/4) .leaf) 18504 (3/4) .leaf))) 18520 (3/4) (.node (.node (.node (.node .leaf
    18628 (0) .leaf) 18640 (3/16) (.node .leaf 18652 (3/4) .leaf)) 18660 (1/2) (.node (.node .leaf
    18700 (3/4) .leaf) 19272 (3/16) (.node .leaf 19296 (11/16) .leaf))) 19320 (11/16) (.node (.node
    (.node .leaf 21264 (3/16) .leaf) 21268 (1/8) (.node .leaf 21272 (3/16) .leaf)) 21284 (1/2)
    (.node (.node .leaf 21292 (47/60) .leaf) 21296 (11/16) .leaf))))))) 21304 (11/16) (.node (.node
    (.node (.node (.node (.node (.node (.node .leaf 21320 (11/16) .leaf) 21340 (11/16) (.node .leaf
    21360 (3/16) .leaf)) 21384 (1/2) (.node (.node .leaf 21392 (47/60) .leaf) 21396 (11/16) (.node
    .leaf 21404 (11/16) .leaf))) 21416 (5719/5760) (.node (.node (.node .leaf 21420 (11/16) .leaf)
    21440 (187/240) (.node .leaf 21504 (11/16) .leaf)) 21520 (11/16) (.node (.node .leaf 21540
    (91/120) .leaf) 21640 (11/16) (.node .leaf 21760 (3/16) .leaf)))) 21780 (1/2) (.node (.node
    (.node (.node .leaf 21800 (11/16) .leaf) 21924 (1/2) (.node .leaf 22420 (1/2) .leaf)) 24396
    (1/4) (.node (.node .leaf 24404 (1/2) .leaf) 24420 (1/2) (.node .leaf 24504 (1/2) .leaf))) 24520
    (1/2) (.node (.node (.node .leaf 24900 (1/2) .leaf) 25024 (3/16) (.node .leaf 25048 (13/16)
    .leaf)) 25120 (3/16) (.node (.node .leaf 25272 (49/48) .leaf) 25296 (283/240) .leaf)))) 25320
    (11/16) (.node (.node (.node (.node (.node .leaf 25420 (11/16) .leaf) 25520 (3/16) (.node .leaf
    25648 (3/16) .leaf)) 25672 (33/40) (.node (.node .leaf 25720 (3/4) .leaf) 25772 (19/24) (.node
    .leaf 25796 (2987/2880) .leaf))) 25820 (373/480) (.node (.node (.node .leaf 25920 (63/80) .leaf)
    26020 (21/32) (.node .leaf 26264 (3/16) .leaf)) 26268 (37/240) (.node (.node .leaf 26272 (5/16)
    .leaf) 26292 (3547/4320) .leaf))) 26296 (29/40) (.node (.node (.node (.node .leaf 26320 (11/16)
    .leaf) 26340 (11/15) (.node .leaf 26392 (233/288) .leaf)) 26416 (25195/24192) (.node (.node
    .leaf 26440 (3367/4320) .leaf) 26540 (3413/4320) (.node .leaf 26640 (17/24) .leaf))) 26920 (1/2)
    (.node (.node (.node .leaf 27504 (3/16) .leaf) 27508 (3/16) (.node .leaf 27520 (3/16) .leaf))
    27528 (13/16) (.node (.node .leaf 27532 (389/480) .leaf) 27540 (15/32) .leaf))))) 27560 (5/8)
    (.node (.node (.node (.node (.node (.node .leaf 27580 (21/32) .leaf) 27600 (3/16) (.node .leaf
    27628 (11/16) .leaf)) 27632 (127/160) (.node (.node .leaf 27640 (15/32) .leaf) 27652 (47/40)
    (.node .leaf 27656 (5893/5760) .leaf))) 27660 (11/16) (.node (.node (.node .leaf 27680 (89/120)
    .leaf) 27700 (5/8) (.node .leaf 27760 (5/8) .leaf)) 27780 (37/48) (.node (.node .leaf 27800
    (11/16) .leaf) 27880 (21/32) .leaf))) 27900 (11/16) (.node (.node (.node (.node .leaf 28000
    (3/16) .leaf) 28144 (3/16) (.node .leaf 28148 (0) .leaf)) 28172 (3/4) (.node (.node .leaf 28220
    (3/4) .leaf) 28272 (3/4) (.node .leaf 28296 (1) .leaf))) 28320 (3/4) (.node (.node (.node .leaf
    28420 (3/4) .leaf) 28520 (3/4) (.node .leaf 28764 (3/16) .leaf)) 28768 (1/16) (.node (.node
    .leaf 28772 (3/16) .leaf) 28792 (31/40) .leaf)))) 28796 (11/16) (.node (.node (.node (.node
    (.node .leaf 28820 (11/16) .leaf) 28840 (3/4) (.node .leaf 28892 (31/40) .leaf)) 28916
    (2923/2880) (.node (.node .leaf 28940 (23/30) .leaf) 29040 (23/30) (.node .leaf 29140 (3/4)
    .leaf))) 29420 (1/2) (.node (.node (.node .leaf 30004 (3/16) .leaf) 30020 (3/16) (.node .leaf
    30628 (0) .leaf)) 30640 (3/16) (.node (.node .leaf 30652 (3/4) .leaf) 30660 (1/2) .leaf))) 30680
    (11/16) (.node (.node (.node (.node .leaf 30700 (3/4) .leaf) 30752 (3/4) (.node .leaf 30760
    (1/2) .leaf)) 30776 (1) (.node (.node .leaf 30780 (11/16) .leaf) 30800 (3/4) (.node .leaf 30880
    (11/16) .leaf))) 30900 (3/4) (.node (.node (.node .leaf 31000 (3/4) .leaf) 31324 (1) (.node
    .leaf 31772 (0) .leaf)) 33764 (1/4) (.node (.node .leaf 33772 (0) .leaf) 33796 (3/4) .leaf))))))
    33804 (1) (.node (.node (.node (.node (.node (.node (.node .leaf 33820 (1) .leaf) 33860 (1/4)
    (.node .leaf 34252 (0) .leaf)) 34260 (1/4) (.node (.node .leaf 34424 (11/16) .leaf) 34896 (3/16)
    (.node .leaf 36884 (1/4) .leaf))) 36892 (1/6) (.node (.node (.node .leaf 36896 (3/16) .leaf)
    36904 (11/16) (.node .leaf 36916 (389/480) .leaf)) 36920 (11/16) (.node (.node .leaf 36940
    (11/12) .leaf) 36980 (1/4) .leaf))) 37380 (1/4) (.node (.node (.node (.node .leaf 37524 (1/4)
    .leaf) 37620 (1/4) (.node .leaf 38020 (1/4) .leaf)) 40004 (1/4) (.node (.node .leaf 40020 (1/4)
    .leaf) 40100 (1/4) (.node .leaf 40500 (1/4) .leaf))) 40644 (1/4) (.node (.node (.node .leaf
    40648 (3/16) .leaf) 40672 (41/48) (.node .leaf 40720 (11/16) .leaf)) 41272 (1/6) (.node (.node
    .leaf 41296 (13/16) .leaf) 41320 (1) .leaf)))) 41884 (1/4) (.node (.node (.node (.node (.node
    .leaf 41892 (1/6) .leaf) 41896 (13/48) (.node .leaf 41916 (3521/4320) .leaf)) 41920 (11/16)
    (.node (.node .leaf 41940 (59/60) .leaf) 42504 (1/4) (.node .leaf 42520 (1/4) .leaf))) 43128
    (3/16) (.node (.node (.node .leaf 43132 (1/6) .leaf) 43140 (1/4) (.node .leaf 43152 (41/48)
    .leaf)) 43156 (19/24) (.node (.node .leaf 43160 (31/48) .leaf) 43180 (11/12) .leaf))) 43200
    (11/16) (.node (.node (.node (.node .leaf 43764 (1/4) .leaf) 43772 (0) (.node .leaf 43796 (3/4)
    .leaf)) 43820 (1) (.node (.node .leaf 44384 (1/4) .leaf) 44392 (1/12) (.node .leaf 44396 (3/16)
    .leaf))) 44416 (187/240) (.node (.node (.node .leaf 44420 (11/16) .leaf) 44440 (1) (.node .leaf
    45004 (1/4) .leaf)) 45020 (1/4) (.node (.node .leaf 46252 (0) .leaf) 46260 (1/4) .leaf)))))
    46276 (3/4) (.node (.node (.node (.node (.node (.node .leaf 46280 (11/16) .leaf) 46300 (1)
    (.node .leaf 46924 (3/4) .leaf)) 49396 (0) (.node (.node .leaf 49404 (3/4) .leaf) 49420 (3/4)
    (.node .leaf 50024 (3/16) .leaf))) 50120 (3/16) (.node (.node (.node .leaf 50520 (3/16) .leaf)
    52504 (3/16) (.node .leaf 52516 (3/16) .leaf)) 52520 (3/16) (.node (.node .leaf 52540 (21/32)
    .leaf) 52600 (3/16) .leaf))) 53000 (3/16) (.node (.node (.node (.node .leaf 56272 (3/16) .leaf)
    56296 (13/16) (.node .leaf 56320 (11/16) .leaf)) 56896 (1/8) (.node (.node .leaf 56920 (3/4)
    .leaf) 57504 (3/16) (.node .leaf 57516 (3/20) .leaf))) 57520 (3/16) (.node (.node (.node .leaf
    57540 (353/480) .leaf) 58752 (3/16) (.node .leaf 58756 (1/8) .leaf)) 58760 (3/16) (.node (.node
    .leaf 58780 (11/16) .leaf) 58800 (11/16) .leaf)))) 59396 (0) (.node (.node (.node (.node (.node
    .leaf 59420 (3/4) .leaf) 60004 (3/16) (.node .leaf 60016 (3/32) .leaf)) 60020 (3/16) (.node
    (.node .leaf 60040 (3/4) .leaf) 61876 (0) (.node .leaf 61880 (3/16) .leaf))) 61900 (3/4) (.node
    (.node (.node .leaf 62524 (0) .leaf) 62620 (0) (.node .leaf 63020 (0) .leaf)) 65004 (0) (.node
    (.node .leaf 65020 (0) .leaf) 65100 (0) .leaf))) 65500 (0) (.node (.node (.node (.node .leaf
    68140 (0) .leaf) 71884 (0) (.node .leaf 71896 (3/16) .leaf)) 71920 (3/16) (.node (.node .leaf
    72504 (0) .leaf) 72520 (0) (.node .leaf 73140 (0) .leaf))) 74376 (3/16) (.node (.node (.node
    .leaf 74380 (0) .leaf) 74400 (3/16) (.node .leaf 75004 (0) .leaf)) 75020 (0) (.node (.node .leaf
    75640 (0) .leaf) 77500 (0) .leaf)))))))


/-- The values `z = y / π` of the LPM1 example. -/
def z1 : Fin 7 → ℚ := ![0, -1, -2, -2, -1, -1, 0]

/-- The values `z = y / π` of the LPM2 example. -/
def z2 : Fin 7 → ℚ := ![-2, -1, 0, 0, -1, -1, -2]

lemma check1 : table1.all (check true z1 table1) = true := by decide +kernel

lemma check2 : table2.all (check false z2 table2) = true := by decide +kernel

lemma start1 : table1.find (code quarters) = some (5 / 4) := by decide +kernel

lemma start2 : table2.find (code quarters) = some (25195 / 24192) := by decide +kernel

/-! The computation is now connected with the definitions above. -/

/-- The real state of a state counted in quarters. -/
noncomputable def real (s : Fin 7 → ℕ) : Fin 7 → ℝ := fun i => s i / 4

lemma sqd_dist (a b : Fin 7) : dist (point a) (point b) ^ 2 = (sqd a b : ℝ) := by
  simp [point, sqd, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dist_le_iff_sqd (a b c e : Fin 7) :
    dist (point a) (point b) ≤ dist (point c) (point e) ↔ sqd a b ≤ sqd c e := by
  rw [← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, sqd_dist, sqd_dist,
    Int.cast_le]

/-- All distances from a point are distinct. -/
lemma sqd_injective : ∀ a b c : Fin 7, b ≠ a → c ≠ a → sqd a b = sqd a c → b = c := by
  decide

lemma decode_code (s : Fin 7 → ℕ) (hs : ∀ i, s i ≤ 4) : decode (code s) = s := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  have h6 := hs 6
  funext i
  unfold decode code
  fin_cases i <;> simp <;> omega

lemma undecided_real (s : Fin 7 → ℕ) : undecided (real s) = (cU s).toFinset := by
  ext i
  have h : (0 < (s i : ℝ) / 4 ∧ (s i : ℝ) / 4 < 1) ↔ (0 < s i ∧ s i < 4) := by
    rw [div_lt_one four_pos, div_pos_iff_of_pos_right four_pos]
    norm_cast
  rw [mem_undecided, List.mem_toFinset, cU, List.mem_filter, decide_eq_true_eq]
  exact h.trans (and_iff_right (List.mem_finRange i)).symm

lemma cU_nodup (s : Fin 7 → ℕ) : (cU s).Nodup := (List.nodup_finRange 7).filter _

lemma foldl_nearest (a : Fin 7) (l : List (Fin 7)) (hl : ∀ b ∈ l, b ≠ a) (m : Fin 7) :
    let r := l.foldl (fun m b => if m = a ∨ sqd a b < sqd a m then b else m) m
    (r = m ∨ r ∈ l) ∧ (m ≠ a → r ≠ a ∧ sqd a r ≤ sqd a m) ∧ (∀ b ∈ l, r ≠ a ∧ sqd a r ≤ sqd a b) := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    intro r
    have hx : x ≠ a := hl x (List.mem_cons_self ..)
    set m' := if m = a ∨ sqd a x < sqd a m then x else m with hm'
    have hr : r = l.foldl (fun m b => if m = a ∨ sqd a b < sqd a m then b else m) m' := rfl
    obtain ⟨h1, h2, h3⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) m'
    rw [← hr] at h1 h2 h3
    have hm'a : m' ≠ a := by
      rw [hm']; split_ifs with h
      · exact hx
      · exact fun e => h (Or.inl e)
    have hm'x : sqd a m' ≤ sqd a x := by
      rw [hm']; split_ifs with h
      · exact le_rfl
      · exact not_lt.1 fun e => h (Or.inr e)
    have hm'm : m ≠ a → sqd a m' ≤ sqd a m := by
      intro hm
      rw [hm']; split_ifs with h
      · exact (h.resolve_left hm).le
      · exact le_rfl
    obtain ⟨hra, hrm⟩ := h2 hm'a
    refine ⟨?_, fun hm => ⟨hra, hrm.trans (hm'm hm)⟩, fun b hb => ⟨hra, ?_⟩⟩
    · rcases h1 with h1 | h1
      · rw [h1, hm']; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hrm.trans hm'x
      · exact (h3 b hb).2

lemma nearest_real {s : Fin 7 → ℕ} (h2 : 2 ≤ #(undecided (real s))) {a : Fin 7}
    (ha : a ∈ cU s) :
    nearest (fun i j => dist (point i) (point j)) (undecided (real s)) a = {cNN s a} ∧
      cNN s a ∈ cU s ∧ cNN s a ≠ a := by
  set l := (cU s).filter fun b => b ≠ a with hl
  have hmem : ∀ b, b ∈ l ↔ b ∈ cU s ∧ b ≠ a := by simp [hl]
  obtain ⟨c, hcU, hca⟩ := exists_mem_ne h2 a
  rw [undecided_real, List.mem_toFinset] at hcU
  have hcl : c ∈ l := (hmem c).2 ⟨hcU, hca⟩
  obtain ⟨h1, -, h3⟩ := foldl_nearest a l (fun b hb => ((hmem b).1 hb).2) a
  have hr : cNN s a = l.foldl (fun m b => if m = a ∨ sqd a b < sqd a m then b else m) a := rfl
  rw [← hr] at h1 h3
  have hne : cNN s a ≠ a := (h3 c hcl).1
  have hin : cNN s a ∈ l := h1.resolve_left hne
  refine ⟨?_, ((hmem _).1 hin).1, hne⟩
  ext b
  rw [mem_nearest, mem_singleton]
  simp only [undecided_real, List.mem_toFinset, dist_le_iff_sqd]
  constructor
  · rintro ⟨⟨hba, hbU⟩, hmin⟩
    refine sqd_injective a _ _ hba hne (le_antisymm ?_ ?_)
    · exact hmin _ hne ((hmem _).1 hin).1
    · exact (h3 b ((hmem b).2 ⟨hbU, hba⟩)).2
  · rintro rfl
    exact ⟨⟨hne, ((hmem _).1 hin).1⟩, fun c hc hcU => (h3 c ((hmem c).2 ⟨hcU, hc⟩)).2⟩

lemma proposal_real (test : Bool) {s : Fin 7 → ℕ} (h2 : 2 ≤ #(undecided (real s)))
    (a b : Fin 7) :
    proposal test (fun i j => dist (point i) (point j)) (undecided (real s)) (a, b)
      = if a ∈ (cOk test s).toFinset ∧ b = cNN s a then (#(undecided (real s)) : ℝ)⁻¹ else 0 := by
  have hU : ∀ x, x ∈ undecided (real s) ↔ x ∈ cU s := by simp [undecided_real]
  unfold proposal
  dsimp only
  by_cases ha : a ∈ cU s
  swap
  · have : a ∉ (cOk test s).toFinset := by
      rw [List.mem_toFinset, cOk, List.mem_filter]; exact fun h => ha h.1
    simp [hU, ha, this]
  obtain ⟨hn, hnU, hne⟩ := nearest_real h2 ha
  rw [hn]
  have hok : a ∈ (cOk test s).toFinset ↔ (test = true → cNN s (cNN s a) = a) := by
    rw [List.mem_toFinset, cOk, List.mem_filter]
    cases test <;> simp [ha]
  have hcond : (a ∈ undecided (real s) ∧ b ∈ ({cNN s a} : Finset (Fin 7)) ∧
        (test = true → a ∈ nearest (fun i j => dist (point i) (point j)) (undecided (real s)) b))
      ↔ (a ∈ (cOk test s).toFinset ∧ b = cNN s a) := by
    rw [hok, mem_singleton, hU]
    simp only [ha, true_and]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨fun ht => ?_, rfl⟩
      have := h ht
      rw [(nearest_real h2 hnU).1, mem_singleton] at this
      exact this.symm
    · rintro ⟨h, rfl⟩
      refine ⟨rfl, fun ht => ?_⟩
      rw [(nearest_real h2 hnU).1, mem_singleton]
      exact (h ht).symm
  simp only [hcond, card_singleton, Nat.cast_one, inv_one, mul_one]

lemma avg_lpmLaw_real (test : Bool) {s : Fin 7 → ℕ} (h2 : 2 ≤ #(undecided (real s)))
    (hok : (cOk test s).length ≠ 0) (F : Fin 7 → Fin 7 → ℝ) :
    avg (lpmLaw test (fun i j => dist (point i) (point j)) (real s)) F
      = ((cOk test s).map fun a => F a (cNN s a)).sum / (cOk test s).length := by
  have hnd : (cOk test s).Nodup := (cU_nodup s).filter _
  have hU0 : (#(undecided (real s)) : ℝ) ≠ 0 := by
    have : 0 < #(undecided (real s)) := by omega
    positivity
  have key : ∀ G : Fin 7 → Fin 7 → ℝ,
      ∑ ab : Fin 7 × Fin 7, proposal test (fun i j => dist (point i) (point j))
        (undecided (real s)) ab * G ab.1 ab.2
        = (#(undecided (real s)) : ℝ)⁻¹ * ((cOk test s).map fun a => G a (cNN s a)).sum := by
    intro G
    rw [← List.sum_toFinset _ hnd, mul_sum, Fintype.sum_prod_type]
    have : ∀ a, (∑ b, proposal test (fun i j => dist (point i) (point j))
          (undecided (real s)) (a, b) * G a b)
        = if a ∈ (cOk test s).toFinset then
            (#(undecided (real s)) : ℝ)⁻¹ * G a (cNN s a) else 0 := by
      intro a
      simp only [proposal_real test h2, ite_and, ite_mul, zero_mul]
      split_ifs with h
      · rw [sum_ite_eq', ite_eq_left (mem_univ _)]
      · exact sum_const_zero
    rw [sum_congr rfl fun a _ => this a, sum_ite_mem, univ_inter]
  have tot : ∑ ab, proposal test (fun i j => dist (point i) (point j)) (undecided (real s)) ab
      = (#(undecided (real s)) : ℝ)⁻¹ * (cOk test s).length := by
    have := key fun _ _ => 1
    simpa using this
  have hlen : ((cOk test s).length : ℝ) ≠ 0 := by exact_mod_cast hok
  have e : avg (lpmLaw test (fun i j => dist (point i) (point j)) (real s)) F
      = (∑ ab : Fin 7 × Fin 7, proposal test (fun i j => dist (point i) (point j))
          (undecided (real s)) ab * F ab.1 ab.2)
        / ((#(undecided (real s)) : ℝ)⁻¹ * (cOk test s).length) := by
    rw [avg, sum_div]
    refine sum_congr rfl fun ab _ => ?_
    rw [lpmLaw, tot]; ring
  rw [e, key, mul_div_mul_left _ _ (inv_ne_zero hU0)]

lemma cNext_real {s : Fin 7 → ℕ} (hs : ∀ i, s i ≤ 4) (a b : Fin 7) (t : Bool) :
    coinNext (real s) a b t = real (cNext s a b t) := by
  have ha := hs a
  have hb := hs b
  have hc : ((s a : ℝ) / 4 + (s b : ℝ) / 4 ≤ 1) ↔ s a + s b ≤ 4 := by
    rw [← add_div, div_le_one four_pos]; norm_cast
  have key : newPair (real s a) (real s b) t
      = (((if s a + s b ≤ 4 then (if t then (s a + s b, 0) else (0, s a + s b))
            else (if t then (4, s a + s b - 4) else (s a + s b - 4, 4)) : ℕ × ℕ).1 : ℝ) / 4,
         ((if s a + s b ≤ 4 then (if t then (s a + s b, 0) else (0, s a + s b))
            else (if t then (4, s a + s b - 4) else (s a + s b - 4, 4)) : ℕ × ℕ).2 : ℝ) / 4) := by
    unfold newPair real
    simp only [hc]
    split_ifs with h1 <;> simp only [Nat.cast_add, Nat.cast_zero, zero_div, add_div, Nat.cast_ofNat]
    all_goals
      rw [Nat.cast_sub (by omega)]
      push_cast
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  funext i
  unfold coinNext cNext real
  rw [show newPair ((s a : ℝ) / 4) ((s b : ℝ) / 4) t = _ from key]
  simp only [Function.update_apply]
  split_ifs <;> rfl

lemma cProb_real {u v : ℕ} (hu : u < 4) (hv : v < 4) (t : Bool) :
    coinProb ((u : ℝ) / 4) ((v : ℝ) / 4) t = (cProb u v t : ℝ) := by
  have hc : ((u : ℝ) / 4 + (v : ℝ) / 4 ≤ 1) ↔ u + v ≤ 4 := by
    rw [← add_div, div_le_one four_pos]; norm_cast
  unfold coinProb cProb
  simp only [hc]
  split_ifs with h1
  · push_cast
    rw [← add_div, div_div_div_cancel_right₀ four_ne_zero]
  · push_cast
    rw [← add_div, div_div_div_cancel_right₀ four_ne_zero]
  · have h8 : (8 : ℝ) - ((u : ℝ) + v) ≠ 0 := by
      have : (u : ℝ) + v < 8 := by exact_mod_cast (by omega : u + v < 8)
      linarith
    have h2 : (2 : ℝ) - ((u : ℝ) / 4 + (v : ℝ) / 4) ≠ 0 := fun h => h8 (by linarith)
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub (by omega : v ≤ 4),
      Nat.cast_sub (by omega : u + v ≤ 8)]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [div_eq_div_iff h2 h8]
    ring
  · have h8 : (8 : ℝ) - ((u : ℝ) + v) ≠ 0 := by
      have : (u : ℝ) + v < 8 := by exact_mod_cast (by omega : u + v < 8)
      linarith
    have h2 : (2 : ℝ) - ((u : ℝ) / 4 + (v : ℝ) / 4) ≠ 0 := fun h => h8 (by linarith)
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub (by omega : u ≤ 4),
      Nat.cast_sub (by omega : u + v ≤ 8)]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [div_eq_div_iff h2 h8]
    ring

lemma cVar_real {u v : ℕ} (hu : u < 4) (hv : v < 4) :
    pairVar ((u : ℝ) / 4) ((v : ℝ) / 4) = (cVar u v : ℝ) := by
  have hc : ((u : ℝ) / 4 + (v : ℝ) / 4 ≤ 1) ↔ u + v ≤ 4 := by
    rw [← add_div, div_le_one four_pos]; norm_cast
  unfold pairVar cVar
  simp only [hc]
  split_ifs with h1
  · push_cast; ring
  · rw [Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Nat.cast_sub hu.le, Nat.cast_sub hv.le]
    push_cast; ring

/-- A checked table gives the variance of the local pivotal method on the seven points. -/
lemma var_of_table (test : Bool) (z : Fin 7 → ℚ) (T : Table) (hT : T.all (check test z T) = true)
    (v : ℚ) (hv : T.find (code quarters) = some v) (hπ : Adm planarPi) :
    Var (lpm test (fun i j => dist (point i) (point j))) planarPi (fun i => (z i : ℝ)) = v := by
  have hq : IsPivotal (lpm test (fun i j => dist (point i) (point j))) :=
    lpm_isPivotal _ _ fun _ a b => dist_comm _ _
  set F : (Fin 7 → ℝ) → ℝ := fun p =>
    (((T.find (code fun i => ⌊4 * p i⌋₊)).getD 0 : ℚ) : ℝ) with hF
  set S : (Fin 7 → ℝ) → Prop := fun p => ∃ s : Fin 7 → ℕ, p = real s ∧ (∀ i, s i ≤ 4) ∧ Adm p ∧
    ∃ w, T.find (code s) = some w with hS
  have Freal : ∀ s, F (real s) = (((T.find (code s)).getD 0 : ℚ) : ℝ) := by
    intro s
    have : (fun i => ⌊4 * real s i⌋₊) = s := by
      funext i
      rw [real, mul_div_cancel₀ _ (four_ne_zero' ℝ), Nat.floor_natCast]
    simp only [hF, this]
  have hstart : real quarters = planarPi := rfl
  have hle : ∀ i, quarters i ≤ 4 := by decide
  have mem : S planarPi := ⟨quarters, hstart.symm, hle, hπ, v, hv⟩
  have entry : ∀ s, (∀ i, s i ≤ 4) → ∀ w, T.find (code s) = some w →
      check test z T (code s) w = true := fun s _ w hw => Table.all_find hT hw
  have main := value_unique (w := lpmLaw test (fun i j => dist (point i) (point j))) hq
    (fun i => (z i : ℝ)) S F (fun p ⟨_, _, _, h, _⟩ => h) ?_ ?_
    (Fintype.card (Fin 7)) [] planarPi mem (card_undecided_le _)
  · rw [Var_eq_spread hq hπ]
    refine main.trans ?_
    rw [← hstart, Freal, hv]; rfl
  · rintro p ⟨s, rfl, hs, hA, w, hw⟩ h2
    have h := entry s hs w hw
    have hlen : (cU s).length < 2 := by
      rwa [undecided_real, List.toFinset_card_of_nodup (cU_nodup s)] at h2
    simp only [check, decode_code s hs, ite_eq_left hlen, beq_iff_eq] at h
    rw [Freal, hw, h]; simp
  · rintro p ⟨s, rfl, hs, hA, w, hw⟩ h2
    have h := entry s hs w hw
    have hlen : ¬(cU s).length < 2 := by
      rw [undecided_real, List.toFinset_card_of_nodup (cU_nodup s)] at h2; omega
    simp only [check, decode_code s hs, ite_eq_right hlen, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨⟨hsucc, hok⟩, hval⟩ := h
    have pair : ∀ a ∈ cOk test s, Valid (real s) a (cNN s a) ∧ s a < 4 ∧ s (cNN s a) < 4 := by
      intro a ha
      have haU : a ∈ cU s := (List.mem_filter.1 ha).1
      obtain ⟨-, hbU, hne⟩ := nearest_real h2 haU
      have lt : ∀ x ∈ cU s, s x < 4 := fun x hx => by
        have := (List.mem_filter.1 hx).2
        simp only [decide_eq_true_eq] at this
        exact this.2
      exact ⟨⟨by simpa [undecided_real] using haU, by simpa [undecided_real] using hbU, hne.symm⟩,
        lt a haU, lt _ hbU⟩
    have succ : ∀ a ∈ cOk test s, ∀ t, S (coinNext (real s) a (cNN s a) t) := by
      intro a ha t
      have hv := (pair a ha).1
      have hA' := (next_spec hA hv t).1
      have hreal := cNext_real hs a (cNN s a) t
      refine ⟨_, hreal, fun i => ?_, hA', ?_⟩
      · have := (hA'.mem i).2
        rw [hreal, real, div_le_one four_pos] at this
        exact_mod_cast this
      · have := hsucc a ha
        cases t
        · exact Option.isSome_iff_exists.1 this.2
        · exact Option.isSome_iff_exists.1 this.1
    refine ⟨fun a b hab t => ?_, ?_⟩
    · have h' : proposal test (fun i j => dist (point i) (point j)) (undecided (real s))
          (a, b) ≠ 0 := fun h0 => hab (by simp [lpmLaw, h0])
      rw [proposal_real test h2] at h'
      split_ifs at h' with hc
      · rw [hc.2]; exact succ a (List.mem_toFinset.1 hc.1) t
      · exact absurd rfl h'
    · rw [avg_lpmLaw_real test h2 hok, Freal, hw, Option.getD_some, hval, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_list_sum, List.map_map]
      congr 2
      refine List.map_congr_left fun a ha => ?_
      obtain ⟨hv, hsa, hsb⟩ := pair a ha
      simp only [Function.comp_apply, coinStep, Fintype.sum_bool, cNext_real hs, Freal,
        Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]
      rw [show real s a = (s a : ℝ) / 4 from rfl,
        show real s (cNN s a) = (s (cNN s a) : ℝ) / 4 from rfl,
        cVar_real hsa hsb, cProb_real hsa hsb, cProb_real hsa hsb, add_assoc]

lemma planar_adm : Adm planarPi ∧ ∑ i, planarPi i = (3 : ℕ) := by
  have h : ∑ i, planarPi i = (3 : ℕ) := by
    simp [planarPi, quarters, Fin.sum_univ_seven]; norm_num
  refine ⟨⟨fun i => ?_, 3, h⟩, h⟩
  have : quarters i ≤ 4 := by revert i; decide
  refine ⟨by unfold planarPi; positivity, ?_⟩
  rw [planarPi, div_le_one four_pos]; exact_mod_cast this

lemma planarPi_bounds (i : Fin 7) : 0 < planarPi i ∧ planarPi i ≤ 1 := by
  refine ⟨?_, (planar_adm.1.mem i).2⟩
  have : 0 < quarters i := by revert i; decide
  unfold planarPi; positivity

lemma z1_eq : (fun i => planarY1 i / planarPi i) = fun i => (z1 i : ℝ) := by
  funext i
  fin_cases i <;> simp [planarY1, planarPi, quarters, z1] <;> norm_num

lemma z2_eq : (fun i => planarY2 i / planarPi i) = fun i => (z2 i : ℝ) := by
  funext i
  fin_cases i <;> simp [planarY2, planarPi, quarters, z2] <;> norm_num

lemma Vwr_planar1 : Vwr planarPi planarY1 = 1 := by
  simp [Vwr, planarY1, planarPi, quarters, Fin.sum_univ_seven]; norm_num

lemma Vwr_planar2 : Vwr planarPi planarY2 = 1 := by
  simp [Vwr, planarY2, planarPi, quarters, Fin.sum_univ_seven]; norm_num

lemma var_planar1 : Var (lpm true (fun i j => dist (point i) (point j))) planarPi
    (fun i => planarY1 i / planarPi i) = 5 / 4 := by
  rw [z1_eq, var_of_table true z1 table1 check1 _ start1 planar_adm.1]; norm_num

lemma var_planar2 : Var (lpm false (fun i j => dist (point i) (point j))) planarPi
    (fun i => planarY2 i / planarPi i) = 25195 / 24192 := by
  rw [z2_eq, var_of_table false z2 table2 check2 _ start2 planar_adm.1]; norm_num

/-- **Planar example for LPM1**: `V = 5/4`, `V_WR = 1`, `E v_HH = 7/8`. -/
theorem planar_lpm1 :
    let q := lpm true (fun i j => dist (point i) (point j))
    ∑ i, planarPi i = 3 ∧ Var q planarPi (fun i => planarY1 i / planarPi i) = 5 / 4 ∧
      Vwr planarPi planarY1 = 1 ∧
      Ex q planarPi (vHH 3 (fun i => planarY1 i / planarPi i)) = 7 / 8 := by
  intro q
  have hq : IsPivotal q := lpm_isPivotal _ _ fun _ a b => dist_comm _ _
  refine ⟨by simpa using planar_adm.2, var_planar1, Vwr_planar1, ?_⟩
  have h := Ex_vHH hq (π := planarPi) (y := planarY1) (n := 3)
    (fun i => ⟨(planarPi_bounds i).1.le, (planarPi_bounds i).2⟩)
    (fun i h => absurd h (planarPi_bounds i).1.ne') planar_adm.2 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  rw [h, var_planar1, Vwr_planar1]; norm_num

/-- **Planar example for LPM2**: `V = 25195/24192 > V_WR = 1`. -/
theorem planar_lpm2 :
    Var (lpm false (fun i j => dist (point i) (point j))) planarPi
        (fun i => planarY2 i / planarPi i) = 25195 / 24192 ∧
      Vwr planarPi planarY2 = 1 :=
  ⟨var_planar2, Vwr_planar2⟩

/-! #### Widely separated copies -/

/-- `m` copies of the seven points, shifted by multiples of `1000` in the first coordinate. -/
noncomputable def copyPoint (m : ℕ) (u : Fin m × Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  point u.2 + ((u.1 : ℕ) : ℝ) • !₂[(1000 : ℝ), 0]

lemma copy_within (m : ℕ) (c : Fin m) (i j : Fin 7) :
    dist (copyPoint m (c, i)) (copyPoint m (c, j)) = dist (point i) (point j) :=
  dist_add_right _ _ _

lemma copy_far (m : ℕ) (c e : Fin m) (i j k : Fin 7) (h : c ≠ e) :
    dist (point i) (point k) < dist (copyPoint m (c, i)) (copyPoint m (e, j)) := by
  have hb : ∀ i k : Fin 7, sqd i k < 10000 := by decide
  have hx : ∀ i j : Fin 7, -100 ≤ px i - px j ∧ px i - px j ≤ 100 := by decide
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  have h1 : dist (point i) (point k) ^ 2 < 10000 := by
    rw [sqd_dist]; exact_mod_cast hb i k
  have h2 : dist (copyPoint m (c, i)) (copyPoint m (e, j)) ^ 2
      = ((px i : ℝ) - px j + 1000 * (((c : ℕ) : ℝ) - ((e : ℕ) : ℝ))) ^ 2
        + ((py i : ℝ) - py j) ^ 2 := by
    simp [copyPoint, point, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  have h3 : (900 : ℝ) ^ 2 ≤ ((px i : ℝ) - px j + 1000 * (((c : ℕ) : ℝ) - ((e : ℕ) : ℝ))) ^ 2 := by
    have l : (-100 : ℝ) ≤ (px i : ℝ) - px j := by exact_mod_cast (hx i j).1
    have u : (px i : ℝ) - px j ≤ 100 := by exact_mod_cast (hx i j).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
    · have : ((c : ℕ) : ℝ) + 1 ≤ ((e : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : ((e : ℕ) : ℝ) + 1 ≤ ((c : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
  nlinarith [sq_nonneg ((py i : ℝ) - py j)]

lemma var_copies (test : Bool) (m : ℕ) (y : Fin 7 → ℝ) :
    Var (lpm test (fun u v => dist (copyPoint m u) (copyPoint m v)))
        (fun u => planarPi u.2) (fun u => y u.2 / planarPi u.2)
      = m * Var (lpm test (fun i j => dist (point i) (point j))) planarPi
          (fun i => y i / planarPi i) := by
  rw [var_clusters (d₁ := fun i j => dist (point i) (point j)) test
    (fun c i j => copy_within m c i j) (fun c e i j k h => copy_far m c e i j k h)
    (fun _ _ => dist_comm _ _) (fun _ _ => dist_comm _ _) (fun u => planarPi u.2)
    (fun u => y u.2 / planarPi u.2) (fun _ => planar_adm.1)]
  change ∑ _c : Fin m, Var (lpm test (fun i j => dist (point i) (point j))) planarPi
    (fun i => y i / planarPi i) = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_copies (m : ℕ) (f : Fin 7 → ℝ) : ∑ u : Fin m × Fin 7, f u.2 = m * ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma Vwr_copies (m : ℕ) (hm : 1 ≤ m) (y : Fin 7 → ℝ) :
    Vwr (fun u : Fin m × Fin 7 => planarPi u.2) (fun u => y u.2) = m * Vwr planarPi y := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := hm
    positivity
  have e : (∑ u : Fin m × Fin 7, y u.2) / (∑ u : Fin m × Fin 7, planarPi u.2)
      = (∑ i, y i) / ∑ i, planarPi i := by
    rw [sum_copies, sum_copies, mul_div_mul_left _ _ hm0]
  unfold Vwr
  rw [e]
  exact sum_copies m fun i => planarPi i * (y i / planarPi i - (∑ i, y i) / ∑ i, planarPi i) ^ 2

/-- **Copies, LPM1**: `N = 7 m` units, `V = 5 m / 4`, `V_WR = m`, so `V / V_WR = 5/4` for every
`m`. The ratio `E v_HH / V` is not preserved: `E v_HH = m (3 m - 5/4) / (3 m - 1)`. -/
theorem copies_lpm1 (m : ℕ) (hm : 1 ≤ m) :
    let q := lpm true (fun u v => dist (copyPoint m u) (copyPoint m v))
    let π : Fin m × Fin 7 → ℝ := fun u => planarPi u.2
    let y : Fin m × Fin 7 → ℝ := fun u => planarY1 u.2
    Var q π (fun u => y u / π u) = 5 / 4 * m ∧ Vwr π y = m ∧
      Ex q π (vHH (3 * m : ℕ) (fun u => y u / π u)) = m * (3 * m - 5 / 4) / (3 * m - 1) := by
  intro q π y
  have hq : IsPivotal q := lpm_isPivotal _ _ fun _ a b => dist_comm _ _
  have hV : Var q π (fun u => y u / π u) = 5 / 4 * m := by
    rw [show Var q π (fun u => y u / π u) = _ from var_copies true m planarY1, var_planar1,
      mul_comm]
  have hW : Vwr π y = m := by
    rw [show Vwr π y = _ from Vwr_copies m hm planarY1, Vwr_planar1, mul_one]
  have hsum : ∑ u, π u = (3 * m : ℕ) := by
    rw [show ∑ u, π u = _ from sum_copies m planarPi, planar_adm.2]; push_cast; ring
  refine ⟨hV, hW, ?_⟩
  rw [Ex_vHH hq (π := π) (y := y) (n := 3 * m)
    (fun u => ⟨(planarPi_bounds _).1.le, (planarPi_bounds _).2⟩)
    (fun u h => absurd h (planarPi_bounds _).1.ne') hsum (by omega), hV, hW]
  push_cast
  ring

/-- **Copies, LPM2**: `V / V_WR = 25195/24192 > 1` for every number `m` of copies. -/
theorem copies_lpm2 (m : ℕ) (hm : 1 ≤ m) :
    let q := lpm false (fun u v => dist (copyPoint m u) (copyPoint m v))
    let π : Fin m × Fin 7 → ℝ := fun u => planarPi u.2
    let y : Fin m × Fin 7 → ℝ := fun u => planarY2 u.2
    Var q π (fun u => y u / π u) = 25195 / 24192 * m ∧ Vwr π y = m := by
  intro q π y
  constructor
  · rw [show Var q π (fun u => y u / π u) = _ from var_copies false m planarY2, var_planar2,
      mul_comm]
  · rw [show Vwr π y = _ from Vwr_copies m hm planarY2, Vwr_planar2, mul_one]

end Planar

end AppliedTheorems.LocalPivotalVariance
