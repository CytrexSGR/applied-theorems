import Mathlib

/-!
# Nesting of rational-inattention choices with state-specific prizes

## Setting

States and actions form the same finite set. Matching state `x` pays `w x > 0`, the prior `μ` has
full support, and at attention cost `lam > 0` the choice rule `Q(a|x)` maximises
`∑ x, μ x ∑ a, Q(a|x) w x [a = x] - lam * I(X;A)`, where `I` is mutual information in nats.
Put `G(w) = ∑ x, (1 - w_min / w x)`.

## What is proved

* `existsUnique_optimal`: the maximiser over all stochastic kernels exists and is unique.
  `isOptimal_iff_eq_closedQ`, `optimal_marginal`, `optimal_logit` give its closed form.
* `nesting_tfae`: the following are equivalent for a fixed `w`:
  (1) for every full-support prior and all `0 < lam < lam'`, the choice at `lam'` is a garbling of
  the choice at `lam` (`GarblingNested`);
  (2) for every full-support prior and all `0 < lam < lam'`, the support of the action marginal at
  `lam'` is contained in the one at `lam` (`SupportNested`);
  (3) `G(w) ≤ 2` (`weightGap_le_two_iff`: equivalently `n - 2 ≤ ∑ x, w_min / w x`).
* The function `F` (`critF`) is strictly decreasing, tends to `∞` at `0` and to `1 - G/2` at `∞`
  (`strictAntiOn_critF`, `tendsto_critF_zero`, `tendsto_critF_atTop`). The threshold
  `lamStar = sup {lam | F lam ≥ 0}` is positive, is infinite iff `G ≤ 2`, and is the zero of `F`
  otherwise (`lamStar_pos`, `lamStar_eq_top_iff`, `exists_threshold`).
* `garblingOn_iff_le_lamStar`: on a nondegenerate interval of costs, garbling holds for every
  prior iff the interval lies in `(0, lamStar]`.
* Both properties hold for equal weights, for at most three states, and whenever at most two
  states are strictly heavier than the lightest. For every `n ≥ 4` some weights violate both
  (`failure_of_four_le`).
* `explicit_failure`: weights `(1/20, 1/2, 1/2, 1/2)`, an explicit prior and costs `1`, `21/20`
  at which there is no garbling.

## What is not proved

The information-theoretic reading (successive refinability of every memoryless source under the
distortion `w x * [xhat ≠ x]` iff `G(w) ≤ 2`) is not formalised: it needs rate-distortion theory
and the Markov-chain criterion of Equitz and Cover, neither of which is developed here.
No claim is made about other cost functions or other payoff matrices.

## Proof idea

1. *Optimum.* Let `s x = 1 / (exp (w x / lam) - 1)`, let `c` be the root of
   `c + ∑ x, min (μ x) (c * s x) = 1` and `z x = min (μ x) (c * s x)` the floors. Gibbs'
   inequality gives, for every kernel, the bound `lam * ∑ x, μ x * log (μ x / z x)`. It is
   attained exactly by `Q(a|x) = P a * (z x + c [a = x]) / μ x` with `P = (μ - z) / c`.
2. *Garbling.* Posteriors are `z + c δ_a`, so rising floors give an explicit garbling kernel, and a
   garbling forces `z x` to rise whenever some action `b ≠ x` is still taken.
3. *Floors.* `c = max_B μ(B) / (1 + ∑ b ∈ B, s b)`, hence floors rise if every ratio
   `s a / (1 + ∑ b ∈ B, s b)` rises with `lam`. Its derivative is at least a positive multiple of
   `F lam`.
4. *Sign of `F`.* With `h y = y / (1 - exp (-y))`, `h` is convex, `h > 1` and
   `y s(y) h'(y) ≤ 1/2`, so `F ≥ h(w_min / lam) - G/2`. The two exponential-polynomial
   inequalities needed are proved by repeated differentiation.
5. *Necessity.* If `F lam < 0`, a prior that makes every floor equal `c * s x` has a floor at a
   lightest state that falls just above `lam`.

## Sources

* W. Equitz and T. Cover, *Successive refinement of information*, IEEE Trans. Inform. Theory 37
  (1991): the equal-weight (Hamming) case and the link between refinability and Markov chains.
* F. Matějka and A. McKay, *Rational inattention to discrete choices: a new foundation for the
  multinomial logit model*, American Economic Review 105 (2015): the logit form of the optimum.
* A. Caplin, M. Dean and J. Leahy, *Rational inattention, optimal consideration sets and
  stochastic choice*, Review of Economic Studies 86 (2019): consideration sets and water-filling.
-/

namespace AppliedTheorems.AttentionNesting

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-! ### Definitions -/

/-- A prior with full support. -/
def IsPrior (μ : ι → ℝ) : Prop := (∀ x, 0 < μ x) ∧ ∑ x, μ x = 1

/-- A stochastic kernel; `Q x a` is the probability of action `a` in state `x`. -/
def IsKernel (Q : ι → ι → ℝ) : Prop := (∀ x a, 0 ≤ Q x a) ∧ ∀ x, ∑ a, Q x a = 1

/-- The action marginal. -/
def marginal (μ : ι → ℝ) (Q : ι → ι → ℝ) (a : ι) : ℝ := ∑ x, μ x * Q x a

/-- Mutual information between state and action, in nats. -/
noncomputable def mutualInfo (μ : ι → ℝ) (Q : ι → ι → ℝ) : ℝ :=
  ∑ x, ∑ a, μ x * Q x a * log (Q x a / marginal μ Q a)

/-- Expected prize for matching the state minus `lam` times the mutual information. -/
noncomputable def objective (w μ : ι → ℝ) (lam : ℝ) (Q : ι → ι → ℝ) : ℝ :=
  (∑ x, ∑ a, μ x * Q x a * (if a = x then w x else 0)) - lam * mutualInfo μ Q

/-- `Q` is a maximiser of the objective among all stochastic kernels. -/
def IsOptimal (w μ : ι → ℝ) (lam : ℝ) (Q : ι → ι → ℝ) : Prop :=
  IsKernel Q ∧ ∀ R, IsKernel R → objective w μ lam R ≤ objective w μ lam Q

/-- `Q'` is a garbling of `Q`, that is `Q' = Q K` for a stochastic kernel `K`. -/
def Garbles (Q Q' : ι → ι → ℝ) : Prop :=
  ∃ K : ι → ι → ℝ, IsKernel K ∧ ∀ x b, Q' x b = ∑ a, Q x a * K a b

/-- For all priors and all costs `lam < lam'` in `I`, the choice at `lam'` is a garbling of the
choice at `lam`. -/
def GarblingOn (w : ι → ℝ) (I : Set ℝ) : Prop :=
  ∀ μ, IsPrior μ → ∀ lam ∈ I, ∀ lam' ∈ I, lam < lam' →
    ∀ Q Q', IsOptimal w μ lam Q → IsOptimal w μ lam' Q' → Garbles Q Q'

/-- Property (1): garbling for all priors and all positive costs. -/
def GarblingNested (w : ι → ℝ) : Prop := GarblingOn w (Set.Ioi 0)

/-- Property (2): consideration sets (supports of the action marginal) only shrink as the cost
of attention rises. -/
def SupportNested (w : ι → ℝ) : Prop :=
  ∀ μ, IsPrior μ → ∀ lam lam', 0 < lam → lam < lam' →
    ∀ Q Q', IsOptimal w μ lam Q → IsOptimal w μ lam' Q' →
      ∀ a, 0 < marginal μ Q' a → 0 < marginal μ Q a

/-- The smallest weight. -/
def minWeight [Nonempty ι] (w : ι → ℝ) : ℝ := univ.inf' univ_nonempty w

/-- `G(w)`. Property (3) is `weightGap w ≤ 2`. -/
noncomputable def weightGap [Nonempty ι] (w : ι → ℝ) : ℝ := ∑ x, (1 - minWeight w / w x)

noncomputable def sfun (y : ℝ) : ℝ := 1 / (exp y - 1)

noncomputable def hfun (y : ℝ) : ℝ := y / (1 - exp (-y))

/-- The function `F(lam)` whose sign decides nesting. -/
noncomputable def critF [Nonempty ι] (w : ι → ℝ) (lam : ℝ) : ℝ :=
  hfun (minWeight w / lam)
    - ∑ b, sfun (w b / lam) * (hfun (w b / lam) - hfun (minWeight w / lam))

/-- The threshold cost `sup {lam > 0 | F(lam) ≥ 0}`, possibly infinite. -/
noncomputable def lamStar [Nonempty ι] (w : ι → ℝ) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) '' {l | 0 < l ∧ 0 ≤ critF w l})

/-! ### Scalar inequalities -/

lemma exp_sub_one_pos {y : ℝ} (hy : 0 < y) : 0 < exp y - 1 := by
  have := Real.one_lt_exp_iff.2 hy; linarith

lemma sfun_pos {y : ℝ} (hy : 0 < y) : 0 < sfun y := one_div_pos.2 (exp_sub_one_pos hy)

lemma one_sub_exp_neg_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - exp (-y) := by
  have : exp (-y) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  linarith

lemma hfun_eq_add {y : ℝ} (hy : 0 < y) : hfun y = y + y * sfun y := by
  have h1 := (exp_sub_one_pos hy).ne'
  have h2 := (exp_pos y).ne'
  unfold hfun sfun
  rw [exp_neg]
  field_simp
  ring

lemma le_hfun {y : ℝ} (hy : 0 < y) : y ≤ hfun y := by
  rw [hfun_eq_add hy]
  have := mul_pos hy (sfun_pos hy)
  linarith

lemma one_lt_hfun {y : ℝ} (hy : 0 < y) : 1 < hfun y := by
  unfold hfun
  rw [one_lt_div (one_sub_exp_neg_pos hy)]
  have := add_one_lt_exp (x := -y) (by linarith)
  linarith

lemma hfun_le {y : ℝ} (hy : 0 < y) : hfun y ≤ 1 + y := by
  rw [hfun_eq_add hy]
  have : y * sfun y ≤ 1 := by
    unfold sfun
    rw [mul_one_div, div_le_one (exp_sub_one_pos hy)]
    have := add_one_le_exp y
    linarith
  linarith

noncomputable def hfun' (y : ℝ) : ℝ := exp y * (exp y - 1 - y) / (exp y - 1) ^ 2

noncomputable def hfun'' (y : ℝ) : ℝ :=
  exp y * (y * (exp y + 1) - 2 * (exp y - 1)) / (exp y - 1) ^ 3

lemma hasDerivAt_hfun {y : ℝ} (hy : 0 < y) : HasDerivAt hfun (hfun' y) y := by
  have h0 := (one_sub_exp_neg_pos hy).ne'
  have h1 := (exp_sub_one_pos hy).ne'
  have h2 := (exp_pos y).ne'
  have hd := (hasDerivAt_id y).div (((hasDerivAt_neg y).exp).const_sub 1) h0
  refine hd.congr_deriv ?_
  unfold hfun'
  simp only [id]
  rw [exp_neg]
  field_simp

lemma hasDerivAt_hfun' {y : ℝ} (hy : 0 < y) : HasDerivAt hfun' (hfun'' y) y := by
  have h1 := (exp_sub_one_pos hy).ne'
  have he := Real.hasDerivAt_exp y
  have hn := he.mul ((he.sub_const 1).sub (hasDerivAt_id y))
  have hd := (he.sub_const 1).pow 2
  have := hn.div hd (pow_ne_zero 2 h1)
  refine this.congr_deriv ?_
  unfold hfun''
  simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- A function that starts nonnegative and has a nonnegative derivative stays nonnegative. -/
lemma nonneg_of_deriv (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (h' : ∀ t, 0 ≤ t → 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => h' t ?_)
    rw [interior_Ici] at ht
    exact le_of_lt ht
  exact h0.trans (hm Set.self_mem_Ici hy hy)

lemma convex_numerator_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y * (exp y + 1) - 2 * (exp y - 1) := by
  have d1 : ∀ t : ℝ, HasDerivAt (fun t => t * exp t - exp t + 1) (t * exp t) t := by
    intro t
    have he := Real.hasDerivAt_exp t
    exact ((((hasDerivAt_id t).mul he).sub he).add_const 1).congr_deriv (by simp only [id]; ring)
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * exp t - exp t + 1 := fun t ht =>
    nonneg_of_deriv _ _ d1 (by simp) (fun u hu => mul_nonneg hu (exp_pos u).le) ht
  refine nonneg_of_deriv (fun t => t * (exp t + 1) - 2 * (exp t - 1)) _ (fun t => ?_)
    (by simp) h1 hy
  have he := Real.hasDerivAt_exp t
  exact (((hasDerivAt_id t).mul (he.add_const 1)).sub ((he.sub_const 1).const_mul 2)).congr_deriv
    (by simp only [id]; ring)

/-- The inequality behind `y s(y) h'(y) ≤ 1/2`. -/
lemma half_numerator_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ exp y * exp y - (3 + 2 * y) * exp y + 3 + 2 * y + 2 * y ^ 2 - exp (-y) := by
  have he : ∀ t : ℝ, HasDerivAt exp (exp t) t := Real.hasDerivAt_exp
  have hn : ∀ t : ℝ, HasDerivAt (fun u => exp (-u)) (-exp (-t)) t := fun t =>
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have hl : ∀ (a t : ℝ),
      HasDerivAt (fun u => (a + 2 * u) * exp u) ((a + 2 + 2 * t) * exp t) t :=
    fun a t => ((((hasDerivAt_id t).const_mul 2).const_add a).mul (he t)).congr_deriv
      (by simp only [id]; ring)
  have hq : ∀ (k t : ℝ),
      HasDerivAt (fun u => k * (exp u * exp u)) (2 * k * (exp t * exp t)) t :=
    fun k t => (((he t).mul (he t)).const_mul k).congr_deriv (by ring)
  have k4 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 16 * (exp t * exp t) - (11 + 2 * t) * exp t - exp (-t) := by
    intro t ht
    refine nonneg_of_deriv (fun u => 16 * (exp u * exp u) - (11 + 2 * u) * exp u - exp (-u))
      (fun u => 32 * (exp u * exp u) - (13 + 2 * u) * exp u + exp (-u))
      (fun u => (((hq 16 u).sub (hl 11 u)).sub (hn u)).congr_deriv (by ring))
      (by norm_num) (fun u hu => ?_) ht
    have h1 := add_one_le_exp u
    have h2 : 0 ≤ (32 * exp u - 13 - 2 * u) * exp u :=
      mul_nonneg (by linarith) (exp_pos u).le
    have h3 := exp_pos (-u)
    nlinarith
  have k3 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 8 * (exp t * exp t) - (9 + 2 * t) * exp t + exp (-t) := by
    intro t ht
    exact nonneg_of_deriv (fun u => 8 * (exp u * exp u) - (9 + 2 * u) * exp u + exp (-u)) _
      (fun u => (((hq 8 u).sub (hl 9 u)).add (hn u)).congr_deriv (by ring))
      (by norm_num) k4 ht
  have k2 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 4 * (exp t * exp t) - (7 + 2 * t) * exp t + 4 - exp (-t) := by
    intro t ht
    exact nonneg_of_deriv (fun u => 4 * (exp u * exp u) - (7 + 2 * u) * exp u + 4 - exp (-u)) _
      (fun u => ((((hq 4 u).sub (hl 7 u)).add_const 4).sub (hn u)).congr_deriv (by ring))
      (by norm_num) k3 ht
  have k1 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 2 * (exp t * exp t) - (5 + 2 * t) * exp t + 2 + 4 * t + exp (-t) := by
    intro t ht
    exact nonneg_of_deriv
      (fun u => 2 * (exp u * exp u) - (5 + 2 * u) * exp u + 2 + 4 * u + exp (-u)) _
      (fun u => (((((hq 2 u).sub (hl 5 u)).add_const 2).add
        ((hasDerivAt_id u).const_mul 4)).add (hn u)).congr_deriv (by ring))
      (by norm_num) k2 ht
  have k0 := nonneg_of_deriv
    (fun u => 1 * (exp u * exp u) - (3 + 2 * u) * exp u + 3 + 2 * u + 2 * u ^ 2 - exp (-u)) _
    (fun u => ((((((hq 1 u).sub (hl 3 u)).add_const 3).add
      ((hasDerivAt_id u).const_mul 2)).add ((hasDerivAt_pow 2 u).const_mul 2)).sub
      (hn u)).congr_deriv (by push_cast; ring))
    (by norm_num) k1 hy
  simpa using k0

/-- The inequality behind `y h''(y) ≤ h'(y) (h(y) - 1)`. -/
lemma mono_numerator_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (y - 1) * exp y + 2 + 2 * y - 2 * y ^ 2 - (1 + 3 * y + y ^ 2) * exp (-y) := by
  have he : ∀ t : ℝ, HasDerivAt exp (exp t) t := Real.hasDerivAt_exp
  have hn : ∀ t : ℝ, HasDerivAt (fun u => exp (-u)) (-exp (-t)) t := fun t =>
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have hl : ∀ (a t : ℝ), HasDerivAt (fun u => (u + a) * exp u) ((t + (a + 1)) * exp t) t :=
    fun a t => (((hasDerivAt_id t).add_const a).mul (he t)).congr_deriv (by simp only [id]; ring)
  have hp : ∀ (a b d t : ℝ), HasDerivAt (fun u => (a * u ^ 2 + b * u + d) * exp (-u))
      ((-a * t ^ 2 + (2 * a - b) * t + (b - d)) * exp (-t)) t := fun a b d t =>
    (((((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul b)).add_const d).mul
      (hn t)).congr_deriv (by simp only [id, Pi.add_apply]; push_cast; ring)
  have k4 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t + 3) * exp t + ((-1) * t ^ 2 + 5 * t + (-1)) * exp (-t) := by
    intro t ht
    refine nonneg_of_deriv
      (fun u => (u + 3) * exp u + ((-1) * u ^ 2 + 5 * u + (-1)) * exp (-u))
      (fun u => (u + 4) * exp u + (1 * u ^ 2 + (-7) * u + 6) * exp (-u))
      (fun u => ((hl 3 u).add (hp (-1) 5 (-1) u)).congr_deriv (by ring))
      (by norm_num) (fun u hu => ?_) ht
    have h1 := add_one_le_exp u
    have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
    have h3 : 1 + 2 * u ≤ exp u * exp u := by nlinarith
    have h4 : 0 ≤ (u + 4) * (exp u * exp u) + (1 * u ^ 2 + (-7) * u + 6) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ u + 4), sq_nonneg u]
    have h5 : (u + 4) * exp u + (1 * u ^ 2 + (-7) * u + 6) * exp (-u)
        = exp (-u) * ((u + 4) * (exp u * exp u) + (1 * u ^ 2 + (-7) * u + 6)) := by
      linear_combination (-(u + 4) * exp u) * h2
    rw [h5]
    exact mul_nonneg (exp_pos _).le h4
  have k3 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t + 2) * exp t + (1 * t ^ 2 + (-3) * t + (-2)) * exp (-t) := by
    intro t ht
    exact nonneg_of_deriv (fun u => (u + 2) * exp u + (1 * u ^ 2 + (-3) * u + (-2)) * exp (-u)) _
      (fun u => ((hl 2 u).add (hp 1 (-3) (-2) u)).congr_deriv (by ring))
      (by norm_num) k4 ht
  have k2 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t + 1) * exp t - 4 + ((-1) * t ^ 2 + 1 * t + 3) * exp (-t) := by
    intro t ht
    exact nonneg_of_deriv
      (fun u => (u + 1) * exp u - 4 + ((-1) * u ^ 2 + 1 * u + 3) * exp (-u)) _
      (fun u => (((hl 1 u).sub_const 4).add (hp (-1) 1 3 u)).congr_deriv (by ring))
      (by norm_num) k3 ht
  have k1 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t + 0) * exp t + 2 - 4 * t + (1 * t ^ 2 + 1 * t + (-2)) * exp (-t) := by
    intro t ht
    exact nonneg_of_deriv
      (fun u => (u + 0) * exp u + 2 - 4 * u + (1 * u ^ 2 + 1 * u + (-2)) * exp (-u)) _
      (fun u => ((((hl 0 u).add_const 2).sub ((hasDerivAt_id u).const_mul 4)).add
        (hp 1 1 (-2) u)).congr_deriv (by ring))
      (by norm_num) k2 ht
  have k0 := nonneg_of_deriv
    (fun u => (u + (-1)) * exp u + 2 + 2 * u - 2 * u ^ 2
      + ((-1) * u ^ 2 + (-3) * u + (-1)) * exp (-u))
    _
    (fun u => (((((hl (-1) u).add_const 2).add ((hasDerivAt_id u).const_mul 2)).sub
      ((hasDerivAt_pow 2 u).const_mul 2)).add (hp (-1) (-3) (-1) u)).congr_deriv
      (by push_cast; ring))
    (by norm_num) k1 hy
  refine k0.trans_eq ?_
  ring

lemma hfun''_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ hfun'' y :=
  div_nonneg (mul_nonneg (exp_pos y).le (convex_numerator_nonneg hy.le))
    (pow_nonneg (exp_sub_one_pos hy).le 3)

lemma exp_sub_one_le_mul_exp (y : ℝ) : exp y - 1 ≤ y * exp y := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
  have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  nlinarith

lemma exp_neg_half_le_hfun' {y : ℝ} (hy : 0 < y) : exp (-y) / 2 ≤ hfun' y := by
  have h1 := exp_sub_one_pos hy
  have h2 : y ^ 2 / 2 ≤ exp y - 1 - y := by
    have := quadratic_le_exp_of_nonneg hy.le; linarith
  have h3 : (exp y - 1) ^ 2 ≤ (y * exp y) ^ 2 :=
    pow_le_pow_left₀ h1.le (exp_sub_one_le_mul_exp y) 2
  unfold hfun'
  rw [exp_neg, le_div_iff₀ (pow_pos h1 2)]
  have h4 := exp_pos y
  calc (exp y)⁻¹ / 2 * (exp y - 1) ^ 2 ≤ (exp y)⁻¹ / 2 * (y * exp y) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = exp y * (y ^ 2 / 2) := by field_simp
    _ ≤ exp y * (exp y - 1 - y) := mul_le_mul_of_nonneg_left h2 h4.le

lemma hfun'_pos {y : ℝ} (hy : 0 < y) : 0 < hfun' y :=
  lt_of_lt_of_le (div_pos (exp_pos _) two_pos) (exp_neg_half_le_hfun' hy)

lemma strictMonoOn_hfun : StrictMonoOn hfun (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := hfun') (convex_Ioi 0)
    (fun t ht => (hasDerivAt_hfun ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ioi] at ht ⊢; exact (hasDerivAt_hfun ht).hasDerivWithinAt
  · rw [interior_Ioi] at ht; exact hfun'_pos ht

lemma monotoneOn_hfun' : MonotoneOn hfun' (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := hfun'') (convex_Ioi 0)
    (fun t ht => (hasDerivAt_hfun' ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ioi] at ht ⊢; exact (hasDerivAt_hfun' ht).hasDerivWithinAt
  · rw [interior_Ioi] at ht; exact hfun''_nonneg ht

/-- Convexity of `h`: the chord lies between the slopes at the end points. -/
lemma hfun_chord {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    hfun' x * (y - x) ≤ hfun y - hfun x ∧ hfun y - hfun x ≤ hfun' y * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope hfun hfun' hlt
    (fun t ht => (hasDerivAt_hfun (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_hfun (hx.trans ht.1))
  have hc0 : 0 < c := hx.trans hc.1
  have hyx : 0 < y - x := sub_pos.2 hlt
  have h : hfun y - hfun x = hfun' c * (y - x) := by
    rw [hceq, div_mul_cancel₀ _ hyx.ne']
  rw [h]
  exact ⟨mul_le_mul_of_nonneg_right (monotoneOn_hfun' hx hc0 hc.1.le) hyx.le,
    mul_le_mul_of_nonneg_right (monotoneOn_hfun' hc0 (hx.trans hlt) hc.2.le) hyx.le⟩

lemma mul_sfun_mul_hfun'_le {y : ℝ} (hy : 0 < y) : y * sfun y * hfun' y ≤ 1 / 2 := by
  have h1 := exp_sub_one_pos hy
  have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  have h3 := mul_nonneg (exp_pos y).le (half_numerator_nonneg hy.le)
  have h4 : y * sfun y * hfun' y = y * exp y * (exp y - 1 - y) / (exp y - 1) ^ 3 := by
    unfold sfun hfun'
    field_simp
  rw [h4, div_le_iff₀ (pow_pos h1 3)]
  nlinarith

lemma summand_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    sfun y * (hfun y - hfun x) ≤ (1 - x / y) / 2 := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 := mul_le_mul_of_nonneg_left (hfun_chord hx hxy).2 (sfun_pos hy).le
  have h2 := mul_le_mul_of_nonneg_right (mul_sfun_mul_hfun'_le hy)
    (div_nonneg (sub_nonneg.2 hxy) hy.le)
  have h3 : y * sfun y * hfun' y * ((y - x) / y) = sfun y * (hfun' y * (y - x)) := by
    field_simp
  have h4 : (1 - x / y) / 2 = 1 / 2 * ((y - x) / y) := by field_simp
  rw [h4]
  linarith

lemma le_summand {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 - x / y) / 2 * exp (-(2 * y)) ≤ sfun y * (hfun y - hfun x) := by
  have hy : 0 < y := hx.trans_le hxy
  have hd : exp (-y) / 2 ≤ hfun' x := by
    refine le_trans ?_ (exp_neg_half_le_hfun' hx)
    gcongr
  have h1 : exp (-y) / 2 * (y - x) ≤ hfun y - hfun x :=
    le_trans (mul_le_mul_of_nonneg_right hd (sub_nonneg.2 hxy)) (hfun_chord hx hxy).1
  have h2 : exp (-y) / y ≤ sfun y := by
    unfold sfun
    rw [exp_neg, div_le_div_iff₀ hy (exp_sub_one_pos hy), one_mul,
      inv_mul_le_iff₀ (exp_pos y), mul_comm]
    exact exp_sub_one_le_mul_exp y
  have h3 := mul_le_mul h2 h1
    (mul_nonneg (div_nonneg (exp_pos _).le two_pos.le) (sub_nonneg.2 hxy)) (sfun_pos hy).le
  refine le_trans (le_of_eq ?_) h3
  have : exp (-(2 * y)) = exp (-y) * exp (-y) := by rw [← exp_add]; ring_nf
  rw [this]
  field_simp

/-- The bracket in the derivative of a summand of `F` is nonnegative. -/
lemma bracket_nonneg {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ hfun y * (hfun y - hfun x) - y * hfun' y + x * hfun' x := by
  have hd : ∀ t, x ≤ t → HasDerivAt
      (fun u => hfun u * (hfun u - hfun x) - u * hfun' u + x * hfun' x)
      (hfun' t * (hfun t - hfun x) + (hfun' t * (hfun t - 1) - t * hfun'' t)) t := by
    intro t ht
    have ht0 := hx.trans_le ht
    have a := hasDerivAt_hfun ht0
    exact (((a.mul (a.sub_const (hfun x))).sub
      ((hasDerivAt_id t).mul (hasDerivAt_hfun' ht0))).add_const (x * hfun' x)).congr_deriv
      (by simp only [id]; ring)
  have hpos : ∀ t, x ≤ t →
      0 ≤ hfun' t * (hfun t - hfun x) + (hfun' t * (hfun t - 1) - t * hfun'' t) := by
    intro t ht
    have ht0 := hx.trans_le ht
    have h1 := exp_sub_one_pos ht0
    refine add_nonneg (mul_nonneg (hfun'_pos ht0).le
      (sub_nonneg.2 (strictMonoOn_hfun.monotoneOn hx ht0 ht))) ?_
    have h2 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have h3 : hfun' t * (hfun t - 1) - t * hfun'' t
        = exp t / (exp t - 1) ^ 3 * (exp t * ((t - 1) * exp t + 2 + 2 * t - 2 * t ^ 2
            - (1 + 3 * t + t ^ 2) * exp (-t))) := by
      have h4 : hfun t = t + t * sfun t := hfun_eq_add ht0
      have h5 : exp t * ((t - 1) * exp t + 2 + 2 * t - 2 * t ^ 2 - (1 + 3 * t + t ^ 2) * exp (-t))
          = (t - 1) * exp t ^ 2 + (2 + 2 * t - 2 * t ^ 2) * exp t - (1 + 3 * t + t ^ 2) := by
        linear_combination (-(1 + 3 * t + t ^ 2)) * h2
      rw [h5, h4]
      unfold hfun' hfun'' sfun
      field_simp
      ring
    rw [h3]
    exact mul_nonneg (div_nonneg (exp_pos t).le (pow_nonneg h1.le 3))
      (mul_nonneg (exp_pos t).le (mono_numerator_nonneg ht0.le))
  have hm : MonotoneOn (fun u => hfun u * (hfun u - hfun x) - u * hfun' u + x * hfun' x)
      (Set.Ici x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
      (f' := fun t => hfun' t * (hfun t - hfun x) + (hfun' t * (hfun t - 1) - t * hfun'' t))
    · rw [interior_Ici] at ht ⊢; exact (hd t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht; exact hpos t (le_of_lt ht)
  have := hm Set.self_mem_Ici hxy hxy
  simpa using this

/-! ### Derivatives in the cost -/

lemma hasDerivAt_div_cost (w : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t => w / t) (-(w / lam) / lam) lam := by
  have := (hasDerivAt_const lam w).div (hasDerivAt_id lam) hlam.ne'
  refine this.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_sfun_cost {w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    HasDerivAt (fun t => sfun (w / t)) (sfun (w / lam) * hfun (w / lam) / lam) lam := by
  have hy := div_pos hw hlam
  have h1 := (exp_sub_one_pos hy).ne'
  have := ((hasDerivAt_div_cost w hlam).exp.sub_const 1).inv h1
  have e : (fun t => sfun (w / t)) = (fun t => exp (w / t) - 1)⁻¹ := by
    funext t; simp [sfun]
  rw [e]
  refine this.congr_deriv ?_
  rw [hfun_eq_add hy]
  unfold sfun
  generalize w / lam = y at h1 ⊢
  field_simp
  ring

lemma hasDerivAt_hfun_cost {w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    HasDerivAt (fun t => hfun (w / t)) (hfun' (w / lam) * (-(w / lam) / lam)) lam :=
  (hasDerivAt_hfun (div_pos hw hlam)).comp lam (hasDerivAt_div_cost w hlam)

/-! ### The optimiser -/

/-- `E x a = exp (prize of action a in state x / lam)`. -/
noncomputable def E (w : ι → ℝ) (lam : ℝ) (x a : ι) : ℝ :=
  exp ((if a = x then w x else 0) / lam)

/-- `c` is the level: the root of `c + ∑ x, min (μ x) (c s_x) = 1`. -/
def IsLevel (w μ : ι → ℝ) (lam c : ℝ) : Prop :=
  0 < c ∧ c + ∑ x, min (μ x) (c * sfun (w x / lam)) = 1

/-- The floor `z x`. -/
noncomputable def floorz (w μ : ι → ℝ) (lam c : ℝ) (x : ι) : ℝ :=
  min (μ x) (c * sfun (w x / lam))

/-- The closed-form action marginal `(μ a / c - s_a)₊`. -/
noncomputable def closedP (w μ : ι → ℝ) (lam c : ℝ) (a : ι) : ℝ :=
  (μ a - floorz w μ lam c a) / c

/-- The closed-form choice rule. -/
noncomputable def closedQ (w μ : ι → ℝ) (lam c : ℝ) (x a : ι) : ℝ :=
  closedP w μ lam c a * (floorz w μ lam c x + c * (if a = x then 1 else 0)) / μ x

lemma exists_level {w μ : ι → ℝ} {lam : ℝ} (hw : ∀ x, 0 < w x) (hμ : IsPrior μ)
    (hlam : 0 < lam) :
    ∃ c, IsLevel w μ lam c := by
  let f : ℝ → ℝ := fun c => c + ∑ x, min (μ x) (c * sfun (w x / lam))
  have hf : Continuous f := by
    refine continuous_id.add (continuous_finsetSum _ fun x _ => ?_)
    exact continuous_const.min (continuous_id.mul continuous_const)
  have h0 : f 0 = 0 := by
    simp only [f, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun x _ => min_eq_right (hμ.1 x).le
  have h1 : 1 ≤ f 1 := by
    have : 0 ≤ ∑ x, min (μ x) (1 * sfun (w x / lam)) :=
      Finset.sum_nonneg fun x _ => le_min (hμ.1 x).le
        (by rw [one_mul]; exact (sfun_pos (div_pos (hw x) hlam)).le)
    simp only [f]; linarith
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by rw [h0]; exact zero_le_one, h1⟩)
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, hfc⟩
  rintro rfl
  rw [h0] at hfc
  exact zero_ne_one hfc

section ClosedForm

variable {w μ : ι → ℝ} {lam c : ℝ}

lemma floorz_pos (hw : ∀ x, 0 < w x) (hμ : IsPrior μ) (hlam : 0 < lam) (hc : IsLevel w μ lam c)
    (x : ι) : 0 < floorz w μ lam c x :=
  lt_min (hμ.1 x) (mul_pos hc.1 (sfun_pos (div_pos (hw x) hlam)))

lemma floorz_le (x : ι) : floorz w μ lam c x ≤ μ x := min_le_left _ _

lemma closedP_nonneg (hc : IsLevel w μ lam c) (a : ι) : 0 ≤ closedP w μ lam c a :=
  div_nonneg (sub_nonneg.2 (floorz_le a)) hc.1.le

lemma sum_floorz (hc : IsLevel w μ lam c) : ∑ x, floorz w μ lam c x = 1 - c := by
  have := hc.2
  unfold floorz
  linarith

lemma sum_closedP (hμ : IsPrior μ) (hc : IsLevel w μ lam c) :
    ∑ a, closedP w μ lam c a = 1 := by
  unfold closedP
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hμ.2, sum_floorz hc, sub_sub_cancel,
    div_self hc.1.ne']

lemma mu_eq_floorz_add (hc : IsLevel w μ lam c) (x : ι) :
    floorz w μ lam c x + c * closedP w μ lam c x = μ x := by
  have := hc.1.ne'
  unfold closedP
  field_simp
  ring

lemma sum_floorz_add_ite (x : ι) (p : ι → ℝ) (hp : ∑ a, p a = 1) (z k : ℝ) :
    ∑ a, p a * (z + k * (if a = x then 1 else 0)) = z + k * p x := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  congr 1
  simp [mul_comm]

lemma isKernel_closedQ (hw : ∀ x, 0 < w x) (hμ : IsPrior μ) (hlam : 0 < lam)
    (hc : IsLevel w μ lam c) : IsKernel (closedQ w μ lam c) := by
  constructor
  · intro x a
    refine div_nonneg (mul_nonneg (closedP_nonneg hc a) (add_nonneg ?_ (mul_nonneg hc.1.le ?_)))
      (hμ.1 x).le
    · exact (floorz_pos hw hμ hlam hc x).le
    · split_ifs <;> norm_num
  · intro x
    unfold closedQ
    rw [← Finset.sum_div, sum_floorz_add_ite x _ (sum_closedP hμ hc), mu_eq_floorz_add hc,
      div_self (hμ.1 x).ne']

lemma marginal_closedQ (hμ : IsPrior μ) (hc : IsLevel w μ lam c) (a : ι) :
    marginal μ (closedQ w μ lam c) a = closedP w μ lam c a := by
  unfold marginal closedQ
  have : ∀ x, μ x * (closedP w μ lam c a
        * (floorz w μ lam c x + c * (if a = x then 1 else 0)) / μ x)
      = closedP w μ lam c a * (floorz w μ lam c x + c * (if a = x then 1 else 0)) := by
    intro x
    rw [mul_div_cancel₀ _ (hμ.1 x).ne']
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_floorz hc]
  simp

/-- On the support of the closed-form marginal the floor is not capped by the prior. -/
lemma floorz_mul_E (hw : ∀ x, 0 < w x) (hlam : 0 < lam) {a : ι} (ha : closedP w μ lam c a ≠ 0)
    (x : ι) : floorz w μ lam c x * E w lam x a
      = floorz w μ lam c x + c * (if a = x then 1 else 0) := by
  unfold E
  by_cases h : a = x
  · subst h
    have hz : floorz w μ lam c a = c * sfun (w a / lam) := by
      refine min_eq_right (le_of_not_ge fun h' => ha ?_)
      unfold closedP floorz
      rw [min_eq_left h', sub_self, zero_div]
    have h1 := (exp_sub_one_pos (div_pos (hw a) hlam)).ne'
    simp only [ite_true, mul_one, hz]
    unfold sfun
    field_simp
    ring
  · simp [h]

/-- The dual bound, together with what equality forces. -/
lemma dual_bound (hμ : IsPrior μ) (hlam : 0 < lam) {z : ι → ℝ} (hz : ∀ x, 0 < z x)
    (hfeas : ∀ a, ∑ x, z x * E w lam x a ≤ 1) {Q : ι → ι → ℝ} (hQ : IsKernel Q) :
    objective w μ lam Q ≤ lam * ∑ x, μ x * log (μ x / z x) ∧
    (objective w μ lam Q = lam * ∑ x, μ x * log (μ x / z x) →
      ∀ x a, μ x * Q x a = z x * E w lam x a * marginal μ Q a) := by
  set P := marginal μ Q with hP
  have hP0 : ∀ a, 0 ≤ P a := fun a =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x).le (hQ.1 x a)
  have hPsum : ∑ a, P a = 1 := by
    simp only [hP, marginal]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hμ.2
  set L : ι → ι → ℝ := fun x a =>
    μ x * Q x a * (if a = x then w x else 0) - lam * (μ x * Q x a * log (Q x a / P a)) with hL
  set U : ι → ι → ℝ := fun x a =>
    lam * (μ x * Q x a * log (μ x / z x) + z x * E w lam x a * P a - μ x * Q x a) with hU
  have term : ∀ x a, L x a ≤ U x a ∧
      (L x a = U x a → μ x * Q x a = z x * E w lam x a * P a) := by
    intro x a
    have hE : 0 < E w lam x a := exp_pos _
    rcases (hQ.1 x a).eq_or_lt with h0 | hpos
    · have hzero : L x a = 0 := by simp only [hL, ← h0]; ring
      have hUv : U x a = lam * (z x * E w lam x a * P a) := by simp only [hU, ← h0]; ring
      refine ⟨?_, fun h => ?_⟩
      · rw [hzero, hUv]
        exact mul_nonneg hlam.le (mul_nonneg (mul_nonneg (hz x).le hE.le) (hP0 a))
      · rw [hzero, hUv] at h
        rw [← h0, mul_zero]
        exact ((mul_eq_zero.1 h.symm).resolve_left hlam.ne').symm
    · have hμQ : 0 < μ x * Q x a := mul_pos (hμ.1 x) hpos
      have hPa : 0 < P a := lt_of_lt_of_le hμQ
        (Finset.single_le_sum (f := fun y => μ y * Q y a)
          (fun y _ => mul_nonneg (hμ.1 y).le (hQ.1 y a)) (mem_univ x))
      set t := z x * E w lam x a * P a / (μ x * Q x a) with ht
      have ht0 : 0 < t := div_pos (mul_pos (mul_pos (hz x) hE) hPa) hμQ
      have hlogt : log t = log (z x) + (if a = x then w x else 0) / lam + log (P a)
          - log (μ x) - log (Q x a) := by
        rw [ht, log_div (mul_pos (mul_pos (hz x) hE) hPa).ne' hμQ.ne',
          log_mul (mul_pos (hz x) hE).ne' hPa.ne', log_mul (hz x).ne' hE.ne',
          log_mul (hμ.1 x).ne' hpos.ne']
        unfold E
        rw [log_exp]
        ring
      have hLv : L x a = lam * (μ x * Q x a) * (log (μ x / z x) + log t) := by
        simp only [hL]
        rw [log_div hpos.ne' hPa.ne', log_div (hμ.1 x).ne' (hz x).ne', hlogt]
        have := hlam.ne'
        field_simp
        ring
      have hUv : U x a = lam * (μ x * Q x a) * (log (μ x / z x) + (t - 1)) := by
        have : μ x * Q x a * t = z x * E w lam x a * P a := by
          rw [ht, mul_div_cancel₀ _ hμQ.ne']
        simp only [hU]
        rw [← this]
        ring
      have hk : 0 < lam * (μ x * Q x a) := mul_pos hlam hμQ
      refine ⟨?_, fun h => ?_⟩
      · rw [hLv, hUv]
        have := log_le_sub_one_of_pos ht0
        exact mul_le_mul_of_nonneg_left (by linarith) hk.le
      · rw [hLv, hUv] at h
        have h' := mul_left_cancel₀ hk.ne' h
        have ht1 : t = 1 := by
          by_contra hne
          have := log_lt_sub_one_of_pos ht0 hne
          linarith
        rw [ht, div_eq_one_iff_eq hμQ.ne'] at ht1
        exact ht1.symm
  have hobj : objective w μ lam Q = ∑ x, ∑ a, L x a := by
    unfold objective mutualInfo
    rw [← hP]
    simp only [hL, Finset.sum_sub_distrib, Finset.mul_sum]
  have hUsum : ∑ x, ∑ a, U x a
      = lam * ∑ x, μ x * log (μ x / z x)
        + lam * ((∑ a, (∑ x, z x * E w lam x a) * P a) - 1) := by
    have h1 : ∑ x, ∑ a, μ x * Q x a * log (μ x / z x) = ∑ x, μ x * log (μ x / z x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.2, mul_one]
    have h2 : ∑ x, ∑ a, z x * E w lam x a * P a = ∑ a, (∑ x, z x * E w lam x a) * P a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    have h3 : ∑ x, ∑ a, μ x * Q x a = 1 := by
      simp_rw [← Finset.mul_sum, hQ.2, mul_one]
      exact hμ.2
    simp only [hU, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum] at h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hslack : lam * ((∑ a, (∑ x, z x * E w lam x a) * P a) - 1) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.2 ?_)
    rw [← hPsum]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (hP0 a) (hfeas a)
  have hLU : ∑ x, ∑ a, L x a ≤ ∑ x, ∑ a, U x a :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => (term x a).1
  refine ⟨by rw [hobj]; linarith, fun heq x a => (term x a).2 ?_⟩
  have hEq : ∑ x, ∑ a, L x a = ∑ x, ∑ a, U x a :=
    le_antisymm hLU (by rw [← hobj, heq]; linarith)
  have hx := (Finset.sum_eq_sum_iff_of_le (fun x _ =>
    Finset.sum_le_sum fun a _ => (term x a).1)).1 hEq x (mem_univ x)
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => (term x a).1)).1 hx a (mem_univ a)

lemma floorz_feasible (hw : ∀ x, 0 < w x) (hlam : 0 < lam) (hc : IsLevel w μ lam c) (a : ι) :
    ∑ x, floorz w μ lam c x * E w lam x a ≤ 1 := by
  have hsplit : ∀ x, floorz w μ lam c x * E w lam x a = floorz w μ lam c x
      + (if x = a then floorz w μ lam c a * (exp (w a / lam) - 1) else 0) := by
    intro x
    unfold E
    by_cases h : x = a
    · subst h; simp only [ite_true]; ring
    · simp [h, Ne.symm h]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_floorz hc, Finset.sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
  have h1 := exp_sub_one_pos (div_pos (hw a) hlam)
  have h2 : floorz w μ lam c a * (exp (w a / lam) - 1) ≤ c := by
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le) (le_of_eq ?_)
    unfold sfun
    field_simp
  linarith

lemma objective_closedQ (hw : ∀ x, 0 < w x) (hμ : IsPrior μ) (hlam : 0 < lam)
    (hc : IsLevel w μ lam c) : objective w μ lam (closedQ w μ lam c)
      = lam * ∑ x, μ x * log (μ x / floorz w μ lam c x) := by
  have hK := isKernel_closedQ hw hμ hlam hc
  have term : ∀ x a, μ x * closedQ w μ lam c x a * (if a = x then w x else 0)
      - lam * (μ x * closedQ w μ lam c x a
        * log (closedQ w μ lam c x a / marginal μ (closedQ w μ lam c) a))
      = closedQ w μ lam c x a * (lam * (μ x * log (μ x / floorz w μ lam c x))) := by
    intro x a
    rw [marginal_closedQ hμ hc]
    by_cases h0 : closedQ w μ lam c x a = 0
    · rw [h0]; ring
    have hP : closedP w μ lam c a ≠ 0 := by
      intro h; apply h0; unfold closedQ; rw [h, zero_mul, zero_div]
    have hz := floorz_pos hw hμ hlam hc x
    have hE : 0 < E w lam x a := exp_pos _
    have hratio : closedQ w μ lam c x a / closedP w μ lam c a
        = floorz w μ lam c x * E w lam x a / μ x := by
      rw [floorz_mul_E hw hlam hP]
      unfold closedQ
      field_simp
    have hlog : log (closedQ w μ lam c x a / closedP w μ lam c a)
        = log (floorz w μ lam c x) + (if a = x then w x else 0) / lam - log (μ x) := by
      rw [hratio, log_div (mul_pos hz hE).ne' (hμ.1 x).ne', log_mul hz.ne' hE.ne']
      unfold E
      rw [log_exp]
    rw [hlog, log_div (hμ.1 x).ne' hz.ne']
    have := hlam.ne'
    field_simp
    ring
  unfold objective mutualInfo
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [term x]
  rw [← Finset.sum_mul, hK.2, one_mul]

/-- **The characterisation of the optimiser.** For any level `c`, the maximisers of the
mutual-information objective are exactly the closed-form kernel. -/
theorem isOptimal_iff_eq_closedQ (hw : ∀ x, 0 < w x) (hμ : IsPrior μ) (hlam : 0 < lam)
    (hc : IsLevel w μ lam c) (Q : ι → ι → ℝ) :
    IsOptimal w μ lam Q ↔ Q = closedQ w μ lam c := by
  have hz := floorz_pos hw hμ hlam hc
  have hf := floorz_feasible hw hlam hc
  have hstar := objective_closedQ hw hμ hlam hc
  have hopt : IsOptimal w μ lam (closedQ w μ lam c) :=
    ⟨isKernel_closedQ hw hμ hlam hc, fun R hR => by
      rw [hstar]; exact (dual_bound hμ hlam hz hf hR).1⟩
  refine ⟨fun hQ => ?_, fun h => h ▸ hopt⟩
  have hb := dual_bound hμ hlam hz hf hQ.1
  have heq : objective w μ lam Q = lam * ∑ x, μ x * log (μ x / floorz w μ lam c x) :=
    le_antisymm hb.1 (hstar ▸ hQ.2 _ hopt.1)
  have hfac := hb.2 heq
  set P := marginal μ Q with hP
  have hPsum : ∑ a, P a = 1 := by
    simp only [hP, marginal]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.1.2, mul_one]
    exact hμ.2
  have hPP : ∀ x, P x = closedP w μ lam c x := by
    intro x
    have h1 := exp_sub_one_pos (div_pos (hw x) hlam)
    have hrow : μ x = floorz w μ lam c x
        + floorz w μ lam c x * (exp (w x / lam) - 1) * P x := by
      have hsplit : ∀ a, floorz w μ lam c x * E w lam x a * P a
          = P a * (floorz w μ lam c x + floorz w μ lam c x * (exp (w x / lam) - 1)
              * (if a = x then 1 else 0)) := by
        intro a
        unfold E
        by_cases h : a = x
        · simp only [ite_eq_left h]; ring
        · simp [h, mul_comm]
      calc μ x = ∑ a, μ x * Q x a := by rw [← Finset.mul_sum, hQ.1.2, mul_one]
        _ = ∑ a, floorz w μ lam c x * E w lam x a * P a :=
            Finset.sum_congr rfl fun a _ => hfac x a
        _ = _ := by
            simp_rw [hsplit]
            rw [sum_floorz_add_ite x _ hPsum]
    unfold closedP
    rcases le_total (μ x) (c * sfun (w x / lam)) with h | h
    · have e : floorz w μ lam c x = μ x := min_eq_left h
      rw [e] at hrow ⊢
      have : μ x * (exp (w x / lam) - 1) * P x = 0 := by linarith
      rw [sub_self, zero_div]
      exact (mul_eq_zero.1 this).resolve_left (mul_pos (hμ.1 x) h1).ne'
    · have e : floorz w μ lam c x = c * sfun (w x / lam) := min_eq_right h
      rw [e] at hrow ⊢
      have : c * sfun (w x / lam) * (exp (w x / lam) - 1) = c := by
        unfold sfun; field_simp
      rw [this] at hrow
      rw [eq_div_iff hc.1.ne']
      linarith
  funext x a
  have hx := hfac x a
  rw [hPP] at hx
  have hμx := (hμ.1 x).ne'
  unfold closedQ
  rw [eq_div_iff hμx, mul_comm, hx]
  by_cases ha : closedP w μ lam c a = 0
  · rw [ha, mul_zero, zero_mul]
  · rw [floorz_mul_E hw hlam ha]; ring

end ClosedForm

/-- A maximiser exists and is unique. -/
theorem existsUnique_optimal {w μ : ι → ℝ} {lam : ℝ} (hw : ∀ x, 0 < w x) (hμ : IsPrior μ)
    (hlam : 0 < lam) : ∃! Q, IsOptimal w μ lam Q := by
  obtain ⟨c, hc⟩ := exists_level hw hμ hlam
  exact ⟨_, (isOptimal_iff_eq_closedQ hw hμ hlam hc _).2 rfl,
    fun Q hQ => (isOptimal_iff_eq_closedQ hw hμ hlam hc Q).1 hQ⟩

/-- Water-filling form of the optimal action marginal: `P a = (μ a / c - s_a)₊`. -/
theorem optimal_marginal {w μ : ι → ℝ} {lam c : ℝ} {Q : ι → ι → ℝ} (hw : ∀ x, 0 < w x)
    (hμ : IsPrior μ) (hlam : 0 < lam) (hc : IsLevel w μ lam c) (hQ : IsOptimal w μ lam Q) (a : ι) :
    marginal μ Q a = max (μ a / c - sfun (w a / lam)) 0 := by
  rw [(isOptimal_iff_eq_closedQ hw hμ hlam hc Q).1 hQ, marginal_closedQ hμ hc]
  have hc0 := hc.1
  have e : μ a / c - sfun (w a / lam) = (μ a - c * sfun (w a / lam)) / c := by field_simp
  unfold closedP floorz
  rcases le_total (μ a) (c * sfun (w a / lam)) with h | h
  · rw [min_eq_left h, sub_self, zero_div, e, max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hc0.le
  · rw [min_eq_right h, e, max_eq_left]
    exact div_nonneg (sub_nonneg.2 h) hc0.le

/-- Logit form of the optimum: `Q(a|x)` is proportional to `P a * exp (w_x [a = x] / lam)`. -/
theorem optimal_logit {w μ : ι → ℝ} {lam : ℝ} {Q : ι → ι → ℝ} (hw : ∀ x, 0 < w x)
    (hμ : IsPrior μ) (hlam : 0 < lam) (hQ : IsOptimal w μ lam Q) (x a : ι) :
    Q x a = marginal μ Q a * exp ((if a = x then w x else 0) / lam)
      / ∑ b, marginal μ Q b * exp ((if b = x then w x else 0) / lam) := by
  obtain ⟨c, hc⟩ := exists_level hw hμ hlam
  have hK := hQ.1
  rw [isOptimal_iff_eq_closedQ hw hμ hlam hc] at hQ
  subst hQ
  simp_rw [marginal_closedQ hμ hc]
  change _ = closedP w μ lam c a * E w lam x a / ∑ b, closedP w μ lam c b * E w lam x b
  have key : ∀ b, closedQ w μ lam c x b
      = floorz w μ lam c x / μ x * (closedP w μ lam c b * E w lam x b) := by
    intro b
    unfold closedQ
    by_cases hb : closedP w μ lam c b = 0
    · rw [hb]; ring
    · rw [← floorz_mul_E hw hlam hb]; ring
  have hsum := hK.2 x
  simp_rw [key] at hsum
  rw [← Finset.mul_sum] at hsum
  have hS : ∑ b, closedP w μ lam c b * E w lam x b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsum
    exact zero_ne_one hsum
  rw [key, eq_div_iff hS]
  linear_combination (closedP w μ lam c a * E w lam x a) * hsum

/-! ### The garbling criterion -/

section Garbling

variable {w μ : ι → ℝ} {lam lam' c c' : ℝ}

/-- If the floors rise, the less attentive choice is a garbling of the more attentive one. -/
lemma garbles_of_floorz_le (hμ : IsPrior μ) (hc : IsLevel w μ lam c) (hc' : IsLevel w μ lam' c')
    (hz : ∀ x, floorz w μ lam c x ≤ floorz w μ lam' c' x) :
    Garbles (closedQ w μ lam c) (closedQ w μ lam' c') := by
  set z := floorz w μ lam c with hzdef
  set z' := floorz w μ lam' c' with hz'def
  set P := closedP w μ lam c with hPdef
  set P' := closedP w μ lam' c' with hP'def
  set k : ι → ι → ℝ := fun a b => (z' a + c' * (if a = b then 1 else 0) - z a) / c with hk
  have hk0 : ∀ a b, 0 ≤ k a b := by
    intro a b
    refine div_nonneg ?_ hc.1.le
    have : 0 ≤ c' * (if a = b then (1:ℝ) else 0) :=
      mul_nonneg hc'.1.le (by split_ifs <;> norm_num)
    have := hz a
    linarith
  have hP'sum : ∑ b, P' b = 1 := sum_closedP hμ hc'
  have hPk : ∀ a b, P a = 0 → P' b * k a b = 0 := by
    intro a b ha
    have h1 : z a = μ a := by
      have := mu_eq_floorz_add hc a
      rw [← hzdef, ← hPdef, ha, mul_zero, add_zero] at this
      exact this
    have h2 : z' a = μ a := le_antisymm (floorz_le a) (h1 ▸ hz a)
    by_cases h : a = b
    · have : P' b = 0 := by
        rw [← h, hP'def]
        unfold closedP
        rw [← hz'def, h2, sub_self, zero_div]
      rw [this, zero_mul]
    · simp [hk, h, h1, h2]
  set K : ι → ι → ℝ := fun a b => if P a = 0 then P' b else P' b * k a b / P a with hK
  have hPK : ∀ a b, P a * K a b = P' b * k a b := by
    intro a b
    by_cases ha : P a = 0
    · rw [ha, zero_mul, hPk a b ha]
    · simp only [hK, ite_eq_right ha]
      rw [mul_div_cancel₀ _ ha]
  refine ⟨K, ⟨fun a b => ?_, fun a => ?_⟩, fun x b => ?_⟩
  · simp only [hK]
    split_ifs
    · exact closedP_nonneg hc' b
    · exact div_nonneg (mul_nonneg (closedP_nonneg hc' b) (hk0 a b)) (closedP_nonneg hc a)
  · by_cases ha : P a = 0
    · simp only [hK, ite_eq_left ha]; exact hP'sum
    · simp only [hK, ite_eq_right ha]
      rw [← Finset.sum_div, div_eq_one_iff_eq ha]
      have : ∀ b, P' b * k a b = (P' b * ((z' a - z a) + c' * (if b = a then 1 else 0))) / c := by
        intro b
        simp only [hk, eq_comm (a := a)]
        ring
      simp_rw [this]
      rw [← Finset.sum_div, sum_floorz_add_ite a _ hP'sum, hPdef]
      unfold closedP
      rw [← hzdef, ← mu_eq_floorz_add hc' a, ← hz'def, ← hP'def]
      ring
  · have hksum : ∑ a, k a b = 1 := by
      simp only [hk]
      rw [← Finset.sum_div, div_eq_one_iff_eq hc.1.ne', Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hz'def, hzdef, sum_floorz hc', sum_floorz hc]
      simp
    have hterm : ∀ a, closedQ w μ lam c x a * K a b
        = P' b / μ x * (k a b * (z x + c * (if a = x then 1 else 0))) := by
      intro a
      have : closedQ w μ lam c x a * K a b
          = (P a * K a b) * (z x + c * (if a = x then 1 else 0)) / μ x := by
        unfold closedQ; rw [← hPdef, ← hzdef]; ring
      rw [this, hPK]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_floorz_add_ite x (fun a => k a b) hksum]
    have : z x + c * k x b = z' x + c' * (if b = x then 1 else 0) := by
      simp only [hk, eq_comm (a := x)]
      rw [mul_div_cancel₀ _ hc.1.ne']
      ring
    rw [this]
    unfold closedQ
    rw [← hP'def, ← hz'def]
    ring

/-- Conversely a garbling forces the floor at `x` to rise, as soon as an action `b ≠ x` is taken
at the higher cost. -/
lemma floorz_le_of_garbles (hμ : IsPrior μ)
    (hc : IsLevel w μ lam c) (hc' : IsLevel w μ lam' c')
    (hg : Garbles (closedQ w μ lam c) (closedQ w μ lam' c'))
    {x b : ι} (hxb : b ≠ x) (hb : 0 < closedP w μ lam' c' b) :
    floorz w μ lam c x ≤ floorz w μ lam' c' x := by
  obtain ⟨K, hK, hQ⟩ := hg
  have hP' : closedP w μ lam' c' b = ∑ a, closedP w μ lam c a * K a b := by
    rw [← marginal_closedQ hμ hc' b]
    unfold marginal
    simp_rw [hQ, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← marginal_closedQ hμ hc a, marginal, Finset.sum_mul]
  have h1 : μ x * closedQ w μ lam' c' x b
      = closedP w μ lam' c' b * floorz w μ lam' c' x := by
    unfold closedQ
    rw [mul_div_cancel₀ _ (hμ.1 x).ne', ite_eq_right hxb, mul_zero, add_zero]
  have h2 : closedP w μ lam' c' b * floorz w μ lam c x ≤ μ x * closedQ w μ lam' c' x b := by
    rw [hQ, hP', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : μ x * (closedQ w μ lam c x a * K a b) = closedP w μ lam c a * K a b
        * (floorz w μ lam c x + c * (if a = x then 1 else 0)) := by
      unfold closedQ
      have := (hμ.1 x).ne'
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_)
      (mul_nonneg (closedP_nonneg hc a) (hK.1 a b))
    exact mul_nonneg hc.1.le (by split_ifs <;> norm_num)
  rw [h1] at h2
  exact le_of_mul_le_mul_left h2 hb

/-- Floors rise if every ratio `s_a / (1 + ∑_{b ∈ B} s_b)` rises. -/
lemma floorz_mono_of_ratio (hw : ∀ x, 0 < w x) (hμ : IsPrior μ) (hlam : 0 < lam)
    (hlam' : 0 < lam') (hc : IsLevel w μ lam c) (hc' : IsLevel w μ lam' c') (a : ι)
    (h : ∀ B : Finset ι, sfun (w a / lam) / (1 + ∑ b ∈ B, sfun (w b / lam))
      ≤ sfun (w a / lam') / (1 + ∑ b ∈ B, sfun (w b / lam'))) :
    floorz w μ lam c a ≤ floorz w μ lam' c' a := by
  set B := univ.filter (fun b => c * sfun (w b / lam) ≤ μ b) with hB
  have split : ∀ f : ι → ℝ, ∑ x, f x = ∑ x ∈ B, f x + ∑ x ∈ univ \ B, f x :=
      fun f => by
    rw [add_comm, Finset.sum_sdiff (subset_univ B)]
  have hD : ∀ t : ℝ, 0 < t → 0 < 1 + ∑ b ∈ B, sfun (w b / t) := fun t ht => by
    have : 0 ≤ ∑ b ∈ B, sfun (w b / t) :=
      Finset.sum_nonneg fun b _ => (sfun_pos (div_pos (hw b) ht)).le
    linarith
  have e1 : c * (1 + ∑ b ∈ B, sfun (w b / lam)) = ∑ b ∈ B, μ b := by
    have h1 := hc.2
    have h2 := hμ.2
    rw [split (fun x => min (μ x) (c * sfun (w x / lam)))] at h1
    rw [split μ] at h2
    have h3 : ∑ x ∈ B, min (μ x) (c * sfun (w x / lam))
        = c * ∑ x ∈ B, sfun (w x / lam) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => min_eq_right (mem_filter.1 hx).2
    have h4 : ∑ x ∈ univ \ B, min (μ x) (c * sfun (w x / lam)) = ∑ x ∈ univ \ B, μ x := by
      refine Finset.sum_congr rfl fun x hx => min_eq_left (le_of_not_ge fun hh => ?_)
      exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨mem_univ x, hh⟩)
    rw [h3, h4] at h1
    linear_combination h1 - h2
  have e2 : ∑ b ∈ B, μ b ≤ c' * (1 + ∑ b ∈ B, sfun (w b / lam')) := by
    have h1 := hc'.2
    have h2 := hμ.2
    rw [split (fun x => min (μ x) (c' * sfun (w x / lam')))] at h1
    rw [split μ] at h2
    have h3 : ∑ x ∈ B, min (μ x) (c' * sfun (w x / lam'))
        ≤ c' * ∑ x ∈ B, sfun (w x / lam') := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => min_le_right _ _
    have h4 : ∑ x ∈ univ \ B, min (μ x) (c' * sfun (w x / lam'))
        ≤ ∑ x ∈ univ \ B, μ x :=
      Finset.sum_le_sum fun x _ => min_le_left _ _
    rw [mul_add, mul_one]
    linarith
  have key : c * sfun (w a / lam) ≤ c' * sfun (w a / lam') := by
    have hμB : 0 ≤ ∑ b ∈ B, μ b := Finset.sum_nonneg fun b _ => (hμ.1 b).le
    have hr' : 0 ≤ sfun (w a / lam') / (1 + ∑ b ∈ B, sfun (w b / lam')) :=
      div_nonneg (sfun_pos (div_pos (hw a) hlam')).le (hD _ hlam').le
    calc c * sfun (w a / lam)
        = (∑ b ∈ B, μ b) * (sfun (w a / lam) / (1 + ∑ b ∈ B, sfun (w b / lam))) := by
          rw [← e1]; have := (hD _ hlam).ne'; field_simp
      _ ≤ (∑ b ∈ B, μ b) * (sfun (w a / lam') / (1 + ∑ b ∈ B, sfun (w b / lam'))) :=
          mul_le_mul_of_nonneg_left (h B) hμB
      _ ≤ (c' * (1 + ∑ b ∈ B, sfun (w b / lam')))
            * (sfun (w a / lam') / (1 + ∑ b ∈ B, sfun (w b / lam'))) :=
          mul_le_mul_of_nonneg_right e2 hr'
      _ = c' * sfun (w a / lam') := by have := (hD _ hlam').ne'; field_simp
  exact min_le_min_left _ key

end Garbling

/-! ### The weights and the function `F` -/

section Weights

variable [Nonempty ι] {w : ι → ℝ}

lemma minWeight_le (x : ι) : minWeight w ≤ w x := inf'_le _ (mem_univ x)

lemma exists_minWeight : ∃ m, w m = minWeight w := by
  obtain ⟨m, _, hm⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) w
  exact ⟨m, hm.symm⟩

lemma minWeight_pos (hw : ∀ x, 0 < w x) : 0 < minWeight w := by
  obtain ⟨m, hm⟩ := exists_minWeight (w := w)
  exact hm ▸ hw m

lemma weightGap_nonneg (hw : ∀ x, 0 < w x) : 0 ≤ weightGap w :=
  Finset.sum_nonneg fun x _ => sub_nonneg.2 ((div_le_one (hw x)).2 (minWeight_le x))

lemma ratio_cost (m x : ℝ) {lam : ℝ} (hlam : lam ≠ 0) : m / lam / (x / lam) = m / x :=
  div_div_div_cancel_right₀ hlam m x

lemma le_critF (hw : ∀ x, 0 < w x) {lam : ℝ} (hlam : 0 < lam) :
    hfun (minWeight w / lam) - weightGap w / 2 ≤ critF w lam := by
  unfold critF weightGap
  rw [Finset.sum_div]
  refine sub_le_sub_left (Finset.sum_le_sum fun b _ => ?_) _
  have := summand_le (div_pos (minWeight_pos hw) hlam)
    (div_le_div_of_nonneg_right (minWeight_le (w := w) b) hlam.le)
  rwa [ratio_cost _ _ hlam.ne'] at this

lemma critF_le (hw : ∀ x, 0 < w x) {lam : ℝ} (hlam : 0 < lam) :
    critF w lam ≤ hfun (minWeight w / lam)
      - weightGap w / 2 * exp (-(2 * (∑ x, w x) / lam)) := by
  unfold critF weightGap
  rw [Finset.sum_div, Finset.sum_mul]
  refine sub_le_sub_left (Finset.sum_le_sum fun b _ => ?_) _
  have h := le_summand (div_pos (minWeight_pos hw) hlam)
    (div_le_div_of_nonneg_right (minWeight_le (w := w) b) hlam.le)
  rw [ratio_cost _ _ hlam.ne'] at h
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) ?_) h
  · have : w b ≤ ∑ x, w x := single_le_sum (fun x _ => (hw x).le) (mem_univ b)
    rw [neg_le_neg_iff, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hlam.le) two_pos.le
  · exact div_nonneg (sub_nonneg.2 ((div_le_one (hw b)).2 (minWeight_le b))) two_pos.le

/-- Under property (3), `F` is positive everywhere. -/
theorem critF_pos_of_weightGap_le (hw : ∀ x, 0 < w x) (hG : weightGap w ≤ 2) {lam : ℝ}
    (hlam : 0 < lam) : 0 < critF w lam := by
  have h1 := le_critF hw hlam
  have h2 := one_lt_hfun (div_pos (minWeight_pos hw) hlam)
  linarith

/-- `F(lam) → 1 - G/2` as `lam → ∞`. -/
theorem tendsto_critF_atTop (hw : ∀ x, 0 < w x) :
    Tendsto (critF w) atTop (𝓝 (1 - weightGap w / 2)) := by
  have hup : Tendsto (fun lam => (1 + minWeight w / lam)
      - weightGap w / 2 * exp (-(2 * (∑ x, w x) / lam))) atTop
      (𝓝 ((1 + 0) - weightGap w / 2 * exp (-0))) := by
    refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).sub
      (tendsto_const_nhds.mul ?_)
    exact ((tendsto_const_nhds.div_atTop tendsto_id).neg).rexp
  rw [add_zero, neg_zero, exp_zero, mul_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    have h1 := le_critF hw hlam
    have h2 := one_lt_hfun (div_pos (minWeight_pos hw) hlam)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    have h1 := critF_le hw hlam
    have h2 := hfun_le (div_pos (minWeight_pos hw) hlam)
    linarith

/-- `F(lam) → ∞` as `lam → 0`. -/
theorem tendsto_critF_zero (hw : ∀ x, 0 < w x) : Tendsto (critF w) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun lam : ℝ => minWeight w * lam⁻¹ + (-(weightGap w / 2)))
      (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (minWeight_pos hw) tendsto_inv_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have h1 := le_critF hw hlam
  have h2 := le_hfun (div_pos (minWeight_pos hw) hlam)
  rw [← div_eq_mul_inv]
  linarith

lemma continuousOn_critF (hw : ∀ x, 0 < w x) : ContinuousOn (critF w) (Set.Ioi 0) := by
  intro lam hlam
  have hm := (hasDerivAt_hfun_cost (minWeight_pos hw) hlam).continuousAt
  refine (hm.sub ?_).continuousWithinAt
  have := tendsto_finsetSum (univ : Finset ι) fun b _ =>
    ((hasDerivAt_sfun_cost (hw b) hlam).continuousAt.mul
      ((hasDerivAt_hfun_cost (hw b) hlam).continuousAt.sub hm)).tendsto
  exact this

lemma summand_monotoneOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MonotoneOn (fun t => sfun (b / t) * (hfun (b / t) - hfun (a / t))) (Set.Ioi 0) := by
  have hb : 0 < b := ha.trans_le hab
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t => sfun (b / t) * (hfun (b / t) - hfun (a / t)))
      (sfun (b / t) / t * (hfun (b / t) * (hfun (b / t) - hfun (a / t))
        - b / t * hfun' (b / t) + a / t * hfun' (a / t))) t := by
    intro t ht
    refine ((hasDerivAt_sfun_cost hb ht).mul
      ((hasDerivAt_hfun_cost hb ht).sub (hasDerivAt_hfun_cost ha ht))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
    (f' := fun t => sfun (b / t) / t * (hfun (b / t) * (hfun (b / t) - hfun (a / t))
        - b / t * hfun' (b / t) + a / t * hfun' (a / t)))
  · rw [interior_Ioi] at ht ⊢; exact (hd t ht).hasDerivWithinAt
  · rw [interior_Ioi] at ht
    have ht0 : 0 < t := ht
    exact mul_nonneg (div_nonneg (sfun_pos (div_pos hb ht0)).le ht0.le)
      (bracket_nonneg (div_pos ha ht0) (div_le_div_of_nonneg_right hab ht0.le))

/-- `F` is strictly decreasing. -/
theorem strictAntiOn_critF (hw : ∀ x, 0 < w x) : StrictAntiOn (critF w) (Set.Ioi 0) := by
  intro l hl l' hl' hll
  have hm := minWeight_pos hw
  have h1 : hfun (minWeight w / l') < hfun (minWeight w / l) :=
    strictMonoOn_hfun (div_pos hm hl') (div_pos hm hl) (div_lt_div_of_pos_left hm hl hll)
  unfold critF
  have h2 := Finset.sum_le_sum (s := univ) fun b _ =>
    summand_monotoneOn hm (minWeight_le (w := w) b) hl hl' hll.le
  linarith

/-! ### Sufficiency -/

lemma hasDerivAt_ratio (hw : ∀ x, 0 < w x) (B : Finset ι) (a : ι) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t => sfun (w a / t) / (1 + ∑ b ∈ B, sfun (w b / t)))
      (sfun (w a / lam) / (lam * (1 + ∑ b ∈ B, sfun (w b / lam)) ^ 2)
        * (hfun (w a / lam)
          - ∑ b ∈ B, sfun (w b / lam) * (hfun (w b / lam) - hfun (w a / lam))))
      lam := by
  have hD : (1 + ∑ b ∈ B, sfun (w b / lam)) ≠ 0 := by
    have : 0 ≤ ∑ b ∈ B, sfun (w b / lam) :=
      Finset.sum_nonneg fun b _ => (sfun_pos (div_pos (hw b) hlam)).le
    exact (by linarith : (0:ℝ) < 1 + ∑ b ∈ B, sfun (w b / lam)).ne'
  have hsum : HasDerivAt (fun t => 1 + ∑ b ∈ B, sfun (w b / t))
      (∑ b ∈ B, sfun (w b / lam) * hfun (w b / lam) / lam) lam :=
    (HasDerivAt.fun_sum fun b _ => hasDerivAt_sfun_cost (hw b) hlam).const_add 1
  refine ((hasDerivAt_sfun_cost (hw a) hlam).div hsum hD).congr_deriv ?_
  have e : ∑ b ∈ B, sfun (w b / lam) * (hfun (w b / lam) - hfun (w a / lam))
      = (∑ b ∈ B, sfun (w b / lam) * hfun (w b / lam))
        - (∑ b ∈ B, sfun (w b / lam)) * hfun (w a / lam) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, ← Finset.sum_div]
  have := hlam.ne'
  field_simp
  ring

/-- If `F ≥ 0` between two costs, every ratio rises. -/
lemma ratio_le_of_critF_nonneg (hw : ∀ x, 0 < w x) {lam lam' : ℝ} (hlam : 0 < lam)
    (h : lam ≤ lam') (hF : ∀ t ∈ Set.Ioo lam lam', 0 ≤ critF w t) (B : Finset ι) (a : ι) :
    sfun (w a / lam) / (1 + ∑ b ∈ B, sfun (w b / lam))
      ≤ sfun (w a / lam') / (1 + ∑ b ∈ B, sfun (w b / lam')) := by
  have hpos : ∀ t ∈ Set.Icc lam lam', 0 < t := fun t ht => hlam.trans_le ht.1
  have hm : MonotoneOn (fun t => sfun (w a / t) / (1 + ∑ b ∈ B, sfun (w b / t)))
      (Set.Icc lam lam') := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hasDerivAt_ratio hw B a (hpos t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_ratio hw B a (hpos t (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht0 := hpos t (interior_subset ht)
    rw [interior_Icc] at ht
    have hs : ∀ b, 0 < sfun (w b / t) := fun b => sfun_pos (div_pos (hw b) ht0)
    refine mul_nonneg (div_nonneg (hs a).le (mul_nonneg ht0.le (sq_nonneg _))) ?_
    have hmono : ∀ b, hfun (minWeight w / t) ≤ hfun (w b / t) := fun b =>
      strictMonoOn_hfun.monotoneOn (div_pos (minWeight_pos hw) ht0) (div_pos (hw b) ht0)
        (div_le_div_of_nonneg_right (minWeight_le b) ht0.le)
    have h1 : ∑ b ∈ B, sfun (w b / t) * (hfun (w b / t) - hfun (w a / t))
        ≤ ∑ b, sfun (w b / t) * (hfun (w b / t) - hfun (minWeight w / t)) := by
      refine le_trans (Finset.sum_le_sum fun b _ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun b => ?_)
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono a) _) (hs b).le
      · exact mul_nonneg (hs b).le (sub_nonneg.2 (hmono b))
    have h2 := hF t ht
    unfold critF at h2
    have h3 := hmono a
    linarith
  exact hm (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h

/-- If `F ≥ 0` between two costs, then for every prior the choice at the higher cost is a garbling
of the choice at the lower cost, and its consideration set is contained in the other one. -/
theorem nested_of_critF_nonneg (hw : ∀ x, 0 < w x) {μ : ι → ℝ} (hμ : IsPrior μ)
    {lam lam' : ℝ} (hlam : 0 < lam) (h : lam < lam') (hF : ∀ t ∈ Set.Ioo lam lam', 0 ≤ critF w t)
    {Q Q' : ι → ι → ℝ} (hQ : IsOptimal w μ lam Q) (hQ' : IsOptimal w μ lam' Q') :
    Garbles Q Q' ∧ ∀ a, 0 < marginal μ Q' a → 0 < marginal μ Q a := by
  have hlam' : 0 < lam' := hlam.trans h
  obtain ⟨c, hc⟩ := exists_level hw hμ hlam
  obtain ⟨c', hc'⟩ := exists_level hw hμ hlam'
  rw [isOptimal_iff_eq_closedQ hw hμ hlam hc] at hQ
  rw [isOptimal_iff_eq_closedQ hw hμ hlam' hc'] at hQ'
  subst hQ hQ'
  have hz : ∀ x, floorz w μ lam c x ≤ floorz w μ lam' c' x := fun x =>
    floorz_mono_of_ratio hw hμ hlam hlam' hc hc' x fun B =>
      ratio_le_of_critF_nonneg hw hlam h.le hF B x
  refine ⟨garbles_of_floorz_le hμ hc hc' hz, fun a ha => ?_⟩
  rw [marginal_closedQ hμ hc'] at ha
  rw [marginal_closedQ hμ hc]
  unfold closedP at ha ⊢
  have h1 : 0 < μ a - floorz w μ lam' c' a := by
    have := mul_pos ha hc'.1
    rwa [div_mul_cancel₀ _ hc'.1.ne'] at this
  have := hz a
  exact div_pos (by linarith) hc.1

/-! ### Necessity -/

/-- Where `F < 0`, the prior built from a target marginal `P` (positive off a lightest state `m`)
has, at all slightly higher costs, a strictly lower floor at `m`. -/
lemma failure_near (hw : ∀ x, 0 < w x) {m : ι} (hm : w m = minWeight w) {lam : ℝ}
    (hlam : 0 < lam) (hF : critF w lam < 0) {P : ι → ℝ} (hP0 : ∀ a, 0 ≤ P a)
    (hPpos : ∀ a, a ≠ m → 0 < P a) (hPsum : ∑ a, P a = 1) :
    ∃ μ : ι → ℝ, IsPrior μ ∧ ∃ c, IsLevel w μ lam c ∧ closedP w μ lam c m = P m ∧
      ∀ᶠ lam' in 𝓝[>] lam, ∃ c', IsLevel w μ lam' c' ∧
        floorz w μ lam' c' m < floorz w μ lam c m ∧
        ∀ a, a ≠ m → 0 < closedP w μ lam' c' a := by
  set D : ℝ → ℝ := fun t => 1 + ∑ b, sfun (w b / t) with hDdef
  have hs : ∀ t : ℝ, 0 < t → ∀ b, 0 < sfun (w b / t) :=
    fun t ht b => sfun_pos (div_pos (hw b) ht)
  have hD : ∀ t : ℝ, 0 < t → 0 < D t := fun t ht => by
    have : 0 ≤ ∑ b, sfun (w b / t) := Finset.sum_nonneg fun b _ => (hs t ht b).le
    simp only [hDdef]; linarith
  set μ : ι → ℝ := fun a => (sfun (w a / lam) + P a) / D lam with hμdef
  have hμ : IsPrior μ := by
    refine ⟨fun a => div_pos (add_pos_of_pos_of_nonneg (hs lam hlam a) (hP0 a))
      (hD lam hlam), ?_⟩
    simp only [hμdef]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hPsum, add_comm]
    exact div_self (hD lam hlam).ne'
  have level : ∀ t : ℝ, 0 < t → (∀ a, sfun (w a / t) / D t ≤ μ a) →
      IsLevel w μ t (1 / D t) ∧ ∀ a, floorz w μ t (1 / D t) a = sfun (w a / t) / D t := by
    intro t ht hle
    have hz : ∀ a, min (μ a) (1 / D t * sfun (w a / t)) = sfun (w a / t) / D t := fun a => by
      rw [one_div_mul_eq_div]
      exact min_eq_right (hle a)
    refine ⟨⟨one_div_pos.2 (hD t ht), ?_⟩, hz⟩
    simp_rw [hz]
    rw [← Finset.sum_div, ← add_div]
    exact div_self (hD t ht).ne'
  have hle0 : ∀ a, sfun (w a / lam) / D lam ≤ μ a := fun a =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (hP0 a)) (hD lam hlam).le
  obtain ⟨hc, hz⟩ := level lam hlam hle0
  refine ⟨μ, hμ, _, hc, ?_, ?_⟩
  · unfold closedP
    rw [hz]
    have := (hD lam hlam).ne'
    simp only [hμdef]
    field_simp
    ring
  have hder : ∀ a, HasDerivAt (fun t => sfun (w a / t) / D t)
      (sfun (w a / lam) / (lam * D lam ^ 2)
        * (hfun (w a / lam) - ∑ b, sfun (w b / lam) * (hfun (w b / lam) - hfun (w a / lam))))
      lam := fun a => hasDerivAt_ratio hw univ a hlam
  have hdecr : ∀ᶠ t in 𝓝[>] lam, sfun (w m / t) / D t < sfun (w m / lam) / D lam := by
    have hneg : sfun (w m / lam) / (lam * D lam ^ 2)
        * (hfun (w m / lam) - ∑ b, sfun (w b / lam) * (hfun (w b / lam) - hfun (w m / lam)))
          < 0 := by
      refine mul_neg_of_pos_of_neg
        (div_pos (hs lam hlam m) (mul_pos hlam (pow_pos (hD lam hlam) 2))) ?_
      rw [hm]
      exact hF
    have ht := (hasDerivAt_iff_tendsto_slope.1 (hder m)).eventually (eventually_lt_nhds hneg)
    have ht' := ht.filter_mono (nhdsWithin_mono lam
      (show Set.Ioi lam ⊆ {lam}ᶜ from fun t ht => ne_of_gt ht))
    filter_upwards [ht', self_mem_nhdsWithin] with t h1 h2
    rw [slope_def_field] at h1
    have h3 : (0:ℝ) < t - lam := sub_pos.2 h2
    have h4 := (div_lt_iff₀ h3).1 h1
    rw [zero_mul] at h4
    exact sub_neg.1 h4
  have hother : ∀ᶠ t in 𝓝[>] lam, ∀ a, a ≠ m → sfun (w a / t) / D t < μ a := by
    rw [eventually_all]
    intro a
    by_cases ha : a = m
    · exact Eventually.of_forall fun _ h => absurd ha h
    have hlt : sfun (w a / lam) / D lam < μ a :=
      div_lt_div_of_pos_right (lt_add_of_pos_right _ (hPpos a ha)) (hD lam hlam)
    have := ((hder a).continuousAt.tendsto.eventually (eventually_lt_nhds hlt))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
  filter_upwards [hdecr, hother, self_mem_nhdsWithin] with t h1 h2 h3
  have ht : 0 < t := hlam.trans h3
  have hlt : sfun (w m / t) / D t < μ m := lt_of_lt_of_le h1 (hle0 m)
  have hle : ∀ a, sfun (w a / t) / D t ≤ μ a := fun a => by
    by_cases ha : a = m
    · subst ha; exact hlt.le
    · exact (h2 a ha).le
  obtain ⟨hc', hz'⟩ := level t ht hle
  refine ⟨_, hc', ?_, fun a ha => ?_⟩
  · rw [hz, hz']; exact h1
  · unfold closedP
    rw [hz']
    exact div_pos (sub_pos.2 (h2 a ha)) hc'.1

/-- `F` can only be negative if the weights are not all equal. -/
lemma exists_ne_of_critF_neg (hw : ∀ x, 0 < w x) {m : ι} (hm : w m = minWeight w) {lam : ℝ}
    (hlam : 0 < lam) (hF : critF w lam < 0) : ∃ b, b ≠ m := by
  by_contra h
  push Not at h
  have h0 : ∑ b, sfun (w b / lam) * (hfun (w b / lam) - hfun (minWeight w / lam)) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [h b, hm, sub_self, mul_zero]
  unfold critF at hF
  rw [h0, sub_zero] at hF
  have := one_lt_hfun (div_pos (minWeight_pos hw) hlam)
  linarith

/-- Where `F < 0` garbling fails, arbitrarily close to the right. -/
theorem not_garblingOn_of_critF_neg (hw : ∀ x, 0 < w x) {lam hi : ℝ} (hlam : 0 < lam)
    (hhi : lam < hi) (hF : critF w lam < 0) : ¬ GarblingOn w (Set.Icc lam hi) := by
  intro hg
  obtain ⟨m, hm⟩ := exists_minWeight (w := w)
  obtain ⟨b, hb⟩ := exists_ne_of_critF_neg hw hm hlam hF
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hn' : (0:ℝ) < 1 / Fintype.card ι :=
    one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨μ, hμ, c, hc, -, hev⟩ := failure_near hw hm hlam hF
    (P := fun _ => 1 / Fintype.card ι) (fun _ => hn'.le) (fun _ _ => hn')
    (by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp)
  have hsmall : ∀ᶠ t in 𝓝[>] lam, t ∈ Set.Ioo lam hi := Ioo_mem_nhdsGT hhi
  obtain ⟨t, ⟨c', hc', hlt, hpos⟩, ht⟩ := (hev.and hsmall).exists
  have ht0 : 0 < t := hlam.trans ht.1
  have hG := hg μ hμ lam (Set.left_mem_Icc.2 hhi.le) t ⟨ht.1.le, ht.2.le⟩ ht.1 _ _
    ((isOptimal_iff_eq_closedQ hw hμ hlam hc _).2 rfl)
    ((isOptimal_iff_eq_closedQ hw hμ ht0 hc' _).2 rfl)
  exact absurd (floorz_le_of_garbles hμ hc hc' hG hb (hpos b hb)) (not_le.2 hlt)

/-- Where `F < 0` some consideration set grows when the cost rises. -/
theorem not_supportNested_of_critF_neg (hw : ∀ x, 0 < w x) {lam : ℝ} (hlam : 0 < lam)
    (hF : critF w lam < 0) : ¬ SupportNested w := by
  intro hs
  obtain ⟨m, hm⟩ := exists_minWeight (w := w)
  obtain ⟨b, hb⟩ := exists_ne_of_critF_neg hw hm hlam hF
  set k : ℝ := ((univ.erase m).card : ℝ) with hk
  have hk0 : 0 < k := by
    rw [hk, Nat.cast_pos, Finset.card_pos]
    exact ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩⟩
  set P : ι → ℝ := fun a => if a = m then 0 else 1 / k with hP
  have hPsum : ∑ a, P a = 1 := by
    rw [← Finset.sum_erase_add univ P (mem_univ m)]
    have h1 : ∑ a ∈ univ.erase m, P a = ∑ a ∈ univ.erase m, 1 / k :=
      Finset.sum_congr rfl fun a ha => ite_eq_right (mem_erase.1 ha).1
    have h2 : P m = 0 := ite_eq_left rfl
    rw [h1, h2, add_zero, Finset.sum_const, nsmul_eq_mul, ← hk]
    field_simp
  obtain ⟨μ, hμ, c, hc, hPm, hev⟩ := failure_near hw hm hlam hF (P := P)
    (fun a => by simp only [hP]; split_ifs <;> positivity)
    (fun a ha => by simp only [hP, ite_eq_right ha]; positivity) hPsum
  have hsmall : ∀ᶠ t in 𝓝[>] lam, lam < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨c', hc', hlt, -⟩, ht⟩ := (hev.and hsmall).exists
  have ht0 : 0 < t := hlam.trans ht
  have hpos : 0 < marginal μ (closedQ w μ t c') m := by
    rw [marginal_closedQ hμ hc']
    exact div_pos (sub_pos.2 (hlt.trans_le (floorz_le m))) hc'.1
  have := hs μ hμ lam t hlam ht _ _ ((isOptimal_iff_eq_closedQ hw hμ hlam hc _).2 rfl)
    ((isOptimal_iff_eq_closedQ hw hμ ht0 hc' _).2 rfl) m hpos
  rw [marginal_closedQ hμ hc, hPm] at this
  simp [hP] at this

/-- If `G > 2`, then `F` takes negative values. -/
lemma exists_critF_neg (hw : ∀ x, 0 < w x) (hG : 2 < weightGap w) :
    ∃ lam, 0 < lam ∧ critF w lam < 0 := by
  have h1 : ∀ᶠ lam in atTop, critF w lam < 0 :=
    (tendsto_critF_atTop hw).eventually (eventually_lt_nhds (by linarith))
  obtain ⟨lam, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
  exact ⟨lam, h3, h2⟩

/-! ### The theorem -/

/-- **Main theorem.** Garbling for every prior and all costs, shrinking consideration sets for
every prior and all costs, and `G(w) ≤ 2` are equivalent. -/
theorem nesting_tfae (hw : ∀ x, 0 < w x) :
    [GarblingNested w, SupportNested w, weightGap w ≤ 2].TFAE := by
  have suff : weightGap w ≤ 2 → ∀ μ, IsPrior μ → ∀ lam lam', 0 < lam → lam < lam' →
      ∀ Q Q', IsOptimal w μ lam Q → IsOptimal w μ lam' Q' →
        Garbles Q Q' ∧ ∀ a, 0 < marginal μ Q' a → 0 < marginal μ Q a :=
    fun hG μ hμ lam lam' hl h Q Q' hQ hQ' => nested_of_critF_nonneg hw hμ hl h
      (fun t ht => (critF_pos_of_weightGap_le hw hG (hl.trans ht.1)).le) hQ hQ'
  tfae_have 3 → 1 := fun hG μ hμ lam hl lam' _ h Q Q' hQ hQ' =>
    (suff hG μ hμ lam lam' hl h Q Q' hQ hQ').1
  tfae_have 3 → 2 := fun hG μ hμ lam lam' hl h Q Q' hQ hQ' =>
    (suff hG μ hμ lam lam' hl h Q Q' hQ hQ').2
  tfae_have 1 → 3 := by
    intro hg
    by_contra hG
    obtain ⟨lam, hl, hF⟩ := exists_critF_neg hw (not_le.1 hG)
    refine not_garblingOn_of_critF_neg hw hl (lt_add_one lam) hF ?_
    exact fun μ hμ a ha b hb => hg μ hμ a (hl.trans_le ha.1) b (hl.trans_le hb.1)
  tfae_have 2 → 3 := by
    intro hs
    by_contra hG
    obtain ⟨lam, hl, hF⟩ := exists_critF_neg hw (not_le.1 hG)
    exact not_supportNested_of_critF_neg hw hl hF hs
  tfae_finish

/-! ### Threshold and interval form -/

lemma coe_le_lamStar {l : ℝ} (hl : 0 < l) (hF : 0 ≤ critF w l) : (l : EReal) ≤ lamStar w :=
  le_sSup ⟨l, ⟨hl, hF⟩, rfl⟩

lemma critF_neg_of_lamStar_lt {l : ℝ} (hl : 0 < l) (h : lamStar w < (l : EReal)) :
    critF w l < 0 :=
  lt_of_not_ge fun hF => absurd (coe_le_lamStar hl hF) (not_le.2 h)

lemma critF_pos_of_lt_lamStar (hw : ∀ x, 0 < w x) {t : ℝ} (ht : 0 < t)
    (h : (t : EReal) < lamStar w) : 0 < critF w t := by
  obtain ⟨_, ⟨u, ⟨hu, hF⟩, rfl⟩, htu⟩ := lt_sSup_iff.1 h
  exact hF.trans_lt (strictAntiOn_critF hw ht hu (EReal.coe_lt_coe_iff.1 htu))

/-- The threshold is positive. -/
theorem lamStar_pos (hw : ∀ x, 0 < w x) : 0 < lamStar w := by
  have h1 := (tendsto_critF_zero hw).eventually_ge_atTop 0
  obtain ⟨l, hF, hl⟩ := (h1.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  exact lt_of_lt_of_le (EReal.coe_pos.2 hl) (coe_le_lamStar hl hF)

/-- The threshold is infinite exactly when `G ≤ 2`. -/
theorem lamStar_eq_top_iff (hw : ∀ x, 0 < w x) : lamStar w = ⊤ ↔ weightGap w ≤ 2 := by
  constructor
  · intro h
    by_contra hG
    obtain ⟨l, hl, hF⟩ := exists_critF_neg hw (not_le.1 hG)
    have := critF_pos_of_lt_lamStar hw hl (h ▸ EReal.coe_lt_top l)
    linarith
  · intro hG
    refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
    have h1 : 0 < max y 0 + 1 := by have := le_max_right y 0; linarith
    refine lt_of_lt_of_le ?_ (coe_le_lamStar h1 (critF_pos_of_weightGap_le hw hG h1).le)
    have := le_max_left y 0
    exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- If `G > 2`, the threshold is the zero of `F`. -/
theorem exists_threshold (hw : ∀ x, 0 < w x) (hG : 2 < weightGap w) :
    ∃ L : ℝ, 0 < L ∧ critF w L = 0 ∧ lamStar w = (L : EReal) := by
  obtain ⟨b, hb, hFb⟩ := exists_critF_neg hw hG
  have h1 := (tendsto_critF_zero hw).eventually_ge_atTop 0
  have h2 : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨a, hFa, ha⟩ := (h1.and h2).exists
  have hcont : ContinuousOn (critF w) (Set.Icc a b) :=
    (continuousOn_critF hw).mono fun t ht => ha.1.trans_le ht.1
  obtain ⟨L, hL, hFL⟩ := intermediate_value_Icc' ha.2.le hcont ⟨hFb.le, hFa⟩
  have hL0 : 0 < L := ha.1.trans_le hL.1
  refine ⟨L, hL0, hFL, le_antisymm (sSup_le ?_) (coe_le_lamStar hL0 hFL.ge)⟩
  rintro _ ⟨u, ⟨hu, hFu⟩, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h => ?_)
  have := strictAntiOn_critF hw hL0 hu h
  linarith

/-- **Interval form.** For a nondegenerate interval `I` of positive costs, garbling holds on `I`
for every prior if and only if `I` lies below the threshold. -/
theorem garblingOn_iff_le_lamStar (hw : ∀ x, 0 < w x) {I : Set ℝ} (hI : I ⊆ Set.Ioi 0)
    (hconn : I.OrdConnected) (hnt : I.Nontrivial) :
    GarblingOn w I ↔ ∀ l ∈ I, (l : EReal) ≤ lamStar w := by
  constructor
  · intro hg l hl
    by_contra hcon
    rw [not_le] at hcon
    have hl0 : 0 < l := hI hl
    have key : ∀ p q : ℝ, p ∈ I → q ∈ I → p < q → critF w p < 0 → False := by
      intro p q hp hq hpq hF
      refine not_garblingOn_of_critF_neg hw (hI hp) hpq hF ?_
      intro μ hμ a ha b hb
      exact hg μ hμ a (hconn.out hp hq ha) b (hconn.out hp hq hb)
    obtain ⟨q, hq, hql⟩ := hnt.exists_ne l
    rcases lt_or_gt_of_ne hql with h | h
    · obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
      have hrl : r < l := EReal.coe_lt_coe_iff.1 hr2
      set p := max r q with hp
      have hpl : p < l := max_lt hrl h
      have hpI : p ∈ I := hconn.out hq hl ⟨le_max_right _ _, hpl.le⟩
      have hstar : lamStar w < (p : EReal) :=
        lt_of_lt_of_le hr1 (EReal.coe_le_coe_iff.2 (le_max_left _ _))
      exact key p l hpI hl hpl (critF_neg_of_lamStar_lt (hI hpI) hstar)
    · exact key l q hl hq h (critF_neg_of_lamStar_lt hl0 hcon)
  · intro h μ hμ l hl l' hl' hll Q Q' hQ hQ'
    refine (nested_of_critF_nonneg hw hμ (hI hl) hll (fun t ht => ?_) hQ hQ').1
    have ht0 : 0 < t := lt_trans (hI hl) ht.1
    exact (critF_pos_of_lt_lamStar hw ht0
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ht.2) (h l' hl'))).le

/-! ### Corollaries -/

/-- Property (3) written as a sum of weight ratios. -/
lemma weightGap_le_two_iff :
    weightGap w ≤ 2 ↔ (Fintype.card ι : ℝ) - 2 ≤ ∑ x, minWeight w / w x := by
  unfold weightGap
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

/-- Each heavier state contributes less than one to `G`. -/
lemma weightGap_le_card_heavy (hw : ∀ x, 0 < w x) :
    weightGap w ≤ (univ.filter fun x => minWeight w < w x).card := by
  unfold weightGap
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 := div_pos (minWeight_pos hw) (hw x)
  split_ifs with h
  · linarith
  · have : minWeight w = w x := le_antisymm (minWeight_le x) (not_lt.1 h)
    rw [this, div_self (hw x).ne', sub_self]

theorem nested_of_at_most_two_heavier (hw : ∀ x, 0 < w x)
    (h : (univ.filter fun x => minWeight w < w x).card ≤ 2) :
    GarblingNested w ∧ SupportNested w := by
  have hG : weightGap w ≤ 2 := (weightGap_le_card_heavy hw).trans (by exact_mod_cast h)
  exact ⟨((nesting_tfae hw).out 3 1).1 hG, ((nesting_tfae hw).out 3 2).1 hG⟩

theorem nested_of_card_le_three (hw : ∀ x, 0 < w x) (h : Fintype.card ι ≤ 3) :
    GarblingNested w ∧ SupportNested w := by
  obtain ⟨m, hm⟩ := exists_minWeight (w := w)
  refine nested_of_at_most_two_heavier hw ?_
  have hsub : (univ.filter fun x => minWeight w < w x) ⊆ univ.erase m := by
    intro x hx
    refine mem_erase.2 ⟨fun hxm => ?_, mem_univ x⟩
    rw [hxm] at hx
    exact (mem_filter.1 hx).2.ne' hm
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_univ m), card_univ] at this
  omega

theorem nested_of_equal_weights (hw : ∀ x, 0 < w x) (h : ∀ x y, w x = w y) :
    GarblingNested w ∧ SupportNested w := by
  obtain ⟨m, hm⟩ := exists_minWeight (w := w)
  refine nested_of_at_most_two_heavier hw ?_
  have : (univ.filter fun x => minWeight w < w x) = ∅ := by
    refine filter_eq_empty_iff.2 fun x _ => ?_
    rw [h x m, hm]
    exact lt_irrefl _
  rw [this]
  simp

end Weights

/-- For every number of states `n ≥ 4` there are weights for which both properties fail. -/
theorem failure_of_four_le (n : ℕ) (hn : 4 ≤ n) :
    ∃ w : Fin n → ℝ, (∀ x, 0 < w x) ∧ ¬ GarblingNested w ∧ ¬ SupportNested w := by
  have : NeZero n := ⟨by omega⟩
  set w : Fin n → ℝ := fun x => if x = 0 then 1 else 10 with hwdef
  have hw : ∀ x, 0 < w x := fun x => by simp only [hwdef]; split_ifs <;> norm_num
  have hmin : minWeight w = 1 := by
    refine le_antisymm ((minWeight_le 0).trans_eq (ite_eq_left rfl)) (le_inf' _ _ fun x _ => ?_)
    simp only [hwdef]; split_ifs <;> norm_num
  have hG : 2 < weightGap w := by
    have hterm : ∀ x, 1 - minWeight w / w x = if x = 0 then 0 else (9/10 : ℝ) := by
      intro x
      rw [hmin]
      simp only [hwdef]
      split_ifs <;> norm_num
    unfold weightGap
    simp_rw [hterm]
    rw [← Finset.sum_erase_add univ _ (mem_univ (0 : Fin n))]
    have h1 : ∑ x ∈ univ.erase (0 : Fin n), (if x = 0 then 0 else (9/10 : ℝ))
        = ∑ x ∈ univ.erase (0 : Fin n), (9/10 : ℝ) :=
      Finset.sum_congr rfl fun x hx => ite_eq_right (mem_erase.1 hx).1
    rw [h1, ite_eq_left rfl, add_zero, Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (3:ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    linarith
  refine ⟨w, hw, fun h => ?_, fun h => ?_⟩
  · exact absurd (((nesting_tfae hw).out 1 3).1 h) (not_le.2 hG)
  · exact absurd (((nesting_tfae hw).out 2 3).1 h) (not_le.2 hG)

/-! ### An explicit failure with four states -/

/-- Weights of the example. -/
noncomputable def exW : Fin 4 → ℝ := ![1/20, 1/2, 1/2, 1/2]

/-- Prior of the example: `μ x = (s_x + 1/4) / (1 + ∑ s)`, with `s_x = s(w_x)`. -/
noncomputable def exMu (x : Fin 4) : ℝ := (sfun (exW x) + 1/4) / (1 + ∑ y, sfun (exW y))

lemma sfun_bounds {y lo hi : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hU : (∑ m ∈ range 7, y ^ m / m.factorial) - 1
      + y ^ 7 * (7 + 1) / ((Nat.factorial 7 : ℝ) * 7) ≤ 1 / lo)
    (hL : 1 / hi ≤ (∑ m ∈ range 7, y ^ m / m.factorial) - 1) (hlo0 : 0 < lo) (hhi0 : 0 < hi) :
    lo ≤ sfun y ∧ sfun y ≤ hi := by
  have h1 := Real.exp_bound' hy0.le hy1 (n := 7) (by norm_num)
  have h2 := Real.sum_le_exp_of_nonneg hy0.le 7
  have h3 := exp_sub_one_pos hy0
  push_cast at h1
  unfold sfun
  constructor
  · rw [le_div_iff₀ h3]
    have h4 : exp y - 1 ≤ 1 / lo := by linarith
    rw [le_div_iff₀ hlo0] at h4
    linarith
  · rw [div_le_iff₀ h3]
    have h4 : 1 / hi ≤ exp y - 1 := by linarith
    rw [div_le_iff₀ hhi0] at h4
    linarith

/-- With weights `(1/20, 1/2, 1/2, 1/2)` and the prior `exMu`, the choice at cost `21/20` is not a
garbling of the choice at cost `1`. -/
theorem explicit_failure :
    (∀ x, 0 < exW x) ∧ IsPrior exMu ∧
      (∃ Q, IsOptimal exW exMu 1 Q) ∧ (∃ Q', IsOptimal exW exMu (21/20) Q') ∧
      ∀ Q Q', IsOptimal exW exMu 1 Q → IsOptimal exW exMu (21/20) Q' → ¬ Garbles Q Q' := by
  have hw : ∀ x, 0 < exW x := fun x => by fin_cases x <;> norm_num [exW]
  have hl : (0:ℝ) < 21/20 := by norm_num
  have b1 : (19504/1000 : ℝ) ≤ sfun (1/20) ∧ sfun (1/20) ≤ 195042/10000 := by
    refine sfun_bounds (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
      (by norm_num) <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have b2 : (15414/10000 : ℝ) ≤ sfun (1/2) ∧ sfun (1/2) ≤ 15415/10000 := by
    refine sfun_bounds (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
      (by norm_num) <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have b3 : (20503/1000 : ℝ) ≤ sfun (1/21) ∧ sfun (1/21) ≤ 205042/10000 := by
    refine sfun_bounds (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
      (by norm_num) <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have b4 : (16394/10000 : ℝ) ≤ sfun (10/21) ∧ sfun (10/21) ≤ 16397/10000 := by
    refine sfun_bounds (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
      (by norm_num) <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  set t := sfun (1/20) with ht
  set u := sfun (1/2) with hu
  set t' := sfun (1/21) with ht'
  set u' := sfun (10/21) with hu'
  have e0 : sfun (exW 0) = t := rfl
  have e1 : sfun (exW 1) = u := rfl
  have e2 : sfun (exW 2) = u := rfl
  have e3 : sfun (exW 3) = u := rfl
  have f0 : sfun (exW 0 / (21/20)) = t' := by rw [ht']; congr 1; norm_num [exW]
  have f1 : sfun (exW 1 / (21/20)) = u' := by rw [hu']; congr 1; norm_num [exW]
  have f2 : sfun (exW 2 / (21/20)) = u' := by rw [hu']; congr 1; norm_num [exW]
  have f3 : sfun (exW 3 / (21/20)) = u' := by
    rw [hu']; congr 1
    show (1/2 : ℝ) / (21/20) = 10/21
    norm_num
  have ht0 : 0 < t := by linarith [b1.1]
  have hu0 : 0 < u := by linarith [b2.1]
  have ht'0 : 0 < t' := by linarith [b3.1]
  have hu'0 : 0 < u' := by linarith [b4.1]
  set D := 1 + t + 3 * u with hD
  set D' := 1 + t' + 3 * u' with hD'
  have hD0 : 0 < D := by rw [hD]; linarith
  have hD'0 : 0 < D' := by rw [hD']; linarith
  have hsum : 1 + ∑ y, sfun (exW y) = D := by
    rw [Fin.sum_univ_four, e0, e1, e2, e3, hD]; ring
  have hmu : ∀ x, exMu x = (sfun (exW x) + 1/4) / D := fun x => by rw [exMu, hsum]
  have hμ : IsPrior exMu := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [hmu]
      exact div_pos (add_pos (sfun_pos (hw x)) (by norm_num)) hD0
    · simp_rw [hmu]
      rw [← Finset.sum_div, div_eq_one_iff_eq hD0.ne', Fin.sum_univ_four, e0, e1, e2, e3, hD]
      ring
  -- the two levels
  have hmin : t' / D' < t / D := by
    rw [div_lt_div_iff₀ hD'0 hD0]
    have h1 : t' * (1 + 3 * u) ≤ 205042/10000 * (1 + 3 * (15415/10000)) :=
      mul_le_mul b3.2 (by linarith [b2.2]) (by linarith) (by norm_num)
    have h2 : 19504/1000 * (1 + 3 * (16394/10000)) ≤ t * (1 + 3 * u') :=
      mul_le_mul b1.1 (by linarith [b4.1]) (by norm_num) ht0.le
    have h3 : (205042/10000 : ℝ) * (1 + 3 * (15415/10000))
        < 19504/1000 * (1 + 3 * (16394/10000)) := by norm_num
    rw [hD, hD']
    nlinarith
  have hheavy : u' / D' ≤ (u + 1/4) / D := by
    rw [div_le_div_iff₀ hD'0 hD0]
    have h1 : u' * D ≤ 16397/10000 * (1 + 195042/10000 + 3 * (15415/10000)) :=
      mul_le_mul b4.2 (by rw [hD]; linarith [b1.2, b2.2]) hD0.le (by norm_num)
    have h2 : (15414/10000 + 1/4) * (1 + 20503/1000 + 3 * (16394/10000)) ≤ (u + 1/4) * D' :=
      mul_le_mul (by linarith [b2.1]) (by rw [hD']; linarith [b3.1, b4.1]) (by norm_num)
        (by linarith)
    refine h1.trans (le_trans ?_ h2)
    norm_num
  have le1 : ∀ x, sfun (exW x) / D ≤ exMu x := fun x => by
    rw [hmu]
    exact div_le_div_of_nonneg_right (by linarith) hD0.le
  have le2 : ∀ x, sfun (exW x / (21/20)) / D' ≤ exMu x := by
    intro x
    fin_cases x
    · show sfun (exW 0 / (21/20)) / D' ≤ exMu 0
      rw [f0]; exact hmin.le.trans (e0 ▸ le1 0)
    · show sfun (exW 1 / (21/20)) / D' ≤ exMu 1
      rw [f1, hmu, e1]; exact hheavy
    · show sfun (exW 2 / (21/20)) / D' ≤ exMu 2
      rw [f2, hmu, e2]; exact hheavy
    · show sfun (exW 3 / (21/20)) / D' ≤ exMu 3
      rw [f3, hmu, e3]; exact hheavy
  have z1 : ∀ x, min (exMu x) (1 / D * sfun (exW x / 1)) = sfun (exW x) / D := fun x => by
    rw [div_one, one_div_mul_eq_div]; exact min_eq_right (le1 x)
  have z2 : ∀ x, min (exMu x) (1 / D' * sfun (exW x / (21/20))) = sfun (exW x / (21/20)) / D' :=
    fun x => by rw [one_div_mul_eq_div]; exact min_eq_right (le2 x)
  have hc : IsLevel exW exMu 1 (1 / D) := by
    refine ⟨one_div_pos.2 hD0, ?_⟩
    simp_rw [z1]
    rw [← Finset.sum_div, ← add_div, hsum, div_self hD0.ne']
  have hc' : IsLevel exW exMu (21/20) (1 / D') := by
    refine ⟨one_div_pos.2 hD'0, ?_⟩
    simp_rw [z2]
    have : 1 + ∑ y, sfun (exW y / (21/20)) = D' := by
      rw [Fin.sum_univ_four, f0, f1, f2, f3, hD']; ring
    rw [← Finset.sum_div, ← add_div, this, div_self hD'0.ne']
  refine ⟨hw, hμ, ⟨_, (isOptimal_iff_eq_closedQ hw hμ one_pos hc _).2 rfl⟩,
    ⟨_, (isOptimal_iff_eq_closedQ hw hμ hl hc' _).2 rfl⟩, fun Q Q' hQ hQ' hg => ?_⟩
  rw [isOptimal_iff_eq_closedQ hw hμ one_pos hc] at hQ
  rw [isOptimal_iff_eq_closedQ hw hμ hl hc'] at hQ'
  subst hQ hQ'
  have hP : 0 < closedP exW exMu (21/20) (1 / D') 1 := by
    refine div_pos (sub_pos.2 ?_) hc'.1
    rw [floorz, z2, f1, hmu, e1, div_lt_div_iff₀ hD'0 hD0]
    have h1 : u' * D ≤ 16397/10000 * (1 + 195042/10000 + 3 * (15415/10000)) :=
      mul_le_mul b4.2 (by rw [hD]; linarith [b1.2, b2.2]) hD0.le (by norm_num)
    have h2 : (15414/10000 + 1/4) * (1 + 20503/1000 + 3 * (16394/10000)) ≤ (u + 1/4) * D' :=
      mul_le_mul (by linarith [b2.1]) (by rw [hD']; linarith [b3.1, b4.1]) (by norm_num)
        (by linarith)
    refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
    norm_num
  have h := floorz_le_of_garbles hμ hc hc' hg (x := 0) (b := 1) (by decide) hP
  rw [floorz, floorz, z1, z2, f0, e0] at h
  exact absurd h (not_le.2 hmin)

end AppliedTheorems.AttentionNesting
