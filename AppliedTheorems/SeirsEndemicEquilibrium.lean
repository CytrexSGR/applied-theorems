import Mathlib

/-!
# A SEIRS epidemic model with varying population: one endemic equilibrium, locally stable

## Source

Florin Avram, Rim Adenane and Andrei Halanay, *New results and open questions for SIR-PH
epidemic models with linear birth rate, loss of immunity, vaccination, and disease and
vaccination fatalities*, arXiv:2205.03700 (version 1); journal version in Symmetry 14 (2022),
995. Section 5.2, "Conjecture for the SEIRS model": the endemic point is unique and locally
stable when `R0 > 1`, "even for SEIRS, with `beta_e = e_r = 0`, `gamma_s >= 0`,
`gamma_r >= 0`". The authors add that this must be viewed as an open problem even when also
`gamma_s = 0`.

## The model

Fractions `s, e, i, r` of a population (susceptible, exposed, infectious, removed) with
`s + e + i + r = 1`. Rates, with the symbol of the source in brackets: `lam` birth (Lambda),
`gs` vaccination (gamma_s), `gr` loss of immunity (gamma_r), `ge` progression from exposed to
infectious (gamma_e), `g` recovery (gamma), `d` extra death rate of the infectious (delta),
`beta` transmission (beta_i). The source takes `g > 0` and the other rates nonnegative
(Section 2). The four equations are `fullField`; `field` is the system for `(s, e, i)`
obtained with `r = 1 - s - e - i`. The reproduction number `R0` is
`(lam+gr)/(lam+gr+gs) * beta*ge / ((lam+ge)*(lam+g+d))`.

The source assumes `lam + gr + gs != 0`. Lean sets `0/0 = 0`, so in the excluded case `R0` is
`0` here and `R0 > 1` is never true (see `degenerate_case`).

An *endemic equilibrium* (`IsEndemic`) is a zero of the four equations with
`s + e + i + r = 1` and all four fractions strictly positive.

## What is proved

Throughout, all rates are nonnegative and `beta > 0` (`Admissible`).

* `seirs_conjecture`: if `g > 0` and `R0 > 1`, there is exactly one endemic equilibrium; at
  every endemic equilibrium all complex eigenvalues of the Jacobian of `(s, e, i)` have
  negative real part; and there are `rho, C, k > 0` such that every solution of the
  `(s, e, i)` system on an interval `[0, T]` that starts within `rho` of it (largest
  coordinate difference) satisfies `dist(t) <= C * exp(-k t) * dist(0)` on `[0, T]`.
* `existsUnique_endemic`: the existence and uniqueness part alone (`g > 0`, `R0 > 1`).
* `existsUnique_endemic_infectious`: for `g > 0` and `R0 > 1` there is also exactly one
  equilibrium among all points with `s, e, r >= 0`, `i > 0` and sum one. So the other reading
  of "endemic", infection present, gives the same point.
* `endemic_eigenvalues_re_neg`: the eigenvalue statement at every endemic equilibrium. It
  needs neither `R0 > 1` nor `g > 0`. `hasFDerivAt_field` shows that `jac` is the derivative
  of `field`.
* `endemic_locally_exp_stable`: the nonlinear estimate above at every endemic equilibrium,
  again without assuming `R0 > 1` or `g > 0`.
* `infectious_eq_of_monotone`: a short second proof that two endemic equilibria have the same
  `i` when `g > 0`, `ge > 0` and either `gs = 0` or `gr <= ge`. There the equation for `i`
  is a strictly increasing function (`equilibrium_function_strictMono`).
* `example_nonvacuous`: the hypotheses can be met.
* `no_endemic_counterexample`, `no_endemic_no_recovery`, `degenerate_case`: examples showing
  what happens outside the assumptions of the source. With `g = 0` there are parameters with
  `R0 = 4` and `R0 = 5` that have no endemic equilibrium.

## What is refuted

Nothing. The source requires `g > 0`, so the examples with `g = 0` are not counterexamples to
its conjecture. They only show that this assumption cannot be dropped.

## What is not proved

* That a solution starting near the equilibrium exists for all `t >= 0`. The estimate is
  about solutions on a given interval `[0, T]`; the usual continuation argument that gives
  global existence is not formalised.
* Stability in all four variables off the plane `s + e + i + r = 1`. The difference of the sum
  from one changes at the rate `d*i - lam`, which can be positive. The source works on the
  plane, as here.
* Global stability, which the conjecture does not ask for.
* The more general model of the source with `beta_e > 0` or `e_r > 0`.

## Proof idea

Write `q = d*i`, `a = lam+ge-q`, `b = lam+g+d-q`, `c = lam+gr-q`, `m = beta*i`, `n = m-q`,
`al = ge-q`. At an endemic point `al*e = i*(lam+g+d*(s+r))`, `n*s = lam*e + i*(lam+g+d*r)` and
`c*r = gs*s + g*i`. These give `lam*q <= n*al` and `q*gs <= n*c`. In these variables the three
coefficients of the characteristic polynomial satisfy the Routh-Hurwitz conditions by short
positive combinations. For the nonlinear step a quadratic Lyapunov function is written down
from `x`, `Ax`, `A^2 x` and the Cayley-Hamilton identity. Uniqueness: the determinant of the
Jacobian equals `i * F'(i)`, where `F` is the cubic whose roots give the equilibria, so
`F' < 0` at every admissible root, which a cubic cannot do at two different roots without
doing the opposite in between. Existence is the intermediate value theorem.

## Known before

Large parts of the statement were known.

* D. Greenhalgh, Math. Comput. Modelling 25 (1997), 85-107, Theorem 2.3. According to the
  source it gives uniqueness for `R0 > 1` when `gr <= min(ge, g)`, with vaccination. Later
  authors report that it also gives existence, and local stability when immunity lasts longer
  than the latent and infectious stages. This is second-hand; the paper was not read.
* M. Y. Li, J. R. Graef, L. Wang and J. Karsai, Math. Biosci. 160 (1999), 191-213, Theorems
  4.1 and 5.2: existence, uniqueness and local stability for `gr = gs = 0` (with births). See
  also M. Y. Li and L. Wang, *A criterion for stability of matrices*, Theorem 5.4.
* C. Sun and Y.-H. Hsieh, Appl. Math. Model. 34 (2010), 2685-2697: `gr = 0` with vaccination,
  under additional conditions. The source (Proposition 5) proves existence and uniqueness for
  `gr = 0` without them. S. Sun, Int. J. Math. Anal. 6 (2012), 1985-1995, also has
  conditional results for this case.
* G. Lu and Z. Lu, Math. Biosci. 296 (2018), 17-25, claim global stability of the endemic
  equilibrium, when it is unique, for SEIRS with disease deaths and loss of immunity. The
  source states that their equation (3.28) is wrong. Only the abstract was read.
* T. Britton and D. Ouedraogo, arXiv:1703.09581, state existence and uniqueness for `gs = 0`
  as believed but not proved.

A short, non-systematic search found no complete earlier proof for all `gr, gs >= 0`. No
claim of priority is made. Uniqueness is elementary when `gs = 0` or `gr <= ge`.
-/

namespace AppliedTheorems.SeirsEndemicEquilibrium

/-- The seven rate constants. -/
structure Params where
  lam : ℝ
  gs : ℝ
  gr : ℝ
  ge : ℝ
  g : ℝ
  d : ℝ
  beta : ℝ

/-- All rates are nonnegative and the transmission rate is positive. -/
structure Admissible (P : Params) : Prop where
  lam : 0 ≤ P.lam
  gs : 0 ≤ P.gs
  gr : 0 ≤ P.gr
  ge : 0 ≤ P.ge
  g : 0 ≤ P.g
  d : 0 ≤ P.d
  beta : 0 < P.beta

/-- Right hand side of the four equations of the model, in the order `s, e, i, r`. -/
def fullField (P : Params) (s e i r : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (P.lam - s * (P.beta * i + P.gs + P.lam) + P.gr * r + P.d * s * i,
   P.beta * s * i - (P.lam + P.ge) * e + P.d * e * i,
   P.ge * e - (P.lam + P.g + P.d) * i + P.d * i * i,
   P.gs * s + P.g * i - (P.gr + P.lam) * r + P.d * i * r)

/-- An endemic equilibrium: a fixed point of the four equations, on the simplex, with all
four fractions strictly positive. -/
structure IsEndemic (P : Params) (s e i r : ℝ) : Prop where
  spos : 0 < s
  epos : 0 < e
  ipos : 0 < i
  rpos : 0 < r
  total : s + e + i + r = 1
  fixed : fullField P s e i r = (0, 0, 0, 0)

/-- The reduced system in `(s, e, i)`, with `r = 1 - s - e - i`. -/
def field (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.lam - x 0 * (P.beta * x 2 + P.gs + P.lam) + P.gr * (1 - x 0 - x 1 - x 2)
      + P.d * x 0 * x 2,
    P.beta * x 0 * x 2 - (P.lam + P.ge) * x 1 + P.d * x 1 * x 2,
    P.ge * x 1 - (P.lam + P.g + P.d) * x 2 + P.d * x 2 * x 2]

/-- The Jacobian matrix of the reduced system. -/
def jac (P : Params) (s e i : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(P.beta * i + P.gs + P.lam + P.gr) + P.d * i, -P.gr, -(P.beta * s) + P.d * s - P.gr;
     P.beta * i, -(P.lam + P.ge) + P.d * i, P.beta * s + P.d * e;
     0, P.ge, -(P.lam + P.g + P.d) + 2 * P.d * i]

/-- `jac` is the derivative of `field`. -/
theorem hasFDerivAt_field (P : Params) (x : Fin 3 → ℝ) :
    HasFDerivAt (field P)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac P (x 0) (x 1) (x 2)))) x := by
  have h : ∀ k : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x :=
    fun k => hasFDerivAt_apply k x
  rw [hasFDerivAt_pi']
  intro k
  fin_cases k
  · have := (((hasFDerivAt_const P.lam x).sub
        ((h 0).mul ((((h 2).const_mul P.beta).add_const P.gs).add_const P.lam))).add
        ((((((hasFDerivAt_const (1 : ℝ) x).sub (h 0)).sub (h 1)).sub (h 2))).const_mul P.gr)).add
        (((h 0).const_mul P.d).mul (h 2))
    refine this.congr_fderiv ?_
    ext v
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have := ((((h 0).const_mul P.beta).mul (h 2)).sub ((h 1).const_mul (P.lam + P.ge))).add
        (((h 1).const_mul P.d).mul (h 2))
    refine this.congr_fderiv ?_
    ext v
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have := (((h 1).const_mul P.ge).sub ((h 2).const_mul (P.lam + P.g + P.d))).add
        (((h 2).const_mul P.d).mul (h 2))
    refine this.congr_fderiv ?_
    ext v
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Routh-Hurwitz criterion for a monic cubic. -/
theorem cubic_hurwitz (a1 a2 a3 : ℝ) (h1 : 0 < a1) (h3 : 0 < a3) (h : a3 < a1 * a2)
    (z : ℂ) (hz : z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) = 0) : z.re < 0 := by
  have h2 : 0 < a2 := pos_of_mul_pos_right (h3.trans h) h1.le
  obtain ⟨x, y⟩ := z
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hre him
  change x < 0
  by_contra hx
  rw [not_lt] at hx
  by_cases hy : y = 0
  · subst hy
    have : 0 < x * x * x + a1 * (x * x) + a2 * x + a3 := by positivity
    nlinarith
  · have hy2 : y * y = 3 * x * x + 2 * a1 * x + a2 := by
      have : y * (3 * x * x + 2 * a1 * x + a2 - y * y) = 0 := by linear_combination him
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hy
      · linarith
    have key : 8 * (x * x * x) + 8 * a1 * (x * x) + (2 * a2 + 2 * a1 * a1) * x
        + (a1 * a2 - a3) = 0 := by
      linear_combination (-1 : ℝ) * hre - (3 * x + a1) * hy2
    have : 0 ≤ 8 * (x * x * x) + 8 * a1 * (x * x) + (2 * a2 + 2 * a1 * a1) * x := by positivity
    linarith

/-- First coefficient of the characteristic polynomial. -/
def c1 (P : Params) (s e i : ℝ) : ℝ :=
  -(jac P s e i 0 0 + jac P s e i 1 1 + jac P s e i 2 2)

/-- Second coefficient: sum of the principal minors of size two. -/
def c2 (P : Params) (s e i : ℝ) : ℝ :=
  (jac P s e i 0 0 * jac P s e i 1 1 - jac P s e i 0 1 * jac P s e i 1 0)
  + (jac P s e i 0 0 * jac P s e i 2 2 - jac P s e i 0 2 * jac P s e i 2 0)
  + (jac P s e i 1 1 * jac P s e i 2 2 - jac P s e i 1 2 * jac P s e i 2 1)

/-- Third coefficient: minus the determinant. -/
def c3 (P : Params) (s e i : ℝ) : ℝ := -(jac P s e i).det

theorem charpoly_root (P : Params) (s e i : ℝ) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ ((jac P s e i).map (algebraMap ℝ ℂ))) :
    μ ^ 3 + (c1 P s e i : ℂ) * μ ^ 2 + (c2 P s e i : ℂ) * μ + (c3 P s e i : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, Matrix.det_fin_three] at hμ
  simp [Matrix.scalar_apply, Matrix.map_apply, c1, c2, c3,
    Matrix.det_fin_three] at hμ ⊢
  linear_combination hμ

set_option maxHeartbeats 1600000 in
/-- The three Routh-Hurwitz inequalities, in the variables explained in the module docstring. -/
theorem hurwitz_ineq {lam g gs gr ge d beta s e i r : ℝ}
    (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hgs : 0 ≤ gs) (hgr : 0 ≤ gr) (hd : 0 ≤ d) (hb : 0 < beta)
    (hs : 0 < s) (he : 0 < e) (hi : 0 < i) (hr : 0 < r) (ht : s + e + i + r = 1)
    (hE : beta * s * i = (lam + ge - d * i) * e)
    (hI : ge * e = (lam + g + d - d * i) * i)
    (hR : (lam + gr - d * i) * r = gs * s + g * i)
    {a b c n : ℝ} (ha : a = lam + ge - d * i) (hbb : b = lam + g + d - d * i)
    (hc : c = lam + gr - d * i) (hn : n = beta * i - d * i) :
    0 < n + gs + c + a + b ∧
    0 < -((n + d * i + gs + c) * (d * i) * (a + b)) + a * b * (beta * i - d * i)
        + beta * i * gr * (a + b - lam) ∧
    -((n + d * i + gs + c) * (d * i) * (a + b)) + a * b * (beta * i - d * i)
        + beta * i * gr * (a + b - lam)
      < (n + gs + c + a + b) *
        ((n + d * i + gs + c) * (a + b - d * i) - d * i * (a + b) + beta * i * gr) := by
  set al := ge - d * i with hal
  set q := d * i with hq
  have hq0 : 0 ≤ q := mul_nonneg hd hi.le
  have hab : a = lam + al := by rw [ha, hal]; ring
  have hapos : 0 < a := by
    have : 0 < a * e := by rw [ha, ← hE]; positivity
    exact pos_of_mul_pos_left this he.le
  have haleq : al * e = i * (lam + g + d * (s + r)) := by
    rw [hal, hq]
    linear_combination hI - d * i * ht
  have hbsum : b = lam + g + d * (s + e + r) := by
    rw [hbb, hq]
    linear_combination (-d) * ht
  have hal0 : 0 ≤ al := by
    have : 0 ≤ al * e := by rw [haleq]; positivity
    exact nonneg_of_mul_nonneg_left this he
  have hw : 0 < lam + g + d * r := by
    have h1 : 0 < a * e := mul_pos hapos he
    have h2 : a * e = lam * e + i * (lam + g + d * (s + r)) := by rw [hab, ← haleq]; ring
    by_contra hcon
    rw [not_lt] at hcon
    have hdr : 0 ≤ d * r := mul_nonneg hd hr.le
    have l0 : lam = 0 := le_antisymm (by linarith) hlam
    have g0 : g = 0 := le_antisymm (by linarith) hg
    have d0 : d = 0 := by
      have : d * r = 0 := le_antisymm (by linarith) hdr
      exact (mul_eq_zero.mp this).resolve_right hr.ne'
    rw [h2, l0, g0, d0] at h1
    simp at h1
  have hns : n * s = lam * e + i * (lam + g + d * r) := by
    have h2 : a * e = lam * e + i * (lam + g + d * (s + r)) := by rw [hab, ← haleq]; ring
    have h3 : beta * s * i = a * e := by rw [ha]; exact hE
    rw [hn, hq]
    linear_combination h3 + h2
  have hnpos : 0 < n := by
    have : 0 < n * s := by
      rw [hns]
      have := mul_pos hi hw
      have := mul_nonneg hlam he.le
      linarith
    exact pos_of_mul_pos_left this hs.le
  have hbpos : 0 < b := by
    have : d * r ≤ d * (s + e + r) := mul_le_mul_of_nonneg_left (by linarith) hd
    rw [hbsum]; linarith
  have hc0 : 0 ≤ c := by
    have : 0 ≤ c * r := by rw [hc, hR]; positivity
    exact nonneg_of_mul_nonneg_left this hr
  -- first key inequality: lam * q ≤ n * al
  have hP : lam * q ≤ n * al := by
    have h1 : lam * e ≤ n * s := by
      rw [hns]; have := mul_pos hi hw; linarith
    have h2 : i * (d * s) ≤ al * e := by
      rw [haleq]
      apply mul_le_mul_of_nonneg_left _ hi.le
      have := mul_nonneg hd hr.le
      nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity) (mul_nonneg hnpos.le hs.le)
    have h4 : lam * q * (e * s) ≤ n * al * (e * s) := by
      rw [hq]; linear_combination h3
    exact le_of_mul_le_mul_right h4 (mul_pos he hs)
  -- second key inequality: q * gs ≤ n * c
  have hEE : q * gs ≤ n * c := by
    have h1 : i * (d * r) ≤ n * s := by
      rw [hns]
      have := mul_nonneg hlam he.le
      have := mul_nonneg hi.le (add_nonneg hlam hg)
      linarith
    have h2 : gs * s ≤ c * r := by
      rw [hc, hR]; have := mul_nonneg hg hi.le; linarith
    have h3 := mul_le_mul h1 h2 (mul_nonneg hgs hs.le) (mul_nonneg hnpos.le hs.le)
    have h4 : q * gs * (r * s) ≤ n * c * (r * s) := by
      rw [hq]; linear_combination h3
    exact le_of_mul_le_mul_right h4 (mul_pos hr hs)
  set E := n * c - q * gs with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; linarith
  set b' := b - lam with hb'
  have hb'sum : b' = g + d * (s + e + r) := by rw [hb', hbsum]; ring
  have hb'0 : 0 ≤ b' := by rw [hb'sum]; positivity
  have hgam : gr = c + q - lam := by rw [hc]; ring
  have hbeta : beta * i = n + q := by rw [hn]; ring
  have hb2 : b = lam + b' := by rw [hb']; ring
  have h3eq : -((n + q + gs + c) * q * (a + b)) + a * b * (beta * i - q)
        + beta * i * gr * (a + b - lam)
      = n * al * b' + (al + b) * E - lam * q * (al + b + n + gs + c + q) := by
    rw [hbeta, hgam, hab, hEdef, hb2]; ring
  have h2eq : (n + q + gs + c) * (a + b - q) - q * (a + b) + beta * i * gr
      = (n * al - lam * q) + E + n * b + (gs + c) * (lam + al + b) := by
    rw [hbeta, hgam, hab, hEdef]; ring
  have h1pos : 0 < n + gs + c + a + b := by linarith
  refine ⟨h1pos, ?_, ?_⟩
  · rw [h3eq]
    -- the terms of `n * al * b'` that are needed
    have hnds : lam * (d * (e + i)) ≤ n * (d * s) := by
      have h1 : lam * (e + i) ≤ n * s := by
        rw [hns]
        have := mul_nonneg hi.le (add_nonneg hg (mul_nonneg hd hr.le))
        linarith
      have := mul_le_mul_of_nonneg_left h1 hd
      linear_combination this
    have hT1 : al * (lam * (d * (e + i))) ≤ al * (n * (d * s)) :=
      mul_le_mul_of_nonneg_left hnds hal0
    have hT2 : n * (d * e) * (i * (lam + d * s)) ≤ n * (d * e) * (al * e) := by
      apply mul_le_mul_of_nonneg_left
      · rw [haleq]
        apply mul_le_mul_of_nonneg_left _ hi.le
        have := mul_nonneg hd hr.le
        nlinarith
      · exact mul_nonneg hnpos.le (mul_nonneg hd he.le)
    have hT2' : n * (q * (lam + d * s)) ≤ al * (n * (d * e)) := by
      apply le_of_mul_le_mul_right _ he
      rw [hq]; linear_combination hT2
    -- the terms of `(al + b) * E` that are needed
    have hEc : lam * e * c ≤ E * s := by
      have h2 : gs * s ≤ c * r := by
        rw [hc, hR]; have := mul_nonneg hg hi.le; linarith
      have h4 : (lam * e * c) * r ≤ (E * s) * r := by
        have hx : E * s * r = (lam * e + i * (lam + g + d * r)) * c * r - q * gs * s * r := by
          rw [hEdef, ← hns]; ring
        rw [hx, hq]
        have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hd hi.le) hr.le)
        have h6 : 0 ≤ i * (lam + g) * (c * r) :=
          mul_nonneg (mul_nonneg hi.le (add_nonneg hlam hg)) (mul_nonneg hc0 hr.le)
        linear_combination h5 + h6
      exact le_of_mul_le_mul_right h4 hr
    have hEg : lam * i * gs ≤ E * r := by
      have h2 : gs * s ≤ c * r := by
        rw [hc, hR]; have := mul_nonneg hg hi.le; linarith
      have h4 : (lam * i * gs) * s ≤ (E * r) * s := by
        have hx : E * r * s = (lam * e + i * (lam + g + d * r)) * (c * r) - q * gs * s * r := by
          rw [hEdef, ← hns]; ring
        rw [hx, hq]
        have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hd hi.le) hr.le)
        have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hi.le hlam)
        have h7 : 0 ≤ (lam * e + i * g) * (c * r) :=
          mul_nonneg (add_nonneg (mul_nonneg hlam he.le) (mul_nonneg hi.le hg))
            (mul_nonneg hc0 hr.le)
        linear_combination h5 + h6 + h7
      exact le_of_mul_le_mul_right h4 hs
    have hT3 : lam * q * c ≤ al * E := by
      have h1 : i * (d * s) ≤ al * e := by
        rw [haleq]
        apply mul_le_mul_of_nonneg_left _ hi.le
        have := mul_nonneg hd hr.le
        nlinarith
      have h3 := mul_le_mul h1 hEc (mul_nonneg (mul_nonneg hlam he.le) hc0)
        (mul_nonneg hal0 he.le)
      have h4 : lam * q * c * (e * s) ≤ al * E * (e * s) := by
        rw [hq]; linear_combination h3
      exact le_of_mul_le_mul_right h4 (mul_pos he hs)
    have hT4 : lam * q * gs ≤ b * E := by
      have h1 : d * r ≤ b := by
        have : d * r ≤ d * (s + e + r) := mul_le_mul_of_nonneg_left (by linarith) hd
        rw [hbsum]; linarith
      have h3 := mul_le_mul h1 hEg (mul_nonneg (mul_nonneg hlam hi.le) hgs) hbpos.le
      have h4 : lam * q * gs * r ≤ b * E * r := by
        rw [hq]; linear_combination h3
      exact le_of_mul_le_mul_right h4 hr
    have hln : lam * q * n + lam * q * (d * (e + i)) ≤ al * (n * (d * e)) := by
      have h3 := mul_le_mul_of_nonneg_left hnds hq0
      linear_combination hT2' + h3
    have hale : al * (lam * (d * e)) = lam * q * (lam + g + d * (s + r)) := by
      have : al * (lam * (d * e)) = lam * d * (al * e) := by ring
      rw [this, haleq, hq]; ring
    have hmain : lam * q * (al + (lam + g + d) + n) + n * al * (g + d * r) ≤ n * al * b' := by
      have h1 : lam * q * al + al * (lam * (d * e)) ≤ al * (n * (d * s)) := by
        have : al * (lam * (d * (e + i))) = lam * q * al + al * (lam * (d * e)) := by
          rw [hq]; ring
        linarith only [this, hT1]
      have h2 : lam * q * (lam + g + d)
          = lam * q * (lam + g + d * (s + r)) + lam * q * (d * (e + i)) := by
        have : lam + g + d = lam + g + d * (s + r) + d * (e + i) := by
          linear_combination (-d) * ht
        rw [← mul_add, ← this]
      have hy : n * al * b' = al * (n * (d * s)) + al * (n * (d * e)) + n * al * (g + d * r) := by
        rw [hb'sum]; ring
      linarith only [h1, h2, hale, hln, hy]
    have hbq : al + b + n + gs + c + q = (al + (lam + g + d) + n) + c + gs := by
      rw [hbb]; ring
    rw [hbq]
    have hsplit : lam * q * (al + (lam + g + d) + n + c + gs)
        = lam * q * (al + (lam + g + d) + n) + lam * q * c + lam * q * gs := by ring
    rw [hsplit]
    have hsplit2 : (al + b) * E = al * E + b * E := by ring
    by_cases hgd : 0 < g + d * r
    · have halpos : 0 < al := by
        have : 0 < al * e := by
          rw [haleq]
          have := mul_nonneg hd hs.le
          exact mul_pos hi (by linarith)
        exact pos_of_mul_pos_left this he.le
      have := mul_pos (mul_pos hnpos halpos) hgd
      linarith only [this, hmain, hT3, hT4, hsplit2]
    · rw [not_lt] at hgd
      have hdr : 0 ≤ d * r := mul_nonneg hd hr.le
      have g0 : g = 0 := le_antisymm (by linarith) hg
      have d0 : d = 0 := by
        have : d * r = 0 := le_antisymm (by linarith) hdr
        exact (mul_eq_zero.mp this).resolve_right hr.ne'
      have q0 : q = 0 := by rw [hq, d0, zero_mul]
      have lpos : 0 < lam := by rw [g0, d0] at hw; simpa using hw
      have cpos : 0 < c := by rw [hc, q0]; linarith only [lpos, hgr]
      have Epos : 0 < E := by rw [hEdef, q0]; simpa using mul_pos hnpos cpos
      have b'0 : b' = 0 := by rw [hb'sum, g0, d0]; ring
      have := mul_pos (add_pos_of_nonneg_of_pos hal0 hbpos) Epos
      rw [q0, b'0]; linarith only [this]
  · rw [h3eq, h2eq]
    have hb'b : b' ≤ b := by rw [hb']; linarith
    have hX : 0 ≤ n * al - lam * q := by linarith
    have hY : 0 ≤ (gs + c) * (lam + al + b) :=
      mul_nonneg (add_nonneg hgs hc0) (by linarith)
    have hA : al + b + n ≤ n + gs + c + a + b := by rw [hab]; linarith
    have hB : E + n * b ≤ (n * al - lam * q) + E + n * b + (gs + c) * (lam + al + b) := by
      linarith
    have hnb : 0 < n * b := mul_pos hnpos hbpos
    have h1 := mul_le_mul hA hB (add_nonneg hE0 hnb.le) h1pos.le
    have h2 : n * al * b' ≤ n * al * b := mul_le_mul_of_nonneg_left hb'b (mul_nonneg hnpos.le hal0)
    have h3 : 0 ≤ lam * q * (al + b + n + gs + c + q) :=
      mul_nonneg (mul_nonneg hlam hq0) (by linarith)
    have h4 : 0 < n * (n * b) := mul_pos hnpos hnb
    have h5 : 0 ≤ n * E := mul_nonneg hnpos.le hE0
    have h6 : n * al * b' + (al + b) * E
        ≤ (n + gs + c + a + b) * ((n * al - lam * q) + E + n * b + (gs + c) * (lam + al + b)) := by
      have hx : (al + b + n) * (E + n * b) = (al + b) * E + n * al * b + n * E + n * (n * b)
          + n * b * b := by ring
      have hbb0 : 0 ≤ n * b * b := mul_nonneg hnb.le hbpos.le
      linarith only [h1, h2, h4, h5, hx, hbb0]
    have hbb1 : 0 < n * b * b := mul_pos hnb hbpos
    have h7 : n * al * b' + (al + b) * E
        < (n + gs + c + a + b) * ((n * al - lam * q) + E + n * b + (gs + c) * (lam + al + b)) := by
      have hx : (al + b + n) * (E + n * b) = (al + b) * E + n * al * b + n * E + n * (n * b)
          + n * b * b := by ring
      linarith only [h1, h2, h4, h5, hx, hbb1]
    linarith only [h7, h3]


/-- At every endemic equilibrium the three Routh-Hurwitz inequalities hold. -/
theorem endemic_coeffs {P : Params} (h : Admissible P) {s e i r : ℝ} (hq : IsEndemic P s e i r) :
    0 < c1 P s e i ∧ 0 < c3 P s e i ∧ c3 P s e i < c1 P s e i * c2 P s e i := by
  have hfix := hq.fixed
  simp only [fullField, Prod.mk.injEq] at hfix
  obtain ⟨-, f2, f3, f4⟩ := hfix
  have key := hurwitz_ineq (lam := P.lam) (g := P.g) (gs := P.gs) (gr := P.gr) (ge := P.ge)
    (d := P.d) (beta := P.beta) (s := s) (e := e) (i := i) (r := r)
    h.lam h.g h.gs h.gr h.d h.beta hq.spos hq.epos hq.ipos hq.rpos hq.total
    (by linear_combination f2) (by linear_combination f3) (by linear_combination -f4)
    rfl rfl rfl rfl
  have hE : P.beta * s * i = (P.lam + P.ge - P.d * i) * e := by linear_combination f2
  have hI : P.ge * e = (P.lam + P.g + P.d - P.d * i) * i := by linear_combination f3
  have hsg : P.beta * s * P.ge
      = (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) := by
    have : (P.beta * s * P.ge
        - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)) * i = 0 := by
      linear_combination P.ge * hE + (P.lam + P.ge - P.d * i) * hI
    rcases mul_eq_zero.mp this with h' | h'
    · linarith only [h']
    · exact absurd h' hq.ipos.ne'
  have e1 : c1 P s e i = (P.beta * i - P.d * i) + P.gs + (P.lam + P.gr - P.d * i)
      + (P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i) := by
    simp [c1, jac]; ring
  have e2 : c2 P s e i = (P.beta * i - P.d * i + P.d * i + P.gs + (P.lam + P.gr - P.d * i))
        * ((P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i) - P.d * i)
      - P.d * i * ((P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i))
      + P.beta * i * P.gr := by
    simp [c2, jac]
    linear_combination (-1 : ℝ) * hsg + (-P.d) * hI
  have e3 : c3 P s e i = -((P.beta * i - P.d * i + P.d * i + P.gs + (P.lam + P.gr - P.d * i))
        * (P.d * i) * ((P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i)))
      + (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) * (P.beta * i - P.d * i)
      + P.beta * i * P.gr * ((P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i)
        - P.lam) := by
    simp [c3, jac, Matrix.det_fin_three]
    linear_combination
      (-(P.gs + P.lam + P.gr)) * hsg
      + (-((P.beta * i + P.gs + P.lam + P.gr - P.d * i) * P.d)) * hI
  rw [e1, e2, e3]
  exact key

/-- **Local stability, linearised form.** At every endemic equilibrium every complex eigenvalue
of the Jacobian has negative real part. -/
theorem endemic_eigenvalues_re_neg {P : Params} (h : Admissible P) {s e i r : ℝ}
    (hq : IsEndemic P s e i r) :
    ∀ μ ∈ spectrum ℂ ((jac P s e i).map (algebraMap ℝ ℂ)), μ.re < 0 := by
  intro μ hμ
  obtain ⟨h1, h3, hH⟩ := endemic_coeffs h hq
  exact cubic_hurwitz _ _ _ h1 h3 hH μ (charpoly_root P s e i μ hμ)

/-! ### Existence and uniqueness -/

/-- The basic reproduction number. -/
noncomputable def R0 (P : Params) : ℝ :=
  (P.lam + P.gr) / (P.lam + P.gr + P.gs)
    * (P.beta * P.ge / ((P.lam + P.ge) * (P.lam + P.g + P.d)))

/-- The cubic whose roots are the equilibrium values of `i`. -/
def Fp (P : Params) (i : ℝ) : ℝ :=
  (P.beta * P.ge - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)
      - P.beta * i * (P.lam + P.g + P.d - P.d * i) - P.beta * P.ge * i)
    * (P.lam + P.gr - P.d * i)
  - P.gs * (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) - P.g * i * P.beta * P.ge

/-- The derivative of `Fp`. -/
def dFp (P : Params) (i : ℝ) : ℝ :=
  (P.d * (P.lam + P.g + P.d - P.d * i) + (P.lam + P.ge - P.d * i) * P.d
      - P.beta * (P.lam + P.g + P.d - P.d * i) + P.beta * i * P.d - P.beta * P.ge)
    * (P.lam + P.gr - P.d * i)
  + (P.beta * P.ge - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)
      - P.beta * i * (P.lam + P.g + P.d - P.d * i) - P.beta * P.ge * i) * (-P.d)
  + P.gs * P.d * ((P.lam + P.ge - P.d * i) + (P.lam + P.g + P.d - P.d * i))
  - P.g * P.beta * P.ge

/-- With `s` and `e` set to their equilibrium values for `i` (and `ge`, `beta` nonzero), the
determinant of the Jacobian is `i * F'(i)`. -/
theorem det_eq (P : Params) (i : ℝ) (hge : P.ge ≠ 0) (hb : P.beta ≠ 0) :
    (jac P ((P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) / (P.beta * P.ge))
      (i * (P.lam + P.g + P.d - P.d * i) / P.ge) i).det = i * dFp P i := by
  simp [jac, dFp, Matrix.det_fin_three]
  field_simp
  ring

theorem endemic_data {P : Params} (h : Admissible P) (hg : 0 < P.g) (hge : 0 < P.ge)
    {s e i r : ℝ} (hq : IsEndemic P s e i r) :
    e = i * (P.lam + P.g + P.d - P.d * i) / P.ge ∧
    s = (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) / (P.beta * P.ge) ∧
    0 < P.lam + P.ge - P.d * i ∧ 0 < P.lam + P.gr - P.d * i ∧ i < 1 ∧ Fp P i = 0 := by
  have hfix := hq.fixed
  simp only [fullField, Prod.mk.injEq] at hfix
  obtain ⟨-, f2, f3, f4⟩ := hfix
  have hb := h.beta
  have hs := hq.spos
  have he := hq.epos
  have hi := hq.ipos
  have hr := hq.rpos
  have hee : e = i * (P.lam + P.g + P.d - P.d * i) / P.ge := by
    rw [eq_div_iff hge.ne']; linear_combination f3
  have ha : 0 < P.lam + P.ge - P.d * i := by
    have h1 : 0 < (P.lam + P.ge - P.d * i) * e := by
      have : (P.lam + P.ge - P.d * i) * e = P.beta * s * i := by linear_combination -f2
      rw [this]; positivity
    exact pos_of_mul_pos_left h1 he.le
  have hss : s = (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) / (P.beta * P.ge) := by
    rw [eq_div_iff (mul_pos hb hge).ne']
    have : (s * (P.beta * P.ge) - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)) * i
        = 0 := by
      linear_combination (P.ge) * f2 + (P.lam + P.ge - P.d * i) * f3
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hi.ne'
  have hrc : r * (P.lam + P.gr - P.d * i) = P.gs * s + P.g * i := by linear_combination -f4
  have hc : 0 < P.lam + P.gr - P.d * i := by
    have h1 : 0 < r * (P.lam + P.gr - P.d * i) := by
      rw [hrc]
      have := mul_nonneg h.gs hs.le
      have := mul_pos hg hi
      linarith
    exact pos_of_mul_pos_right h1 hr.le
  refine ⟨hee, hss, ha, hc, by linarith [hq.total], ?_⟩
  have hr' : r = 1 - s - e - i := by linarith [hq.total]
  have h1 : P.beta * P.ge - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)
      - P.beta * i * (P.lam + P.g + P.d - P.d * i) - P.beta * P.ge * i = P.beta * P.ge * r := by
    rw [hr', hss, hee]; field_simp
  have h2 : (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) = P.beta * P.ge * s := by
    rw [hss]; field_simp
  unfold Fp
  rw [h1, mul_assoc P.gs, h2]
  linear_combination (P.beta * P.ge) * hrc

theorem endemic_of_root {P : Params} (h : Admissible P) (hg : 0 < P.g) (hge : 0 < P.ge)
    {i : ℝ} (hi : 0 < i) (hi1 : i < 1) (ha : 0 < P.lam + P.ge - P.d * i)
    (hc : 0 < P.lam + P.gr - P.d * i) (hF : Fp P i = 0) :
    ∃ s e r, IsEndemic P s e i r := by
  have hb := h.beta
  have hbb : 0 < P.lam + P.g + P.d - P.d * i := by
    have : P.d * i ≤ P.d * 1 := mul_le_mul_of_nonneg_left hi1.le h.d
    linarith [h.lam]
  set s := (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) / (P.beta * P.ge) with hs
  set e := i * (P.lam + P.g + P.d - P.d * i) / P.ge with he
  have spos : 0 < s := div_pos (mul_pos ha hbb) (mul_pos hb hge)
  have epos : 0 < e := div_pos (mul_pos hi hbb) hge
  set r := 1 - s - e - i with hr
  have h1 : P.beta * P.ge - (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i)
      - P.beta * i * (P.lam + P.g + P.d - P.d * i) - P.beta * P.ge * i = P.beta * P.ge * r := by
    rw [hr, hs, he]; field_simp
  have h2 : (P.lam + P.ge - P.d * i) * (P.lam + P.g + P.d - P.d * i) = P.beta * P.ge * s := by
    rw [hs]; field_simp
  have hrc : r * (P.lam + P.gr - P.d * i) = P.gs * s + P.g * i := by
    have h3 : (P.beta * P.ge) * (r * (P.lam + P.gr - P.d * i) - (P.gs * s + P.g * i)) = 0 := by
      unfold Fp at hF
      rw [h1, mul_assoc P.gs, h2] at hF
      linear_combination hF
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact absurd h' (mul_pos hb hge).ne'
    · linarith
  have rpos : 0 < r := by
    have : 0 < r * (P.lam + P.gr - P.d * i) := by
      rw [hrc]
      have := mul_nonneg h.gs spos.le
      have := mul_pos hg hi
      linarith
    exact pos_of_mul_pos_left this hc.le
  have f2 : P.beta * s * i - (P.lam + P.ge) * e + P.d * e * i = 0 := by
    rw [hs, he]; field_simp; ring
  have f3 : P.ge * e - (P.lam + P.g + P.d) * i + P.d * i * i = 0 := by
    rw [he]; field_simp; ring
  have f4 : P.gs * s + P.g * i - (P.gr + P.lam) * r + P.d * i * r = 0 := by
    linear_combination -hrc
  refine ⟨s, e, r, spos, epos, hi, rpos, by rw [hr]; ring, ?_⟩
  have f1 : P.lam - s * (P.beta * i + P.gs + P.lam) + P.gr * r + P.d * s * i = 0 := by
    have ht : s + e + i + r = 1 := by rw [hr]; ring
    linear_combination (-1 : ℝ) * f2 - f3 - f4 + (P.d * i - P.lam) * ht
  simp only [fullField, Prod.mk.injEq]
  exact ⟨f1, f2, f3, f4⟩

/-- A cubic with two roots at which the derivative is negative has a root in between at which
the derivative is positive. -/
theorem cubic_between (k3 k2 k1 k0 x1 x2 : ℝ) (hlt : x1 < x2)
    (f1 : k3 * x1 ^ 3 + k2 * x1 ^ 2 + k1 * x1 + k0 = 0)
    (f2 : k3 * x2 ^ 3 + k2 * x2 ^ 2 + k1 * x2 + k0 = 0)
    (d1 : 3 * k3 * x1 ^ 2 + 2 * k2 * x1 + k1 < 0)
    (d2 : 3 * k3 * x2 ^ 2 + 2 * k2 * x2 + k1 < 0) :
    ∃ x, x1 < x ∧ x < x2 ∧ k3 * x ^ 3 + k2 * x ^ 2 + k1 * x + k0 = 0 ∧
      0 < 3 * k3 * x ^ 2 + 2 * k2 * x + k1 := by
  set m := k2 + k3 * (x1 + x2) with hm
  have hk1 : k1 = -(k3 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) + k2 * (x1 + x2)) := by
    have : (x1 - x2) * (k3 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) + k2 * (x1 + x2) + k1) = 0 := by
      linear_combination f1 - f2
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hk0 : k0 = x1 * x2 * m := by
    rw [hm]; linear_combination f1 - x1 * hk1
  have D1 : (x1 - x2) * (k3 * x1 + m) < 0 := by
    have : (x1 - x2) * (k3 * x1 + m) = 3 * k3 * x1 ^ 2 + 2 * k2 * x1 + k1 := by
      rw [hk1, hm]; ring
    linarith
  have D2 : (x2 - x1) * (k3 * x2 + m) < 0 := by
    have : (x2 - x1) * (k3 * x2 + m) = 3 * k3 * x2 ^ 2 + 2 * k2 * x2 + k1 := by
      rw [hk1, hm]; ring
    linarith
  have g1 : 0 < k3 * x1 + m := by
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos (by linarith : x1 - x2 ≤ 0) (not_lt.mp hc)
    linarith
  have g2 : k3 * x2 + m < 0 := by
    by_contra hc
    have := mul_nonneg (by linarith : 0 ≤ x2 - x1) (not_lt.mp hc)
    linarith
  have hk3 : k3 < 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left hlt.le (not_lt.mp hc)
    linarith
  set x := -m / k3 with hx
  have hkx : k3 * x = -m := by rw [hx]; field_simp [hk3.ne]
  have l1 : x1 < x := by
    by_contra hc
    have := mul_le_mul_of_nonpos_left (not_lt.mp hc) hk3.le
    linarith
  have l2 : x < x2 := by
    by_contra hc
    have := mul_le_mul_of_nonpos_left (not_lt.mp hc) hk3.le
    linarith
  have hm' : m = -(k3 * x) := by linarith
  have hk2 : k2 = -(k3 * x) - k3 * (x1 + x2) := by linarith
  refine ⟨x, l1, l2, ?_, ?_⟩
  · rw [hk0, hk1, hm', hk2]; ring
  · have : 3 * k3 * x ^ 2 + 2 * k2 * x + k1 = (-k3) * ((x - x1) * (x2 - x)) := by
      rw [hk1, hk2]; ring
    rw [this]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- **Existence and uniqueness** of the endemic equilibrium for `R0 > 1` and `g > 0`. -/
theorem existsUnique_endemic {P : Params} (h : Admissible P) (hg : 0 < P.g) (hR : 1 < R0 P) :
    ∃! x : ℝ × ℝ × ℝ × ℝ, IsEndemic P x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hb := h.beta
  have hd := h.d
  have hlam := h.lam
  have hgs := h.gs
  have hbb0 : 0 < P.lam + P.g + P.d := by linarith
  have hge : 0 < P.ge := by
    rcases lt_or_eq_of_le h.ge with h' | h'
    · exact h'
    · rw [R0, ← h'] at hR; simp at hR; linarith
  have hv1 : 0 < P.lam + P.ge := by linarith
  have hc0 : 0 < P.lam + P.gr := by
    rcases lt_or_eq_of_le (add_nonneg hlam h.gr) with h' | h'
    · exact h'
    · rw [R0, ← h'] at hR; simp at hR; linarith
  have hF0 : 0 < Fp P 0 := by
    have hsum : 0 < P.lam + P.gr + P.gs := by linarith
    have : (P.lam + P.gr + P.gs) * ((P.lam + P.ge) * (P.lam + P.g + P.d))
        < (P.lam + P.gr) * (P.beta * P.ge) := by
      rw [R0, div_mul_div_comm, one_lt_div (mul_pos hsum (mul_pos hv1 hbb0))] at hR
      exact hR
    unfold Fp
    simp only [mul_zero, sub_zero, zero_mul]
    linear_combination this
  -- right end of the admissible interval
  set m : ℝ → ℝ := fun i => min (min (P.lam + P.ge) (P.lam + P.gr) - P.d * i) (1 - i) with hm
  have hmc : Continuous m := by rw [hm]; fun_prop
  have hmin : 0 < min (P.lam + P.ge) (P.lam + P.gr) := lt_min hv1 hc0
  have hm0 : 0 < m 0 := by
    simp only [hm, mul_zero, sub_zero]; exact lt_min hmin one_pos
  have hm1 : m 1 ≤ 0 := by
    simp only [hm, sub_self]; exact min_le_right _ _
  obtain ⟨I, hI, hmI⟩ := intermediate_value_Icc' (zero_le_one) hmc.continuousOn ⟨hm1, hm0.le⟩
  have hI0 : 0 < I := by
    rcases lt_or_eq_of_le hI.1 with h' | h'
    · exact h'
    · rw [← h'] at hmI; linarith
  have hI1 : I ≤ 1 := hI.2
  have hle : 0 ≤ min (min (P.lam + P.ge) (P.lam + P.gr) - P.d * I) (1 - I) := by
    have : m I = 0 := hmI
    simp only [hm] at this; rw [this]
  have haI : 0 ≤ P.lam + P.ge - P.d * I := by
    have := (le_min_iff.mp hle).1
    linarith [min_le_left (P.lam + P.ge) (P.lam + P.gr)]
  have hcI : 0 ≤ P.lam + P.gr - P.d * I := by
    have := (le_min_iff.mp hle).1
    linarith [min_le_right (P.lam + P.ge) (P.lam + P.gr)]
  have hzero : P.lam + P.ge - P.d * I = 0 ∨ P.lam + P.gr - P.d * I = 0 ∨ I = 1 := by
    have : m I = 0 := hmI
    simp only [hm] at this
    rcases min_choice (min (P.lam + P.ge) (P.lam + P.gr) - P.d * I) (1 - I) with h' | h'
    · rcases min_choice (P.lam + P.ge) (P.lam + P.gr) with h'' | h''
      · left; rw [h', h''] at this; exact this
      · right; left; rw [h', h''] at this; exact this
    · right; right; rw [h'] at this; linarith
  have hbI : 0 < P.lam + P.g + P.d - P.d * I := by
    have : P.d * I ≤ P.d * 1 := mul_le_mul_of_nonneg_left hI1 hd
    linarith
  have hFI : Fp P I < 0 := by
    have hlast : 0 < P.g * I * P.beta * P.ge := by positivity
    have hgsab : 0 ≤ P.gs * (P.lam + P.ge - P.d * I) * (P.lam + P.g + P.d - P.d * I) :=
      mul_nonneg (mul_nonneg hgs haI) hbI.le
    have hfirst : (P.beta * P.ge - (P.lam + P.ge - P.d * I) * (P.lam + P.g + P.d - P.d * I)
          - P.beta * I * (P.lam + P.g + P.d - P.d * I) - P.beta * P.ge * I)
        * (P.lam + P.gr - P.d * I) ≤ 0 := by
      rcases hzero with h' | h' | h'
      · apply mul_nonpos_of_nonpos_of_nonneg _ hcI
        have hgeI : P.ge ≤ P.d * I := by linarith
        have h1 : P.ge * (1 - I) ≤ P.d * I * (1 - I) :=
          mul_le_mul_of_nonneg_right hgeI (by linarith)
        have h2 : I * (P.d * (1 - I)) ≤ I * (P.lam + P.g + P.d - P.d * I) :=
          mul_le_mul_of_nonneg_left (by linarith) hI0.le
        have h3 : P.ge * (1 - I) - I * (P.lam + P.g + P.d - P.d * I) ≤ 0 := by
          linear_combination h1 + h2
        have h4 := mul_nonpos_of_nonneg_of_nonpos hb.le h3
        rw [h', zero_mul]; linear_combination h4
      · rw [h', mul_zero]
      · apply mul_nonpos_of_nonpos_of_nonneg _ hcI
        have h1 : 0 ≤ (P.lam + P.ge - P.d * I) * (P.lam + P.g + P.d - P.d * I) :=
          mul_nonneg haI hbI.le
        have h2 : 0 ≤ P.beta * I * (P.lam + P.g + P.d - P.d * I) :=
          mul_nonneg (mul_nonneg hb.le hI0.le) hbI.le
        have h3 : P.beta * P.ge * I = P.beta * P.ge := by rw [h', mul_one]
        linarith
    unfold Fp; linarith
  have hFc : Continuous (Fp P) := by unfold Fp; fun_prop
  obtain ⟨i, hi, hFi⟩ := intermediate_value_Icc' hI0.le hFc.continuousOn ⟨hFI.le, hF0.le⟩
  have hi0 : 0 < i := by
    rcases lt_or_eq_of_le hi.1 with h' | h'
    · exact h'
    · rw [← h'] at hFi; linarith
  have hiI : i < I := by
    rcases lt_or_eq_of_le hi.2 with h' | h'
    · exact h'
    · rw [h'] at hFi; linarith
  have hai : 0 < P.lam + P.ge - P.d * i := by
    rcases lt_or_eq_of_le hd with h' | h'
    · have := mul_lt_mul_of_pos_left hiI h'; linarith
    · rw [← h', zero_mul, sub_zero]; exact hv1
  have hci : 0 < P.lam + P.gr - P.d * i := by
    rcases lt_or_eq_of_le hd with h' | h'
    · have := mul_lt_mul_of_pos_left hiI h'; linarith
    · rw [← h', zero_mul, sub_zero]; exact hc0
  obtain ⟨s, e, r, hE⟩ := endemic_of_root h hg hge hi0 (lt_of_lt_of_le hiI hI1) hai hci hFi
  -- the derivative is negative at every admissible root
  have hneg : ∀ j, (∃ s e r, IsEndemic P s e j r) → dFp P j < 0 := by
    rintro j ⟨s, e, r, hE⟩
    obtain ⟨he, hs, -⟩ := endemic_data h hg hge hE
    have h3 := (endemic_coeffs h hE).2.1
    rw [c3, hs, he, det_eq P j hge.ne' hb.ne'] at h3
    by_contra hc
    have := mul_nonneg hE.ipos.le (not_lt.mp hc)
    linarith
  have huniq : ∀ j1 j2, (∃ s e r, IsEndemic P s e j1 r) → (∃ s e r, IsEndemic P s e j2 r) →
      j1 < j2 → False := by
    intro j1 j2 h1 h2 hlt
    have n1 := hneg j1 h1
    have n2 := hneg j2 h2
    obtain ⟨s1, e1, r1, E1⟩ := h1
    obtain ⟨s2, e2, r2, E2⟩ := h2
    obtain ⟨-, -, -, -, -, F1⟩ := endemic_data h hg hge E1
    obtain ⟨-, -, a2, c2', l2, F2⟩ := endemic_data h hg hge E2
    set A := P.lam + P.ge with hA
    set B := P.lam + P.g + P.d with hB
    set T := P.lam + P.gr with hT
    set K := P.beta * P.ge with hK
    set k3 := -P.d * (P.beta * P.d - P.d ^ 2) with hk3
    set k2 := T * (P.beta * P.d - P.d ^ 2) - P.d * (P.d * (A + B) - P.beta * B - K)
      - P.gs * P.d ^ 2 with hk2
    set k1 := T * (P.d * (A + B) - P.beta * B - K) - P.d * (K - A * B)
      + P.gs * P.d * (A + B) - P.g * P.beta * P.ge with hk1
    set k0 := T * (K - A * B) - P.gs * A * B with hk0
    have eF : ∀ x, Fp P x = k3 * x ^ 3 + k2 * x ^ 2 + k1 * x + k0 := by
      intro x; simp only [Fp, hk3, hk2, hk1, hk0, hA, hB, hT, hK]; ring
    have eD : ∀ x, dFp P x = 3 * k3 * x ^ 2 + 2 * k2 * x + k1 := by
      intro x; simp only [dFp, hk3, hk2, hk1, hA, hB, hT, hK]; ring
    rw [eF] at F1 F2
    rw [eD] at n1 n2
    obtain ⟨x, x1, x2, Fx, Dx⟩ := cubic_between k3 k2 k1 k0 j1 j2 hlt F1 F2 n1 n2
    rw [← eF] at Fx
    rw [← eD] at Dx
    have hx : P.d * x ≤ P.d * j2 := mul_le_mul_of_nonneg_left x2.le hd
    have := hneg x (endemic_of_root h hg hge (E1.ipos.trans x1) (x2.trans l2)
      (by linarith) (by linarith) Fx)
    linarith
  refine ⟨(s, e, i, r), hE, ?_⟩
  rintro ⟨s', e', i', r'⟩ hE'
  have hii : i' = i := by
    rcases lt_trichotomy i' i with h' | h' | h'
    · exact (huniq i' i ⟨_, _, _, hE'⟩ ⟨_, _, _, hE⟩ h').elim
    · exact h'
    · exact (huniq i i' ⟨_, _, _, hE⟩ ⟨_, _, _, hE'⟩ h').elim
  subst i'
  obtain ⟨he, hs, -⟩ := endemic_data h hg hge hE
  obtain ⟨he', hs', -⟩ := endemic_data h hg hge hE'
  have h1 : s' = s := hs'.trans hs.symm
  have h2 : e' = e := he'.trans he.symm
  have h3 : r' = r := by
    have := hE.total; have := hE'.total; simp only at *; linarith
  simp [h1, h2, h3]

/-- Without `g > 0` existence fails: here `R0 = 4` but there is no endemic equilibrium. -/
theorem no_endemic_counterexample :
    Admissible ⟨0, 1, 4, 1, 0, 2, 10⟩ ∧ R0 ⟨0, 1, 4, 1, 0, 2, 10⟩ = 4 ∧
      ∀ s e i r, ¬ IsEndemic ⟨0, 1, 4, 1, 0, 2, 10⟩ s e i r := by
  refine ⟨by constructor <;> norm_num, by norm_num [R0], ?_⟩
  intro s e i r hq
  have hfix := hq.fixed
  simp only [fullField, Prod.mk.injEq] at hfix
  obtain ⟨-, f2, f3, f4⟩ := hfix
  have hs := hq.spos
  have he := hq.epos
  have hi := hq.ipos
  have ht := hq.total
  have hee : e = 2 * i * (1 - i) := by linear_combination f3
  have hss : s = (1 - i) * (1 - 2 * i) / 5 := by
    have : (10 * s - 2 * (1 - i) * (1 - 2 * i)) * i = 0 := by
      linear_combination f2 + (1 - 2 * i) * hee
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hi.ne'
  have hr : r = 4 * s := by
    linear_combination ht - hee - 5 * hss
  have h2 : s * (15 - 8 * i) = 0 := by
    linear_combination (-1 : ℝ) * f4 + (-(4 - 2 * i)) * hr
  rcases mul_eq_zero.mp h2 with h' | h'
  · exact hs.ne' h'
  · have hi2 : i = 15 / 8 := by linarith
    have : i < 1 := by linarith [hq.rpos]
    linarith

/-- With births but no recovery, vaccination, loss of immunity or disease deaths, the removed class
is empty at every steady state: here `R0 = 5` but there is no endemic equilibrium. -/
theorem no_endemic_no_recovery :
    Admissible ⟨1, 0, 0, 1, 0, 0, 10⟩ ∧ R0 ⟨1, 0, 0, 1, 0, 0, 10⟩ = 5 ∧
      ∀ s e i r, ¬ IsEndemic ⟨1, 0, 0, 1, 0, 0, 10⟩ s e i r := by
  refine ⟨by constructor <;> norm_num, by norm_num [R0], ?_⟩
  intro s e i r hq
  have hfix := hq.fixed
  simp only [fullField, Prod.mk.injEq] at hfix
  obtain ⟨-, -, -, f4⟩ := hfix
  have : r = 0 := by linear_combination -f4
  exact hq.rpos.ne' this

/-- The hypotheses can be met. -/
theorem example_nonvacuous : ∃ P : Params, Admissible P ∧ 0 < P.g ∧ 1 < R0 P ∧
    ∃ s e i r, IsEndemic P s e i r := by
  have h : Admissible ⟨1, 1, 1, 1, 1, 1, 20⟩ := by constructor <;> norm_num
  have hR : 1 < R0 ⟨1, 1, 1, 1, 1, 1, 20⟩ := by norm_num [R0]
  obtain ⟨x, hx, -⟩ := existsUnique_endemic h one_pos hR
  exact ⟨_, h, one_pos, hR, _, _, _, _, hx⟩


/-- A Lyapunov estimate: if a bounded bilinear form dominates the squared norm and decreases
along the linear part, then solutions of `y' = A y + g y` with `g` quadratically small that start
close
to zero decay exponentially. -/
theorem lyapunov_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) (g : E → E) (K e0 : ℝ) (hK : 0 ≤ K) (he0 : 0 < e0)
    (hpos : ∀ x, ‖x‖ ^ 2 ≤ B x x)
    (hdec : ∀ x, B (A x) x + B x (A x) ≤ -(e0 * ‖x‖ ^ 2))
    (hg : ∀ x, ‖g x‖ ≤ K * ‖x‖ ^ 2) :
    ∃ ρ > 0, ∃ C > 0, ∃ k > 0, ∀ (T : ℝ) (y : ℝ → E),
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (A (y t) + g (y t)) (Set.Icc 0 T) t) → ‖y 0‖ < ρ →
      ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ C * Real.exp (-(k * t)) * ‖y 0‖ := by
  set N := ‖B‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  have hBle : ∀ x z, |B x z| ≤ N * ‖x‖ * ‖z‖ := by
    intro x z
    have := B.le_opNorm₂ x z
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    gcongr
    linarith
  set r := e0 / (4 * N * K + 1) with hr
  have hden : 0 < 4 * N * K + 1 := by positivity
  have hrpos : 0 < r := div_pos he0 hden
  set k := e0 / (4 * N) with hk
  have hkpos : 0 < k := by positivity
  refine ⟨r / N, div_pos hrpos hNpos, N, hNpos, k, hkpos, ?_⟩
  intro T y hy h0 t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set W : ℝ → ℝ := fun u => B (y u) (y u) * Real.exp (2 * k * u) with hW
  set W' : ℝ → ℝ := fun u =>
    (B (A (y u) + g (y u)) (y u) + B (y u) (A (y u) + g (y u))) * Real.exp (2 * k * u)
      + B (y u) (y u) * (Real.exp (2 * k * u) * (2 * k)) with hW'
  have hWd : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt W (W' u) (Set.Icc 0 T) u := by
    intro u hu
    have h1 := (B.hasFDerivAt.comp_hasDerivWithinAt u (hy u hu)).clm_apply (hy u hu)
    have h2 : HasDerivAt (fun v => Real.exp (2 * k * v)) (Real.exp (2 * k * u) * (2 * k)) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * k)).exp
    exact h1.mul h2.hasDerivWithinAt
  have hW'neg : ∀ u, ‖y u‖ ≤ r → W' u ≤ 0 := by
    intro u hu
    have hn := norm_nonneg (y u)
    have hsm : 4 * N * K * ‖y u‖ ≤ e0 := by
      have h1 : ‖y u‖ * (4 * N * K + 1) ≤ e0 := by
        rwa [hr, le_div_iff₀ hden] at hu
      linear_combination h1 + hn
    have hgu := hg (y u)
    have a1 : B (g (y u)) (y u) ≤ N * (K * ‖y u‖ ^ 2) * ‖y u‖ := by
      refine (le_abs_self _).trans ((hBle _ _).trans ?_)
      gcongr
    have a2 : B (y u) (g (y u)) ≤ N * ‖y u‖ * (K * ‖y u‖ ^ 2) := by
      refine (le_abs_self _).trans ((hBle _ _).trans ?_)
      gcongr
    have a3 := hdec (y u)
    have a4 : B (y u) (y u) ≤ N * ‖y u‖ * ‖y u‖ := (le_abs_self _).trans (hBle _ _)
    have a5 : B (y u) (y u) * (2 * k) ≤ e0 / 2 * ‖y u‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right a4 (by positivity : (0:ℝ) ≤ 2 * k)
      refine this.trans (le_of_eq ?_)
      rw [hk]; field_simp; ring
    have a6 : 2 * (N * K * ‖y u‖) * ‖y u‖ ^ 2 ≤ e0 / 2 * ‖y u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hsm]) (sq_nonneg _)
    have hsum : B (A (y u) + g (y u)) (y u) + B (y u) (A (y u) + g (y u))
        + B (y u) (y u) * (2 * k) ≤ 0 := by
      rw [map_add, add_apply, map_add]
      linear_combination a1 + a2 + a3 + a5 + a6
    have := mul_nonpos_of_nonpos_of_nonneg hsum (Real.exp_pos (2 * k * u)).le
    simp only [hW']
    linear_combination this
  -- the solution stays in the ball of radius r
  have hy0 : ‖y 0‖ < r := by
    refine h0.trans_le (div_le_self hrpos.le ?_)
    have := norm_nonneg B
    linarith
  have hmono : ∀ b ∈ Set.Icc 0 T, (∀ u ∈ Set.Ico 0 b, ‖y u‖ ≤ r) → W b ≤ W 0 := by
    intro b hb hsmall
    have hsub : Set.Icc 0 b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hb.2
    have hanti : AntitoneOn W (Set.Icc 0 b) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) (f' := W')
      · exact fun u hu => (hWd u (hsub hu)).continuousWithinAt.mono hsub
      · intro u hu
        rw [interior_Icc] at hu ⊢
        exact (hWd u (hsub (Set.Ioo_subset_Icc_self hu))).mono
          (Set.Ioo_subset_Icc_self.trans hsub)
      · intro u hu
        rw [interior_Icc] at hu
        exact hW'neg u (hsmall u (Set.Ioo_subset_Ico_self hu))
    exact hanti (Set.left_mem_Icc.mpr hb.1) (Set.right_mem_Icc.mpr hb.1) hb.1
  have hW0 : W 0 = B (y 0) (y 0) := by simp [hW]
  have hW0le : W 0 ≤ N * ‖y 0‖ * ‖y 0‖ := by
    rw [hW0]; exact (le_abs_self _).trans (hBle _ _)
  have hstay : ∀ u ∈ Set.Icc 0 T, ‖y u‖ < r := by
    by_contra hc
    push Not at hc
    set S : Set ℝ := Set.Icc 0 T ∩ (fun u => ‖y u‖) ⁻¹' Set.Ici r with hS
    have hSc : IsClosed S := by
      have hcont : ContinuousOn (fun u => ‖y u‖) (Set.Icc 0 T) :=
        fun u hu => (hy u hu).continuousWithinAt.norm
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := by
      obtain ⟨u, hu, hur⟩ := hc
      exact ⟨u, hu, hur⟩
    have hSb : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
    have hmem := hSc.csInf_mem hSne hSb
    set b := sInf S with hb
    have hbefore : ∀ u ∈ Set.Ico 0 b, ‖y u‖ ≤ r := by
      intro u hu
      by_contra h'
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, (not_le.mp h').le⟩
      exact absurd (csInf_le hSb huS) (not_le.mpr hu.2)
    have hWb := hmono b hmem.1 hbefore
    have hbr : r ≤ ‖y b‖ := hmem.2
    have h1 : ‖y b‖ ^ 2 ≤ W b := by
      refine (hpos (y b)).trans ?_
      have hexp : 1 ≤ Real.exp (2 * k * b) := Real.one_le_exp (by have := hmem.1.1; positivity)
      exact le_mul_of_one_le_right ((sq_nonneg _).trans (hpos (y b))) hexp
    have h2 : N * ‖y 0‖ < r := by
      rw [lt_div_iff₀ hNpos] at h0; linarith
    have h3 : N * ‖y 0‖ * ‖y 0‖ ≤ (N * ‖y 0‖) ^ 2 := by
      have hN1 : 1 ≤ N := by rw [hN]; linarith [norm_nonneg B]
      have := mul_le_mul_of_nonneg_right hN1 (mul_nonneg hNpos.le (mul_self_nonneg ‖y 0‖))
      linear_combination this
    have h4 : (N * ‖y 0‖) ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    have h5 : r ^ 2 ≤ ‖y b‖ ^ 2 := pow_le_pow_left₀ hrpos.le hbr 2
    linarith only [h1, h3, h4, h5, hWb, hW0le]
  have hfin := hmono t ht (fun u hu => (hstay u ⟨hu.1, hu.2.le.trans ht.2⟩).le)
  have h1 : ‖y t‖ ^ 2 ≤ (N * Real.exp (-(k * t)) * ‖y 0‖) ^ 2 := by
    have hE : Real.exp (-(k * t)) ^ 2 * Real.exp (2 * k * t) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; ring_nf
    have h2 : ‖y t‖ ^ 2 * Real.exp (2 * k * t) ≤ N * ‖y 0‖ * ‖y 0‖ :=
      le_trans (mul_le_mul_of_nonneg_right (hpos (y t)) (Real.exp_pos _).le) (hfin.trans hW0le)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.exp (-(k * t))))
    have h4 : ‖y t‖ ^ 2 * Real.exp (2 * k * t) * Real.exp (-(k * t)) ^ 2 = ‖y t‖ ^ 2 := by
      rw [mul_assoc, mul_comm (Real.exp (2 * k * t)), hE, mul_one]
    rw [h4] at h3
    refine h3.trans ?_
    have hN1 : 1 ≤ N := by rw [hN]; linarith [norm_nonneg B]
    have := mul_le_mul_of_nonneg_right hN1
      (mul_nonneg hNpos.le (sq_nonneg (‖y 0‖ * Real.exp (-(k * t)))))
    linear_combination this
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1


/-! ### Nonlinear stability -/

/-- Cayley-Hamilton for a three by three matrix, in terms of its principal minors. -/
theorem cayley3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (a1 a2 a3 : ℝ)
    (h1 : a1 = -(M 0 0 + M 1 1 + M 2 2))
    (h2 : a2 = (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0)
      + (M 1 1 * M 2 2 - M 1 2 * M 2 1))
    (h3 : a3 = -M.det) (k : Fin 3) :
    M.mulVec (M.mulVec (M.mulVec x)) k
      = -a3 * x k - a2 * M.mulVec x k - a1 * M.mulVec (M.mulVec x) k := by
  subst h1 h2 h3
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;>
    ring

set_option maxHeartbeats 800000 in
/-- The scalar facts behind the Lyapunov function of a Hurwitz cubic. -/
theorem lyapunov_scalar (a1 a2 a3 : ℝ) (h1 : 0 < a1) (h3 : 0 < a3) (h : a3 < a1 * a2) :
    ∃ M : ℝ,
      (∀ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 ≤
        M * (a1 * a3 * u ^ 2 + 2 * a3 * u * v + a2 * v ^ 2 + (w + a1 * v) ^ 2)
          + (u * w + a1 * u * v - v * w)) ∧
      (∀ u v w : ℝ,
        M * (-2 * (a1 * a2 - a3) * v ^ 2)
          + (-a3 * u ^ 2 - w ^ 2 + (a3 - a2) * u * v + (1 + a1) * v * w + (a1 + a2) * v ^ 2)
          ≤ -(a3 / 2) * u ^ 2) := by
  set H := a1 * a2 - a3 with hH
  have hHp : 0 < H := by rw [hH]; linarith
  have h2 : 0 < a2 := pos_of_mul_pos_right (h3.trans h) h1.le
  set Q0 := 2 / (a1 * a3) + (1 + 2 / a1 ^ 2 + 2 * a1 ^ 2) * a1 / H + 2 with hQ0
  set K1 := (a3 - a2) ^ 2 / (2 * a3) + (1 + a1) ^ 2 / 4 + a1 + a2 with hK1
  have hK1p : 0 ≤ K1 := by rw [hK1]; positivity
  have hQ0p : 0 ≤ Q0 := by rw [hQ0]; positivity
  refine ⟨Q0 * (a1 + 2) + K1 / (2 * H), ?_, ?_⟩
  · intro u v w
    set V0 := a1 * a3 * u ^ 2 + 2 * a3 * u * v + a2 * v ^ 2 + (w + a1 * v) ^ 2 with hV0
    set X := a1 * u + v with hX
    set Y := w + a1 * v with hY
    have eV : V0 = a3 / a1 * X ^ 2 + H / a1 * v ^ 2 + Y ^ 2 := by
      rw [hV0, hX, hH]; field_simp; ring
    have hV0p : 0 ≤ V0 := by rw [eV]; positivity
    have hu : u ^ 2 ≤ 2 / a1 ^ 2 * X ^ 2 + 2 / a1 ^ 2 * v ^ 2 := by
      have e : u = (X - v) / a1 := by rw [hX]; field_simp; ring
      have : (X - v) ^ 2 ≤ 2 * X ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (X + v)]
      have := div_le_div_of_nonneg_right this (sq_nonneg a1)
      rw [e, div_pow]; refine this.trans (le_of_eq ?_); ring
    have hw : w ^ 2 ≤ 2 * Y ^ 2 + 2 * a1 ^ 2 * v ^ 2 := by
      have e : w = Y - a1 * v := by rw [hY]; ring
      rw [e]; nlinarith [sq_nonneg (Y + a1 * v)]
    have hnorm : u ^ 2 + v ^ 2 + w ^ 2 ≤ Q0 * V0 := by
      have p1 : 2 / a1 ^ 2 * X ^ 2 ≤ 2 / (a1 * a3) * V0 := by
        have : a3 / a1 * X ^ 2 ≤ V0 := by
          rw [eV]
          have : 0 ≤ H / a1 * v ^ 2 := by positivity
          linarith only [this, sq_nonneg Y]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 / (a1 * a3))
        refine le_trans (le_of_eq ?_) this
        field_simp
      have p2 : (1 + 2 / a1 ^ 2 + 2 * a1 ^ 2) * v ^ 2
          ≤ (1 + 2 / a1 ^ 2 + 2 * a1 ^ 2) * a1 / H * V0 := by
        have : H / a1 * v ^ 2 ≤ V0 := by
          rw [eV]
          have : 0 ≤ a3 / a1 * X ^ 2 := by positivity
          linarith only [this, sq_nonneg Y]
        have := mul_le_mul_of_nonneg_left this
          (by positivity : (0:ℝ) ≤ (1 + 2 / a1 ^ 2 + 2 * a1 ^ 2) * a1 / H)
        refine le_trans (le_of_eq ?_) this
        field_simp
      have p3 : 2 * Y ^ 2 ≤ 2 * V0 := by
        have : 0 ≤ a3 / a1 * X ^ 2 := by positivity
        have : 0 ≤ H / a1 * v ^ 2 := by positivity
        rw [eV]; linarith
      rw [hQ0]; linarith only [hu, hw, p1, p2, p3]
    have hV1 : -(a1 + 1) * (u ^ 2 + v ^ 2 + w ^ 2) ≤ u * w + a1 * u * v - v * w := by
      have q1 : 0 ≤ (u + w) ^ 2 / 2 + a1 * (u + v) ^ 2 / 2 + (v - w) ^ 2 / 2 := by
        have := h1.le
        positivity
      have q2 : 0 ≤ (1 + a1) / 2 * (u ^ 2 + v ^ 2) + a1 * w ^ 2 := by
        have := h1.le
        positivity
      have e : u * w + a1 * u * v - v * w - -(a1 + 1) * (u ^ 2 + v ^ 2 + w ^ 2)
          = ((u + w) ^ 2 / 2 + a1 * (u + v) ^ 2 / 2 + (v - w) ^ 2 / 2)
            + ((1 + a1) / 2 * (u ^ 2 + v ^ 2) + a1 * w ^ 2) := by ring
      linarith only [q1, q2, e]
    have h5 : Q0 * (a1 + 2) * V0 ≤ (Q0 * (a1 + 2) + K1 / (2 * H)) * V0 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hV0p
    have h6 := mul_le_mul_of_nonneg_left hnorm (by linarith : (0:ℝ) ≤ a1 + 2)
    linarith only [h5, h6, hV1]
  · intro u v w
    have p1 : (a3 - a2) * u * v ≤ a3 / 2 * u ^ 2 + (a3 - a2) ^ 2 / (2 * a3) * v ^ 2 := by
      have e : a3 / 2 * u ^ 2 + (a3 - a2) ^ 2 / (2 * a3) * v ^ 2 - (a3 - a2) * u * v
          = (a3 * u - (a3 - a2) * v) ^ 2 / (2 * a3) := by field_simp; ring
      have : 0 ≤ (a3 * u - (a3 - a2) * v) ^ 2 / (2 * a3) := by positivity
      linarith
    have p2 : (1 + a1) * v * w ≤ w ^ 2 + (1 + a1) ^ 2 / 4 * v ^ 2 := by
      nlinarith [sq_nonneg (w - (1 + a1) / 2 * v)]
    have p3 : K1 * v ^ 2 ≤ (Q0 * (a1 + 2) + K1 / (2 * H)) * (2 * H) * v ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
      have e : (Q0 * (a1 + 2) + K1 / (2 * H)) * (2 * H) = Q0 * (a1 + 2) * (2 * H) + K1 := by
        field_simp
      have : 0 ≤ Q0 * (a1 + 2) * (2 * H) := by
        have : 0 ≤ a1 + 2 := by linarith
        positivity
      linarith
    have e : K1 * v ^ 2 = (a3 - a2) ^ 2 / (2 * a3) * v ^ 2 + (1 + a1) ^ 2 / 4 * v ^ 2
        + (a1 + a2) * v ^ 2 := by rw [hK1]; ring
    linarith only [p1, p2, p3, e]

set_option maxHeartbeats 1600000 in
/-- **Local asymptotic stability** of the nonlinear system. Every solution of the reduced
system that starts close enough to an endemic equilibrium stays close and approaches it at
an exponential rate. -/
theorem endemic_locally_exp_stable {P : Params} (h : Admissible P) {s e i r : ℝ}
    (hq : IsEndemic P s e i r) :
    ∃ ρ > 0, ∃ C > 0, ∃ k > 0, ∀ (T : ℝ) (y : ℝ → Fin 3 → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (field P (y t)) (Set.Icc 0 T) t) →
      ‖y 0 - ![s, e, i]‖ < ρ →
      ∀ t ∈ Set.Icc 0 T,
        ‖y t - ![s, e, i]‖ ≤ C * Real.exp (-(k * t)) * ‖y 0 - ![s, e, i]‖ := by
  obtain ⟨h1, h3, hH⟩ := endemic_coeffs h hq
  set a1 := c1 P s e i with ha1
  set a2 := c2 P s e i with ha2
  set a3 := c3 P s e i with ha3
  obtain ⟨M, hpos, hdec⟩ := lyapunov_scalar a1 a2 a3 h1 h3 hH
  set A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (jac P s e i)) with hA
  have hAv : ∀ x, A x = (jac P s e i).mulVec x := fun x => by simp [hA]
  let m : ((Fin 3 → ℝ) →L[ℝ] ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ) →
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun f g => (ContinuousLinearMap.mul ℝ ℝ).bilinearComp f g
  have hm : ∀ f g x z, m f g x z = f x * g z := fun _ _ _ _ => rfl
  let U : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k
  let V : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k => (U k).comp A
  let Wf : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k => (V k).comp A
  let S : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ := fun k =>
    M • ((a1 * a3) • m (U k) (U k) + a3 • (m (U k) (V k) + m (V k) (U k)) + a2 • m (V k) (V k)
        + m (Wf k + a1 • V k) (Wf k + a1 • V k))
      + ((1 / 2 : ℝ) • (m (U k) (Wf k) + m (Wf k) (U k))
        + (a1 / 2) • (m (U k) (V k) + m (V k) (U k))
        - (1 / 2 : ℝ) • (m (V k) (Wf k) + m (Wf k) (V k)))
  set B := S 0 + S 1 + S 2 with hB
  have hSxx : ∀ k x, S k x x
      = M * (a1 * a3 * (x k) ^ 2 + 2 * a3 * (x k) * (A x k) + a2 * (A x k) ^ 2
          + (A (A x) k + a1 * A x k) ^ 2)
        + (x k * A (A x) k + a1 * x k * A x k - A x k * A (A x) k) := by
    intro k x
    simp only [S, U, V, Wf, add_apply, sub_apply,
      smul_apply, hm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hSd : ∀ k x, S k (A x) x + S k x (A x)
      = M * (-2 * (a1 * a2 - a3) * (A x k) ^ 2)
        + (-a3 * (x k) ^ 2 - (A (A x) k) ^ 2 + (a3 - a2) * (x k) * (A x k)
          + (1 + a1) * (A x k) * (A (A x) k) + (a1 + a2) * (A x k) ^ 2) := by
    intro k x
    have hc : A (A (A x)) k = -a3 * x k - a2 * A x k - a1 * A (A x) k := by
      simp only [hAv]
      exact cayley3 (jac P s e i) x a1 a2 a3 rfl rfl rfl k
    simp only [S, U, V, Wf, add_apply, sub_apply,
      smul_apply, hm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [hc]; ring
  have hnorm : ∀ x : Fin 3 → ℝ, ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    have hsum : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
    have : ‖x‖ ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro k
      rw [Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      fin_cases k <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have := pow_le_pow_left₀ (norm_nonneg x) this 2
    rwa [Real.sq_sqrt hsum] at this
  have hBpos : ∀ x, ‖x‖ ^ 2 ≤ B x x := by
    intro x
    refine (hnorm x).trans ?_
    simp only [hB, add_apply, hSxx]
    have q : ∀ k, x k ^ 2 ≤ M * (a1 * a3 * (x k) ^ 2 + 2 * a3 * (x k) * (A x k)
        + a2 * (A x k) ^ 2 + (A (A x) k + a1 * A x k) ^ 2)
        + (x k * A (A x) k + a1 * x k * A x k - A x k * A (A x) k) := fun k =>
      le_trans (by linarith only [sq_nonneg (A x k), sq_nonneg (A (A x) k)])
        (hpos (x k) (A x k) (A (A x) k))
    linarith only [q 0, q 1, q 2]
  have hBdec : ∀ x, B (A x) x + B x (A x) ≤ -(a3 / 2 * ‖x‖ ^ 2) := by
    intro x
    have q : ∀ k, S k (A x) x + S k x (A x) ≤ -(a3 / 2) * (x k) ^ 2 := fun k => by
      rw [hSd]; exact hdec _ _ _
    have := mul_le_mul_of_nonneg_left (hnorm x) (by positivity : (0:ℝ) ≤ a3 / 2)
    simp only [hB, add_apply]
    linarith only [q 0, q 1, q 2, this]
  set g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z =>
    ![-(P.beta * z 0 * z 2) + P.d * z 0 * z 2,
      P.beta * z 0 * z 2 + P.d * z 1 * z 2,
      P.d * z 2 * z 2] with hg
  have hgb : ∀ z, ‖g z‖ ≤ (P.beta + 2 * P.d) * ‖z‖ ^ 2 := by
    intro z
    have hb := h.beta.le
    have hd := h.d
    have hz : ∀ k, |z k| ≤ ‖z‖ := fun k => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z k
    have hp : ∀ j k, |z j * z k| ≤ ‖z‖ ^ 2 := fun j k => by
      rw [abs_mul, sq]; exact mul_le_mul (hz j) (hz k) (abs_nonneg _) (norm_nonneg _)
    have hbd : ∀ (c : ℝ), 0 ≤ c → ∀ j k, |c * z j * z k| ≤ c * ‖z‖ ^ 2 := fun c hc j k => by
      rw [mul_assoc, abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hp j k) hc
    have hn := sq_nonneg ‖z‖
    have hbn := mul_nonneg hb hn
    have hdn := mul_nonneg hd hn
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Real.norm_eq_abs]
    fin_cases k
    · show |-(P.beta * z 0 * z 2) + P.d * z 0 * z 2| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith only [hbd _ hb 0 2, hbd _ hd 0 2, hdn]
    · show |P.beta * z 0 * z 2 + P.d * z 1 * z 2| ≤ _
      refine (abs_add_le _ _).trans ?_
      linarith only [hbd _ hb 0 2, hbd _ hd 1 2, hdn]
    · show |P.d * z 2 * z 2| ≤ _
      linarith only [hbd _ hd 2 2, hbn, hdn]
  have hfield : ∀ x : Fin 3 → ℝ, field P x = A (x - ![s, e, i]) + g (x - ![s, e, i]) := by
    intro x
    have hfix := hq.fixed
    simp only [fullField, Prod.mk.injEq] at hfix
    obtain ⟨f1, f2, f3, -⟩ := hfix
    have hr : r = 1 - s - e - i := by linarith [hq.total]
    rw [hr] at f1
    rw [hAv]
    funext k
    fin_cases k
    · simp [field, jac, hg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
      linear_combination f1
    · simp [field, jac, hg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
      linear_combination f2
    · simp [field, jac, hg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
      linear_combination f3
  obtain ⟨ρ, hρ, C, hC, k, hk, H⟩ := lyapunov_exp B A g (P.beta + 2 * P.d) (a3 / 2)
    (by have := h.beta; have := h.d; positivity) (by positivity) hBpos hBdec hgb
  refine ⟨ρ, hρ, C, hC, k, hk, ?_⟩
  intro T y hy h0 t ht
  refine H T (fun u => y u - ![s, e, i]) (fun u hu => ?_) h0 t ht
  have := (hy u hu).sub_const ![s, e, i]
  rwa [hfield] at this

/-- The conjecture of the source, under the parameter ranges of the source (`g > 0`, the other
rates nonnegative): for `R0 > 1` there is exactly one endemic equilibrium, all eigenvalues of
the Jacobian there have negative real part, and it is locally exponentially stable. -/
theorem seirs_conjecture {P : Params} (h : Admissible P) (hg : 0 < P.g) (hR : 1 < R0 P) :
    (∃! x : ℝ × ℝ × ℝ × ℝ, IsEndemic P x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
    ∀ s e i r, IsEndemic P s e i r →
      (∀ μ ∈ spectrum ℂ ((jac P s e i).map (algebraMap ℝ ℂ)), μ.re < 0) ∧
      ∃ ρ > 0, ∃ C > 0, ∃ k > 0, ∀ (T : ℝ) (y : ℝ → Fin 3 → ℝ),
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (field P (y t)) (Set.Icc 0 T) t) →
        ‖y 0 - ![s, e, i]‖ < ρ →
        ∀ t ∈ Set.Icc 0 T,
          ‖y t - ![s, e, i]‖ ≤ C * Real.exp (-(k * t)) * ‖y 0 - ![s, e, i]‖ :=
  ⟨existsUnique_endemic h hg hR, fun _ _ _ _ hq =>
    ⟨endemic_eigenvalues_re_neg h hq, endemic_locally_exp_stable h hq⟩⟩

/-! ### Other readings and special cases -/

/-- With `g > 0` and `ge > 0`, an equilibrium with `i > 0` in the closed simplex is
automatically in its interior. -/
theorem isEndemic_of_infectious_pos {P : Params} (h : Admissible P) (hg : 0 < P.g)
    (hge : 0 < P.ge) {s e i r : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hi : 0 < i) (hr : 0 ≤ r)
    (ht : s + e + i + r = 1) (hf : fullField P s e i r = (0, 0, 0, 0)) :
    IsEndemic P s e i r := by
  simp only [fullField, Prod.mk.injEq] at hf
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hb := h.beta
  have hd := h.d
  have hlam := h.lam
  have hi1 : i ≤ 1 := by linarith
  have hbb : 0 < P.lam + P.g + P.d - P.d * i := by
    have : P.d * i ≤ P.d * 1 := mul_le_mul_of_nonneg_left hi1 hd
    linarith
  have epos : 0 < e := by
    have h1 : 0 < P.ge * e := by
      have : P.ge * e = (P.lam + P.g + P.d - P.d * i) * i := by linear_combination f3
      rw [this]; positivity
    exact pos_of_mul_pos_right h1 hge.le
  have spos : 0 < s := by
    rcases lt_or_eq_of_le hs with h' | h'
    · exact h'
    exfalso
    subst h'
    have a0 : P.lam + P.ge - P.d * i = 0 := by
      have : (P.lam + P.ge - P.d * i) * e = 0 := by linear_combination -f2
      exact (mul_eq_zero.mp this).resolve_right epos.ne'
    have l0 : P.lam = 0 := by
      have : 0 ≤ P.gr * r := mul_nonneg h.gr hr
      have : P.lam + P.gr * r = 0 := by linear_combination f1
      linarith
    have : P.d * i * e = i * (P.g + P.d - P.d * i) := by
      have hge' : P.ge = P.d * i := by linarith
      rw [hge', l0] at f3; linear_combination f3
    have h3 : P.d * e = P.g + P.d - P.d * i := by
      have : (P.d * e - (P.g + P.d - P.d * i)) * i = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h'' | h''
      · linarith
      · exact absurd h'' hi.ne'
    have : P.d * (e + i) ≤ P.d * 1 := mul_le_mul_of_nonneg_left (by linarith) hd
    linarith
  have rpos : 0 < r := by
    rcases lt_or_eq_of_le hr with h' | h'
    · exact h'
    exfalso
    subst h'
    have := mul_nonneg h.gs hs
    have := mul_pos hg hi
    linarith
  exact ⟨spos, epos, hi, rpos, ht, by simp only [fullField, Prod.mk.injEq]; exact ⟨f1, f2, f3, f4⟩⟩

/-- For `g > 0` and `R0 > 1` there is exactly one equilibrium with `s, e, r >= 0`, `i > 0` and
`s + e + i + r = 1`. -/
theorem existsUnique_endemic_infectious {P : Params} (h : Admissible P) (hg : 0 < P.g)
    (hR : 1 < R0 P) :
    ∃! x : ℝ × ℝ × ℝ × ℝ, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 < x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
      x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 1 ∧
      fullField P x.1 x.2.1 x.2.2.1 x.2.2.2 = (0, 0, 0, 0) := by
  have hge : 0 < P.ge := by
    rcases lt_or_eq_of_le h.ge with h' | h'
    · exact h'
    · rw [R0, ← h'] at hR; simp at hR; linarith
  obtain ⟨x, hx, huniq⟩ := existsUnique_endemic h hg hR
  refine ⟨x, ⟨hx.spos.le, hx.epos.le, hx.ipos, hx.rpos.le, hx.total, hx.fixed⟩, ?_⟩
  rintro y ⟨y1, y2, y3, y4, y5, y6⟩
  exact huniq y (isEndemic_of_infectious_pos h hg hge y1 y2 y3 y4 y5 y6)

/-- The function of `i` whose zeros are the equilibrium values, divided so that each term is
monotone when `gs = 0` or `gr <= ge`: it is strictly increasing for `d < beta`. -/
theorem equilibrium_function_strictMono (lam gs gr ge g d beta x y : ℝ)
    (hlam : 0 ≤ lam) (hgs : 0 ≤ gs) (hge : 0 < ge) (hg : 0 < g) (hd : 0 ≤ d)
    (hb : d < beta) (hcase : gs = 0 ∨ gr ≤ ge)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) (hC : 0 < lam + gr - d * y) :
    let F := fun i : ℝ =>
      ((lam + ge - d * i) + beta * i) / (beta * ge)
      + gs * ((lam + ge - d * i) / (lam + gr - d * i)) / (beta * ge)
      + g * i / ((lam + g + d - d * i) * (lam + gr - d * i))
      - (1 - i) / (lam + g + d - d * i)
    F x < F y := by
  intro F
  have hdxy : d * x ≤ d * y := mul_le_mul_of_nonneg_left hxy.le hd
  have hCx : 0 < lam + gr - d * x := by linarith
  have hBy : 0 < lam + g + d - d * y := by
    have : 0 ≤ d * (1 - y) := mul_nonneg hd (by linarith)
    linarith
  have hBx : 0 < lam + g + d - d * x := by linarith
  have hb0 : 0 < beta := lt_of_le_of_lt hd hb
  have h1 : ((lam + ge - d * x) + beta * x) / (beta * ge)
      < ((lam + ge - d * y) + beta * y) / (beta * ge) := by
    apply div_lt_div_of_pos_right _ (mul_pos hb0 hge)
    nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 hxy)]
  have h2 : gs * ((lam + ge - d * x) / (lam + gr - d * x)) / (beta * ge)
      ≤ gs * ((lam + ge - d * y) / (lam + gr - d * y)) / (beta * ge) := by
    apply div_le_div_of_nonneg_right _ (mul_pos hb0 hge).le
    rcases hcase with h | h
    · rw [h]; simp
    · apply mul_le_mul_of_nonneg_left _ hgs
      rw [div_le_div_iff₀ hCx hC]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hdxy)]
  have h3 : g * x / ((lam + g + d - d * x) * (lam + gr - d * x))
      ≤ g * y / ((lam + g + d - d * y) * (lam + gr - d * y)) := by
    apply div_le_div₀ (mul_nonneg hg.le (by linarith))
      (mul_le_mul_of_nonneg_left hxy.le hg.le) (mul_pos hBy hC)
    exact mul_le_mul (by linarith) (by linarith) hC.le hBx.le
  have h4 : (1 - y) / (lam + g + d - d * y) ≤ (1 - x) / (lam + g + d - d * x) := by
    rw [div_le_div_iff₀ hBy hBx]
    nlinarith [mul_nonneg (add_nonneg hlam hg.le) (sub_nonneg.2 hxy.le)]
  show _ < _
  simp only [F]
  linarith

/-- When `gs = 0` or `gr <= ge`, two endemic equilibria have the same infectious fraction, by
monotonicity alone. -/
theorem infectious_eq_of_monotone {P : Params} (h : Admissible P) (hg : 0 < P.g)
    (hge : 0 < P.ge) (hcase : P.gs = 0 ∨ P.gr ≤ P.ge) {s e i r s' e' i' r' : ℝ}
    (hq : IsEndemic P s e i r) (hq' : IsEndemic P s' e' i' r') : i = i' := by
  have zero : ∀ s e i r, IsEndemic P s e i r →
      P.d < P.beta ∧ 0 < P.lam + P.gr - P.d * i ∧ i < 1 ∧
      ((P.lam + P.ge - P.d * i) + P.beta * i) / (P.beta * P.ge)
      + P.gs * ((P.lam + P.ge - P.d * i) / (P.lam + P.gr - P.d * i)) / (P.beta * P.ge)
      + P.g * i / ((P.lam + P.g + P.d - P.d * i) * (P.lam + P.gr - P.d * i))
      - (1 - i) / (P.lam + P.g + P.d - P.d * i) = 0 := by
    intro s e i r hq
    obtain ⟨he, hs, -, hc, hi1, -⟩ := endemic_data h hg hge hq
    have hfix := hq.fixed
    simp only [fullField, Prod.mk.injEq] at hfix
    obtain ⟨-, f2, f3, f4⟩ := hfix
    have hi := hq.ipos
    have ht := hq.total
    have hb := h.beta
    have hbb : 0 < P.lam + P.g + P.d - P.d * i := by
      have : P.d * i ≤ P.d * 1 := mul_le_mul_of_nonneg_left hi1.le h.d
      linarith [h.lam]
    have hdb : P.d < P.beta := by
      have key : (P.beta - P.d) * (s * i)
          = P.lam * e + i * (P.lam + P.g + P.d * r) := by
        linear_combination f2 + f3 - (P.d * i) * ht
      have : 0 < (P.beta - P.d) * (s * i) := by
        rw [key]
        have h1 := mul_nonneg h.lam hq.epos.le
        have h2 := mul_pos hi hg
        have h3 := mul_nonneg hi.le (add_nonneg h.lam (mul_nonneg h.d hq.rpos.le))
        linarith
      have := pos_of_mul_pos_left this (mul_pos hq.spos hi).le
      linarith
    have hr : r = (P.gs * s + P.g * i) / (P.lam + P.gr - P.d * i) := by
      rw [eq_div_iff hc.ne']; linear_combination -f4
    refine ⟨hdb, hc, hi1, ?_⟩
    have : ((P.lam + P.ge - P.d * i) + P.beta * i) / (P.beta * P.ge)
        + P.gs * ((P.lam + P.ge - P.d * i) / (P.lam + P.gr - P.d * i)) / (P.beta * P.ge)
        + P.g * i / ((P.lam + P.g + P.d - P.d * i) * (P.lam + P.gr - P.d * i))
        - (1 - i) / (P.lam + P.g + P.d - P.d * i)
        = (s + e + i + r - 1) / (P.lam + P.g + P.d - P.d * i) := by
      rw [hr, he, hs]
      field_simp
      ring
    rw [this, ht, sub_self, zero_div]
  obtain ⟨hdb, hc, hi1, hz⟩ := zero s e i r hq
  obtain ⟨-, hc', hi1', hz'⟩ := zero s' e' i' r' hq'
  rcases lt_trichotomy i i' with hlt | heq | hlt
  · have := equilibrium_function_strictMono P.lam P.gs P.gr P.ge P.g P.d P.beta i i'
      h.lam h.gs hge hg h.d hdb hcase hq.ipos.le hlt hi1' hc'
    simp only at this
    linarith
  · exact heq
  · have := equilibrium_function_strictMono P.lam P.gs P.gr P.ge P.g P.d P.beta i' i
      h.lam h.gs hge hg h.d hdb hcase hq'.ipos.le hlt hi1 hc
    simp only at this
    linarith

/-- The case excluded by the source, `lam + gr + gs = 0`: here `R0` is `0` by the convention
`0/0 = 0`, although the quotient without the first factor is `10`, and there is no endemic
equilibrium. -/
theorem degenerate_case :
    R0 ⟨0, 0, 0, 1, 1, 0, 10⟩ = 0 ∧
      (10 : ℝ) * 1 / ((0 + 1) * (0 + 1 + 0)) = 10 ∧
      ∀ s e i r, ¬ IsEndemic ⟨0, 0, 0, 1, 1, 0, 10⟩ s e i r := by
  refine ⟨by norm_num [R0], by norm_num, ?_⟩
  intro s e i r hq
  have hfix := hq.fixed
  simp only [fullField, Prod.mk.injEq] at hfix
  obtain ⟨-, -, -, f4⟩ := hfix
  have : i = 0 := by linear_combination f4
  exact hq.ipos.ne' this

end AppliedTheorems.SeirsEndemicEquilibrium
