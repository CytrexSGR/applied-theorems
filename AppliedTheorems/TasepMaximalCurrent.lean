import Mathlib

/-!
# A TASEP Renyi entropy conjecture for the maximal current phase fails for large lambda

The conjecture is stated for all `λ ≥ 1`. It is false as stated: this file disproves it for every
finite `λ ≥ 4000`. It proves nothing about `1 ≤ λ < 4000`.

## Source
A. J. Wood, R. A. Blythe, M. R. Evans, "Renyi entropy of the totally asymmetric exclusion
process", arXiv:1708.00303v3, section 6.1. Journal version: J. Phys. A: Math. Theor. 50 (2017)
475005, doi:10.1088/1751-8121/aa90fe. The text used here is arXiv version 3; the journal version
was not compared. The source conjectures that within the maximal current phase, for all `λ ≥ 1`,
`H_λ = N log 2 - (1/2) log N + O(1)` (110), equivalently `e^(H_λ)` proportional to `2^N / √N`
(111).

The partition function and the most probable configuration used below are published facts:
A. J. Wood, R. A. Blythe, M. R. Evans, "Combinatorial mappings of exclusion processes",
arXiv:1908.00942, section 3.1.1, doi:10.1088/1751-8121/ab73aa, and the doctoral thesis of
A. J. Wood, equations (2.14) and (2.17).

## The model
Open TASEP (totally asymmetric simple exclusion process) on `N` sites with injection rate `α = 1`
and extraction rate `β = 1`. This lies in the maximal current phase (`α > 1/2`, `β > 1/2`). The
steady state is given by the matrix product ansatz with `DE = D + E`, `⟨W|E = ⟨W|`, `D|V⟩ = |V⟩`,
`⟨W|V⟩ = 1`. A configuration is a word in `Bool` (`true` is a particle) and `IsWeight W` states
these rules. That the matrix product weights are the stationary measure of the Markov chain is the
standard theorem quoted by the source; it is not proved here. `Z W N` is the sum of all weights of
length `N`, `P(C) = W(C) / Z_N`, `Hren W λ N = (1-λ)⁻¹ log Σ_C P(C)^λ` and
`Hinf W N = -log max_C P(C)`.

## What is proved
Every statement about a weight `W` assumes `IsWeight W`.
* `isWeight_g`: an explicit lattice path count obeys the rules, so the assumption can be met.
* `weight_unique`: every `W` obeying the rules equals that path count.
* `Z_catalan`: `Z_N` is the Catalan number `C_(N+1)` (formalisation of a known fact).
* `Pmax_eq`: the largest probability is `choose(N, N/2) / Z_N` (formalisation of a known fact).
* `Hinf_asymptotic`: for `N ≥ 1`, `|H_∞(N) - (N log 2 - log N)| ≤ 10 log 2`.
* `Hren_sandwich`: for `λ > 1`, `H_∞ ≤ H_λ ≤ λ/(λ-1) H_∞`.
* `Hren_antitone`: for `1 < μ ≤ λ`, `H_λ ≤ H_μ`.
* `tendsto_Hren`: `H_λ` tends to `H_∞` as `λ → ∞`.

## What is refuted
The statement (110)/(111) "for all `λ ≥ 1`", by the following.

Finite `λ`:
* `conjecture_false`: for every real `λ ≥ 4000` there are no `K, N0` with
  `|H_λ(N) - (N log 2 - (1/2) log N)| ≤ K` for all `N ≥ N0`.
* `conjecture_false_explicit`: some weight obeys the rules and has this property, so no assumption
  is left.
* `conjecture_false_exponential`: the form (111). For every real `λ ≥ 4000` there are no `a > 0`,
  `b`, `N0` with `a 2^N/√N ≤ e^(H_λ) ≤ b 2^N/√N` for all `N ≥ N0`. It is stated with the
  explicit path count and without the definitions `Z`, `P`, `Hren`.
* `no_lower_bound_4000`: at `λ = 4000` there are no `K, N0` with
  `H_λ(N) - (N log 2 - (1/2) log N) ≥ -K` for all `N ≥ N0`.

The limit `λ = ∞`. This case follows in one line from the published facts above: the largest
probability is the central binomial coefficient divided by a Catalan number, which is of order
`N 2^(-N)`, not `√N 2^(-N)`.
* `not_half_at_infinity`: there are no `K, N0` with
  `|H_∞(N) - (N log 2 - (1/2) log N)| ≤ K` for all `N ≥ N0`.
* `not_half_uniformly`: there are no `K, N0` such that
  `|H_λ(N) - (N log 2 - (1/2) log N)| ≤ K` holds for all `λ > 1` and all `N ≥ N0` at once.

## What is not proved
* Nothing about `1 ≤ λ < 4000`, including the Shannon entropy `λ = 1`. At `λ = 2` the source
  derives the coefficient `1/2` by asymptotic analysis (not checked here). The value 4000 is what
  this proof gives, not a sharp threshold. The sketch under "Known before" reaches `λ ≥ 3`; it
  does not cover `1 ≤ λ < 2` or `2 < λ < 3`.
* The true coefficient of `log N` at finite `λ`, or even that it has a limit.
* Other rates `α, β` in the maximal current phase.

## Proof idea
`W(C)` counts lattice paths lying weakly below the path of `C` with the same end points.
For finite `λ` take paths built from dyadic blocks of lengths `180 * 4^j`. In each block the
upper path is made of 180 pieces of length `4^j`, each ending at height at least `2^j / 2` and
staying within `5 * 2^j` (Paley-Zygmund, then Kolmogorov), and the lower path stays within
`40 * 2^j` (Kolmogorov). Then every lower path lies below every upper path, with a final gap of
order `2^J`. The upper paths are a fraction of all paths that is only polynomially small in `N`,
and so large a part of all paths lies below each of them that gluing one upper path to the mirror
image of another and applying Jensen's inequality makes `Σ_C W(C)^λ` large enough to contradict
(110) at `λ = 4000`. Monotonicity in `λ` gives all larger `λ`.

## Known before
* `λ = ∞`. `Z_N = C_(N+1)` and the most probable configuration `1^(N/2) 0^(N/2)` with its weight
  are in the review and the thesis cited under Source. They contradict (110) in the limit at once.
  The thesis repeats the conjecture, and we found no place where the contradiction is drawn.
* `λ = 2`. The source derives the coefficient `1/2`.
* Finite `λ ≥ 3`. Published results imply more than this file proves. The following is a sketch
  and is not formalised here. For an integer `k`, `Σ_C W(C)^k` counts `k` walkers
  staying weakly below one top walker with common end points, the one-sided capture problem of a lamb and lions
  (M. Bramson, D. Griffeath; P. L. Krapivsky, S. Redner; see A. Gabel, S. N. Majumdar,
  N. K. Panduranga, S. Redner, arXiv:1203.2985). With capture exponents `β_k` (`β_1 = 1/2`, `β_2 = 3/4`,
  `β_3` about `0.91342`, `β_k` about `(log k)/4` for large `k`) the coefficient of `log N` in `H_k`
  is `(k - 2 β_k)/(k - 1)` for integers `k ≥ 2`. D. Denisov and V. Wachtel, "Random walks in
  cones", arXiv:1110.1254, give the asymptotics of such counts. J. Ratzkin and A. Treibergs,
  arXiv:math/0505274, bound the relevant eigenvalue for `k = 3`, which makes the coefficient of
  `log N` in `H_3` larger than `1/2` (numerically about `0.587`). Since `(λ-1) H_λ` is concave in
  `λ`, the values at 2 (from the source) and 3 then rule out (110) for every `λ ≥ 3`. We did not find this written
  down as a statement about the conjecture.
* So the theorem for `λ ≥ 4000` is an elementary, self-contained, formally checked proof on a
  smaller range than the literature reaches.
* We searched the web, works citing the source and the review (most by title only), the thesis
  and code repositories and found no correction or disproof. The search was not exhaustive.
  The inequalities of Kolmogorov and Paley-Zygmund are classical.
-/

namespace AppliedTheorems.TasepMaximalCurrent

open Finset

set_option maxRecDepth 20000

/-- Path count. `true` is a particle (matrix `D`), `false` a hole (matrix `E`).
`g C h` counts words `d` of the same length such that
`h + #particles(C up to i) - #particles(d up to i)` stays `≥ 0` and ends at `0`. -/
def g : List Bool → ℕ → ℕ
  | [], h => if h = 0 then 1 else 0
  | false :: C, h => g C h + (if h = 0 then 0 else g C (h - 1))
  | true :: C, h => g C (h + 1) + g C h

/-- The reduction rules of the matrix product ansatz at `α = β = 1`, written for the weight
`W(C) = ⟨W| product |V⟩`: `DE = D + E` anywhere in the word, and a normal ordered word
`E^a D^b` has weight `⟨W|V⟩ = 1` because `⟨W|E = ⟨W|` and `D|V⟩ = |V⟩`. -/
structure IsWeight (W : List Bool → ℕ) : Prop where
  reduce : ∀ X Y : List Bool,
    W (X ++ true :: false :: Y) = W (X ++ true :: Y) + W (X ++ false :: Y)
  normal : ∀ a b : ℕ, W (List.replicate a false ++ List.replicate b true) = 1

lemma g_reduce (X Y : List Bool) (h : ℕ) :
    g (X ++ true :: false :: Y) h = g (X ++ true :: Y) h + g (X ++ false :: Y) h := by
  induction X generalizing h with
  | nil =>
    simp [List.nil_append, g]
    try ring
  | cons x X ih =>
    cases x
    · simp only [List.cons_append, g, ih]
      split <;> ring
    · simp only [List.cons_append, g, ih]
      ring

lemma g_particles (b h : ℕ) : g (List.replicate b true) h = if h = 0 then 1 else 0 := by
  induction b generalizing h with
  | zero => simp [g]
  | succ b ih => simp [List.replicate_succ, g, ih]

lemma g_normal (a b : ℕ) : g (List.replicate a false ++ List.replicate b true) 0 = 1 := by
  induction a with
  | zero => simp [g_particles]
  | succ a ih => simpa [List.replicate_succ, g] using ih

/-- The rules can be met. -/
theorem isWeight_g : IsWeight (fun C => g C 0) :=
  ⟨fun X Y => g_reduce X Y 0, g_normal⟩

lemma normal_or_reducible (C : List Bool) :
    (∃ a b, C = List.replicate a false ++ List.replicate b true) ∨
    (∃ X Y, C = X ++ true :: false :: Y) := by
  induction C with
  | nil => exact Or.inl ⟨0, 0, rfl⟩
  | cons x C ih =>
    rcases ih with ⟨a, b, rfl⟩ | ⟨X, Y, rfl⟩
    · cases x
      · exact Or.inl ⟨a + 1, b, by simp [List.replicate_succ]⟩
      · cases a with
        | zero => exact Or.inl ⟨0, b + 1, by simp [List.replicate_succ]⟩
        | succ a =>
          exact Or.inr ⟨[], List.replicate a false ++ List.replicate b true,
            by simp [List.replicate_succ]⟩
    · exact Or.inr ⟨x :: X, Y, rfl⟩

/-- The rules determine the weight: any `W` obeying them is the path count. -/
theorem weight_unique {W : List Bool → ℕ} (hW : IsWeight W) (C : List Bool) : W C = g C 0 := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rcases normal_or_reducible C with ⟨a, b, rfl⟩ | ⟨X, Y, rfl⟩
    · rw [hW.normal, g_normal]
    · rw [hW.reduce, g_reduce]
      simp only [List.length_append, List.length_cons] at hn
      rw [ih (X ++ true :: Y).length (by simp; omega) _ rfl,
        ih (X ++ false :: Y).length (by simp; omega) _ rfl]

lemma g_le (C : List Bool) (h : ℕ) : g C h ≤ C.length.choose (C.count true + h) := by
  induction C generalizing h with
  | nil => cases h <;> simp [g]
  | cons x C ih =>
    cases x
    · have e : (false :: C).count true = C.count true := by simp
      rw [e, List.length_cons]
      simp only [g]
      split
      · next h0 =>
        rw [Nat.add_zero]
        exact (ih h).trans (Nat.choose_le_choose _ (Nat.le_succ _))
      · next h0 =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have h1 := ih (m + 1)
        have h2 := ih m
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← Nat.add_assoc, Nat.choose_succ_succ']
        rw [← Nat.add_assoc] at h1
        omega
    · have e : (true :: C).count true = C.count true + 1 := by simp
      rw [e, List.length_cons, show C.count true + 1 + h = (C.count true + h) + 1 by omega,
        Nat.choose_succ_succ']
      simp only [g]
      have h1 := ih (h + 1)
      have h2 := ih h
      rw [← Nat.add_assoc] at h1
      omega

/-- The corner word `1^a 0^b` has weight `choose (a+b) a`. -/
lemma g_corner (a b : ℕ) :
    g (List.replicate a true ++ List.replicate b false) 0 = (a + b).choose a := by
  induction a generalizing b with
  | zero => simpa using g_normal b 0
  | succ a iha =>
    induction b with
    | zero => simpa using g_normal 0 (a + 1)
    | succ b ihb =>
      have key := g_reduce (List.replicate a true) (List.replicate b false) 0
      have e1 : List.replicate (a + 1) true ++ List.replicate (b + 1) false
          = List.replicate a true ++ true :: false :: List.replicate b false := by
        rw [List.replicate_succ' (n := a), List.replicate_succ (n := b)]; simp
      have e2 : List.replicate a true ++ true :: List.replicate b false
          = List.replicate (a + 1) true ++ List.replicate b false := by
        rw [List.replicate_succ' (n := a)]; simp
      have e3 : List.replicate a true ++ false :: List.replicate b false
          = List.replicate a true ++ List.replicate (b + 1) false := by
        rw [List.replicate_succ (n := b)]
      rw [e1, key, e2, e3, ihb, iha]
      rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, Nat.choose_succ_succ',
        show a + (b + 1) = a + 1 + b by omega]
      omega

/-- Total weight of all configurations of length `n`, started at height `h`. -/
def T (n h : ℕ) : ℕ := ∑ f : Fin n → Bool, g (List.ofFn f) h

lemma sum_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List Bool → M) :
    ∑ f : Fin (n + 1) → Bool, F (List.ofFn f)
      = ∑ f : Fin n → Bool, (F (true :: List.ofFn f) + F (false :: List.ofFn f)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  simp [Fin.consEquiv]

lemma T_succ (n h : ℕ) :
    T (n + 1) h = T n (h + 1) + T n h + (T n h + if h = 0 then 0 else T n (h - 1)) := by
  unfold T
  rw [sum_succ n (fun C => g C h)]
  simp only [g, Finset.sum_add_distrib]
  split <;> simp

lemma choose_two_step (m k : ℕ) :
    (m + 2).choose (k + 2) = m.choose k + 2 * m.choose (k + 1) + m.choose (k + 2) := by
  simp only [Nat.choose_succ_succ']
  ring

lemma T_ballot (n h : ℕ) : T n h + (2 * n).choose (n + h + 2) = (2 * n).choose (n + h) := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [T, g, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [T_succ]
    have e : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [e]
    cases h with
    | zero =>
      simp only [ite_true, Nat.add_zero, Nat.zero_add]
      have h0 := ih 0
      have h1 := ih 1
      simp only [Nat.add_zero] at h0
      cases n with
      | zero => simp [T, g, Nat.choose]
      | succ m =>
        rw [show m + 1 + 1 + 2 = (m + 2) + 2 by omega, choose_two_step,
          show m + 1 + 1 = m + 2 by omega, choose_two_step]
        have sym : (2 * (m + 1)).choose m = (2 * (m + 1)).choose (m + 2) :=
          Nat.choose_symm_of_eq_add (by omega)
        rw [show m + 1 + 2 = m + 3 by omega] at h0
        rw [show m + 1 + 1 = m + 2 by omega, show m + 2 + 2 = m + 4 by omega] at h1
        rw [show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega,
          show m + 1 = m + 1 from rfl]
        omega
    | succ k =>
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      have h0 := ih k
      have h1 := ih (k + 1)
      have h2 := ih (k + 2)
      rw [show n + 1 + (k + 1) + 2 = (n + k + 2) + 2 by omega, choose_two_step,
        show n + 1 + (k + 1) = (n + k) + 2 by omega, choose_two_step]
      rw [show k + 1 + 1 = k + 2 by omega]
      rw [show n + (k + 1) + 2 = n + k + 3 by omega, show n + (k + 1) = n + k + 1 by omega] at h1
      rw [show n + (k + 2) + 2 = n + k + 4 by omega, show n + (k + 2) = n + k + 2 by omega] at h2
      rw [show n + k + 2 + 1 = n + k + 3 by omega, show n + k + 2 + 2 = n + k + 4 by omega]
      omega

/-- Partition function: `Z_N = Catalan (N+1)`, in the form `(N+2) Z_N = centralBinom (N+1)`. -/
lemma T_central (N : ℕ) : (N + 2) * T N 0 = Nat.centralBinom (N + 1) := by
  have hb := T_ballot N 0
  simp only [Nat.add_zero] at hb
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (N + 1) = 2 * N + 2 by ring]
  cases N with
  | zero => simp [T, g, Nat.choose]
  | succ m =>
    rw [show m + 1 + 1 = m + 2 by omega, choose_two_step]
    have sym : (2 * (m + 1)).choose m = (2 * (m + 1)).choose (m + 2) :=
      Nat.choose_symm_of_eq_add (by omega)
    have r1 := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 1)
    have r2 := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 2)
    rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega, show m + 1 + 1 = m + 2 by omega] at r1
    rw [show 2 * (m + 1) - (m + 2) = m by omega, show m + 2 + 1 = m + 3 by omega] at r2
    rw [show m + 1 + 2 = m + 3 by omega] at hb ⊢
    rw [sym]
    generalize (2 * (m + 1)).choose (m + 1) = x at *
    generalize (2 * (m + 1)).choose (m + 2) = y at *
    generalize (2 * (m + 1)).choose (m + 3) = z at *
    generalize T (m + 1) 0 = t at *
    zify at hb r1 r2 ⊢
    linear_combination (m + 3 : ℤ) * hb - r2 - r1

/-! ### Probabilities and entropies -/

/-- Partition function `Z_N = Σ_C W(C)` over all `2^N` configurations. -/
def Z (W : List Bool → ℕ) (N : ℕ) : ℕ := ∑ f : Fin N → Bool, W (List.ofFn f)

/-- Steady state probability `P(C) = W(C) / Z_N`. -/
noncomputable def P (W : List Bool → ℕ) (N : ℕ) (f : Fin N → Bool) : ℝ :=
  (W (List.ofFn f) : ℝ) / (Z W N : ℝ)

/-- The largest configuration probability. -/
noncomputable def Pmax (W : List Bool → ℕ) (N : ℕ) : ℝ :=
  univ.sup' univ_nonempty (P W N)

/-- `H_∞ = - log max_C P(C)`. -/
noncomputable def Hinf (W : List Bool → ℕ) (N : ℕ) : ℝ := -Real.log (Pmax W N)

/-- Renyi entropy `H_λ = (1 - λ)⁻¹ log Σ_C P(C)^λ`. -/
noncomputable def Hren (W : List Bool → ℕ) (lam : ℝ) (N : ℕ) : ℝ :=
  1 / (1 - lam) * Real.log (∑ f : Fin N → Bool, P W N f ^ lam)

/-- Size of the middle layer, `choose N (N/2)`. -/
def mid (N : ℕ) : ℕ := N.choose (N / 2)

lemma weight_eq {W : List Bool → ℕ} (hW : IsWeight W) : W = fun C => g C 0 :=
  funext (weight_unique hW)

theorem Z_catalan {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) : Z W N = catalan (N + 1) := by
  have h1 : (N + 2) * T N 0 = (N + 2) * catalan (N + 1) := by
    rw [T_central, ← succ_mul_catalan_eq_centralBinom]
  have h2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < N + 2) h1
  rw [weight_eq hW]
  exact h2

lemma Z_central {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) :
    (N + 2) * Z W N = Nat.centralBinom (N + 1) := by
  rw [Z_catalan hW, ← succ_mul_catalan_eq_centralBinom]

lemma Z_pos {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) : 0 < Z W N := by
  have h := Z_central hW N
  have := Nat.centralBinom_pos (N + 1)
  rcases Nat.eq_zero_or_pos (Z W N) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

lemma W_le_mid {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) (f : Fin N → Bool) :
    W (List.ofFn f) ≤ mid N := by
  rw [weight_eq hW]
  have h := g_le (List.ofFn f) 0
  rw [List.length_ofFn, Nat.add_zero] at h
  exact h.trans (Nat.choose_le_middle _ _)

/-- The half filled corner `1^(N/2) 0^(N - N/2)` attains the bound. -/
lemma exists_W_eq_mid {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) :
    ∃ f : Fin N → Bool, W (List.ofFn f) = mid N := by
  set l := List.replicate (N / 2) true ++ List.replicate (N - N / 2) false with hl
  have hlen : l.length = N := by simp [hl]; omega
  refine ⟨fun i => l[i.val]'(by omega), ?_⟩
  have : List.ofFn (fun i : Fin N => l[i.val]'(by omega)) = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp
  rw [this, weight_eq hW]
  show g l 0 = mid N
  rw [hl, g_corner, mid, show N / 2 + (N - N / 2) = N by omega]

theorem Pmax_eq {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) :
    Pmax W N = (mid N : ℝ) / (Z W N : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro f _
    unfold P
    gcongr
    exact_mod_cast W_le_mid hW N f
  · obtain ⟨f, hf⟩ := exists_W_eq_mid hW N
    have : P W N f = (mid N : ℝ) / (Z W N : ℝ) := by unfold P; rw [hf]
    rw [← this]
    exact Finset.le_sup' (P W N) (mem_univ f)

/-! ### Elementary bounds for central binomial coefficients -/

lemma centralBinom_rec (n : ℕ) :
    ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)
      = 2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

lemma centralBinom_sq_step (n : ℕ) :
    (Nat.centralBinom (n + 1) : ℝ) ^ 2
      = (2 * (2 * n + 1) / (n + 1)) ^ 2 * (Nat.centralBinom n : ℝ) ^ 2 := by
  have h := centralBinom_rec n
  have h' : (Nat.centralBinom (n + 1) : ℝ)
      = 2 * (2 * n + 1) / (n + 1) * (Nat.centralBinom n : ℝ) := by
    field_simp
    linear_combination h
  rw [h']; ring

lemma centralBinom_sq_upper (n : ℕ) :
    (Nat.centralBinom n : ℝ) ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : (2 * (2 * (n : ℝ) + 1) / (n + 1)) ^ 2 * (3 * ((n : ℝ) + 1) + 1)
        ≤ 16 * (3 * n + 1) := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [centralBinom_sq_step, pow_succ (16 : ℝ)]
    push_cast
    calc _ = (Nat.centralBinom n : ℝ) ^ 2
            * ((2 * (2 * (n : ℝ) + 1) / (n + 1)) ^ 2 * (3 * ((n : ℝ) + 1) + 1)) := by ring
      _ ≤ (Nat.centralBinom n : ℝ) ^ 2 * (16 * (3 * n + 1)) := by
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (Nat.centralBinom n : ℝ) ^ 2 * (3 * n + 1) * 16 := by ring
      _ ≤ 16 ^ n * 16 := by exact mul_le_mul_of_nonneg_right ih (by norm_num)

lemma centralBinom_sq_lower (n : ℕ) (hn : 1 ≤ n) :
    16 ^ n ≤ (Nat.centralBinom n : ℝ) ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  | succ n hn ih =>
    have hr : 16 * (4 * (n : ℝ))
        ≤ (2 * (2 * (n : ℝ) + 1) / (n + 1)) ^ 2 * (4 * ((n : ℝ) + 1)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [centralBinom_sq_step, pow_succ (16 : ℝ)]
    push_cast
    calc (16 : ℝ) ^ n * 16 ≤ (Nat.centralBinom n : ℝ) ^ 2 * (4 * n) * 16 :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (Nat.centralBinom n : ℝ) ^ 2 * (16 * (4 * n)) := by ring
      _ ≤ (Nat.centralBinom n : ℝ) ^ 2
            * ((2 * (2 * (n : ℝ) + 1) / (n + 1)) ^ 2 * (4 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring

lemma mid_bounds (N : ℕ) :
    (4 : ℝ) ^ N / 2 ≤ (mid N : ℝ) ^ 2 * (N + 1) ∧ (mid N : ℝ) ^ 2 * (N + 1) ≤ 4 ^ N := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · have hm : mid (2 * m) = Nat.centralBinom m := by
      rw [mid, Nat.centralBinom_eq_two_mul_choose, show 2 * m / 2 = m by omega]
    have h4 : (4 : ℝ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [hm, h4]
    push_cast
    have hu := centralBinom_sq_upper m
    have hc : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor
    · rcases Nat.eq_zero_or_pos m with rfl | hpos
      · norm_num
      · have hl := centralBinom_sq_lower m hpos
        nlinarith
    · nlinarith
  · have hm : 2 * mid (2 * m + 1) = Nat.centralBinom (m + 1) := by
      rw [mid, Nat.centralBinom_eq_two_mul_choose, show (2 * m + 1) / 2 = m by omega,
        show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ',
        Nat.choose_symm_half]
      ring
    have hmR : (mid (2 * m + 1) : ℝ) = (Nat.centralBinom (m + 1) : ℝ) / 2 := by
      rw [← hm]; push_cast; ring
    have h4 : (4 : ℝ) ^ (2 * m + 1) = 16 ^ (m + 1) / 4 := by
      rw [pow_succ, pow_mul, pow_succ (16 : ℝ)]; norm_num; ring
    rw [hmR, h4]
    have hu := centralBinom_sq_upper (m + 1)
    have hl := centralBinom_sq_lower (m + 1) (by omega)
    push_cast at hu hl ⊢
    have hc : (0 : ℝ) ≤ (Nat.centralBinom (m + 1) : ℝ) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> nlinarith

/-! ### The entropy at `λ = ∞` -/

/-- `H_∞(N) = N log 2 - log N + O(1)`, with explicit constant `10 log 2`. -/
theorem Hinf_asymptotic {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) (hN : 1 ≤ N) :
    |Hinf W N - (N * Real.log 2 - Real.log N)| ≤ 10 * Real.log 2 := by
  have hZ : (0 : ℝ) < Z W N := by exact_mod_cast Z_pos hW N
  have hmid : (0 : ℝ) < mid N := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self N 2)
  set c : ℝ := (Nat.centralBinom (N + 1) : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.centralBinom_pos (N + 1)
  have hZc : ((N : ℝ) + 2) * Z W N = c := by
    rw [hc]; exact_mod_cast Z_central hW N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : Hinf W N = Real.log (Z W N) - Real.log (mid N) := by
    rw [Hinf, Pmax_eq hW, Real.log_div hmid.ne' hZ.ne']; ring
  have hlZ : Real.log (Z W N) = Real.log c - Real.log (N + 2) := by
    rw [← hZc, Real.log_mul (by positivity) hZ.ne']; ring
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logsq : ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x ^ 2 * y) = 2 * Real.log x + Real.log y := by
    intro x y hx hy
    rw [Real.log_mul (by positivity) hy.ne', Real.log_pow]; norm_num
  -- bounds for log c
  have cu : 2 * Real.log c + Real.log (3 * N + 4) ≤ (N + 1) * (4 * Real.log 2) := by
    have h := centralBinom_sq_upper (N + 1)
    rw [← hc] at h
    push_cast at h
    rw [show 3 * ((N : ℝ) + 1) + 1 = 3 * N + 4 by ring] at h
    have h' := Real.log_le_log (by positivity) h
    rw [logsq c _ hcpos (by positivity), Real.log_pow, l16] at h'
    push_cast at h'
    exact h'
  have cl : (N + 1) * (4 * Real.log 2) ≤ 2 * Real.log c + Real.log (4 * (N + 1)) := by
    have h := centralBinom_sq_lower (N + 1) (by omega)
    rw [← hc] at h
    push_cast at h
    have h' := Real.log_le_log (by positivity) h
    rw [logsq c _ hcpos (by positivity), Real.log_pow, l16] at h'
    push_cast at h'
    exact h'
  -- bounds for log mid
  have mu : 2 * Real.log (mid N) + Real.log (N + 1) ≤ N * (2 * Real.log 2) := by
    have h' := Real.log_le_log (by positivity) (mid_bounds N).2
    rw [logsq _ _ hmid (by positivity), Real.log_pow, l4] at h'
    exact h'
  have ml : N * (2 * Real.log 2) - Real.log 2
      ≤ 2 * Real.log (mid N) + Real.log (N + 1) := by
    have h' := Real.log_le_log (by positivity) (mid_bounds N).1
    rw [logsq _ _ hmid (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_pow, l4] at h'
    exact h'
  -- comparison of logarithms of linear terms
  have shift : ∀ x a : ℝ, 0 < x → x ≤ a * N → 0 < a →
      Real.log x ≤ Real.log a + Real.log N := by
    intro x a hx hxa ha
    rw [← Real.log_mul ha.ne' (by positivity)]
    exact Real.log_le_log hx hxa
  have mono : ∀ x : ℝ, (N : ℝ) ≤ x → Real.log N ≤ Real.log x :=
    fun x hx => Real.log_le_log (by positivity) hx
  have a1 := mono (N + 1) (by linarith)
  have a2 := mono (N + 2) (by linarith)
  have a3 := mono (3 * N + 4) (by linarith)
  have b1 := shift (N + 1) 2 (by positivity) (by linarith) (by norm_num)
  have b2 := shift (N + 2) 4 (by positivity) (by linarith) (by norm_num)
  have b3 := shift (3 * N + 4) 8 (by positivity) (by linarith) (by norm_num)
  have b4 := shift (4 * (N + 1)) 8 (by positivity) (by linarith) (by norm_num)
  have a4 := mono (4 * (N + 1)) (by linarith)
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [l4] at b2
  rw [l8] at b3 b4
  rw [abs_le, hH, hlZ]
  constructor <;> linarith

/-- The conjecture fails at `λ = ∞`: the coefficient of `log N` is not `1/2`. -/
theorem not_half_at_infinity {W : List Bool → ℕ} (hW : IsWeight W) :
    ¬ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |Hinf W N - (N * Real.log 2 - (1 / 2) * Real.log N)| ≤ K := by
  rintro ⟨K, N0, h⟩
  have ht : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hbig, hN0, hN1⟩ :=
    ((ht.eventually_gt_atTop (2 * (K + 10 * Real.log 2))).and
      ((Filter.eventually_ge_atTop N0).and (Filter.eventually_ge_atTop 1))).exists
  have h1 := abs_le.mp (h N hN0)
  have h2 := abs_le.mp (Hinf_asymptotic hW N hN1)
  linarith [h1.1, h2.2]

/-! ### Finite `λ` -/

lemma P_nonneg (W : List Bool → ℕ) (N : ℕ) (f : Fin N → Bool) : 0 ≤ P W N f := by
  unfold P; positivity

lemma sum_P {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) : ∑ f, P W N f = 1 := by
  have hZ : (Z W N : ℝ) ≠ 0 := by exact_mod_cast (Z_pos hW N).ne'
  unfold P
  rw [← Finset.sum_div, div_eq_one_iff_eq hZ]
  simp [Z]

/-- `H_∞ ≤ H_λ ≤ λ/(λ-1) H_∞` for every finite `λ > 1`. -/
theorem Hren_sandwich {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) (lam : ℝ) (hl : 1 < lam) :
    Hinf W N ≤ Hren W lam N ∧ Hren W lam N ≤ lam / (lam - 1) * Hinf W N := by
  have hZ : (0 : ℝ) < Z W N := by exact_mod_cast Z_pos hW N
  have hmid : (0 : ℝ) < mid N := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self N 2)
  have hpm : 0 < Pmax W N := by rw [Pmax_eq hW]; positivity
  have hle : ∀ f, P W N f ≤ Pmax W N := fun f => Finset.le_sup' (P W N) (mem_univ f)
  obtain ⟨f0, -, hf0⟩ := Finset.exists_mem_eq_sup' univ_nonempty (P W N)
  change Pmax W N = P W N f0 at hf0
  set S := ∑ f : Fin N → Bool, P W N f ^ lam with hS
  have low : Pmax W N ^ lam ≤ S := by
    rw [hf0, hS]
    exact Finset.single_le_sum (f := fun f => P W N f ^ lam)
      (fun f _ => Real.rpow_nonneg (P_nonneg W N f) _) (mem_univ f0)
  have hSpos : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hpm _) low
  have up : S ≤ Pmax W N ^ (lam - 1) := by
    have : ∀ f, P W N f ^ lam ≤ P W N f * Pmax W N ^ (lam - 1) := by
      intro f
      have e : P W N f ^ lam = P W N f * P W N f ^ (lam - 1) := by
        conv_lhs => rw [show lam = 1 + (lam - 1) by ring]
        rw [Real.rpow_add' (P_nonneg W N f) (by linarith), Real.rpow_one]
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (P_nonneg W N f) (hle f) (by linarith)) (P_nonneg W N f)
    calc S ≤ ∑ f, P W N f * Pmax W N ^ (lam - 1) := Finset.sum_le_sum (fun f _ => this f)
      _ = Pmax W N ^ (lam - 1) := by rw [← Finset.sum_mul, sum_P hW, one_mul]
  have l1 := Real.log_le_log (Real.rpow_pos_of_pos hpm _) low
  have l2 := Real.log_le_log hSpos up
  rw [Real.log_rpow hpm] at l1 l2
  have hpos : 0 < lam - 1 := by linarith
  have e : Hren W lam N = -Real.log S / (lam - 1) := by
    unfold Hren
    rw [← hS, show 1 - lam = -(lam - 1) by ring, one_div_neg_eq_neg_one_div]
    ring
  rw [e, Hinf]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by nlinarith)

/-- `H_λ → H_∞` as `λ → ∞`, so `Hinf` is the limit used in the paper. -/
theorem tendsto_Hren {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) :
    Filter.Tendsto (fun lam => Hren W lam N) Filter.atTop (nhds (Hinf W N)) := by
  have h1 : Filter.Tendsto (fun lam : ℝ => Hinf W N + Hinf W N * (lam - 1)⁻¹)
      Filter.atTop (nhds (Hinf W N + Hinf W N * 0)) := by
    apply tendsto_const_nhds.add
    apply tendsto_const_nhds.mul
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) Filter.tendsto_id)
  rw [mul_zero, add_zero] at h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · filter_upwards [Filter.eventually_gt_atTop 1] with lam hl
    exact (Hren_sandwich hW N lam hl).1
  · filter_upwards [Filter.eventually_gt_atTop 1] with lam hl
    refine (Hren_sandwich hW N lam hl).2.trans (le_of_eq ?_)
    have : lam - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- No constant `K` serves all finite `λ > 1` in `H_λ = N log 2 - (1/2) log N + O(1)`. -/
theorem not_half_uniformly {W : List Bool → ℕ} (hW : IsWeight W) :
    ¬ ∃ K : ℝ, ∃ N0 : ℕ, ∀ lam : ℝ, 1 < lam → ∀ N ≥ N0,
      |Hren W lam N - (N * Real.log 2 - (1 / 2) * Real.log N)| ≤ K := by
  rintro ⟨K, N0, h⟩
  apply not_half_at_infinity hW
  refine ⟨K, N0, fun N hN => ?_⟩
  refine le_of_tendsto (((tendsto_Hren hW N).sub_const _).abs) ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with lam hl
  exact h lam hl N hN

/-! ### A finite value: `λ = 4000` -/

/-- All words of length `L`. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (words L).image (List.cons true) ∪ (words L).image (List.cons false)

lemma mem_words {L : ℕ} {w : List Bool} : w ∈ words L ↔ w.length = L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ L ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

lemma sum_words_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (F : List Bool → M) :
    ∑ w ∈ words (L + 1), F w = ∑ w ∈ words L, (F (true :: w) + F (false :: w)) := by
  rw [words, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [Finset.disjoint_left]
    simp

lemma card_words (L : ℕ) : (words L).card = 2 ^ L := by
  induction L with
  | zero => simp [words]
  | succ L ih =>
    rw [Finset.card_eq_sum_ones, sum_words_succ L (fun _ => 1), Finset.sum_const, ih,
      pow_succ, smul_eq_mul]

lemma sum_ofFn {M : Type*} [AddCommMonoid M] (L : ℕ) (F : List Bool → M) :
    ∑ f : Fin L → Bool, F (List.ofFn f) = ∑ w ∈ words L, F w := by
  induction L generalizing F with
  | zero => simp [words]
  | succ L ih =>
    rw [sum_succ, sum_words_succ]
    exact ih (fun w => F (true :: w) + F (false :: w))

/-- The `±1` walk. -/
def val : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then 1 else -1) + val w

lemma val_append (x y : List Bool) : val (x ++ y) = val x + val y := by
  induction x with
  | nil => simp [val]
  | cons b x ih => simp [val, ih]; ring

lemma val_count (w : List Bool) : val w = 2 * (w.count true : ℤ) - w.length := by
  induction w with
  | nil => simp [val]
  | cons b w ih => cases b <;> simp [val, ih] <;> ring

lemma val_flip (w : List Bool) : val (w.map (!·)) = -val w := by
  induction w with
  | nil => simp [val]
  | cons b w ih => cases b <;> simp [val, ih] <;> ring

lemma moment2 (L : ℕ) : ∑ w ∈ words L, val w ^ 2 = (L : ℤ) * 2 ^ L := by
  induction L with
  | zero => simp [words, val]
  | succ L ih =>
    have e : ∀ w, val (true :: w) ^ 2 + val (false :: w) ^ 2 = 2 * val w ^ 2 + 2 := by
      intro w; simp [val]; ring
    rw [sum_words_succ L (fun w => val w ^ 2)]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, card_words]
    push_cast
    ring

lemma moment4 (L : ℕ) : ∑ w ∈ words L, val w ^ 4 = (3 * (L : ℤ) ^ 2 - 2 * L) * 2 ^ L := by
  induction L with
  | zero => simp [words, val]
  | succ L ih =>
    have e : ∀ w, val (true :: w) ^ 4 + val (false :: w) ^ 4
        = 2 * val w ^ 4 + 12 * val w ^ 2 + 2 := by
      intro w; simp [val]; ring
    rw [sum_words_succ L (fun w => val w ^ 4)]
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih,
      moment2, Finset.sum_const, card_words]
    push_cast
    ring

/-- The walk started at `x` never leaves `[-B, B]`. -/
def stays (B : ℤ) : ℤ → List Bool → Prop
  | x, [] => |x| ≤ B
  | x, b :: w => |x| ≤ B ∧ stays B (x + if b then 1 else -1) w

instance (B x : ℤ) (w : List Bool) : Decidable (stays B x w) := by
  induction w generalizing x with
  | nil => unfold stays; infer_instance
  | cons b w ih => unfold stays; infer_instance

lemma stays_take {B x : ℤ} {w : List Bool} (h : stays B x w) (t : ℕ) :
    |x + val (w.take t)| ≤ B := by
  induction w generalizing x t with
  | nil => simpa [val, stays] using h
  | cons b w ih =>
    cases t with
    | zero => simpa [val] using h.1
    | succ t =>
      have := ih h.2 t
      simpa [val, add_assoc] using this

/-- Kolmogorov's maximal inequality, by induction on the length. -/
lemma kolmogorov (B : ℤ) (hB : 0 ≤ B) (L : ℕ) (x : ℤ) :
    ((words L).filter (fun w => ¬ stays B x w)).card * (B + 1) ^ 2
      ≤ 2 ^ L * (x ^ 2 + L) := by
  induction L generalizing x with
  | zero =>
    by_cases hx : |x| ≤ B
    · have : (words 0).filter (fun w => ¬ stays B x w) = ∅ := by
        simp [words, Finset.filter_singleton, stays, hx]
      rw [this]; simp; positivity
    · have h1 : (B + 1) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (by omega) (by omega) 2
      have h2 : ((words 0).filter (fun w => ¬ stays B x w)).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (by simp [words])
      have h3 : (((words 0).filter (fun w => ¬ stays B x w)).card : ℤ) ≤ 1 := by exact_mod_cast h2
      simpa using (mul_le_mul_of_nonneg_right h3 (sq_nonneg (B + 1))).trans (by simpa using h1)
  | succ L ih =>
    by_cases hx : |x| ≤ B
    · have split : ((words (L + 1)).filter (fun w => ¬ stays B x w)).card
          = ((words L).filter (fun w => ¬ stays B (x + 1) w)).card
            + ((words L).filter (fun w => ¬ stays B (x + -1) w)).card := by
        rw [Finset.card_filter, sum_words_succ L (fun w => if ¬ stays B x w then 1 else 0),
          Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
        simp [stays, hx]
      rw [split]
      have h1 := ih (x + 1)
      have h2 := ih (x + -1)
      have e : (2 : ℤ) ^ (L + 1) * (x ^ 2 + ((L + 1 : ℕ) : ℤ))
          = 2 ^ L * ((x + 1) ^ 2 + L) + 2 ^ L * ((x + -1) ^ 2 + L) := by
        push_cast; ring
      rw [e, Nat.cast_add, add_mul]
      exact add_le_add h1 h2
    · have h1 : (B + 1) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (by omega) (by omega) 2
      have h2 : ((words (L + 1)).filter (fun w => ¬ stays B x w)).card ≤ 2 ^ (L + 1) :=
        (Finset.card_filter_le _ _).trans (card_words _).le
      have h3 : (((words (L + 1)).filter (fun w => ¬ stays B x w)).card : ℤ) ≤ 2 ^ (L + 1) := by
        exact_mod_cast h2
      refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg (B + 1))).trans ?_
      exact mul_le_mul_of_nonneg_left (h1.trans (by omega)) (by positivity)

/-- Paley-Zygmund: a walk of length `s^2` ends at least at `s/2` with probability `≥ 3/32`. -/
lemma anti (s : ℕ) (hs : 1 ≤ s) :
    3 * 2 ^ (s ^ 2) ≤ 32 * ((words (s ^ 2)).filter (fun w => (s : ℤ) ≤ 2 * val w)).card := by
  set L := s ^ 2 with hL
  set E := (words L).filter (fun w => (s : ℤ) ≤ 2 * val w) with hE
  set E' := (words L).filter (fun w => 2 * val w ≤ -(s : ℤ)) with hE'
  set M := (words L).filter (fun w => ¬ |2 * val w| < (s : ℤ)) with hM
  have hcard : E'.card = E.card := by
    refine Finset.card_nbij' (fun w => w.map (!·)) (fun w => w.map (!·)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [hE, hE', Finset.coe_filter, Set.mem_ofPred_eq, mem_words] at hw ⊢
      rw [val_flip, List.length_map]; exact ⟨hw.1, by omega⟩
    · intro w hw
      simp only [hE, hE', Finset.coe_filter, Set.mem_ofPred_eq, mem_words] at hw ⊢
      rw [val_flip, List.length_map]; exact ⟨hw.1, by omega⟩
    · intro w _; simp [Function.comp_def]
    · intro w _; simp [Function.comp_def]
  have hMle : M.card ≤ 2 * E.card := by
    have : M ⊆ E ∪ E' := by
      intro w hw
      simp only [hM, hE, hE', Finset.mem_union, Finset.mem_filter] at hw ⊢
      have h := hw.2
      rw [abs_lt] at h
      rcases le_or_gt (s : ℤ) (2 * val w) with h1 | h1
      · exact Or.inl ⟨hw.1, h1⟩
      · exact Or.inr ⟨hw.1, by omega⟩
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    omega
  have hLs : (L : ℤ) = (s : ℤ) ^ 2 := by rw [hL]; push_cast; ring
  have split := Finset.sum_filter_add_sum_filter_not (words L)
    (fun w => |2 * val w| < (s : ℤ)) (fun w => val w ^ 2)
  rw [← hM, moment2] at split
  have small : 4 * ∑ w ∈ (words L).filter (fun w => |2 * val w| < (s : ℤ)), val w ^ 2
      ≤ (L : ℤ) * 2 ^ L := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (L : ℤ) ?_).trans ?_
    · intro w hw
      have h := (Finset.mem_filter.mp hw).2
      have := pow_le_pow_left₀ (abs_nonneg _) h.le 2
      rw [sq_abs] at this
      rw [hLs]; linarith
    · rw [nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_words L).le
  have big : 3 * ((L : ℤ) * 2 ^ L) ≤ 4 * ∑ w ∈ M, val w ^ 2 := by omega
  have cs := Finset.sum_mul_sq_le_sq_mul_sq M (fun _ => (1 : ℤ)) (fun w => val w ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  have m4 : ∑ w ∈ M, (val w ^ 2) ^ 2 ≤ 3 * (L : ℤ) ^ 2 * 2 ^ L := by
    have : ∑ w ∈ M, (val w ^ 2) ^ 2 ≤ ∑ w ∈ words L, val w ^ 4 := by
      simp only [← pow_mul, show 2 * 2 = 4 from rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => Even.pow_nonneg ⟨2, rfl⟩ _)
    rw [moment4] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    omega
  have hLpos : (0 : ℤ) < L := by rw [hLs]; positivity
  have key : 9 * (2 : ℤ) ^ L * ((L : ℤ) ^ 2 * 2 ^ L)
      ≤ 48 * M.card * ((L : ℤ) ^ 2 * 2 ^ L) := by
    have h1 := pow_le_pow_left₀ (by positivity) big 2
    have h2 := cs.trans (mul_le_mul_of_nonneg_left m4 (by positivity))
    nlinarith [h1, h2]
  have h3 := le_of_mul_le_mul_right key (by positivity)
  have h4 : 9 * 2 ^ L ≤ 48 * M.card := by exact_mod_cast h3
  omega

/-- Good sub-block for the upper path: length `4^j`. -/
def Sset (j : ℕ) : Finset (List Bool) :=
  (words (4 ^ j)).filter (fun w => stays (5 * 2 ^ j) 0 w ∧ (2 : ℤ) ^ j ≤ 2 * val w)

/-- Good block for the lower paths: length `180 * 4^j`. -/
def Tset (j : ℕ) : Finset (List Bool) :=
  (words (180 * 4 ^ j)).filter (fun w => stays (40 * 2 ^ j) 0 w)

lemma card_Sset (j : ℕ) : 2 ^ (4 ^ j) ≤ 20 * (Sset j).card := by
  have h4 : 4 ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ha := anti (2 ^ j) Nat.one_le_two_pow
  rw [← h4] at ha
  push_cast at ha
  have hk := kolmogorov (5 * 2 ^ j) (by positivity) (4 ^ j) 0
  set X := (words (4 ^ j)).filter (fun w => ¬ stays (5 * 2 ^ j) 0 w) with hX
  have hX25 : 25 * X.card ≤ 2 ^ (4 ^ j) := by
    have e : ((4 ^ j : ℕ) : ℤ) = (2 ^ j) ^ 2 := by exact_mod_cast h4
    rw [e] at hk
    have h5 : (25 * (X.card : ℤ)) * (2 ^ j) ^ 2 ≤ 2 ^ (4 ^ j) * (2 ^ j) ^ 2 := by
      have h6 : (5 * (2 : ℤ) ^ j) ^ 2 ≤ (5 * 2 ^ j + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by omega) 2
      have h7 := mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg X.card)
      nlinarith [h7, hk]
    exact_mod_cast le_of_mul_le_mul_right h5 (by positivity)
  have hsub : (words (4 ^ j)).filter (fun w => (2 : ℤ) ^ j ≤ 2 * val w) ⊆ Sset j ∪ X := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_union, Sset, hX, Finset.mem_filter, Finset.mem_filter]
    by_cases h : stays (5 * 2 ^ j) 0 w
    · exact Or.inl ⟨hw.1, h, hw.2⟩
    · exact Or.inr ⟨hw.1, h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma card_Tset (j : ℕ) : 7 * 2 ^ (180 * 4 ^ j) ≤ 8 * (Tset j).card := by
  have hk := kolmogorov (40 * 2 ^ j) (by positivity) (180 * 4 ^ j) 0
  set X := (words (180 * 4 ^ j)).filter (fun w => ¬ stays (40 * 2 ^ j) 0 w) with hX
  have h4 : (4 : ℤ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hX8 : 8 * X.card ≤ 2 ^ (180 * 4 ^ j) := by
    have e : ((180 * 4 ^ j : ℕ) : ℤ) = 180 * (2 ^ j) ^ 2 := by push_cast; rw [h4]
    rw [e] at hk
    have h5 : (8 * (X.card : ℤ)) * (2 ^ j) ^ 2 ≤ 2 ^ (180 * 4 ^ j) * (2 ^ j) ^ 2 := by
      have h6 : (40 * (2 : ℤ) ^ j) ^ 2 ≤ (40 * 2 ^ j + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by omega) 2
      have h7 := mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg X.card)
      have h8 : (0 : ℤ) ≤ 2 ^ (180 * 4 ^ j) * (2 ^ j) ^ 2 := by positivity
      nlinarith [h7, hk, h8]
    exact_mod_cast le_of_mul_le_mul_right h5 (by positivity)
  have := Finset.card_filter_add_card_filter_not (s := words (180 * 4 ^ j))
    (fun w => stays (40 * 2 ^ j) 0 w)
  rw [← hX, card_words] at this
  unfold Tset
  omega

/-- Concatenation of two families of words. -/
def conc (X Y : Finset (List Bool)) : Finset (List Bool) :=
  (X ×ˢ Y).image (fun p => p.1 ++ p.2)

lemma mem_conc {X Y : Finset (List Bool)} {w : List Bool} :
    w ∈ conc X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ++ y = w := by
  simp [conc, and_assoc]

lemma card_conc {X Y : Finset (List Bool)} {L : ℕ} (h : ∀ x ∈ X, x.length = L) :
    (conc X Y).card = X.card * Y.card := by
  rw [conc, Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq e
  rw [Finset.mem_coe, Finset.mem_product] at hp hq
  have := List.append_inj e (by rw [h _ hp.1, h _ hq.1])
  exact Prod.ext this.1 this.2

def rep (X : Finset (List Bool)) : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => conc (rep X k) X

lemma rep_spec (j k : ℕ) : ∀ w ∈ rep (Sset j) k,
    w.length = k * 4 ^ j ∧ (k : ℤ) * 2 ^ j ≤ 2 * val w ∧ val w ≤ 5 * k * 2 ^ j
      ∧ ∀ t, -(5 * 2 ^ j) ≤ val (w.take t) := by
  induction k with
  | zero => simp [rep, val]
  | succ k ih =>
    intro w hw
    rw [rep, mem_conc] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    obtain ⟨xl, xlo, xhi, xp⟩ := ih x hx
    rw [Sset, Finset.mem_filter, mem_words] at hy
    obtain ⟨yl, ys, ylo⟩ := hy
    have yhi := stays_take ys y.length
    rw [List.take_length, zero_add, abs_le] at yhi
    refine ⟨by rw [List.length_append, xl, yl]; ring, ?_, ?_, ?_⟩
    · rw [val_append]; push_cast; linarith
    · rw [val_append]; push_cast; linarith [yhi.2]
    · intro t
      rw [List.take_append, val_append]
      have h2 := stays_take ys (t - x.length)
      rw [zero_add, abs_le] at h2
      rcases le_or_gt x.length t with h | h
      · rw [List.take_of_length_le h]
        have : (0 : ℤ) ≤ val x := by
          have : (0 : ℤ) ≤ (k : ℤ) * 2 ^ j := by positivity
          omega
        linarith [h2.1]
      · rw [Nat.sub_eq_zero_of_le h.le, List.take_zero]
        simpa [val] using xp t

lemma card_rep (j k : ℕ) : (Sset j).card ^ k = (rep (Sset j) k).card := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep, card_conc (L := k * 4 ^ j) (fun x hx => (rep_spec j k x hx).1), ← ih, pow_succ]

/-- Upper paths. -/
def Afam : ℕ → Finset (List Bool)
  | 0 => {List.replicate 24 true}
  | J + 1 => conc (Afam J) (rep (Sset J) 180)

/-- Lower paths. -/
def Dfam : ℕ → Finset (List Bool)
  | 0 => {List.replicate 24 false}
  | J + 1 => conc (Dfam J) (Tset J)

def len : ℕ → ℕ
  | 0 => 24
  | J + 1 => len J + 180 * 4 ^ J

lemma len_eq (J : ℕ) : len J + 60 = 24 + 60 * 4 ^ J := by
  induction J with
  | zero => simp [len]
  | succ J ih => rw [len, pow_succ]; omega

lemma Afam_len (J : ℕ) : ∀ a ∈ Afam J, a.length = len J := by
  induction J with
  | zero => simp [Afam, len]
  | succ J ih =>
    intro a ha
    rw [Afam, mem_conc] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    rw [List.length_append, ih x hx, (rep_spec J 180 y hy).1, len]

lemma Dfam_len (J : ℕ) : ∀ a ∈ Dfam J, a.length = len J := by
  induction J with
  | zero => simp [Dfam, len]
  | succ J ih =>
    intro a ha
    rw [Dfam, mem_conc] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    rw [Tset, Finset.mem_filter, mem_words] at hy
    rw [List.length_append, ih x hx, hy.1, len]

/-- `Run h c d k`: the gap starting at `h` stays nonnegative and ends at `k`. -/
def Run : ℤ → List Bool → List Bool → ℤ → Prop
  | h, [], [], k => h = k ∧ 0 ≤ k
  | h, c :: C, d :: D, k => 0 ≤ h ∧ Run (h + (if c then 1 else 0) - (if d then 1 else 0)) C D k
  | _, _, _, _ => False

lemma Run_start {h k : ℤ} {C D : List Bool} (r : Run h C D k) : 0 ≤ h := by
  cases C <;> cases D <;> simp [Run] at r
  · omega
  · exact r.1

lemma Run_append {h m k : ℤ} {C D C' D' : List Bool} (r : Run h C D m) (r' : Run m C' D' k) :
    Run h (C ++ C') (D ++ D') k := by
  induction C generalizing h D with
  | nil =>
    cases D with
    | nil => simp only [Run] at r; rw [r.1]; simpa using r'
    | cons d D => simp [Run] at r
  | cons c C ih =>
    cases D with
    | nil => simp [Run] at r
    | cons d D =>
      simp only [Run, List.cons_append] at r ⊢
      exact ⟨r.1, ih r.2⟩

def mirror (w : List Bool) : List Bool := (w.map (!·)).reverse

lemma Run_mirror {h k : ℤ} {C D : List Bool} (r : Run h C D k) :
    Run k (mirror C) (mirror D) h := by
  induction C generalizing h D with
  | nil =>
    cases D with
    | nil =>
      simp only [Run] at r
      simp only [mirror, List.map_nil, List.reverse_nil, Run]
      omega
    | cons d D => simp [Run] at r
  | cons c C ih =>
    cases D with
    | nil => simp [Run] at r
    | cons d D =>
      simp only [Run] at r
      have h1 := Run_start r.2
      have e : ∀ x : Bool, ∀ w, mirror (x :: w) = mirror w ++ [!x] := by simp [mirror]
      rw [e, e]
      refine Run_append (ih r.2) ?_
      refine ⟨h1, ?_, r.1⟩
      cases c <;> cases d <;> simp

lemma Run_of_prefix (h : ℤ) (C D : List Bool) (hl : C.length = D.length)
    (hp : ∀ t, 0 ≤ h + ((C.take t).count true : ℤ) - ((D.take t).count true : ℤ)) :
    Run h C D (h + (C.count true : ℤ) - (D.count true : ℤ)) := by
  induction C generalizing h D with
  | nil =>
    cases D with
    | nil => simpa [Run] using hp 0
    | cons d D => simp at hl
  | cons c C ih =>
    cases D with
    | nil => simp at hl
    | cons d D =>
      refine ⟨by simpa using hp 0, ?_⟩
      have := ih (h + (if c then 1 else 0) - (if d then 1 else 0)) D (by simpa using hl) (by
        intro t
        have := hp (t + 1)
        cases c <;> cases d <;> simp at this ⊢ <;> omega)
      convert this using 1
      cases c <;> cases d <;> simp <;> omega

/-- Every upper path dominates every lower path, with final gap of order `2^J`. -/
lemma fam_run (J : ℕ) : ∀ a ∈ Afam J, ∀ d ∈ Dfam J,
    ∃ k : ℤ, Run 0 a d k ∧ 24 * 2 ^ J ≤ k ∧ k ≤ 500 * 2 ^ J := by
  induction J with
  | zero =>
    intro a ha d hd
    rw [Afam, Finset.mem_singleton] at ha
    rw [Dfam, Finset.mem_singleton] at hd
    subst ha hd
    refine ⟨24, ?_, by norm_num, by norm_num⟩
    have := Run_of_prefix 0 (List.replicate 24 true) (List.replicate 24 false) (by simp) (by
      intro t
      have e : (List.take t (List.replicate 24 false)).count true = 0 := by
        rw [List.take_replicate, List.count_replicate]; simp
      rw [e]; omega)
    simpa [List.count_replicate] using this
  | succ J ih =>
    intro a ha d hd
    rw [Afam, mem_conc] at ha
    rw [Dfam, mem_conc] at hd
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    obtain ⟨z, hz, w, hw, rfl⟩ := hd
    obtain ⟨k, hr, klo, khi⟩ := ih x hx z hz
    obtain ⟨yl, ylo, yhi, yp⟩ := rep_spec J 180 y hy
    rw [Tset, Finset.mem_filter, mem_words] at hw
    obtain ⟨wl, ws⟩ := hw
    have wp : ∀ t, |val (w.take t)| ≤ 40 * 2 ^ J := fun t => by
      simpa using stays_take ws t
    have hlen : y.length = w.length := by rw [yl, wl]
    have gap : ∀ t, 2 * (((y.take t).count true : ℤ) - ((w.take t).count true : ℤ))
        = val (y.take t) - val (w.take t) := by
      intro t
      rw [val_count, val_count, List.length_take, List.length_take, hlen]; ring
    have gapf := gap y.length
    rw [List.take_length, hlen, List.take_length] at gapf
    have wf := wp w.length
    rw [List.take_length, abs_le] at wf
    have hrun := Run_of_prefix k y w hlen (by
      intro t
      have := gap t
      have h1 := yp t
      have h2 := (abs_le.mp (wp t)).2
      have : (0 : ℤ) ≤ 2 ^ J := by positivity
      omega)
    refine ⟨_, Run_append hr hrun, ?_, ?_⟩
    · rw [pow_succ]
      push_cast at ylo
      omega
    · rw [pow_succ]
      push_cast at yhi
      omega

lemma card_Afam (J : ℕ) : 2 ^ (len J - 24) ≤ 20 ^ (180 * J) * (Afam J).card := by
  induction J with
  | zero => simp [len, Afam]
  | succ J ih =>
    have h24 : 24 ≤ len J := by have := len_eq J; have := Nat.one_le_pow J 4 (by norm_num); omega
    have e : len (J + 1) - 24 = (len J - 24) + 4 ^ J * 180 := by rw [len]; omega
    have hb : 2 ^ (4 ^ J * 180) ≤ 20 ^ 180 * (rep (Sset J) 180).card := by
      rw [← card_rep, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (card_Sset J) 180
    rw [e, pow_add (2 : ℕ), Afam, card_conc (Afam_len J),
      show 180 * (J + 1) = 180 * J + 180 by ring, pow_add (20 : ℕ)]
    calc _ ≤ (20 ^ (180 * J) * (Afam J).card) * (20 ^ 180 * (rep (Sset J) 180).card) :=
          Nat.mul_le_mul ih hb
      _ = _ := by ac_rfl

lemma card_Dfam (J : ℕ) : 7 ^ J * 2 ^ (len J - 24) ≤ 8 ^ J * (Dfam J).card := by
  induction J with
  | zero => simp [len, Dfam]
  | succ J ih =>
    have h24 : 24 ≤ len J := by have := len_eq J; have := Nat.one_le_pow J 4 (by norm_num); omega
    have e : len (J + 1) - 24 = (len J - 24) + 180 * 4 ^ J := by rw [len]; omega
    rw [e, pow_add (2 : ℕ), Dfam, card_conc (Dfam_len J), pow_succ (7 : ℕ), pow_succ (8 : ℕ)]
    calc _ = (7 ^ J * 2 ^ (len J - 24)) * (7 * 2 ^ (180 * 4 ^ J)) := by ac_rfl
      _ ≤ (8 ^ J * (Dfam J).card) * (8 * (Tset J).card) := Nat.mul_le_mul ih (card_Tset J)
      _ = _ := by ac_rfl

/-- Words that can be placed below `c`. -/
def Dset : List Bool → ℕ → Finset (List Bool)
  | [], h => if h = 0 then {[]} else ∅
  | false :: C, h => (Dset C h).image (List.cons false)
      ∪ (if h = 0 then ∅ else (Dset C (h - 1)).image (List.cons true))
  | true :: C, h => (Dset C (h + 1)).image (List.cons false) ∪ (Dset C h).image (List.cons true)

lemma card_Dset (C : List Bool) (h : ℕ) : (Dset C h).card ≤ g C h := by
  induction C generalizing h with
  | nil => simp only [Dset, g]; split <;> simp
  | cons c C ih =>
    cases c
    · simp only [Dset, g]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans (ih h)) ?_)
      split
      · simp
      · exact Finset.card_image_le.trans (ih _)
    · simp only [Dset, g]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans (ih _))
        (Finset.card_image_le.trans (ih _)))

lemma Run_mem (C D : List Bool) (h : ℕ) (r : Run h C D 0) : D ∈ Dset C h := by
  induction C generalizing h D with
  | nil =>
    cases D with
    | nil =>
      simp only [Run] at r
      have : h = 0 := by omega
      simp [Dset, this]
    | cons d D => simp [Run] at r
  | cons c C ih =>
    cases D with
    | nil => simp [Run] at r
    | cons d D =>
      have r2 := r.2
      have h1 := Run_start r2
      cases c <;> cases d
      · have := ih D h (by simpa using r2)
        simp [Dset, this]
      · have h0 : h ≠ 0 := by simp at h1; omega
        have := ih D (h - 1) (by
          rw [Nat.cast_sub (by omega)]; simpa using r2)
        simp [Dset, h0, this]
      · have := ih D (h + 1) (by simpa using r2)
        simp [Dset, this]
      · have := ih D h (by simpa using r2)
        simp [Dset, this]

open Classical in
/-- The lower paths below `a` ending at gap `k`. -/
noncomputable def Ak (J : ℕ) (a : List Bool) (k : ℕ) : Finset (List Bool) :=
  (Dfam J).filter (fun d => Run 0 a d k)

lemma mem_Ak {J : ℕ} {a d : List Bool} {k : ℕ} : d ∈ Ak J a k ↔ d ∈ Dfam J ∧ Run 0 a d k := by
  classical
  simp [Ak]

lemma sum_Ak (J : ℕ) (a : List Bool) (ha : a ∈ Afam J) :
    (Dfam J).card ≤ ∑ k ∈ range (500 * 2 ^ J + 1), (Ak J a k).card := by
  have : Dfam J ⊆ (range (500 * 2 ^ J + 1)).biUnion (Ak J a) := by
    intro d hd
    obtain ⟨k, hr, klo, khi⟩ := fam_run J a ha d hd
    have k0 : 0 ≤ k := le_trans (by positivity) klo
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    rw [Finset.mem_biUnion]
    refine ⟨m, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : m ≤ 500 * 2 ^ J := by exact_mod_cast khi
      omega
    · rw [mem_Ak]; exact ⟨hd, hr⟩
  exact (Finset.card_le_card this).trans Finset.card_biUnion_le

lemma glue (J : ℕ) (a b : List Bool) :
    ∑ k ∈ range (500 * 2 ^ J + 1), (Ak J a k).card * (Ak J b k).card
      ≤ g (a ++ mirror b) 0 := by
  refine le_trans ?_ (card_Dset (a ++ mirror b) 0)
  have inj : ∀ k, (conc (Ak J a k) ((Ak J b k).image mirror)).card
      = (Ak J a k).card * (Ak J b k).card := by
    intro k
    rw [card_conc (L := len J) (fun x hx => Dfam_len J x (mem_Ak.mp hx).1),
      Finset.card_image_of_injective]
    intro u v e
    have : Function.Injective (fun x : Bool => !x) := fun p q h => by simpa using h
    exact (List.map_injective_iff.mpr this) (List.reverse_injective e)
  simp only [← inj]
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨k, _, hw⟩ := hw
    rw [mem_conc] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    rw [Finset.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [mem_Ak] at hx hy'
    exact Run_mem _ _ 0 (Run_append hx.2 (Run_mirror hy'.2))
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    rw [mem_conc] at h1 h2
    obtain ⟨x, hx, y, _, rfl⟩ := h1
    obtain ⟨x', hx', y', _, e⟩ := h2
    rw [mem_Ak] at hx hx'
    have hxx := (List.append_inj e (by rw [Dfam_len J x' hx'.1, Dfam_len J x hx.1])).1
    subst hxx
    have uniq : ∀ (C D : List Bool) (h m m' : ℤ), Run h C D m → Run h C D m' → m = m' := by
      intro C
      induction C with
      | nil =>
        intro D h m m' r r'
        cases D <;> simp [Run] at r r'
        omega
      | cons c C ih =>
        intro D h m m' r r'
        cases D with
        | nil => simp [Run] at r
        | cons d D => exact ih D _ m m' r.2 r'.2
    exact hne (by exact_mod_cast uniq _ _ _ _ _ hx.2 hx'.2)

/-- Lower bound for the average weight over the glued family. -/
lemma first_moment (J : ℕ) :
    (Afam J).card ^ 2 * (Dfam J).card ^ 2
      ≤ (500 * 2 ^ J + 1) * ∑ p ∈ Afam J ×ˢ Afam J, g (p.1 ++ mirror p.2) 0 := by
  set K := range (500 * 2 ^ J + 1) with hK
  set F : ℕ → ℕ := fun k => ∑ a ∈ Afam J, (Ak J a k).card with hF
  have h1 : (Afam J).card * (Dfam J).card ≤ ∑ k ∈ K, F k := by
    simp only [hF]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun a ha => sum_Ak J a ha)
  have h2 : (∑ k ∈ K, F k) ^ 2 ≤ K.card * ∑ k ∈ K, F k ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∑ k ∈ K, F k ^ 2 ≤ ∑ p ∈ Afam J ×ˢ Afam J, g (p.1 ++ mirror p.2) 0 := by
    have e : ∑ k ∈ K, F k ^ 2
        = ∑ p ∈ Afam J ×ˢ Afam J, ∑ k ∈ K, (Ak J p.1 k).card * (Ak J p.2 k).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [hF, sq, Finset.sum_mul_sum, Finset.sum_product]
    rw [e]
    exact Finset.sum_le_sum (fun p _ => glue J p.1 p.2)
  rw [← mul_pow]
  have hKc : K.card = 500 * 2 ^ J + 1 := by rw [hK, Finset.card_range]
  rw [hKc] at h2
  exact (Nat.pow_le_pow_left h1 2).trans (h2.trans (Nat.mul_le_mul_left _ h3))

/-- Lower bound for `Σ_C W(C)^(n+1)` at length `N = 2 len J`. -/
lemma moment_lower (J n : ℕ) :
    (Afam J).card ^ 2 * (Dfam J).card ^ (2 * (n + 1))
      ≤ (501 * 2 ^ J) ^ (n + 1) * ∑ w ∈ words (len J + len J), g w 0 ^ (n + 1) := by
  set S := Afam J ×ˢ Afam J with hS
  set G : List Bool × List Bool → ℕ := fun p => g (p.1 ++ mirror p.2) 0 with hG
  set X := ∑ w ∈ words (len J + len J), g w 0 ^ (n + 1) with hX
  have hsub : ∑ p ∈ S, G p ^ (n + 1) ≤ X := by
    have inj : Set.InjOn (fun p : List Bool × List Bool => p.1 ++ mirror p.2) S := by
      intro p hp q hq e
      rw [hS, Finset.coe_product, Set.mem_prod] at hp hq
      have := List.append_inj e (by rw [Afam_len J _ hp.1, Afam_len J _ hq.1])
      have hm : Function.Injective mirror := by
        intro u v e
        have : Function.Injective (fun x : Bool => !x) := fun p q h => by simpa using h
        exact (List.map_injective_iff.mpr this) (List.reverse_injective e)
      exact Prod.ext this.1 (hm this.2)
    rw [hG, hX, ← Finset.sum_image (f := fun w => g w 0 ^ (n + 1)) inj]
    apply Finset.sum_le_sum_of_subset
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [hS, Finset.mem_product] at hp
    rw [mem_words, List.length_append, Afam_len J _ hp.1, mirror, List.length_reverse,
      List.length_map, Afam_len J _ hp.2]
  have jensen : (∑ p ∈ S, G p) ^ (n + 1) ≤ S.card ^ n * ∑ p ∈ S, G p ^ (n + 1) := by
    exact_mod_cast pow_sum_le_card_mul_sum_pow (s := S) (f := G) (fun _ _ => Nat.zero_le _) n
  have hc : S.card = (Afam J).card ^ 2 := by rw [hS, Finset.card_product, sq]
  have hfm : (Afam J).card ^ 2 * (Dfam J).card ^ 2 ≤ (501 * 2 ^ J) * ∑ p ∈ S, G p := by
    refine (first_moment J).trans (Nat.mul_le_mul_right _ ?_)
    have := Nat.one_le_two_pow (n := J)
    omega
  have hA : 0 < (Afam J).card := by
    have h := card_Afam J
    rcases Nat.eq_zero_or_pos (Afam J).card with h0 | h0
    · rw [h0, mul_zero] at h
      exact absurd h (by simp)
    · exact h0
  have big := (Nat.pow_le_pow_left hfm (n + 1)).trans (le_of_eq (mul_pow _ _ _))
  have big2 := big.trans (Nat.mul_le_mul_left _ (jensen.trans (Nat.mul_le_mul_left _ hsub)))
  rw [hc] at big2
  refine Nat.le_of_mul_le_mul_left (c := ((Afam J).card ^ 2) ^ n) ?_ (by positivity)
  calc ((Afam J).card ^ 2) ^ n * ((Afam J).card ^ 2 * (Dfam J).card ^ (2 * (n + 1)))
      = ((Afam J).card ^ 2 * (Dfam J).card ^ 2) ^ (n + 1) := by
        rw [mul_pow, ← pow_mul (Dfam J).card, pow_succ ((Afam J).card ^ 2)]; ac_rfl
    _ ≤ (501 * 2 ^ J) ^ (n + 1) * (((Afam J).card ^ 2) ^ n * X) := big2
    _ = ((Afam J).card ^ 2) ^ n * ((501 * 2 ^ J) ^ (n + 1) * X) := by ac_rfl

/-- At `λ = 4000` even the lower half of the conjectured estimate fails. -/
theorem no_lower_bound_4000 {W : List Bool → ℕ} (hW : IsWeight W) :
    ¬ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      -K ≤ Hren W 4000 N - (N * Real.log 2 - (1 / 2) * Real.log N) := by
  rintro ⟨K, N0, h⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C0 : ℝ := 4000 * Real.log 501 + 2 * 4001 * 24 * Real.log 2 + 2 * 4000 * Real.log 2
    + 3999 * (Real.log 120 / 2 + K) with hC0
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, N0 ≤ J ∧ C0 / Real.log 2 < J := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (max (N0 : ℝ) (C0 / Real.log 2))
    refine ⟨J, ?_, lt_of_le_of_lt (le_max_right _ _) hJ⟩
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hJ).le
  rw [div_lt_iff₀ l2] at hJ2
  set m := len J with hm
  set N := m + m with hN
  have hlen := len_eq J
  rw [← hm] at hlen
  have h4J : 1 ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have hJ4 : J < 4 ^ J := Nat.lt_pow_self (by norm_num)
  have hNlo : 4 ^ J ≤ N := by omega
  have hNhi : N ≤ 120 * 4 ^ J := by omega
  have hNN0 : N0 ≤ N := by omega
  have hm24 : 24 ≤ m := by omega
  have H := h N hNN0
  have hZ : (0 : ℝ) < Z W N := by exact_mod_cast Z_pos hW N
  set X := ∑ w ∈ words N, g w 0 ^ 4000 with hX
  have hA : (0 : ℝ) < (Afam J).card := by
    have h := card_Afam J
    have : 0 < (Afam J).card := by
      rcases Nat.eq_zero_or_pos (Afam J).card with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h (by simp)
      · exact h0
    exact_mod_cast this
  have hD : (0 : ℝ) < (Dfam J).card := by
    have h := card_Dfam J
    have : 0 < (Dfam J).card := by
      rcases Nat.eq_zero_or_pos (Dfam J).card with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h (by simp)
      · exact h0
    exact_mod_cast this
  have ml : ((Afam J).card : ℝ) ^ 2 * ((Dfam J).card : ℝ) ^ 8000
      ≤ (501 * 2 ^ J) ^ 4000 * (X : ℝ) := by
    have := moment_lower J 3999
    rw [show 3999 + 1 = 4000 from rfl, show 2 * 4000 = 8000 from rfl, ← hm, ← hN, ← hX] at this
    exact_mod_cast this
  have hXpos : (0 : ℝ) < X :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (pow_pos hA _) (pow_pos hD _)) ml)
      (by positivity)
  have hsum : ∑ f : Fin N → Bool, P W N f ^ (4000 : ℝ) = (X : ℝ) / (Z W N : ℝ) ^ 4000 := by
    have e : ∀ f : Fin N → Bool, P W N f ^ (4000 : ℝ)
        = (g (List.ofFn f) 0 : ℝ) ^ 4000 / (Z W N : ℝ) ^ 4000 := by
      intro f
      rw [show (4000 : ℝ) = ((4000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, P, div_pow]
      rw [show W (List.ofFn f) = g (List.ofFn f) 0 from weight_unique hW _]
    simp only [e]
    rw [← Finset.sum_div, sum_ofFn N (fun w => (g w 0 : ℝ) ^ 4000), hX]
    push_cast
    rfl
  -- logarithms
  have lX := Real.log_le_log (mul_pos (pow_pos hA _) (pow_pos hD _)) ml
  rw [Real.log_mul (pow_pos hA _).ne' (pow_pos hD _).ne',
    Real.log_mul (pow_ne_zero _ (by positivity)) hXpos.ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at lX
  have lA : ((m : ℝ) - 24) * Real.log 2
      ≤ 180 * J * Real.log 20 + Real.log (Afam J).card := by
    have h : (2 : ℝ) ^ (m - 24) ≤ 20 ^ (180 * J) * (Afam J).card := by
      exact_mod_cast card_Afam J
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) hA.ne', Real.log_pow, Real.log_pow, Nat.cast_sub hm24] at h'
    push_cast at h'
    exact h'
  have lD : J * Real.log 7 + ((m : ℝ) - 24) * Real.log 2
      ≤ J * Real.log 8 + Real.log (Dfam J).card := by
    have h : (7 : ℝ) ^ J * 2 ^ (m - 24) ≤ 8 ^ J * (Dfam J).card := by
      exact_mod_cast card_Dfam J
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hD.ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hm24] at h'
    push_cast at h'
    exact h'
  have lZ : Real.log (Z W N) + J * Real.log 8 ≤ (N + 1) * Real.log 4 := by
    have hz : (Z W N : ℝ) * 8 ^ J ≤ 4 ^ (N + 1) := by
      have h1 := centralBinom_sq_upper (N + 1)
      have h2 : ((N : ℝ) + 2) * Z W N = Nat.centralBinom (N + 1) := by
        exact_mod_cast Z_central hW N
      rw [← h2] at h1
      have h3 : (4 : ℝ) ^ J ≤ N := by exact_mod_cast hNlo
      have h4 : ((8 : ℝ) ^ J) ^ 2 = (4 ^ J) ^ 3 := by
        rw [← pow_mul, ← pow_mul, mul_comm J 2, mul_comm J 3, pow_mul, pow_mul]; norm_num
      have h5 : (16 : ℝ) ^ (N + 1) = (4 ^ (N + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm (N + 1), pow_mul]; norm_num
      have h6 : ((8 : ℝ) ^ J) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 * (3 * ((N + 1 : ℕ) : ℝ) + 1) := by
        rw [h4, show (4 ^ J : ℝ) ^ 3 = (4 ^ J) ^ 2 * 4 ^ J by ring]
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        · push_cast; linarith
        · positivity
        · positivity
      have h7 : ((Z W N : ℝ) * 8 ^ J) ^ 2 ≤ (4 ^ (N + 1)) ^ 2 := by
        rw [mul_pow, ← h5]
        refine le_trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)) (le_trans (le_of_eq ?_) h1)
        ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp h7
    have h' := Real.log_le_log (by positivity) hz
    rw [Real.log_mul hZ.ne' (by positivity), Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    exact h'
  have lN : Real.log N ≤ Real.log 120 + J * (2 * Real.log 2) := by
    have h1 : (N : ℝ) ≤ 120 * 4 ^ J := by exact_mod_cast hNhi
    have h0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le h4J hNlo)
    have h' := Real.log_le_log h0 h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h'
    push_cast at h'
    exact h'
  have hren : Hren W 4000 N = -(Real.log X - 4000 * Real.log (Z W N)) / 3999 := by
    unfold Hren
    rw [hsum, Real.log_div hXpos.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hren] at H
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have l20 : Real.log 20 ≤ 5 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (show (20 : ℝ) ≤ 2 ^ 5 by norm_num)
    rw [Real.log_pow] at this
    exact_mod_cast this
  have l7 : 5 * Real.log 2 ≤ 2 * Real.log 7 - Real.log 2 / 2 := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 11 ≤ 7 ^ 4 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hNR : (N : ℝ) = 2 * m := by rw [hN]; push_cast; ring
  rw [l4] at lZ
  rw [l8] at lZ lD
  rw [hNR] at H lZ lN
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have p20 := mul_le_mul_of_nonneg_left l20 hJ0
  have p7 := mul_le_mul_of_nonneg_left l7 hJ0
  have pJ : (0 : ℝ) ≤ J * Real.log 2 := by positivity
  push_cast at lX
  rw [hC0] at hJ2
  linarith

/-- The Renyi entropy does not increase with `λ` (on `λ > 1`). -/
theorem Hren_antitone {W : List Bool → ℕ} (hW : IsWeight W) (N : ℕ) (mu lam : ℝ)
    (hmu : 1 < mu) (hle : mu ≤ lam) : Hren W lam N ≤ Hren W mu N := by
  have hZ : (0 : ℝ) < Z W N := by exact_mod_cast Z_pos hW N
  have hmid : (0 : ℝ) < mid N := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self N 2)
  have hpm : 0 < Pmax W N := by rw [Pmax_eq hW]; positivity
  obtain ⟨f0, -, hf0⟩ := Finset.exists_mem_eq_sup' univ_nonempty (P W N)
  change Pmax W N = P W N f0 at hf0
  have pow : ∀ l : ℝ, 1 < l → ∀ f, P W N f * P W N f ^ (l - 1) = P W N f ^ l := by
    intro l hl f
    conv_rhs => rw [show l = 1 + (l - 1) by ring]
    rw [Real.rpow_add' (P_nonneg W N f) (by linarith), Real.rpow_one]
  have pos : ∀ l : ℝ, 0 < ∑ f : Fin N → Bool, P W N f ^ l := by
    intro l
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (hf0 ▸ hpm) l) ?_
    exact Finset.single_le_sum (f := fun f => P W N f ^ l)
      (fun f _ => Real.rpow_nonneg (P_nonneg W N f) _) (mem_univ f0)
  have h1 : 0 < mu - 1 := by linarith
  have h2 : 0 < lam - 1 := by linarith
  set q := (lam - 1) / (mu - 1) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ h1]; linarith
  have key := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun f => P W N f)
    (fun f => P W N f ^ (mu - 1)) (fun f _ => P_nonneg W N f) (sum_P hW N)
    (fun f _ => Real.rpow_nonneg (P_nonneg W N f) _) hq1
  have e : ∀ f, (P W N f ^ (mu - 1)) ^ q = P W N f ^ (lam - 1) := by
    intro f
    rw [← Real.rpow_mul (P_nonneg W N f)]
    congr 1
    rw [hq]; field_simp
  simp only [e, pow mu hmu, pow lam (lt_of_lt_of_le hmu hle)] at key
  have lk := Real.log_le_log (Real.rpow_pos_of_pos (pos mu) _) key
  rw [Real.log_rpow (pos mu), hq, div_mul_eq_mul_div, div_le_iff₀ h1] at lk
  have ex : ∀ l : ℝ, Hren W l N = -Real.log (∑ f : Fin N → Bool, P W N f ^ l) / (l - 1) := by
    intro l
    unfold Hren
    rw [show 1 - l = -(l - 1) by ring, one_div_neg_eq_neg_one_div]
    ring
  rw [ex, ex, div_le_div_iff₀ h2 h1]
  nlinarith [lk]

/-- **Main result.** For every real `λ ≥ 4000` the conjectured estimate (110) is false. -/
theorem conjecture_false {W : List Bool → ℕ} (hW : IsWeight W) (lam : ℝ) (hl : 4000 ≤ lam) :
    ¬ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |Hren W lam N - (N * Real.log 2 - (1 / 2) * Real.log N)| ≤ K := by
  rintro ⟨K, N0, h⟩
  refine no_lower_bound_4000 hW ⟨K, N0, fun N hN => ?_⟩
  have h1 := (abs_le.mp (h N hN)).1
  have h2 := Hren_antitone hW N 4000 lam (by norm_num) hl
  linarith

/-- The same as an existence statement: some weight obeys the rules and has this property, so
nothing
is assumed. -/
theorem conjecture_false_explicit :
    ∃ W : List Bool → ℕ, IsWeight W ∧ ∀ lam : ℝ, 4000 ≤ lam →
      ¬ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
        |Hren W lam N - (N * Real.log 2 - (1 / 2) * Real.log N)| ≤ K :=
  ⟨_, isWeight_g, conjecture_false isWeight_g⟩

/-- The form (111), restated with the explicit path count and without `Z`, `P`, `Hren`:
for `λ ≥ 4000` the quantity `e^(H_λ)` is not of exact order `2^N / √N`. -/
theorem conjecture_false_exponential (lam : ℝ) (hl : 4000 ≤ lam) :
    ¬ ∃ a b : ℝ, 0 < a ∧ ∃ N0 : ℕ, ∀ N ≥ N0,
      a * ((2 : ℝ) ^ N / Real.sqrt N) ≤
        Real.exp ((1 - lam)⁻¹ * Real.log (∑ f : Fin N → Bool,
          ((g (List.ofFn f) 0 : ℝ) / ∑ f' : Fin N → Bool, (g (List.ofFn f') 0 : ℝ)) ^ lam))
      ∧ Real.exp ((1 - lam)⁻¹ * Real.log (∑ f : Fin N → Bool,
          ((g (List.ofFn f) 0 : ℝ) / ∑ f' : Fin N → Bool, (g (List.ofFn f') 0 : ℝ)) ^ lam))
        ≤ b * ((2 : ℝ) ^ N / Real.sqrt N) := by
  rintro ⟨a, b, ha, N0, h⟩
  refine conjecture_false isWeight_g lam hl
    ⟨max (-Real.log a) (Real.log b), max N0 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := h N (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := le_trans (le_max_right N0 1) hN
  have hH : Hren (fun C => g C 0) lam N
      = (1 - lam)⁻¹ * Real.log (∑ f : Fin N → Bool,
          ((g (List.ofFn f) 0 : ℝ) / ∑ f' : Fin N → Bool, (g (List.ofFn f') 0 : ℝ)) ^ lam) := by
    unfold Hren P Z
    push_cast
    rw [one_div]
  rw [← hH] at h1 h2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hm : (0 : ℝ) < (2 : ℝ) ^ N / Real.sqrt N := by positivity
  have hlm : Real.log ((2 : ℝ) ^ N / Real.sqrt N) = N * Real.log 2 - 1 / 2 * Real.log N := by
    rw [Real.log_div (by positivity) hs.ne', Real.log_pow, Real.log_sqrt hNr.le]; ring
  have hb : 0 < b := pos_of_mul_pos_left ((Real.exp_pos _).trans_le h2) hm.le
  have l1 := Real.log_le_log (mul_pos ha hm) h1
  have l2 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_mul ha.ne' hm.ne', Real.log_exp, hlm] at l1
  rw [Real.log_mul hb.ne' hm.ne', Real.log_exp, hlm] at l2
  have m1 := le_max_left (-Real.log a) (Real.log b)
  have m2 := le_max_right (-Real.log a) (Real.log b)
  rw [abs_le]; constructor <;> linarith

end AppliedTheorems.TasepMaximalCurrent
