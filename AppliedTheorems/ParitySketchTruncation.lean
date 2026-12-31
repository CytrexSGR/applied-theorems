import Mathlib

/-!
# When is truncation the best linear sketch for testing a correlation?

Setting. Under hypothesis `h` in `{0, 1}` the input is a vector `Z` of `n` i.i.d.
Bernoulli(`p_h`) bits. In the two terminal language `Z` is the noise between a uniform source and
its correlated copy, and `p_h = (1 - rho_h) / 2`. A `k`-bit linear sketch is a `k x n` matrix
`G` over the field with two elements, the output is `G Z`. One sketch is at least as informative
as another (Blackwell dominance) if one stochastic kernel, the same under both hypotheses,
turns the law of the first output into the law of the second (`Dominates`, `SketchDominates`).
Truncation keeps the first `k` bits. `TruncationOptimal k n p0 p1` says that truncation is at
least as informative as every `k`-bit linear sketch. The boundary condition `Cond k p0 p1`,
for `p0 < p1 <= 1/2` and `q = 1 - p`, is
`(q0^(k+1) + p0^(k+1)) / q0^k <= (q1^(k+1) + p1^(k+1)) / q1^k`.

## What is proved

* Necessity (`cond_of_truncationOptimal`): for all `k < n` and `0 <= p0 <= p1 <= 1/2`,
  optimality of truncation implies `Cond k p0 p1`.
* Block length `n = k + 1`, every `k` (`truncationOptimal_succ_iff`): for
  `0 < p0 < p1 <= 1/2` truncation is optimal if and only if `Cond k p0 p1`.
* At most four output bits, every `n > k` (`truncationOptimal_iff_of_le_four`): the same
  equivalence for `k <= 4`.
* Both equivalences for all pairs `0 < p0, p1 < 1` on the same side of `1/2`, after folding to
  `[0, 1/2]` and ordering (`truncationOptimal_iff_same_side`).
* Conditional result for general `k` (`truncationOptimal_iff_of_lemma`): if for every `m <= k`
  the condition `Cond m` implies that the syndrome of `m + 1` bits is a random affine image of
  `m` bits (`SynSim`), then the equivalence holds for every `n > k`. This premise is proved here
  for `m <= 4` (`synSim_le_four`).
* No other sketch can be optimal (`isCoordinateSketch_of_sketchDominates`): for
  `0 < p0 < p1 <= 1/2` and `k <= n`, a sketch that is at least as informative as truncation
  reads `k` coordinates through an invertible map. Hence some linear sketch is optimal exactly
  when truncation is (`optimalExists_iff_same_side`), and if `Cond k` fails with `k < n` there
  is no optimal sketch at all (`not_exists_optimal_of_not_cond`).
* Every fixed pair fails for large `k` (`eventually_not_truncationOptimal`): for fixed
  `0 < p0 < p1 < 1/2`, truncation is not optimal for any large `k` and any `n > k`.
* `n = k` is trivial (`truncationOptimal_self_length`).

## What is not proved

* Sufficiency of `Cond k` for `k >= 5` and `n >= k + 2` is open. It is not claimed here; only
  the implication from the simulation premise above.
* The case of parameters on opposite sides of `1/2` (truncation is then optimal according to
  arXiv 2611.03979, Theorem 1) is not formalised.
* In the degenerate cases `p_h` in `{0, 1}` only necessity (for `p0 = 0`) is covered. The
  statements on uniqueness of the optimal sketch do need `0 < p0`.
* Two terminal sketches `(G X, H Y)` are not formalised, only sketches of the noise vector.
* The extension of sufficiency, for every `k` and `n`, to sketches whose kernel is spanned by
  vectors with disjoint supports is not formalised.

## Proof idea

Necessity: compare the likelihood ratio of the all-zero syndrome `(Z_i + Z_k)`, `i < k`, with
the largest likelihood ratio of `k` bits.

`n = k + 1`: a sketch of rank at most `k` has a nonzero kernel vector, so it is a function of
one syndrome and of the remaining raw bits. The syndrome of `m + 1` bits is a degradation of
`m` bits under `Cond m` (`syn_dominated`): the Neyman-Pearson tests are matched one by one,
using that a certain coefficient sequence changes sign at most once, and a finite
Blackwell-Sherman-Stein theorem (`dominates_of_tests`) turns this into a kernel.

General `n`: that kernel is not enough for an induction over the columns. If the syndrome is a
random affine image of source bits, inserting it into the sketch yields a sketch of one bit
less (`affSim_of_synSim`). For `m <= 4` such affine channels are written down explicitly.

Uniqueness: a Bernoulli(`p`) bit is uniform with probability `2 p` and zero otherwise. Coupling
two such random sets of uniform coordinates shows that `P_p(G Z = v) / p^k` does not increase
in `p` on `(0, 1/2]`, and for `v` in the image of `G` decreases strictly unless `G` is a
coordinate sketch (`law_ratio`).

## Sources

* The question of the exact region of parameters, and of optimal sketches outside it:
  Cung, Girish, Telatar, arXiv 2611.03979, section 1.3.
* Predecessor with the boundaries for `(k, n) = (1, 2), (2, 3)` and numerical pictures:
  arXiv 2601.10526, section 5.

No claim of novelty is made.
-/

set_option linter.unusedSectionVars false

namespace AppliedTheorems.ParitySketchTruncation

open Finset

/-! ## Definitions -/

/-- Probability of one bit `b` under the Bernoulli(`p`) law. -/
def wt (p : ℝ) (b : ZMod 2) : ℝ := if b = 0 then 1 - p else p

/-- Probability of the bit vector `z` when its coordinates are i.i.d. Bernoulli(`p`). -/
def bern {ι : Type*} [Fintype ι] (p : ℝ) (z : ι → ZMod 2) : ℝ := ∏ i, wt p (z i)

/-- The experiment with the two laws `Q0, Q1` is a degradation of the experiment with the two
laws `P0, P1` (Blackwell dominance): one stochastic kernel `K`, the same under both
hypotheses, turns `P0` into `Q0` and `P1` into `Q1`. -/
def Dominates {α β : Type*} [Fintype α] [Fintype β] (P0 P1 : α → ℝ) (Q0 Q1 : β → ℝ) : Prop :=
  ∃ K : α → β → ℝ, (∀ a b, 0 ≤ K a b) ∧ (∀ a, ∑ b, K a b = 1) ∧
    (∀ b, ∑ a, P0 a * K a b = Q0 b) ∧ (∀ b, ∑ a, P1 a * K a b = Q1 b)

/-- The law of the `k`-bit linear sketch `G Z`, where `Z` consists of `n` i.i.d.
Bernoulli(`p`) bits. -/
def sketchLaw {k n : ℕ} (p : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (v : Fin k → ZMod 2) : ℝ :=
  ∑ z : Fin n → ZMod 2, if G.mulVec z = v then bern p z else 0

/-- Truncation: the sketch that outputs the first `k` of the `n` bits (meant for `k ≤ n`). -/
def truncation (k n : ℕ) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  fun i j => if (j : ℕ) = (i : ℕ) then 1 else 0

/-- The sketch `G` is at least as informative as the sketch `G'` for testing `p0` against
`p1`. -/
def SketchDominates {k n : ℕ} (p0 p1 : ℝ) (G G' : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  Dominates (sketchLaw p0 G) (sketchLaw p1 G) (sketchLaw p0 G') (sketchLaw p1 G')

/-- Truncation is optimal among all `k`-bit binary linear sketches of `n` bits, that is, among
all `k × n` matrices over `F₂` (these are exactly the linear sketches of rank at most `k`
with `k` output bits). -/
def TruncationOptimal (k n : ℕ) (p0 p1 : ℝ) : Prop :=
  ∀ G : Matrix (Fin k) (Fin n) (ZMod 2), SketchDominates p0 p1 (truncation k n) G

/-- The boundary condition `C(k)`. -/
def Cond (k : ℕ) (p0 p1 : ℝ) : Prop :=
  ((1 - p0) ^ (k + 1) + p0 ^ (k + 1)) / (1 - p0) ^ k ≤
    ((1 - p1) ^ (k + 1) + p1 ^ (k + 1)) / (1 - p1) ^ k

/-- The law of the output `f Z` (with `Z` i.i.d. Bernoulli bits indexed by `ι`) is a random
affine image of the law of i.i.d. Bernoulli bits indexed by `κ`: one random affine map
`x ↦ A x + b`, drawn independently of the bits and with the same law under both hypotheses
`p0` and `p1`, produces the law of `f Z` from the `κ`-bits. Equality of laws is written as
equality of the expectations of all test functions `g`. -/
def AffSim (p0 p1 : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] {ι : Type} [Fintype ι]
    [DecidableEq ι] {β : Type} [AddCommGroup β] [Module (ZMod 2) β]
    (f : (ι → ZMod 2) → β) : Prop :=
  ∃ (ω : Type) (_ : Fintype ω) (μ : ω → ℝ) (A : ω → ((κ → ZMod 2) →ₗ[ZMod 2] β)) (b : ω → β),
    (∀ o, 0 ≤ μ o) ∧ ∑ o, μ o = 1 ∧
      ∀ p, p = p0 ∨ p = p1 → ∀ g : β → ℝ,
        ∑ z : ι → ZMod 2, bern p z * g (f z) =
          ∑ o, μ o * ∑ x : κ → ZMod 2, bern p x * g (A o x + b o)

/-- The parity syndrome `(Z_j + Z_*)_{j ∈ J}` of the bits indexed by `J` plus one extra bit. -/
def synd {J : Type} (z : J ⊕ Unit → ZMod 2) : J → ZMod 2 :=
  fun j => z (Sum.inl j) + z (Sum.inr ())

/-- The lemma `L(m)`: the syndrome of `m + 1` bits is a random affine image of `m` bits. -/
def SynSim (p0 p1 : ℝ) (J : Type) [Fintype J] [DecidableEq J] : Prop :=
  AffSim p0 p1 J (synd : (J ⊕ Unit → ZMod 2) → (J → ZMod 2))

/-- `G` is truncation up to the choice and order of the `k` kept coordinates and an invertible
change of the output. -/
def IsCoordinateSketch {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  ∃ σ : Fin k → Fin n, Function.Injective σ ∧
    ∃ U : Matrix (Fin k) (Fin k) (ZMod 2), IsUnit U ∧
      ∀ z : Fin n → ZMod 2, G.mulVec z = U.mulVec (z ∘ σ)

/-! ## Bits -/

section Bits

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

@[simp] lemma wt_zero (p : ℝ) : wt p 0 = 1 - p := by simp [wt]

@[simp] lemma wt_one (p : ℝ) : wt p 1 = p := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [wt, this]

lemma sum_wt (p : ℝ) : ∑ b, wt p b = 1 := by simp [sum_zmod2]

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ZMod 2) : 0 ≤ wt p b := by
  unfold wt; split <;> linarith

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : ι → ZMod 2) : 0 ≤ bern p z :=
  prod_nonneg fun _ _ => wt_nonneg h0 h1 _

lemma sum_bern (p : ℝ) : ∑ z : ι → ZMod 2, bern p z = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : ι) b => wt p b)]
  simp [sum_wt]

lemma sum_split (F : (ι ⊕ κ → ZMod 2) → ℝ) :
    ∑ z, F z = ∑ x : ι → ZMod 2, ∑ y : κ → ZMod 2, F (Sum.elim x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm F).symm

lemma bern_elim (p : ℝ) (x : ι → ZMod 2) (y : κ → ZMod 2) :
    bern p (Sum.elim x y) = bern p x * bern p y := by
  simp [bern, Fintype.prod_sum_type]

lemma sum_reindex (p : ℝ) (e : ι ≃ κ) (g : (ι → ZMod 2) → ℝ) :
    ∑ z : κ → ZMod 2, bern p z * g (z ∘ e) = ∑ x : ι → ZMod 2, bern p x * g x := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun z => ?_
  have h1 : (Equiv.arrowCongr e.symm (Equiv.refl (ZMod 2))) z = z ∘ e := by
    funext i; simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  unfold bern
  exact (Equiv.prod_comp e (fun k => wt p (z k))).symm

/-- Marginalisation: looking at an injectively chosen set of i.i.d. bits gives i.i.d. bits. -/
lemma sum_marginal (p : ℝ) (σ : ι → κ) (hσ : Function.Injective σ) (g : (ι → ZMod 2) → ℝ) :
    ∑ z : κ → ZMod 2, bern p z * g (z ∘ σ) = ∑ x : ι → ZMod 2, bern p x * g x := by
  classical
  let e : ι ⊕ {k // k ∉ Set.range σ} ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective σ hσ) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range σ))
  have he : ∀ i, e (Sum.inl i) = σ i := fun i => by simp [e]
  have h1 : ∀ z : κ → ZMod 2, z ∘ σ = (z ∘ e) ∘ Sum.inl := fun z => by
    funext i; simp [he]
  simp_rw [h1]
  rw [sum_reindex p e (fun w => g (w ∘ Sum.inl)), sum_split]
  refine sum_congr rfl fun x _ => ?_
  simp only [Sum.elim_comp_inl, bern_elim]
  rw [← sum_mul, ← mul_sum, sum_bern, mul_one]

lemma sum_bern_apply (p : ℝ) (i : ι) (G : ZMod 2 → ℝ) :
    ∑ z : ι → ZMod 2, bern p z * G (z i) = (1 - p) * G 0 + p * G 1 := by
  have h := sum_marginal p (fun _ : Unit => i) (fun _ _ _ => rfl) (fun w => G (w ()))
  simp only [Function.comp] at h
  rw [h, ← Equiv.sum_comp (Equiv.funUnique Unit (ZMod 2)).symm, sum_zmod2]
  simp [bern]

/-- Number of ones. -/
def wgt (z : ι → ZMod 2) : ℕ := (univ.filter fun i => z i = 1).card

lemma wgt_le (z : ι → ZMod 2) : wgt z ≤ Fintype.card ι := card_le_univ _

lemma card_zero_bits (z : ι → ZMod 2) :
    (univ.filter fun i => z i = 0).card = Fintype.card ι - wgt z := by
  have h : (univ.filter fun i => z i = 0) = (univ.filter fun i => z i = 1)ᶜ := by
    ext i
    rcases zmod2_cases (z i) with h | h <;> simp [h]
  rw [h, card_compl, wgt]

lemma bern_eq_pow (p : ℝ) (z : ι → ZMod 2) :
    bern p z = p ^ wgt z * (1 - p) ^ (Fintype.card ι - wgt z) := by
  unfold bern wt
  rw [prod_ite, prod_const, prod_const, card_zero_bits, mul_comm]
  congr 2
  rw [wgt]
  congr 1
  ext i
  rcases zmod2_cases (z i) with h | h <;> simp [h]

lemma wgt_add_one (z : ι → ZMod 2) : wgt (z + 1) = Fintype.card ι - wgt z := by
  rw [← card_zero_bits]
  unfold wgt
  congr 1
  ext i
  rcases zmod2_cases (z i) with h | h <;> simp [h]

lemma sum_by_wgt (F : ℕ → ℝ) :
    ∑ z : ι → ZMod 2, F (wgt z)
      = ∑ j ∈ range (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) * F j := by
  let e : (ι → ZMod 2) ≃ Finset ι :=
    { toFun := fun z => univ.filter fun i => z i = 1
      invFun := fun S i => if i ∈ S then 1 else 0
      left_inv := fun z => by
        funext i
        rcases zmod2_cases (z i) with h | h <;> simp [h]
      right_inv := fun S => by
        ext i
        by_cases h : i ∈ S <;> simp [h] }
  have h1 : ∑ z : ι → ZMod 2, F (wgt z) = ∑ S : Finset ι, F S.card :=
    Equiv.sum_comp e (fun S => F S.card)
  rw [h1, ← powerset_univ, sum_powerset_apply_card]
  simp [nsmul_eq_mul]

/-- Expectation of a function of the number of ones among `m` Bernoulli bits. -/
def Ew (m : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ w ∈ range (m + 1), (m.choose w : ℝ) * p ^ w * (1 - p) ^ (m - w) * f w

lemma sum_bern_wgt (p : ℝ) (F : ℕ → ℝ) :
    ∑ z : ι → ZMod 2, bern p z * F (wgt z) = Ew (Fintype.card ι) p F := by
  have h : ∀ z : ι → ZMod 2, bern p z * F (wgt z)
      = (fun w => p ^ w * (1 - p) ^ (Fintype.card ι - w) * F w) (wgt z) := fun z => by
    rw [bern_eq_pow]
  simp_rw [h]
  rw [sum_by_wgt (fun w => p ^ w * (1 - p) ^ (Fintype.card ι - w) * F w)]
  exact sum_congr rfl fun w _ => by ring

lemma wgt_elim (x : ι → ZMod 2) (y : κ → ZMod 2) : wgt (Sum.elim x y) = wgt x + wgt y := by
  unfold wgt
  simp only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

end Bits

/-! ## Blackwell dominance: elementary facts -/

lemma Dominates.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P0 P1 : α → ℝ} {Q0 Q1 : β → ℝ} {R0 R1 : γ → ℝ}
    (h1 : Dominates P0 P1 Q0 Q1) (h2 : Dominates Q0 Q1 R0 R1) : Dominates P0 P1 R0 R1 := by
  obtain ⟨K, Kn, Ks, K0, K1⟩ := h1
  obtain ⟨L, Ln, Ls, L0, L1⟩ := h2
  have comp : ∀ (P : α → ℝ) (Q : β → ℝ), (∀ b, ∑ a, P a * K a b = Q b) → ∀ c,
      ∑ a, P a * ∑ b, K a b * L b c = ∑ b, Q b * L b c := by
    intro P Q h c
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← h b, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  refine ⟨fun a c => ∑ b, K a b * L b c, fun a c => sum_nonneg fun b _ =>
    mul_nonneg (Kn a b) (Ln b c), fun a => ?_, fun c => ?_, fun c => ?_⟩
  · rw [sum_comm]
    simp_rw [← mul_sum, Ls, mul_one]
    exact Ks a
  · rw [comp P0 Q0 K0, L0]
  · rw [comp P1 Q1 K1, L1]

/-! ## The syndrome -/

section Syn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the syndrome `(Z_j + Z_*)_{j ∈ ι}`, written out by conditioning on `Z_*`. -/
def syn (p : ℝ) (s : ι → ZMod 2) : ℝ := ∑ t : ZMod 2, wt p t * bern p (fun j => s j + t)

lemma sum_syn (p : ℝ) (g : (ι → ZMod 2) → ℝ) :
    ∑ s : ι → ZMod 2, syn p s * g s
      = ∑ t : ZMod 2, wt p t * ∑ x : ι → ZMod 2, bern p x * g (fun j => x j + t) := by
  unfold syn
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (fun _ : ι => t)) _ _ fun s => ?_
  have h1 : (Equiv.addRight (fun _ : ι => t)) s = fun j => s j + t := rfl
  have h2 : (fun j => s j + t + t) = s := by
    funext j
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h1, h2, mul_assoc]

lemma syn_eq (p : ℝ) (s : ι → ZMod 2) :
    syn p s = p ^ wgt s * (1 - p) ^ (Fintype.card ι + 1 - wgt s)
      + (1 - p) ^ wgt s * p ^ (Fintype.card ι + 1 - wgt s) := by
  have h1 : (fun j => s j + 1) = s + 1 := rfl
  have h2 := wgt_le s
  unfold syn
  rw [sum_zmod2]
  simp only [wt_zero, wt_one, add_zero]
  rw [h1, bern_eq_pow, bern_eq_pow, wgt_add_one]
  have h3 : Fintype.card ι + 1 - wgt s = (Fintype.card ι - wgt s) + 1 := by omega
  have h4 : Fintype.card ι - (Fintype.card ι - wgt s) = wgt s := by omega
  rw [h3, h4, pow_succ, pow_succ]
  ring

end Syn

/-- The expectation of a function of the syndrome. -/
lemma sum_synd {J : Type} [Fintype J] [DecidableEq J] (p : ℝ) (g : (J → ZMod 2) → ℝ) :
    ∑ z : J ⊕ Unit → ZMod 2, bern p z * g (synd z) = ∑ s : J → ZMod 2, syn p s * g s := by
  rw [sum_syn, sum_split]
  rw [sum_comm, ← Equiv.sum_comp (Equiv.funUnique Unit (ZMod 2)).symm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h1 : synd (Sum.elim x ((Equiv.funUnique Unit (ZMod 2)).symm t)) = fun j => x j + t := by
    funext j; simp [synd]
  have h2 : bern p ((Equiv.funUnique Unit (ZMod 2)).symm t) = wt p t := by simp [bern]
  rw [h1, bern_elim, h2]
  ring

/-! ## Two elementary inequalities behind the boundary -/

/-- `1 - f_{m+1}(r)`, in the variable `r = p / (1 - p)`. -/
noncomputable def hh (m : ℕ) (r : ℝ) : ℝ := r * (1 - r ^ m) / (1 + r)

lemma geom_compare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {e m : ℕ} (he : e ≤ m) :
    (1 - b ^ e) * (1 - a ^ m) ≤ (1 - a ^ e) * (1 - b ^ m) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hg : ∀ (x : ℝ) (k : ℕ), 1 - x ^ k = (1 - x) * ∑ i ∈ range k, x ^ i := fun x k => by
    rw [mul_neg_geom_sum]
  have key : (∑ i ∈ range e, b ^ i) * (∑ i ∈ range m, a ^ i)
      ≤ (∑ i ∈ range e, a ^ i) * (∑ i ∈ range m, b ^ i) := by
    rw [← sum_range_add_sum_Ico _ he, ← sum_range_add_sum_Ico (fun i => b ^ i) he,
      mul_add, mul_add, mul_comm (∑ i ∈ range e, b ^ i) (∑ i ∈ range e, a ^ i)]
    refine add_le_add le_rfl ?_
    rw [sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hij : i ≤ j := le_of_lt (lt_of_lt_of_le (mem_range.1 hi) (mem_Ico.1 hj).1)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 : a ^ d ≤ b ^ d := pow_le_pow_left₀ ha hab d
    have h2 : 0 ≤ a ^ i * b ^ i := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb0 _)
    calc b ^ i * a ^ (i + d) = (a ^ i * b ^ i) * a ^ d := by rw [pow_add]; ring
      _ ≤ (a ^ i * b ^ i) * b ^ d := mul_le_mul_of_nonneg_left h1 h2
      _ = a ^ i * b ^ (i + d) := by rw [pow_add]; ring
  rw [hg b e, hg a m, hg a e, hg b m]
  have h3 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left key h3
  linarith

/-- The comparison used both for monotonicity in `k` and for the last vertex of the
Neyman-Pearson curve. -/
lemma key_compare {ι : Type*} (s : Finset ι) (c : ι → ℝ) (e : ι → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hc : ∀ l ∈ s, 0 ≤ c l) (hc1 : 1 ≤ ∑ l ∈ s, c l) (he : ∀ l ∈ s, e l ≤ m)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hC : hh m b ≤ hh m a)
    (hX : 0 ≤ 1 - ∑ l ∈ s, c l * b ^ e l) :
    b * (1 - ∑ l ∈ s, c l * b ^ e l) / (1 + b)
      ≤ a * (1 - ∑ l ∈ s, c l * a ^ e l) / (1 + a) := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  set X : ℝ → ℝ := fun r => 1 - ∑ l ∈ s, c l * r ^ e l with hXdef
  have hXab : X b ≤ X a := by
    have : ∑ l ∈ s, c l * a ^ e l ≤ ∑ l ∈ s, c l * b ^ e l :=
      sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) (hc l hl)
    simp only [hXdef]; linarith
  change 0 ≤ X b at hX
  change b * X b / (1 + b) ≤ a * X a / (1 + a)
  rcases eq_or_lt_of_le hb with h1 | h1
  · have hXb : X b = 0 := by
      refine le_antisymm ?_ hX
      simp only [hXdef, h1, one_pow, mul_one]; linarith
    rw [hXb, mul_zero, zero_div]
    exact div_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)
  · have hm0 : m ≠ 0 := by omega
    have hYb : 0 < 1 - b ^ m := by
      have := pow_lt_one₀ hb0.le h1 hm0; linarith
    have hYa : 0 < 1 - a ^ m := by
      have := pow_lt_one₀ ha.le (lt_of_le_of_lt hab h1) hm0; linarith
    have hXY : X b * (1 - a ^ m) ≤ X a * (1 - b ^ m) := by
      have hsplit : ∀ r : ℝ, X r = (1 - ∑ l ∈ s, c l) + ∑ l ∈ s, c l * (1 - r ^ e l) := by
        intro r
        simp only [hXdef, mul_sub, mul_one, sum_sub_distrib]
        ring
      rw [hsplit a, hsplit b, add_mul, add_mul, sum_mul, sum_mul]
      refine add_le_add ?_ (sum_le_sum fun l hl => ?_)
      · have h2 : a ^ m ≤ b ^ m := pow_le_pow_left₀ ha.le hab m
        exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (geom_compare ha.le hab hb (he l hl)) (hc l hl)
    have hb' : b * X b / (1 + b) = hh m b * (X b / (1 - b ^ m)) := by
      unfold hh
      have := hYb.ne'
      field_simp
    have ha' : a * X a / (1 + a) = hh m a * (X a / (1 - a ^ m)) := by
      unfold hh
      have := hYa.ne'
      field_simp
    rw [hb', ha']
    have hhb : 0 ≤ hh m b := div_nonneg (mul_nonneg hb0.le hYb.le) (by linarith)
    refine mul_le_mul hC ?_ (div_nonneg hX hYb.le) (hhb.trans hC)
    rw [div_le_div_iff₀ hYb hYa]
    exact hXY

lemma ratio_facts {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 ≤ p1) (h1 : p1 ≤ 1 / 2) :
    0 < p0 / (1 - p0) ∧ p0 / (1 - p0) ≤ p1 / (1 - p1) ∧ p1 / (1 - p1) ≤ 1 := by
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  refine ⟨div_pos h0 hq0, ?_, ?_⟩
  · rw [div_le_div_iff₀ hq0 hq1]; nlinarith
  · rw [div_le_one hq1]; linarith

lemma cond_iff_hh (k : ℕ) {p0 p1 : ℝ} (h0 : p0 < 1) (h0' : 0 ≤ p0) (h1 : p1 < 1)
    (h1' : 0 ≤ p1) :
    Cond k p0 p1 ↔ hh k (p1 / (1 - p1)) ≤ hh k (p0 / (1 - p0)) := by
  have key : ∀ p : ℝ, p < 1 → 0 ≤ p →
      ((1 - p) ^ (k + 1) + p ^ (k + 1)) / (1 - p) ^ k = 1 - hh k (p / (1 - p)) := by
    intro p hp hp'
    have hq : (1 - p) ≠ 0 := by linarith
    have hqk : (1 - p) ^ k ≠ 0 := pow_ne_zero _ hq
    have h2 : 1 + p / (1 - p) = 1 / (1 - p) := by field_simp; ring
    unfold hh
    rw [h2, div_pow, pow_succ, pow_succ]
    field_simp
    ring
  unfold Cond
  rw [key p0 h0 h0', key p1 h1 h1']
  constructor <;> intro h <;> linarith

/-- `C(K)` implies `C(m)` for all `m ≤ K`. -/
lemma cond_mono {m K : ℕ} (hmK : m ≤ K) {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 ≤ p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond K p0 p1) : Cond m p0 p1 := by
  have hp0 : p0 < 1 := by linarith
  have hp1 : p1 < 1 := by linarith
  have h0' : 0 ≤ p1 := by linarith
  rw [cond_iff_hh K hp0 h0.le hp1 h0'] at hC
  rw [cond_iff_hh m hp0 h0.le hp1 h0']
  obtain ⟨ha, hab, hb⟩ := ratio_facts h0 h01 h1
  set a := p0 / (1 - p0)
  set b := p1 / (1 - p1)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have hm0 : m = 0 := by omega
    subst hm0; simp [hh]
  have hX : 0 ≤ 1 - ∑ l ∈ ({()} : Finset Unit), (1 : ℝ) * b ^ m := by
    have := pow_le_one₀ (n := m) (ha.le.trans hab) hb
    simp; linarith
  have := key_compare ({()} : Finset Unit) (fun _ => 1) (fun _ => m) hK
    (fun _ _ => zero_le_one) (by simp) (fun _ _ => hmK) ha hab hb hC hX
  simpa [hh] using this

/-! ## Necessity -/

section Sketch

lemma sum_sketchLaw {k n : ℕ} (p : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (g : (Fin k → ZMod 2) → ℝ) :
    ∑ v, sketchLaw p G v * g v = ∑ z : Fin n → ZMod 2, bern p z * g (G.mulVec z) := by
  unfold sketchLaw
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp [ite_mul]

lemma sketchLaw_eq_sum {k n : ℕ} (p : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (v : Fin k → ZMod 2) :
    sketchLaw p G v = ∑ z : Fin n → ZMod 2, bern p z * (if G.mulVec z = v then 1 else 0) := by
  unfold sketchLaw
  exact sum_congr rfl fun z _ => by split <;> simp

lemma truncation_mulVec {k n : ℕ} (h : k ≤ n) (z : Fin n → ZMod 2) :
    (truncation k n).mulVec z = z ∘ Fin.castLE h := by
  funext i
  simp only [Matrix.mulVec, dotProduct, truncation, Function.comp]
  rw [sum_eq_single (Fin.castLE h i)]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ (i : ℕ) := fun hc => hj (Fin.ext (by simpa using hc))
    simp [this]
  · simp

/-- Truncation of i.i.d. bits is `k` i.i.d. bits. -/
lemma sketchLaw_truncation {k n : ℕ} (h : k ≤ n) (p : ℝ) :
    sketchLaw p (truncation k n) = (bern p : (Fin k → ZMod 2) → ℝ) := by
  funext v
  rw [sketchLaw_eq_sum]
  simp_rw [truncation_mulVec h]
  rw [sum_marginal p (Fin.castLE h) (Fin.castLE_injective h) (fun x => if x = v then 1 else 0)]
  simp

/-- **Necessity.** If truncation is optimal for some `n > k`, then `C(k)` holds. -/
theorem cond_of_truncationOptimal {k n : ℕ} (hkn : k < n) {p0 p1 : ℝ} (h0 : 0 ≤ p0)
    (h01 : p0 ≤ p1) (h1 : p1 ≤ 1 / 2) (h : TruncationOptimal k n p0 p1) : Cond k p0 p1 := by
  classical
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  -- the parity sketch `(Z_i + Z_k)_{i < k}`
  let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j =>
    (if (j : ℕ) = (i : ℕ) then 1 else 0) + (if (j : ℕ) = k then 1 else 0)
  let σ : Fin k ⊕ Unit → Fin n :=
    Sum.elim (Fin.castLE hkn.le) (fun _ => ⟨k, hkn⟩)
  have hσ : Function.Injective σ := by
    rintro (i | u) (j | v) hij
    · exact congrArg Sum.inl (Fin.castLE_injective hkn.le hij)
    · have := congrArg Fin.val hij
      simp [σ] at this; omega
    · have := congrArg Fin.val hij
      simp [σ] at this; omega
    · rfl
  have hG : ∀ z, G.mulVec z = synd (z ∘ σ) := by
    intro z
    funext i
    have e1 : ∑ j : Fin n, (if (j : ℕ) = (i : ℕ) then z j else 0) = z (Fin.castLE hkn.le i) := by
      rw [sum_eq_single (Fin.castLE hkn.le i)]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ (i : ℕ) := fun hc => hj (Fin.ext (by simpa using hc))
        simp [this]
      · simp
    have e2 : ∑ j : Fin n, (if (j : ℕ) = k then z j else 0) = z ⟨k, hkn⟩ := by
      rw [sum_eq_single ⟨k, hkn⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ k := fun hc => hj (Fin.ext hc)
        simp [this]
      · simp
    simp only [Matrix.mulVec, dotProduct, G, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib]
    rw [e1, e2]
    rfl
  -- probability of the syndrome `0`
  have hzero : ∀ p : ℝ, sketchLaw p G 0 = (1 - p) ^ (k + 1) + p ^ (k + 1) := by
    intro p
    rw [sketchLaw_eq_sum]
    simp_rw [hG]
    rw [sum_marginal p σ hσ (fun w => if synd w = 0 then 1 else 0),
      sum_synd p (fun s => if s = 0 then (1 : ℝ) else 0)]
    have hw : wgt (0 : Fin k → ZMod 2) = 0 := by simp [wgt]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [syn_eq, hw]
    simp
  -- likelihood ratios of the truncation are at most `((1-p0)/(1-p1))^k`
  have hratio : ∀ a : Fin k → ZMod 2,
      bern p0 a * (1 - p1) ^ k ≤ bern p1 a * (1 - p0) ^ k := by
    intro a
    have hconst : ∀ q : ℝ, q ^ k = ∏ _i : Fin k, q := fun q => by simp
    rw [hconst, hconst]
    unfold bern
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (wt_nonneg h0 (by linarith) _) hq1.le)
      (fun i _ => ?_)
    rcases zmod2_cases (a i) with ha | ha
    · rw [ha, wt_zero, wt_zero, mul_comm]
    · rw [ha, wt_one, wt_one]
      nlinarith
  obtain ⟨K, Kn, _, K0, K1⟩ := h G
  have b0 := K0 0
  have b1 := K1 0
  rw [sketchLaw_truncation hkn.le] at b0 b1
  rw [hzero] at b0 b1
  have main : ((1 - p0) ^ (k + 1) + p0 ^ (k + 1)) * (1 - p1) ^ k
      ≤ ((1 - p1) ^ (k + 1) + p1 ^ (k + 1)) * (1 - p0) ^ k := by
    rw [← b0, ← b1, sum_mul, sum_mul]
    refine sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_right (hratio a) (Kn a 0)
    linarith
  unfold Cond
  rw [div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq1 _)]
  exact main

end Sketch

/-! ## From nested tests to a kernel -/

/-- Summation by parts inequality. -/
lemma abel_le (a d : ℕ → ℝ) (M : ℕ) (ha : ∀ j, j < M → a (j + 1) ≤ a j)
    (hd : ∀ n, n ≤ M → 0 ≤ ∑ j ∈ range (n + 1), d j) :
    a M * ∑ j ∈ range (M + 1), d j ≤ ∑ j ∈ range (M + 1), a j * d j := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := ih (fun j hj => ha j (by omega)) (fun n hn => hd n (by omega))
    have h2 := mul_le_mul_of_nonneg_right (ha M (by omega)) (hd M (by omega))
    rw [sum_range_succ (fun j => a j * d j) (M + 1), sum_range_succ d (M + 1), mul_add]
    linarith

/-- A binary experiment on the ordered set `{0, ..., M}` (likelihood ratio `Q0/Q1` strictly
decreasing) is a degradation of `(P0, P1)` as soon as there is a kernel `T` which reproduces
`Q1` exactly and whose output under `P0` is stochastically below `Q0`. This is the finite
binary case of the Blackwell-Sherman-Stein theorem, proved here by separating hyperplanes. -/
lemma dominates_of_tests {α : Type*} [Fintype α] [DecidableEq α] (M : ℕ) (P0 P1 : α → ℝ)
    (Q0 Q1 : ℕ → ℝ) (T : α → ℕ → ℝ)
    (hQ1 : ∀ j, j ≤ M → 0 < Q1 j)
    (hmono : ∀ i j, i < j → j ≤ M → Q0 j * Q1 i < Q0 i * Q1 j)
    (hT0 : ∀ a j, j ≤ M → 0 ≤ T a j)
    (hT1 : ∀ a, ∑ j ∈ range (M + 1), T a j = 1)
    (h1 : ∀ j, j ≤ M → ∑ a, P1 a * T a j = Q1 j)
    (h0 : ∀ n, n ≤ M → ∑ j ∈ range (n + 1), Q0 j
      ≤ ∑ j ∈ range (n + 1), ∑ a, P0 a * T a j)
    (htot : ∑ j ∈ range (M + 1), ∑ a, P0 a * T a j = ∑ j ∈ range (M + 1), Q0 j) :
    Dominates P0 P1 (fun J : Fin (M + 1) => Q0 J) (fun J : Fin (M + 1) => Q1 J) := by
  classical
  let Φ : (α → Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ) :=
    { toFun := fun K => (fun j => ∑ a, P0 a * K a j, fun j => ∑ a, P1 a * K a j)
      map_add' := fun K L => by
        ext j <;> simp [mul_add, sum_add_distrib]
      map_smul' := fun c K => by
        ext j <;> simp [mul_sum, mul_left_comm] }
  let S : Set (α → Fin (M + 1) → ℝ) := {K | (∀ a j, 0 ≤ K a j) ∧ ∀ a, ∑ j, K a j = 1}
  have hScpt : IsCompact S := by
    refine (isCompact_univ_pi fun _ : α => isCompact_univ_pi fun _ : Fin (M + 1) =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have e : S = (⋂ a, ⋂ j, {K | 0 ≤ K a j}) ∩ ⋂ a, {K | ∑ j, K a j = 1} := by
        ext K
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [e]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun a => isClosed_iInter fun j =>
          isClosed_le continuous_const (by fun_prop)
      · exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const
    · intro K hK a _ j _
      exact ⟨hK.1 a j, (hK.2 a) ▸ single_le_sum (fun j _ => hK.1 a j) (mem_univ j)⟩
  have hScvx : Convex ℝ S := by
    intro K hK L hL s t hs ht hst
    refine ⟨fun a j => ?_, fun a => ?_⟩
    · exact add_nonneg (mul_nonneg hs (hK.1 a j)) (mul_nonneg ht (hL.1 a j))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hK.2,
        hL.2, mul_one, hst]
  have hmem : ((fun J : Fin (M + 1) => Q0 J), (fun J : Fin (M + 1) => Q1 J)) ∈ Φ '' S := by
    by_contra hnot
    have hcpt : IsCompact (Φ '' S) := hScpt.image Φ.continuous_of_finiteDimensional
    have hcvx : Convex ℝ (Φ '' S) := hScvx.linear_image Φ
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point hcvx hcpt.isClosed hnot
    -- coordinates of the separating functional
    let u0 : Fin (M + 1) → ℝ := fun j => f (Pi.single j 1, 0)
    let u1 : Fin (M + 1) → ℝ := fun j => f (0, Pi.single j 1)
    have hf : ∀ c0 c1 : Fin (M + 1) → ℝ, f (c0, c1) = ∑ j, (u0 j * c0 j + u1 j * c1 j) := by
      intro c0 c1
      have e : (c0, c1) = ∑ j, (c0 j • ((Pi.single j 1 : Fin (M + 1) → ℝ), (0 : Fin (M + 1) → ℝ))
          + c1 j • ((0 : Fin (M + 1) → ℝ), (Pi.single j 1 : Fin (M + 1) → ℝ))) := by
        refine Prod.ext ?_ ?_
        · funext i
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext i
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [e, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_add, map_smul, map_smul]
      simp only [u0, u1, smul_eq_mul]
      ring
    have hmax : ∀ x y : ℝ, ∃ b : Fin (M + 1), ∀ c, u0 c * x + u1 c * y ≤ u0 b * x + u1 b * y := by
      intro x y
      obtain ⟨b, _, hb⟩ := exists_max_image (univ : Finset (Fin (M + 1)))
        (fun c => u0 c * x + u1 c * y) univ_nonempty
      exact ⟨b, fun c => hb c (mem_univ _)⟩
    choose best hbest using fun a => hmax (P0 a) (P1 a)
    choose l hl using fun j : Fin (M + 1) => hmax (Q0 j) (Q1 j)
    -- the maximising linear forms are monotone
    let F : ℕ → Fin (M + 1) := fun j => if h : j < M + 1 then l ⟨j, h⟩ else 0
    have hF : ∀ j : Fin (M + 1), F j = l j := fun j => by simp only [F, dite_eq_left j.isLt, Fin.eta]
    have hanti : ∀ j, j < M → u0 (F (j + 1)) ≤ u0 (F j) := by
      intro j hj
      have hj1 : j < M + 1 := by omega
      have hj2 : j + 1 < M + 1 := by omega
      have eF1 : F j = l ⟨j, hj1⟩ := hF ⟨j, hj1⟩
      have eF2 : F (j + 1) = l ⟨j + 1, hj2⟩ := hF ⟨j + 1, hj2⟩
      rw [eF1, eF2]
      have A := hl ⟨j, hj1⟩ (l ⟨j + 1, hj2⟩)
      have B := hl ⟨j + 1, hj2⟩ (l ⟨j, hj1⟩)
      have C := hmono j (j + 1) (by omega) (by omega)
      have q1 := hQ1 j (by omega)
      have q2 := hQ1 (j + 1) (by omega)
      simp only at A B
      by_contra hcon
      push Not at hcon
      have A' := mul_le_mul_of_nonneg_right A q2.le
      have B' := mul_le_mul_of_nonneg_right B q1.le
      have := mul_pos (sub_pos.2 hcon) (sub_pos.2 C)
      nlinarith
    let c0 : ℕ → ℝ := fun j => ∑ a, P0 a * T a j
    have habel := abel_le (fun j => u0 (F j)) (fun j => c0 j - Q0 j) M hanti (fun n hn => by
      rw [sum_sub_distrib]; exact sub_nonneg.2 (h0 n hn))
    have hz : ∑ j ∈ range (M + 1), (c0 j - Q0 j) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]; exact htot
    rw [hz, mul_zero] at habel
    have habel' : ∑ j : Fin (M + 1), u0 (l j) * Q0 j ≤ ∑ j : Fin (M + 1), u0 (l j) * c0 j := by
      have e : ∀ g : ℕ → ℝ, ∑ j : Fin (M + 1), u0 (l j) * g j
          = ∑ j ∈ range (M + 1), u0 (F j) * g j := by
        intro g
        rw [← Fin.sum_univ_eq_sum_range (fun j => u0 (F j) * g j)]
        exact sum_congr rfl fun j _ => by rw [hF]
      rw [e, e]
      simp only [mul_sub, sum_sub_distrib] at habel
      linarith
    -- the best kernel for the functional
    let K : α → Fin (M + 1) → ℝ := fun a => Pi.single (best a) 1
    have hK : K ∈ S := by
      refine ⟨fun a j => ?_, fun a => ?_⟩
      · simp only [K, Pi.single_apply]; split <;> norm_num
      · simp [K]
    have hlt := (hf1 _ (Set.mem_image_of_mem Φ hK)).trans hf2
    refine absurd hlt (not_lt.2 ?_)
    have hQ : f ((fun J : Fin (M + 1) => Q0 J), (fun J : Fin (M + 1) => Q1 J))
        ≤ ∑ j : Fin (M + 1), (u0 (l j) * c0 j + u1 (l j) * Q1 j) := by
      rw [hf]
      calc ∑ j : Fin (M + 1), (u0 j * Q0 j + u1 j * Q1 j)
          ≤ ∑ j : Fin (M + 1), (u0 (l j) * Q0 j + u1 (l j) * Q1 j) :=
            sum_le_sum fun j _ => hl j j
        _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib]; exact add_le_add habel' le_rfl
    have hsplit : ∑ j : Fin (M + 1), (u0 (l j) * c0 j + u1 (l j) * Q1 j)
        = ∑ a, ∑ j : Fin (M + 1), T a j * (u0 (l j) * P0 a + u1 (l j) * P1 a) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← h1 j (by omega)]
      simp only [c0, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    have hbound : ∀ a, ∑ j : Fin (M + 1), T a j * (u0 (l j) * P0 a + u1 (l j) * P1 a)
        ≤ u0 (best a) * P0 a + u1 (best a) * P1 a := by
      intro a
      have hsum : ∑ j : Fin (M + 1), T a j = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => T a j)]; exact hT1 a
      calc ∑ j : Fin (M + 1), T a j * (u0 (l j) * P0 a + u1 (l j) * P1 a)
          ≤ ∑ j : Fin (M + 1), T a j * (u0 (best a) * P0 a + u1 (best a) * P1 a) :=
            sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hbest a (l j)) (hT0 a j (by omega))
        _ = _ := by rw [← sum_mul, hsum, one_mul]
    have hfK : f (Φ K) = ∑ a, (u0 (best a) * P0 a + u1 (best a) * P1 a) := by
      have e : Φ K = (fun j => ∑ a, P0 a * K a j, fun j => ∑ a, P1 a * K a j) := rfl
      rw [e, hf]
      have e2 : ∀ a, u0 (best a) * P0 a + u1 (best a) * P1 a
          = ∑ j, (u0 j * (P0 a * K a j) + u1 j * (P1 a * K a j)) := by
        intro a
        simp [K, Pi.single_apply, sum_add_distrib]
      simp_rw [e2]
      rw [sum_comm (γ := α)]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_add_distrib, mul_sum, mul_sum]
    rw [hfK]
    refine hQ.trans ?_
    rw [hsplit]
    exact sum_le_sum fun a _ => hbound a
  obtain ⟨K, hK, hKQ⟩ := hmem
  refine ⟨K, hK.1, hK.2, fun b => ?_, fun b => ?_⟩
  · exact congrFun (congrArg Prod.fst hKQ) b
  · exact congrFun (congrArg Prod.snd hKQ) b

/-! ## The syndrome is a degradation of the source bits (not necessarily affinely) -/

/-- Indicator of the Neyman-Pearson set `{min(j, n - j) ≤ J}` of weights, `n = m + 1`. -/
def ind (m J j : ℕ) : ℝ := if min j (m + 1 - j) ≤ J then 1 else 0

/-- The test on `m` bits that accepts weights below `τ` and randomises at `⌊τ⌋`. -/
def phi (τ : ℝ) (w : ℕ) : ℝ := max 0 (min 1 (τ - w))

/-- Probability of the event `{min(w, n - w) ≤ J}` for the weight `w` of `n = m + 1` bits. -/
def Bm (m J : ℕ) (p : ℝ) : ℝ :=
  Ew m p (fun w => (1 - p) * ind m J w + p * ind m J (w + 1))

/-- Coefficients of the difference between the two tests in powers of `r = p / (1 - p)`. -/
def dco (m J : ℕ) (τ : ℝ) (j : ℕ) : ℝ :=
  (m.choose j : ℝ) * phi τ j + (if j = 0 then 0 else (m.choose (j - 1) : ℝ) * phi τ (j - 1))
    - ((m + 1).choose j : ℝ) * ind m J j

lemma phi_nonneg (τ : ℝ) (w : ℕ) : 0 ≤ phi τ w := le_max_left _ _

lemma phi_le_one (τ : ℝ) (w : ℕ) : phi τ w ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma phi_mono {τ τ' : ℝ} (h : τ ≤ τ') (w : ℕ) : phi τ w ≤ phi τ' w :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma Ew_one (m : ℕ) (p : ℝ) : Ew m p (fun _ => 1) = 1 := by
  have h := add_pow p (1 - p) m
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  unfold Ew
  refine (sum_congr rfl fun w _ => ?_).trans h.symm
  ring

lemma Ew_phi_full (m : ℕ) (p : ℝ) : Ew m p (phi (m + 1)) = 1 := by
  refine Eq.trans (sum_congr rfl fun w hw => ?_) (Ew_one m p)
  rw [mem_range] at hw
  have : (w : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hw
  have e : phi (m + 1) w = 1 := by
    unfold phi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [e]

lemma choose_succ_cast (m j : ℕ) (hj : j ≠ 0) :
    ((m + 1).choose j : ℝ) = (m.choose (j - 1) : ℝ) + (m.choose j : ℝ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [Nat.choose_succ_succ']
  push_cast
  simp

lemma sum_dco (m J : ℕ) (τ p : ℝ) (hp : p < 1) :
    Ew m p (phi τ) - Bm m J p
      = (1 - p) ^ (m + 1) * ∑ j ∈ range (m + 2), dco m J τ j * (p / (1 - p)) ^ j := by
  have hq : (1 - p) ≠ 0 := by linarith
  set r := p / (1 - p) with hr
  have hsum : ∑ j ∈ range (m + 2), dco m J τ j * r ^ j
      = ∑ w ∈ range (m + 1), (m.choose w : ℝ) * r ^ w
          * ((phi τ w - ind m J w) + r * (phi τ w - ind m J (w + 1))) := by
    have hd : ∀ j, dco m J τ j * r ^ j
        = (m.choose j : ℝ) * (phi τ j - ind m J j) * r ^ j
          + (if j = 0 then 0 else (m.choose (j - 1) : ℝ) * (phi τ (j - 1) - ind m J j) * r ^ j) := by
      intro j
      unfold dco
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ite_eq_right hj, ite_eq_right hj, choose_succ_cast m j hj]; ring
    simp_rw [hd]
    rw [sum_add_distrib, sum_range_succ (fun j => (m.choose j : ℝ) * (phi τ j - ind m J j) * r ^ j),
      sum_range_succ' (fun j => if j = 0 then 0
        else (m.choose (j - 1) : ℝ) * (phi τ (j - 1) - ind m J j) * r ^ j)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.succ_ne_zero,
      ite_false, ite_true, add_tsub_cancel_right]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [pow_succ]
    ring
  rw [hsum, mul_sum]
  unfold Ew Bm Ew
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ m := by rw [mem_range] at hw; omega
  have h1 : (1 - p) ^ (m + 1) * r ^ w = p ^ w * (1 - p) ^ (m - w) * (1 - p) := by
    have e : m + 1 = w + (m - w) + 1 := by omega
    rw [e, hr, div_pow, pow_succ, pow_add]
    field_simp
  have h2 : (1 - p) * (1 + r) = 1 := by rw [hr]; field_simp; ring
  have h3 : (1 - p) * r = p := by rw [hr]; field_simp
  calc (m.choose w : ℝ) * p ^ w * (1 - p) ^ (m - w) * phi τ w
        - (m.choose w : ℝ) * p ^ w * (1 - p) ^ (m - w)
          * ((1 - p) * ind m J w + p * ind m J (w + 1))
      = (m.choose w : ℝ) * (p ^ w * (1 - p) ^ (m - w))
          * (phi τ w - ((1 - p) * ind m J w + p * ind m J (w + 1))) := by ring
    _ = (m.choose w : ℝ) * (p ^ w * (1 - p) ^ (m - w))
          * ((1 - p) * ((phi τ w - ind m J w) + r * (phi τ w - ind m J (w + 1)))) := by
        congr 1
        linear_combination (-(phi τ w)) * h2 + (ind m J (w + 1)) * h3
    _ = (m.choose w : ℝ) * ((1 - p) ^ (m + 1) * r ^ w)
          * ((phi τ w - ind m J w) + r * (phi τ w - ind m J (w + 1))) := by rw [h1]; ring
    _ = _ := by ring

/-- A polynomial whose coefficients change sign at most once, from plus to minus. -/
lemma sign_change (s : Finset ℕ) (d : ℕ → ℝ) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hpos : ∀ j ∈ s, j < N → 0 ≤ d j) (hneg : ∀ j ∈ s, N ≤ j → d j ≤ 0) :
    a ^ N * ∑ j ∈ s, d j * b ^ j ≤ b ^ N * ∑ j ∈ s, d j * a ^ j := by
  have hb : 0 ≤ b := ha.trans hab
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rcases lt_or_ge j N with h | h
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h.le
    have h1 : a ^ e ≤ b ^ e := pow_le_pow_left₀ ha hab e
    have h2 : 0 ≤ d j * (a ^ j * b ^ j) :=
      mul_nonneg (hpos j hj h) (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
    have := mul_le_mul_of_nonneg_left h1 h2
    rw [he, pow_add, pow_add]
    linarith
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    subst he
    have h1 : a ^ e ≤ b ^ e := pow_le_pow_left₀ ha hab e
    have h2 : d (N + e) * (a ^ N * b ^ N) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hneg _ hj h)
        (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
    have := mul_le_mul_of_nonpos_left h1 h2
    rw [pow_add, pow_add]
    linarith

/-- The test with the right level under `p1` has at least the level of the Neyman-Pearson set
under `p0`. -/
lemma core {m J : ℕ} (hJ : 2 * J + 1 ≤ m) {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 ≤ p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond m p0 p1) {τ : ℝ} (hτ : 0 ≤ τ)
    (heq : Ew m p1 (phi τ) = Bm m J p1) : Bm m J p0 ≤ Ew m p0 (phi τ) := by
  have hp0 : p0 < 1 := by linarith
  have hp1 : p1 < 1 := by linarith
  have h0' : 0 ≤ p1 := by linarith
  have hhC := (cond_iff_hh m hp0 h0.le hp1 h0').1 hC
  obtain ⟨ha, hab, hb⟩ := ratio_facts h0 h01 h1
  set a := p0 / (1 - p0) with hadef
  set b := p1 / (1 - p1) with hbdef
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hzero : ∑ j ∈ range (m + 2), dco m J τ j * b ^ j = 0 := by
    have h := sum_dco m J τ p1 hp1
    rw [heq, sub_self, ← hbdef] at h
    have hq : (1 - p1) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    exact (mul_eq_zero.1 h.symm).resolve_left hq
  suffices H : 0 ≤ ∑ j ∈ range (m + 2), dco m J τ j * a ^ j by
    have h := sum_dco m J τ p0 hp0
    rw [← hadef] at h
    have := mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 1 - p0 by linarith) (m + 1)) H
    linarith
  -- the shape of the test
  set i := ⌊τ⌋₊ with hi
  set θ := τ - i with hθ
  have hiτ : (i : ℝ) ≤ τ := Nat.floor_le hτ
  have hτi : τ < i + 1 := Nat.lt_floor_add_one τ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have phi_lt : ∀ j, j < i → phi τ j = 1 := by
    intro j hj
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    unfold phi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have phi_eq : phi τ i = θ := by
    unfold phi
    rw [← hθ, min_eq_right hθ1, max_eq_right hθ0]
  have phi_gt : ∀ j, i < j → phi τ j = 0 := by
    intro j hj
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj
    unfold phi
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have ind_cases : ∀ j, ind m J j = 1 ∧ (j ≤ J ∨ m + 1 - j ≤ J) ∨
      ind m J j = 0 ∧ J < j ∧ J < m + 1 - j := by
    intro j
    unfold ind
    split
    · next h => exact Or.inl ⟨rfl, by omega⟩
    · next h => exact Or.inr ⟨rfl, by omega, by omega⟩
  by_cases hiJ : i = J
  · -- the vertex where the randomised weight is the boundary weight
    set C : ℝ := (m.choose J : ℝ) with hCdef
    have hC0 : 0 < C := by
      rw [hCdef]; exact_mod_cast Nat.choose_pos (by omega : J ≤ m)
    have hd : ∀ j ∈ range (m + 2), dco m J τ j
        = (if j = J then -((1 - θ) * C) else 0) + (if j = J + 1 then θ * C else 0)
          + (if m + 1 - J ≤ j then -((m + 1).choose j : ℝ) else 0) := by
      intro j hj
      rw [mem_range] at hj
      unfold dco
      rcases lt_trichotomy j J with h | h | h
      · have n1 : ¬ j = J := by omega
        have n2 : ¬ j = J + 1 := by omega
        have n3 : ¬ m + 1 - J ≤ j := by omega
        have e1 : ind m J j = 1 := by
          rcases ind_cases j with ⟨e, _⟩ | ⟨_, c, _⟩
          · exact e
          · omega
        rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, phi_lt j (by omega), e1]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [ite_eq_right hj0, phi_lt (j - 1) (by omega), choose_succ_cast m j hj0]; ring
      · subst h
        have n2 : ¬ j = j + 1 := by omega
        have n3 : ¬ m + 1 - j ≤ j := by omega
        have e1 : ind m j j = 1 := by simp [ind]
        rw [ite_eq_left rfl, ite_eq_right n2, ite_eq_right n3, e1, ← hiJ, phi_eq, hiJ, ← hCdef]
        by_cases hj0 : j = 0
        · have : C = 1 := by rw [hCdef, hj0]; simp
          rw [this, hj0]; simp
        · rw [ite_eq_right hj0, phi_lt (j - 1) (by omega), choose_succ_cast m j hj0, ← hCdef]; ring
      · have n1 : ¬ j = J := by omega
        have hj0 : ¬ j = 0 := by omega
        rw [ite_eq_right n1, ite_eq_right hj0, phi_gt j (by omega)]
        by_cases h2 : j = J + 1
        · have n3 : ¬ m + 1 - J ≤ j := by omega
          have e1 : ind m J j = 0 := by
            rcases ind_cases j with ⟨_, c⟩ | ⟨e, _⟩
            · omega
            · exact e
          have e2 : j - 1 = i := by omega
          rw [ite_eq_left h2, ite_eq_right n3, e1, e2, phi_eq, hiJ, ← hCdef]; ring
        · rw [ite_eq_right h2, phi_gt (j - 1) (by omega)]
          by_cases h3 : m + 1 - J ≤ j
          · have e1 : ind m J j = 1 := by
              rcases ind_cases j with ⟨e, _⟩ | ⟨_, _, c⟩
              · exact e
              · omega
            rw [ite_eq_left h3, e1]; ring
          · have e1 : ind m J j = 0 := by
              rcases ind_cases j with ⟨_, c⟩ | ⟨e, _⟩
              · omega
              · exact e
            rw [ite_eq_right h3, e1]; ring
    set c : ℕ → ℝ := fun l => ((m + 1).choose (J - l) : ℝ) / C with hc
    set ex : ℕ → ℕ := fun l => m - 2 * J + l with hex
    have htail : ∀ r : ℝ, ∑ j ∈ range (m + 2),
        (if m + 1 - J ≤ j then -((m + 1).choose j : ℝ) else 0) * r ^ j
          = -(C * r ^ J * (r * ∑ l ∈ range (J + 1), c l * r ^ ex l)) := by
      intro r
      have e : m + 2 = (m + 1 - J) + (J + 1) := by omega
      rw [e, sum_range_add]
      have z : ∑ j ∈ range (m + 1 - J),
          (if m + 1 - J ≤ j then -((m + 1).choose j : ℝ) else 0) * r ^ j = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul]
      rw [z, zero_add, mul_sum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      have e1 : (m + 1).choose (m + 1 - J + l) = (m + 1).choose (J - l) := by
        have : m + 1 - J + l = (m + 1) - (J - l) := by omega
        rw [this, Nat.choose_symm (by omega)]
      have e2 : m + 1 - J + l = J + (ex l + 1) := by simp only [hex]; omega
      rw [ite_eq_left (Nat.le_add_right _ _), e1, e2]
      simp only [hc, pow_add, pow_one]
      field_simp
    have hpoly : ∀ r : ℝ, ∑ j ∈ range (m + 2), dco m J τ j * r ^ j
        = C * r ^ J * (r * (1 - ∑ l ∈ range (J + 1), c l * r ^ ex l) - (1 + r) * (1 - θ)) := by
      intro r
      have e : ∑ j ∈ range (m + 2), dco m J τ j * r ^ j
          = ∑ j ∈ range (m + 2), ((if j = J then -((1 - θ) * C) * r ^ j else 0)
              + (if j = J + 1 then θ * C * r ^ j else 0)
              + (if m + 1 - J ≤ j then -((m + 1).choose j : ℝ) else 0) * r ^ j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hd j hj, add_mul, add_mul, ite_mul, ite_mul, zero_mul]
      rw [e, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', htail r,
        ite_eq_left (mem_range.2 (by omega)), ite_eq_left (mem_range.2 (by omega)), pow_succ]
      ring
    have hXb : b * (1 - ∑ l ∈ range (J + 1), c l * b ^ ex l) = (1 + b) * (1 - θ) := by
      have h := hzero
      rw [hpoly b] at h
      have hne : C * b ^ J ≠ 0 := mul_ne_zero hC0.ne' (pow_ne_zero _ hb0.ne')
      have := (mul_eq_zero.1 h).resolve_left hne
      linarith
    have hX0 : 0 ≤ 1 - ∑ l ∈ range (J + 1), c l * b ^ ex l := by
      refine nonneg_of_mul_nonneg_right ?_ hb0
      rw [hXb]; exact mul_nonneg (by linarith) (by linarith)
    have hc0 : ∀ l ∈ range (J + 1), 0 ≤ c l := fun l _ =>
      div_nonneg (Nat.cast_nonneg _) hC0.le
    have hc1 : 1 ≤ ∑ l ∈ range (J + 1), c l := by
      refine le_trans ?_ (single_le_sum hc0 (mem_range.2 (Nat.succ_pos J)))
      simp only [hc, Nat.sub_zero]
      rw [one_le_div hC0, hCdef]
      exact_mod_cast Nat.choose_le_succ m J
    have hcmp := key_compare (range (J + 1)) c ex (m := m) (by omega) hc0 hc1
      (fun l hl => by rw [mem_range] at hl; simp only [hex]; omega) ha hab hb hhC hX0
    rw [hXb, mul_div_cancel_left₀ _ (by linarith : (1:ℝ) + b ≠ 0),
      le_div_iff₀ (by linarith : (0:ℝ) < 1 + a)] at hcmp
    rw [hpoly a]
    exact mul_nonneg (mul_nonneg hC0.le (pow_nonneg ha.le _)) (by linarith)
  · -- one sign change of the coefficients
    have hhead : ∀ j, j < i → 0 ≤ dco m J τ j := by
      intro j hj
      unfold dco
      rw [phi_lt j hj, mul_one]
      have hle : ind m J j ≤ 1 := by unfold ind; split <;> norm_num
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) ((m + 1).choose j))
      by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true, Nat.choose_zero_right, Nat.cast_one, add_zero] at this ⊢
        linarith
      · rw [ite_eq_right hj0, phi_lt (j - 1) (by omega), mul_one]
        rw [choose_succ_cast m j hj0] at this ⊢
        linarith
    have htail : ∀ j, i + 2 ≤ j → dco m J τ j ≤ 0 := by
      intro j hj
      unfold dco
      rw [phi_gt j (by omega), ite_eq_right (by omega), phi_gt (j - 1) (by omega)]
      have : 0 ≤ ind m J j := by unfold ind; split <;> norm_num
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) ((m + 1).choose j)) this
      linarith
    have hmid : dco m J τ i < 0 → dco m J τ (i + 1) ≤ 0 := by
      intro hneg
      by_contra hpos
      push Not at hpos
      have hA : ind m J i = 1 := by
        rcases ind_cases i with ⟨e, _⟩ | ⟨e, _⟩
        · exact e
        · exfalso
          unfold dco at hneg
          rw [e, mul_zero, sub_zero] at hneg
          have h1 : 0 ≤ (m.choose i : ℝ) * phi τ i :=
            mul_nonneg (Nat.cast_nonneg _) (phi_nonneg _ _)
          have h2 : (0 : ℝ) ≤ if i = 0 then 0 else (m.choose (i - 1) : ℝ) * phi τ (i - 1) := by
            split
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (phi_nonneg _ _)
          linarith
      have hform : dco m J τ (i + 1)
          = (m.choose i : ℝ) * θ - ((m + 1).choose (i + 1) : ℝ) * ind m J (i + 1) := by
        unfold dco
        rw [phi_gt (i + 1) (by omega), ite_eq_right (by omega), add_tsub_cancel_right, phi_eq]
        ring
      have hB : ind m J (i + 1) = 0 := by
        rcases ind_cases (i + 1) with ⟨e, _⟩ | ⟨e, _⟩
        · exfalso
          rw [hform, e, mul_one, choose_succ_cast m (i + 1) (by omega),
            add_tsub_cancel_right] at hpos
          have h1 := mul_le_mul_of_nonneg_left hθ1 (Nat.cast_nonneg (α := ℝ) (m.choose i))
          have h2 : (0:ℝ) ≤ (m.choose (i + 1) : ℝ) := Nat.cast_nonneg _
          linarith
        · exact e
      have c1 : i ≤ J ∨ m + 1 - i ≤ J := by
        rcases ind_cases i with ⟨_, c⟩ | ⟨e, _⟩
        · exact c
        · rw [hA] at e; exact absurd e one_ne_zero
      have c2 : J < i + 1 ∧ J < m + 1 - (i + 1) := by
        rcases ind_cases (i + 1) with ⟨e, _⟩ | ⟨_, c⟩
        · rw [hB] at e; exact absurd e zero_ne_one
        · exact c
      omega
    have hN : ∃ N : ℕ, (∀ j, j < N → 0 ≤ dco m J τ j) ∧ (∀ j, N ≤ j → dco m J τ j ≤ 0) := by
      by_cases h2 : 0 < dco m J τ (i + 1)
      · have hi0 : 0 ≤ dco m J τ i := by
          by_contra h; push Not at h
          linarith [hmid h]
        refine ⟨i + 2, fun j hj => ?_, fun j hj => htail j hj⟩
        rcases lt_trichotomy j i with h | h | h
        · exact hhead j h
        · rw [h]; exact hi0
        · have : j = i + 1 := by omega
          rw [this]; exact h2.le
      · push Not at h2
        by_cases h3 : 0 ≤ dco m J τ i
        · refine ⟨i + 1, fun j hj => ?_, fun j hj => ?_⟩
          · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h | h
            · exact hhead j h
            · rw [h]; exact h3
          · rcases eq_or_lt_of_le hj with h | h
            · rw [← h]; exact h2
            · exact htail j h
        · push Not at h3
          refine ⟨i, hhead, fun j hj => ?_⟩
          rcases eq_or_lt_of_le hj with h | h
          · rw [← h]; exact h3.le
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
          · rw [← h']; exact h2
          · exact htail j h'
    obtain ⟨N, hN1, hN2⟩ := hN
    have h := sign_change (range (m + 2)) (dco m J τ) N ha.le hab (fun j _ => hN1 j)
      (fun j _ => hN2 j)
    rw [hzero, mul_zero] at h
    exact nonneg_of_mul_nonneg_right h (pow_pos hb0 N)

/-- **The claim of part A.** Under `C(m)` the syndrome of `m + 1` bits is a degradation of `m`
source bits. -/
theorem syn_dominated {ι : Type*} [Fintype ι] [DecidableEq ι] {p0 p1 : ℝ} (h0 : 0 < p0)
    (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2) (hC : Cond (Fintype.card ι) p0 p1) :
    Dominates (bern p0 : (ι → ZMod 2) → ℝ) (bern p1) (syn p0 : (ι → ZMod 2) → ℝ) (syn p1) := by
  classical
  set m := Fintype.card ι with hm
  set M := (m + 1) / 2 with hM
  have hp0 : p0 < 1 := by linarith
  have hp1 : p1 < 1 := by linarith
  have h0' : 0 < p1 := by linarith
  set T : ℕ → ℕ := fun w => min w (m + 1 - w) with hT
  set W : ℝ → ℕ → ℝ := fun p J =>
    p ^ J * (1 - p) ^ (m + 1 - J) + (1 - p) ^ J * p ^ (m + 1 - J) with hW
  have hsynW : ∀ (p : ℝ) (s : ι → ZMod 2), syn p s = W p (T (wgt s)) := by
    intro p s
    have := wgt_le s
    rw [syn_eq, ← hm]
    simp only [hW, hT]
    rcases le_total (wgt s) (m + 1 - wgt s) with h | h
    · rw [min_eq_left h]
    · have e : m + 1 - (m + 1 - wgt s) = wgt s := by omega
      rw [min_eq_right h, e]; ring
  have hTM : ∀ s : ι → ZMod 2, T (wgt s) ≤ M := by
    intro s; have := wgt_le s; simp only [hT, hM]; omega
  set N : ℕ → ℝ := fun J => ((univ.filter fun s : ι → ZMod 2 => T (wgt s) = J).card : ℝ)
    with hNdef
  set Q : ℝ → ℕ → ℝ := fun p J => N J * W p J with hQdef
  have hN : ∀ J, J ≤ M → 0 < N J := by
    intro J hJ
    have hJm : J ≤ m := by omega
    obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := J)
      (by rwa [card_univ, ← hm])
    have hw : wgt (fun i => if i ∈ S then (1 : ZMod 2) else 0) = J := by
      rw [← hS]; unfold wgt; congr 1; ext i; simp
    simp only [hNdef, Nat.cast_pos, card_pos]
    refine ⟨fun i => if i ∈ S then 1 else 0, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [hw]; simp only [hT]; omega
  have hWpos : ∀ p : ℝ, 0 < p → p < 1 → ∀ J, 0 < W p J := by
    intro p a b J
    have c : 0 < 1 - p := by linarith
    exact add_pos (mul_pos (pow_pos a _) (pow_pos c _)) (mul_pos (pow_pos c _) (pow_pos a _))
  -- cumulative probabilities of the classes
  have hcum : ∀ (p : ℝ) (J : ℕ), ∑ j ∈ range (J + 1), Q p j = Bm m J p := by
    intro p J
    have hfib : ∑ j ∈ range (J + 1), Q p j
        = ∑ s : ι → ZMod 2, syn p s * (if T (wgt s) ≤ J then 1 else 0) := by
      have e1 : ∀ j, Q p j = ∑ s ∈ univ.filter (fun s : ι → ZMod 2 => T (wgt s) = j), syn p s := by
        intro j
        have e2 : ∀ s ∈ univ.filter (fun s : ι → ZMod 2 => T (wgt s) = j), syn p s = W p j := by
          intro s hs
          rw [hsynW, (mem_filter.1 hs).2]
        rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]
      simp_rw [e1, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_ite_eq]
      simp [mem_range]
    rw [hfib, sum_syn]
    have hA : ∀ x : ι → ZMod 2, (if T (wgt (fun j => x j + 0)) ≤ J then (1:ℝ) else 0)
        = ind m J (wgt x) := by
      intro x; simp only [add_zero]; rfl
    have hB : ∀ x : ι → ZMod 2, (if T (wgt (fun j => x j + 1)) ≤ J then (1:ℝ) else 0)
        = ind m J (wgt x + 1) := by
      intro x
      have e : wgt (fun j => x j + 1) = m - wgt x := wgt_add_one x
      have := wgt_le x
      have e' : T (m - wgt x) = min (wgt x + 1) (m + 1 - (wgt x + 1)) := by
        simp only [hT]; omega
      rw [e, e']; rfl
    rw [sum_zmod2]
    simp only [wt_zero, wt_one, hA, hB]
    rw [sum_bern_wgt p (fun w => ind m J w), sum_bern_wgt p (fun w => ind m J (w + 1)), ← hm]
    unfold Bm Ew
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  have hBM : ∀ p : ℝ, Bm m M p = 1 := by
    intro p
    have e : ∀ w, ind m M w = 1 := by
      intro w; unfold ind; rw [ite_eq_left (by omega)]
    have e' : (fun w => (1 - p) * ind m M w + p * ind m M (w + 1)) = fun _ => 1 := by
      funext w
      rw [e, e]; ring
    unfold Bm
    rw [e', Ew_one]
  have hBstrict : ∀ J, J + 1 ≤ M → Bm m J p1 < Bm m (J + 1) p1 := by
    intro J hJ
    rw [← hcum, ← hcum, sum_range_succ (Q p1) (J + 1)]
    have : 0 < Q p1 (J + 1) := mul_pos (hN _ hJ) (hWpos p1 h0' hp1 _)
    linarith
  -- the thresholds
  have hEφ : ∀ J, J ≤ M → ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ m + 1 ∧ (J = M → τ = m + 1) ∧
      Ew m p1 (phi τ) = Bm m J p1 := by
    intro J hJ
    have hfull : Ew m p1 (phi (m + 1)) = 1 := Ew_phi_full m p1
    rcases eq_or_lt_of_le hJ with h | h
    · refine ⟨m + 1, by positivity, le_rfl, fun _ => rfl, ?_⟩
      rw [hfull, h, hBM]
    · have hcont : Continuous fun τ => Ew m p1 (phi τ) := by
        unfold Ew phi
        fun_prop
      have hz : Ew m p1 (phi 0) = 0 := by
        refine sum_eq_zero fun w _ => ?_
        have : phi 0 w = 0 := by
          unfold phi
          exact max_eq_left ((min_le_right _ _).trans (by simp))
        rw [this, mul_zero]
      have hlo : 0 ≤ Bm m J p1 := by
        rw [← hcum]
        exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hWpos p1 h0' hp1 _).le
      have hhi : Bm m J p1 ≤ 1 := by
        rw [← hBM p1, ← hcum, ← hcum]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hWpos p1 h0' hp1 _).le
      have hmem : Bm m J p1 ∈ Set.Icc (Ew m p1 (phi 0)) (Ew m p1 (phi (m + 1))) := by
        rw [hz, hfull]; exact ⟨hlo, hhi⟩
      obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ m + 1)
        hcont.continuousOn hmem
      exact ⟨τ, hτ.1, hτ.2, fun c => absurd c h.ne, e⟩
  choose! τ hτ0 hτm hτM hτE using hEφ
  set t : ℕ → ℝ := fun j => if j = 0 then 0 else τ (j - 1) with ht
  set K : (ι → ZMod 2) → ℕ → ℝ := fun x j => phi (t (j + 1)) (wgt x) - phi (t j) (wgt x) with hK
  have htmono : ∀ j, j ≤ M → t j ≤ t (j + 1) := by
    intro j hj
    cases j with
    | zero => simpa [ht] using hτ0 0 (Nat.zero_le _)
    | succ i =>
      have e1 : t (i + 1) = τ i := by simp [ht]
      have e2 : t (i + 1 + 1) = τ (i + 1) := by simp [ht]
      rw [e1, e2]
      rcases eq_or_lt_of_le hj with h | h
      · rw [hτM (i + 1) hj h]; exact hτm i (by omega)
      · by_contra hcon
        push Not at hcon
        have hle : Ew m p1 (phi (τ (i + 1))) ≤ Ew m p1 (phi (τ i)) := by
          refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (phi_mono hcon.le w) ?_
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0'.le _))
            (pow_nonneg (by linarith) _)
        rw [hτE i (by omega), hτE (i + 1) hj] at hle
        exact absurd (hBstrict i hj) (not_lt.2 hle)
  have hφ0 : ∀ w : ℕ, phi 0 w = 0 := by
    intro w
    unfold phi
    exact max_eq_left ((min_le_right _ _).trans (by simp))
  have htel : ∀ x n, ∑ j ∈ range (n + 1), K x j = phi (τ n) (wgt x) := by
    intro x n
    simp only [hK]
    rw [sum_range_sub (fun j => phi (t j) (wgt x))]
    simp [ht, hφ0]
  have hout : ∀ (p : ℝ) n, ∑ j ∈ range (n + 1), ∑ x, bern p x * K x j
      = Ew m p (phi (τ n)) := by
    intro p n
    rw [sum_comm]
    simp_rw [← mul_sum, htel]
    rw [sum_bern_wgt p (phi (τ n)), ← hm]
  have hout1 : ∀ j, j ≤ M → ∑ x, bern p1 x * K x j = Q p1 j := by
    intro j hj
    cases j with
    | zero =>
      have a := hout p1 0
      have b := hcum p1 0
      simp only [zero_add, sum_range_one] at a b
      rw [a, b]; exact hτE 0 hj
    | succ i =>
      have a := hout p1 (i + 1)
      have a' := hout p1 i
      have b := hcum p1 (i + 1)
      have b' := hcum p1 i
      rw [sum_range_succ, a'] at a
      rw [sum_range_succ, b'] at b
      rw [hτE (i + 1) hj, hτE i (by omega)] at a
      linarith
  have hbase : Dominates (bern p0 : (ι → ZMod 2) → ℝ) (bern p1)
      (fun J : Fin (M + 1) => Q p0 J) (fun J : Fin (M + 1) => Q p1 J) := by
    refine dominates_of_tests M _ _ (Q p0) (Q p1) K
      (fun j hj => mul_pos (hN j hj) (hWpos p1 h0' hp1 _)) ?_ ?_ ?_ hout1 ?_ ?_
    · -- the likelihood ratios decrease strictly in the class
      intro i j hij hj
      have hNi := hN i (by omega)
      have hNj := hN j hj
      have key : W p0 j * W p1 i < W p0 i * W p1 j := by
        obtain ⟨ha, hab, hb⟩ := ratio_facts h0 h01.le h1
        have hab' : p0 / (1 - p0) < p1 / (1 - p1) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        set a := p0 / (1 - p0) with hadef
        set b := p1 / (1 - p1) with hbdef
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
        obtain ⟨f, hf⟩ : ∃ f, m + 1 = 2 * j + f := ⟨m + 1 - 2 * j, by omega⟩
        have hWr : ∀ p : ℝ, p < 1 → ∀ J, J ≤ m + 1 → W p J
            = (1 - p) ^ (m + 1) * ((p / (1 - p)) ^ J + (p / (1 - p)) ^ (m + 1 - J)) := by
          intro p hp J hJ
          have hq : (1 - p) ≠ 0 := by linarith
          have e : (1 - p) ^ (m + 1) = (1 - p) ^ J * (1 - p) ^ (m + 1 - J) := by
            rw [← pow_add, Nat.add_sub_cancel' hJ]
          simp only [hW]
          rw [e, div_pow, div_pow]
          field_simp
        have ei : m + 1 - i = i + (f + 2 * (d + 1)) := by omega
        have ej : m + 1 - j = i + (d + 1) + f := by omega
        have ej' : j = i + (d + 1) := by omega
        rw [hWr p0 hp0 j (by omega), hWr p1 hp1 i (by omega), hWr p0 hp0 i (by omega),
          hWr p1 hp1 j (by omega), ← hadef, ← hbdef, ei, ej]
        rw [ej']
        have hb0 : 0 < b := lt_trans ha hab'
        have hx : a ^ (d + 1) < b ^ (d + 1) := pow_lt_pow_left₀ hab' ha.le (by omega)
        have hy : a ^ (d + 1 + f) ≤ b ^ (d + 1 + f) := pow_le_pow_left₀ ha.le hab'.le _
        have hab1 : a * b < 1 := by
          have : a < 1 := lt_of_lt_of_le hab' hb
          calc a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb ha.le
            _ < 1 := by linarith
        have hz : (a * b) ^ (d + 1) < 1 :=
          pow_lt_one₀ (mul_nonneg ha.le hb0.le) hab1 (by omega)
        have hz' : (a * b) ^ (d + 1 + f) < 1 :=
          pow_lt_one₀ (mul_nonneg ha.le hb0.le) hab1 (by omega)
        have P : 0 < (b ^ (d + 1) - a ^ (d + 1)) * (1 - (a * b) ^ (d + 1 + f))
            + (b ^ (d + 1 + f) - a ^ (d + 1 + f)) * (1 - (a * b) ^ (d + 1)) :=
          add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
        have Z : 0 < (1 - p0) ^ (m + 1) * (1 - p1) ^ (m + 1) * (a ^ i * b ^ i) :=
          mul_pos (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))
            (mul_pos (pow_pos ha _) (pow_pos hb0 _))
        have := mul_pos Z P
        have e2 : f + 2 * (d + 1) = (d + 1) + (d + 1 + f) := by omega
        rw [e2]
        rw [show i + (d + 1) + f = i + (d + 1 + f) by omega]
        simp only [pow_add _ i, pow_add _ (d + 1) (d + 1 + f), mul_pow] at this ⊢
        simp only [pow_add _ (d + 1) f] at this ⊢
        nlinarith [this]
      calc Q p0 j * Q p1 i = (N i * N j) * (W p0 j * W p1 i) := by simp only [hQdef]; ring
        _ < (N i * N j) * (W p0 i * W p1 j) := mul_lt_mul_of_pos_left key (mul_pos hNi hNj)
        _ = Q p0 i * Q p1 j := by simp only [hQdef]; ring
    · intro x j hj
      exact sub_nonneg.2 (phi_mono (htmono j hj) _)
    · intro x
      rw [htel, hτM M le_rfl rfl]
      have h2 : (wgt x : ℝ) ≤ m := by
        have := wgt_le x
        rw [← hm] at this
        exact_mod_cast this
      unfold phi
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · intro n hn
      rw [hcum, hout]
      rcases eq_or_lt_of_le hn with h | h
      · have e := hτE M le_rfl
        have e' := hτM M le_rfl rfl
        rw [h, hBM, e']
        rw [Ew_phi_full]
      · exact core (by omega) h0 h01.le h1 hC (hτ0 n hn) (hτE n hn)
    · rw [hout, hcum, hBM, hτM M le_rfl rfl, Ew_phi_full]
  -- from the classes back to the syndromes
  refine hbase.trans ?_
  refine ⟨fun J s => if T (wgt s) = J then 1 / N J else 0, fun J s => ?_, fun J => ?_,
    fun s => ?_, fun s => ?_⟩
  · dsimp only
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  · have hJ : (J : ℕ) ≤ M := by omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    exact div_self (hN J hJ).ne'
  all_goals
    have hs : T (wgt s) < M + 1 := Nat.lt_succ_of_le (hTM s)
    rw [sum_eq_single (⟨T (wgt s), hs⟩ : Fin (M + 1))]
    · dsimp only
      rw [ite_eq_left rfl, hsynW]
      simp only [hQdef]
      have := (hN _ (hTM s)).ne'
      field_simp
    · intro J _ hJ
      dsimp only
      rw [ite_eq_right (fun c => hJ (Fin.ext c.symm)), mul_zero]
    · simp


/-! ## Peeling one kernel vector off a linear sketch -/

/-- If `c` lies in the kernel of `G` and `c a = 1`, then `G Z` has the law of `H (S, Y)`, where
`S` is the syndrome of the bits in the support of `c` and `Y` are the bits outside the support,
independent of `S`. -/
lemma peel {ι : Type} [Fintype ι] [DecidableEq ι] {β : Type} [AddCommGroup β]
    [Module (ZMod 2) β] (G : (ι → ZMod 2) →ₗ[ZMod 2] β) (c : ι → ZMod 2) (hc : G c = 0) (a : ι)
    (ha : c a = 1) :
    Fintype.card {i // i ≠ a ∧ c i = 1} + Fintype.card {i // c i = 0} + 1 = Fintype.card ι ∧
    ∃ H : (({i // i ≠ a ∧ c i = 1} ⊕ {i // c i = 0}) → ZMod 2) →ₗ[ZMod 2] β,
      LinearMap.range H ≤ LinearMap.range G ∧
      ∀ (p : ℝ) (g : β → ℝ), ∑ z : ι → ZMod 2, bern p z * g (G z)
        = ∑ s : {i // i ≠ a ∧ c i = 1} → ZMod 2, syn p s *
            ∑ y : {i // c i = 0} → ZMod 2, bern p y * g (H (Sum.elim s y)) := by
  classical
  have hca : c a ≠ 0 := by rw [ha]; decide
  have h01 : ∀ i, c i ≠ 1 → c i = 0 := fun i h => (zmod2_cases (c i)).resolve_right h
  let e : ({i // i ≠ a ∧ c i = 1} ⊕ {i // c i = 0}) ⊕ Unit ≃ ι :=
    { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (fun _ => a)
      invFun := fun i => if h : i = a then Sum.inr ()
        else if h1 : c i = 1 then Sum.inl (Sum.inl ⟨i, h, h1⟩) else Sum.inl (Sum.inr ⟨i, h01 i h1⟩)
      left_inv := by
        rintro ((⟨j, hj, hj1⟩ | ⟨r, hr⟩) | u)
        · simp [hj, hj1]
        · have h1 : r ≠ a := fun h => hca (h ▸ hr)
          have h2 : c r ≠ 1 := by rw [hr]; decide
          simp [h1, h2]
        · simp
      right_inv := by
        intro i
        dsimp only
        split
        · next h => simp [h]
        · split <;> simp }
  have hcard : Fintype.card {i // i ≠ a ∧ c i = 1} + Fintype.card {i // c i = 0} + 1
      = Fintype.card ι := by
    have := Fintype.card_congr e
    simpa [Fintype.card_sum] using this
  refine ⟨hcard, ?_⟩
  let E : (({i // i ≠ a ∧ c i = 1} ⊕ {i // c i = 0}) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun w i => Sum.elim w (fun _ : Unit => 0) (e.symm i)
      map_add' := fun v w => by
        funext i; rcases h : e.symm i with x | x <;> simp [h]
      map_smul' := fun t w => by
        funext i; rcases h : e.symm i with x | x <;> simp [h] }
  refine ⟨G ∘ₗ E, LinearMap.range_comp_le_range _ _, fun p g => ?_⟩
  have key : ∀ (x : {i // i ≠ a ∧ c i = 1} → ZMod 2) (y : {i // c i = 0} → ZMod 2)
      (t : Unit → ZMod 2),
      G (Sum.elim (Sum.elim x y) t ∘ e.symm) = (G ∘ₗ E) (Sum.elim (fun j => x j + t ()) y) := by
    intro x y t
    have h : Sum.elim (Sum.elim x y) t ∘ e.symm
        = E (Sum.elim (fun j => x j + t ()) y) + t () • c := by
      funext i
      obtain ⟨w, rfl⟩ := e.surjective i
      have hE : E (Sum.elim (fun j => x j + t ()) y) (e w)
          = Sum.elim (Sum.elim (fun j => x j + t ()) y) (fun _ : Unit => 0) w := by
        change Sum.elim _ _ (e.symm (e w)) = _
        rw [e.symm_apply_apply]
      simp only [Function.comp, e.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE]
      rcases w with (⟨j, hj, hj1⟩ | ⟨r, hr⟩) | u
      · have : e (Sum.inl (Sum.inl ⟨j, hj, hj1⟩)) = j := rfl
        rw [this]
        simp only [Sum.elim_inl]
        simp only [hj1, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · have : e (Sum.inl (Sum.inr ⟨r, hr⟩)) = r := rfl
        rw [this]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hr, mul_zero, add_zero]
      · have : e (Sum.inr u) = a := rfl
        rw [this]
        simp only [Sum.elim_inr]
        rw [ha, mul_one, zero_add]
    rw [h, map_add, map_smul, hc, smul_zero, add_zero]
    rfl
  -- split the source bits into the three blocks
  have h1 : ∑ z : ι → ZMod 2, bern p z * g (G z)
      = ∑ w, bern p w * g (G (w ∘ e.symm)) := by
    rw [← sum_reindex p e (fun w => g (G (w ∘ e.symm)))]
    refine sum_congr rfl fun z _ => ?_
    have : (z ∘ e) ∘ e.symm = z := by funext i; simp
    rw [this]
  rw [h1, sum_split, sum_split]
  rw [sum_syn p (fun s => ∑ y, bern p y * g ((G ∘ₗ E) (Sum.elim s y)))]
  have hunit : ∀ F : (Unit → ZMod 2) → ℝ, ∑ t, F t = ∑ b : ZMod 2, F (fun _ => b) := by
    intro F
    rw [← Equiv.sum_comp (Equiv.funUnique Unit (ZMod 2)).symm]
    rfl
  have hbu : ∀ b : ZMod 2, bern p (fun _ : Unit => b) = wt p b := fun b => by simp [bern]
  simp only [hunit, bern_elim, key, hbu]
  calc ∑ x : {i // i ≠ a ∧ c i = 1} → ZMod 2, ∑ y : {i // c i = 0} → ZMod 2, ∑ b : ZMod 2,
        bern p x * bern p y * wt p b * g ((G ∘ₗ E) (Sum.elim (fun j => x j + b) y))
      = ∑ x : {i // i ≠ a ∧ c i = 1} → ZMod 2, ∑ b : ZMod 2,
          wt p b * (bern p x * ∑ y : {i // c i = 0} → ZMod 2,
            bern p y * g ((G ∘ₗ E) (Sum.elim (fun j => x j + b) y))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => by rw [mul_sum]

/-- A sketch of `n` bits into `k` output bits with `n > k` has a non-zero kernel vector whose
support has at most `k + 1` elements. -/
lemma exists_short_kernel {ι : Type} [Fintype ι] [DecidableEq ι] {β : Type} [AddCommGroup β]
    [Module (ZMod 2) β] (G : (ι → ZMod 2) →ₗ[ZMod 2] β) {k : ℕ}
    (hG : Module.finrank (ZMod 2) (LinearMap.range G) ≤ k) (hk : k < Fintype.card ι) :
    ∃ (c : ι → ZMod 2) (a : ι), G c = 0 ∧ c a = 1 ∧ wgt c ≤ k + 1 := by
  classical
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k + 1)
    (by rw [card_univ]; omega)
  let v : U → LinearMap.range G := fun i => ⟨G (Pi.single (i : ι) 1), LinearMap.mem_range_self _ _⟩
  have hdep : ¬ LinearIndependent (ZMod 2) v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe, hU] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set c : ι → ZMod 2 := fun x => if h : x ∈ U then g ⟨x, h⟩ else 0 with hcdef
  have hci : c i = 1 := by
    have : c i = g i := by simp [hcdef]
    rw [this]; exact (zmod2_cases (g i)).resolve_left hi
  refine ⟨c, i, ?_, hci, ?_⟩
  · have e : c = ∑ j : U, g j • Pi.single (j : ι) (1 : ZMod 2) := by
      funext x
      rw [Finset.sum_apply]
      by_cases h : x ∈ U
      · rw [sum_eq_single (⟨x, h⟩ : U)]
        · simp [hcdef, h]
        · intro j _ hj
          have : x ≠ (j : ι) := fun c => hj (Subtype.ext c.symm)
          simp [this]
        · simp
      · have : ∀ j : U, x ≠ (j : ι) := fun j c => h (c ▸ j.2)
        simp [hcdef, h, this]
    have hg' := congrArg Subtype.val hg
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero, v] at hg'
    rw [e, map_sum]
    simpa only [map_smul] using hg'
  · rw [← hU]
    refine card_le_card fun x hx => ?_
    by_contra h
    rw [mem_filter] at hx
    have : c x = 0 := by simp [hcdef, h]
    rw [this] at hx
    exact zero_ne_one hx.2

lemma card_support_peel {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) (a : ι)
    (ha : c a = 1) : Fintype.card {i // i ≠ a ∧ c i = 1} + 1 = wgt c := by
  rw [Fintype.card_subtype]
  have e : (univ.filter fun i => i ≠ a ∧ c i = 1) = (univ.filter fun i => c i = 1).erase a := by
    ext i; simp
  rw [e, wgt, card_erase_add_one]
  exact mem_filter.2 ⟨mem_univ _, ha⟩

/-! ## Part A: block length `n = k + 1` -/

lemma sum_reverse3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ c, ∑ b, ∑ a, F a b c = ∑ a, ∑ b, ∑ c, F a b c := by
  have h1 : ∀ c, ∑ b, ∑ a, F a b c = ∑ a, ∑ b, F a b c := fun c => sum_comm
  simp_rw [h1]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-- Truncation dominates a sketch (`k ≤ n`) as soon as one stochastic kernel, applied to `k`
source bits, gives the law of the sketch under both parameters. -/
lemma dominates_of_expect {k n : ℕ} {p0 p1 : ℝ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (K : (Fin k → ZMod 2) → (Fin k → ZMod 2) → ℝ) (hK0 : ∀ a b, 0 ≤ K a b)
    (hK1 : ∀ a, ∑ b, K a b = 1)
    (h : ∀ p, p = p0 ∨ p = p1 → ∀ v, ∑ a, bern p a * K a v = sketchLaw p G v) (hkn : k ≤ n) :
    SketchDominates p0 p1 (truncation k n) G := by
  unfold SketchDominates
  rw [sketchLaw_truncation hkn, sketchLaw_truncation hkn]
  exact ⟨K, hK0, hK1, h p0 (Or.inl rfl), h p1 (Or.inr rfl)⟩

/-- **Part A.** For every `k`, at block length `n = k + 1`, `C(k)` implies that truncation is
optimal. -/
theorem truncationOptimal_succ {k : ℕ} {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond k p0 p1) : TruncationOptimal k (k + 1) p0 p1 := by
  classical
  intro G
  have hrank : Module.finrank (ZMod 2) (LinearMap.range G.mulVecLin) ≤ k := by
    have := (LinearMap.range G.mulVecLin).finrank_le
    simpa using this
  obtain ⟨c, a, hc, ha, hw⟩ := exists_short_kernel G.mulVecLin hrank (by simp)
  obtain ⟨hcard, H, _, hH⟩ := peel G.mulVecLin c hc a ha
  have hJk : Fintype.card {i : Fin (k + 1) // i ≠ a ∧ c i = 1} ≤ k := by
    have := card_support_peel c a ha; omega
  have hJR : Fintype.card ({i : Fin (k + 1) // i ≠ a ∧ c i = 1} ⊕ {i : Fin (k + 1) // c i = 0})
      = k := by
    rw [Fintype.card_sum]; rw [Fintype.card_fin] at hcard; omega
  obtain ⟨K0, K0n, K0s, K00, K01⟩ := syn_dominated (ι := {i : Fin (k + 1) // i ≠ a ∧ c i = 1})
    h0 h01 h1 (cond_mono hJk h0 h01.le h1 hC)
  let e := Fintype.equivFinOfCardEq hJR
  let K : (Fin k → ZMod 2) → (Fin k → ZMod 2) → ℝ := fun x v =>
    ∑ s, K0 (fun j => x (e (Sum.inl j))) s
      * (if H (Sum.elim s (fun r => x (e (Sum.inr r)))) = v then 1 else 0)
  refine dominates_of_expect G K (fun x v => ?_) (fun x => ?_) (fun p hp v => ?_) (Nat.le_succ k)
  · exact sum_nonneg fun s _ => mul_nonneg (K0n _ _) (by split <;> norm_num)
  · simp only [K]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one]
    exact K0s _
  · have hK0 : ∀ s, ∑ x, bern p x * K0 x s = syn p s := by
      rcases hp with rfl | rfl
      · exact K00
      · exact K01
    have h2 : sketchLaw p G v
        = ∑ s, syn p s * ∑ y, bern p y * (if H (Sum.elim s y) = v then 1 else 0) := by
      rw [sketchLaw_eq_sum]
      exact hH p (fun w => if w = v then 1 else 0)
    have h4 : ∑ x, bern p x * K x v
        = ∑ w : ({i : Fin (k + 1) // i ≠ a ∧ c i = 1} ⊕ {i : Fin (k + 1) // c i = 0}) → ZMod 2,
            bern p w * K (w ∘ e.symm) v := by
      rw [← sum_reindex p e (fun w => K (w ∘ e.symm) v)]
      refine sum_congr rfl fun z _ => ?_
      have : (z ∘ e) ∘ e.symm = z := by funext i; simp
      rw [this]
    rw [h4, h2, sum_split]
    have h5 : ∀ (x : {i : Fin (k + 1) // i ≠ a ∧ c i = 1} → ZMod 2)
        (y : {i : Fin (k + 1) // c i = 0} → ZMod 2),
        K (Sum.elim x y ∘ e.symm) v
          = ∑ s, K0 x s * (if H (Sum.elim s y) = v then 1 else 0) := by
      intro x y
      simp only [K, Function.comp, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [h5, bern_elim, ← hK0, sum_mul, mul_sum]
    symm
    rw [sum_reverse3]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring

/-- **Result 0, block length `n = k + 1`.** -/
theorem truncationOptimal_succ_iff {k : ℕ} {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) : TruncationOptimal k (k + 1) p0 p1 ↔ Cond k p0 p1 :=
  ⟨cond_of_truncationOptimal (Nat.lt_succ_self k) h0.le h01.le h1,
    truncationOptimal_succ h0 h01 h1⟩


/-! ## The reduction lemma: affine simulation of syndromes gives all block lengths -/

lemma synSim_congr {p0 p1 : ℝ} {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] (e : J ≃ J') (h : SynSim p0 p1 J) : SynSim p0 p1 J' := by
  obtain ⟨ω, _, μ, A, b, hμ, hμ1, hsim⟩ := h
  let L : (J → ZMod 2) →ₗ[ZMod 2] (J' → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm
  let R : (J' → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) e
  refine ⟨ω, inferInstance, μ, fun o => L ∘ₗ A o ∘ₗ R, fun o => L (b o), hμ, hμ1,
    fun p hp g => ?_⟩
  have h1 := hsim p hp (fun s => g (L s))
  have h2 : ∑ z : J' ⊕ Unit → ZMod 2, bern p z * g (synd z)
      = ∑ z : J ⊕ Unit → ZMod 2, bern p z * g (L (synd z)) := by
    rw [← sum_reindex p (Equiv.sumCongr e (Equiv.refl Unit)) (fun w => g (L (synd w)))]
    refine sum_congr rfl fun z _ => ?_
    have : L (synd (z ∘ Equiv.sumCongr e (Equiv.refl Unit))) = synd z := by
      funext j
      simp [L, synd, LinearMap.funLeft_apply]
    rw [this]
  rw [h2, h1]
  refine sum_congr rfl fun o _ => ?_
  congr 1
  refine Eq.trans ?_ (sum_reindex p e (fun x => g (L (A o x) + L (b o)))).symm
  refine sum_congr rfl fun x _ => ?_
  rw [map_add]

/-- **Reduction lemma.** If every syndrome with at most `k` output bits is a random affine image
of source bits, then every linear sketch of rank at most `k`, of any block length, has the law
of a random affine image of `k` source bits. -/
theorem affSim_of_synSim {p0 p1 : ℝ} {k : ℕ}
    (hL : ∀ m ≤ k, SynSim p0 p1 (Fin m)) (N : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
      ∀ (β : Type) [AddCommGroup β] [Module (ZMod 2) β] (G : (ι → ZMod 2) →ₗ[ZMod 2] β),
        Module.finrank (ZMod 2) (LinearMap.range G) ≤ k → AffSim p0 p1 (Fin k) G := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ι _ _ hN β _ _ G hG
    rcases le_or_gt N k with hNk | hNk
    · -- at most `k` source bits: pad with unused bits
      obtain ⟨σ⟩ : Nonempty (ι ↪ Fin k) :=
        Function.Embedding.nonempty_of_card_le (by rw [hN, Fintype.card_fin]; exact hNk)
      refine ⟨Unit, inferInstance, fun _ => 1,
        fun _ => G ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) σ, fun _ => 0,
        fun _ => zero_le_one, by simp, fun p _ g => ?_⟩
      simp only [univ_unique, sum_singleton, one_mul, add_zero]
      exact (sum_marginal p σ σ.injective (fun x => g (G x))).symm
    · obtain ⟨c, a, hc, ha, hw⟩ := exists_short_kernel G hG (by rw [hN]; exact hNk)
      obtain ⟨hcard, H, hH, hlaw⟩ := peel G c hc a ha
      have hJk : Fintype.card {i // i ≠ a ∧ c i = 1} ≤ k := by
        have := card_support_peel c a ha; omega
      obtain ⟨ω, _, μ, A, b, hμ, hμ1, hsim⟩ : SynSim p0 p1 {i // i ≠ a ∧ c i = 1} :=
        synSim_congr (Fintype.equivFin _).symm (hL _ hJk)
      -- the sketches of `N - 1` bits that remain after inserting the simulation
      let Ho : ω → ((({i // i ≠ a ∧ c i = 1} ⊕ {i // c i = 0}) → ZMod 2) →ₗ[ZMod 2] β) :=
        fun o => H ∘ₗ LinearMap.pi (Sum.elim
          (fun j => (LinearMap.proj j) ∘ₗ A o ∘ₗ
            LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl)
          (fun r => LinearMap.proj (Sum.inr r)))
      have hHo : ∀ o x y, Ho o (Sum.elim x y) = H (Sum.elim (A o x) y) := by
        intro o x y
        refine congrArg H ?_
        funext i
        cases i with
        | inl j => rfl
        | inr r => rfl
      have hrec : ∀ o, AffSim p0 p1 (Fin k) (Ho o) := by
        intro o
        refine ih (Fintype.card ({i // i ≠ a ∧ c i = 1} ⊕ {i // c i = 0})) ?_ _ rfl β (Ho o) ?_
        · rw [Fintype.card_sum]; omega
        · exact (Submodule.finrank_mono
            ((LinearMap.range_comp_le_range _ _).trans hH)).trans hG
      choose ω' inst μ' A' b' hμ' hμ'1 hsim' using hrec
      refine ⟨Σ o, ω' o, inferInstance, fun q => μ q.1 * μ' q.1 q.2, fun q => A' q.1 q.2,
        fun q => b' q.1 q.2 + H (Sum.elim (b q.1) 0), fun q => ?_, ?_, fun p hp g => ?_⟩
      · exact mul_nonneg (hμ _) (hμ' _ _)
      · rw [Fintype.sum_sigma]
        simp only [← mul_sum, hμ'1, mul_one, hμ1]
      · rw [hlaw p g, ← sum_synd p (fun s => ∑ y, bern p y * g (H (Sum.elim s y))),
          hsim p hp (fun s => ∑ y, bern p y * g (H (Sum.elim s y))), Fintype.sum_sigma]
        refine sum_congr rfl fun o _ => ?_
        simp only [mul_assoc]
        rw [← mul_sum]
        congr 1
        have h1 : ∀ x y, H (Sum.elim (A o x + b o) y)
            = Ho o (Sum.elim x y) + H (Sum.elim (b o) 0) := by
          intro x y
          rw [hHo, ← map_add]
          refine congrArg H ?_
          funext i
          cases i with
          | inl j => simp
          | inr r => simp
        have h2 := hsim' o p hp (fun v => g (v + H (Sum.elim (b o) 0)))
        calc ∑ x, bern p x * ∑ y, bern p y * g (H (Sum.elim (A o x + b o) y))
            = ∑ w, bern p w * g (Ho o w + H (Sum.elim (b o) 0)) := by
              rw [sum_split]
              refine sum_congr rfl fun x _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [h1, bern_elim, mul_assoc]
          _ = _ := by
              rw [h2]
              refine sum_congr rfl fun q _ => ?_
              simp only [add_assoc]

/-- If all syndromes with at most `k` output bits can be simulated affinely, truncation is
optimal at every block length `n ≥ k`. -/
theorem truncationOptimal_of_synSim {p0 p1 : ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hL : ∀ m ≤ k, SynSim p0 p1 (Fin m)) : TruncationOptimal k n p0 p1 := by
  classical
  intro G
  have hrank : Module.finrank (ZMod 2) (LinearMap.range G.mulVecLin) ≤ k := by
    have := (LinearMap.range G.mulVecLin).finrank_le
    simpa using this
  obtain ⟨ω, _, μ, A, b, hμ, hμ1, hsim⟩ :=
    affSim_of_synSim hL n (Fin n) (Fintype.card_fin n) (Fin k → ZMod 2) G.mulVecLin hrank
  refine dominates_of_expect G (fun x v => ∑ o, μ o * (if A o x + b o = v then 1 else 0))
    (fun x v => ?_) (fun x => ?_) (fun p hp v => ?_) hkn
  · exact sum_nonneg fun o _ => mul_nonneg (hμ o) (by split <;> norm_num)
  · rw [sum_comm]
    simp_rw [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one]
    exact hμ1
  · rw [sketchLaw_eq_sum]
    refine Eq.trans ?_ (hsim p hp (fun w => if w = v then 1 else 0)).symm
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun o _ => sum_congr rfl fun x _ => by ring

/-! ## Affine simulation for `m ≤ 4` -/

/-- Class of a word of `m + 1` bits: its weight up to complementation. -/
def cls {m : ℕ} (w : Fin m ⊕ Unit → ZMod 2) : ℕ := min (wgt w) (m + 1 - wgt w)

/-- The linear map that takes the syndrome. -/
def synL (J : Type) : (J ⊕ Unit → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) where
  toFun := synd
  map_add' x y := by
    funext j
    simp only [synd, Pi.add_apply]
    ring
  map_smul' c x := by
    funext j
    simp only [synd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]

/-- Two words of the same weight differ by a permutation of positions. -/
lemma exists_perm_of_wgt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (w w' : ι → ZMod 2)
    (h : wgt w = wgt w') : ∃ σ : Equiv.Perm ι, w' = w ∘ σ := by
  classical
  have h1 : Fintype.card {i // w' i = 1} = Fintype.card {i // w i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  let e1 := Fintype.equivOfCardEq h1
  have h2 : Fintype.card {i // ¬ w' i = 1} = Fintype.card {i // ¬ w i = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  funext i
  by_cases hi : w' i = 1
  · have : Equiv.subtypeCongr e1 e2 i = (e1 ⟨i, hi⟩ : ι) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos, hi]
    rw [Function.comp, this, (e1 ⟨i, hi⟩).2, hi]
  · have : Equiv.subtypeCongr e1 e2 i = (e2 ⟨i, hi⟩ : ι) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg, hi]
    rw [Function.comp, this]
    have h3 := (e2 ⟨i, hi⟩).2
    have h4 := (zmod2_cases (w' i)).resolve_right hi
    rw [h4, (zmod2_cases (w (e2 ⟨i, hi⟩))).resolve_right h3]

/-- It suffices to reproduce the law of the weight class of `m + 1` bits by random affine
images of `m` bits: a random permutation of the positions does the rest. -/
lemma synSim_of_classes {p0 p1 : ℝ} {m : ℕ} {ω : Type} [Fintype ω] (μ : ω → ℝ)
    (A : ω → ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m ⊕ Unit → ZMod 2)))
    (b : ω → (Fin m ⊕ Unit → ZMod 2)) (hμ : ∀ o, 0 ≤ μ o) (hμ1 : ∑ o, μ o = 1)
    (h : ∀ p, p = p0 ∨ p = p1 → ∀ Φ : ℕ → ℝ,
      ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * Φ (cls z)
        = ∑ o, μ o * ∑ x : Fin m → ZMod 2, bern p x * Φ (cls (A o x + b o))) :
    SynSim p0 p1 (Fin m) := by
  classical
  set P := Equiv.Perm (Fin m ⊕ Unit) with hP
  set c : ℝ := (Fintype.card P : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Nat.cast_nonneg _)
  have hcP : (Fintype.card P : ℝ) * c = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let R : P → ((Fin m ⊕ Unit → ZMod 2) →ₗ[ZMod 2] (Fin m ⊕ Unit → ZMod 2)) :=
    fun π => LinearMap.funLeft (ZMod 2) (ZMod 2) π
  refine ⟨ω × P, inferInstance, fun q => μ q.1 * c,
    fun q => synL (Fin m) ∘ₗ R q.2 ∘ₗ A q.1, fun q => synL (Fin m) (R q.2 (b q.1)),
    fun q => mul_nonneg (hμ _) hc0, ?_, fun p hp g => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have : ∀ o, (Fintype.card P : ℝ) * (μ o * c) = μ o := fun o => by
      rw [mul_left_comm, hcP, mul_one]
    rw [sum_congr rfl fun o _ => this o, hμ1]
  -- the test function averaged over all positions
  set G : (Fin m ⊕ Unit → ZMod 2) → ℝ := fun w => c * ∑ π : P, g (synd (w ∘ π)) with hG
  have hGperm : ∀ (σ : P) (w), G (w ∘ σ) = G w := by
    intro σ w
    simp only [hG]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl
  have hGcompl : ∀ w, G (w + 1) = G w := by
    intro w
    simp only [hG]
    congr 1
    refine sum_congr rfl fun π _ => congrArg g ?_
    funext j
    simp only [synd, Function.comp, Pi.add_apply, Pi.one_apply]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have hcard : Fintype.card (Fin m ⊕ Unit) = m + 1 := by simp
  have hGcls : ∀ w w' : Fin m ⊕ Unit → ZMod 2, cls w = cls w' → G w = G w' := by
    intro w w' hww
    have a1 := wgt_le w
    have a2 := wgt_le w'
    rw [hcard] at a1 a2
    have : wgt w = wgt w' ∨ wgt (w + 1) = wgt w' := by
      rw [wgt_add_one, hcard]
      unfold cls at hww
      omega
    rcases this with e | e
    · obtain ⟨σ, hσ⟩ := exists_perm_of_wgt_eq w w' e
      rw [hσ, hGperm]
    · obtain ⟨σ, hσ⟩ := exists_perm_of_wgt_eq (w + 1) w' e
      rw [hσ, hGperm, hGcompl]
  set Φ : ℕ → ℝ := fun j => if h : ∃ w : Fin m ⊕ Unit → ZMod 2, cls w = j then G h.choose else 0
    with hΦ
  have hGΦ : ∀ w, G w = Φ (cls w) := by
    intro w
    have hex : ∃ w' : Fin m ⊕ Unit → ZMod 2, cls w' = cls w := ⟨w, rfl⟩
    simp only [hΦ, dite_eq_left hex]
    exact hGcls _ _ hex.choose_spec.symm
  have hinv : ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * g (synd z)
      = ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * G z := by
    have e : ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * G z
        = c * ∑ π : P, ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * g (synd (z ∘ π)) := by
      simp only [hG, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun π _ => sum_congr rfl fun z _ => by ring
    have e2 : ∀ π : P, ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * g (synd (z ∘ π))
        = ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * g (synd z) :=
      fun π => sum_reindex p π (fun w => g (synd w))
    rw [e, sum_congr rfl fun π _ => e2 π, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_comm c, hcP, one_mul]
  rw [hinv]
  simp_rw [hGΦ]
  rw [h p hp Φ, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  have e3 : ∀ x : Fin m → ZMod 2, Φ (cls (A o x + b o))
      = c * ∑ π : P, g (synd ((A o x + b o) ∘ π)) := fun x => (hGΦ _).symm
  simp_rw [e3, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => sum_congr rfl fun x _ => ?_
  have e4 : synd ((A o x + b o) ∘ π)
      = (synL (Fin m) ∘ₗ R π ∘ₗ A o) x + synL (Fin m) (R π (b o)) := by
    change synL (Fin m) (R π (A o x + b o)) = _
    rw [map_add, map_add]
    rfl
  rw [e4]
  ring

/-- The weights of the three kinds of words `(x, 0)`, `(x, 1)` and `(0, 1, y)`. -/
lemma channel_weights {m : ℕ} (hm : 1 ≤ m) {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond m p0 p1) :
    ∃ β0 β1 : ℝ, 0 ≤ β0 ∧ 0 ≤ β1 ∧ 0 ≤ 1 - β0 - β1 ∧
      ∀ p, p = p0 ∨ p = p1 →
        (1 - p) ^ m * β0 + p ^ m * β1 = (1 - p) ^ (m + 1) + p ^ (m + 1) := by
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  have hp1 : 0 < p1 := by linarith
  have hm0 : m ≠ 0 := by omega
  set N0 := (1 - p0) ^ (m + 1) + p0 ^ (m + 1) with hN0
  set N1 := (1 - p1) ^ (m + 1) + p1 ^ (m + 1) with hN1
  set Δ := (1 - p0) ^ m * p1 ^ m - (1 - p1) ^ m * p0 ^ m with hΔ
  have hΔpos : 0 < Δ := by
    have : (1 - p1) * p0 < (1 - p0) * p1 := by nlinarith
    have := pow_lt_pow_left₀ this (mul_nonneg hq1.le h0.le) hm0
    rw [mul_pow, mul_pow] at this
    rw [hΔ]; linarith
  have hC' : N0 * (1 - p1) ^ m ≤ N1 * (1 - p0) ^ m := by
    unfold Cond at hC
    rwa [div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq1 _)] at hC
  set β0 := (N0 * p1 ^ m - N1 * p0 ^ m) / Δ with hβ0
  set β1 := ((1 - p0) ^ m * N1 - (1 - p1) ^ m * N0) / Δ with hβ1
  have E0 : (1 - p0) ^ m * β0 + p0 ^ m * β1 = N0 := by
    rw [hβ0, hβ1, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔpos.ne', hΔ]; ring
  have E1 : (1 - p1) ^ m * β0 + p1 ^ m * β1 = N1 := by
    rw [hβ0, hβ1, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔpos.ne', hΔ]; ring
  have hb0 : 0 ≤ β0 := by
    refine div_nonneg ?_ hΔpos.le
    have e : N0 * p1 ^ m - N1 * p0 ^ m
        = (1 - p0) * (((1 - p0) * p1) ^ m - (p0 * p1) ^ m)
          - (1 - p1) * (((1 - p1) * p0) ^ m - (p0 * p1) ^ m) := by
      simp only [hN0, hN1, mul_pow, pow_succ]; ring
    rw [e, sub_nonneg]
    have a1 : p0 * p1 ≤ (1 - p0) * p1 := mul_le_mul_of_nonneg_right (by linarith) hp1.le
    have a2 : (1 - p1) * p0 ≤ (1 - p0) * p1 := by nlinarith
    have a3 : p0 * p1 ≤ (1 - p1) * p0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    refine mul_le_mul (by linarith) ?_ ?_ hq0.le
    · exact sub_le_sub_right (pow_le_pow_left₀ (mul_nonneg hq1.le h0.le) a2 m) _
    · exact sub_nonneg.2 (pow_le_pow_left₀ (mul_nonneg h0.le hp1.le) a3 m)
  have hb1 : 0 ≤ β1 := by
    refine div_nonneg ?_ hΔpos.le
    linarith
  have hb1p : β1 ≤ p0 := by
    rw [hβ1, div_le_iff₀ hΔpos]
    have e : (1 - p0) ^ m * N1 - (1 - p1) ^ m * N0 - p0 * Δ
        = (1 - p0) ^ m * ((p1 - p0) * (p1 ^ m - (1 - p1) ^ m)) := by
      simp only [hN0, hN1, hΔ, pow_succ]; ring
    have : (1 - p0) ^ m * ((p1 - p0) * (p1 ^ m - (1 - p1) ^ m)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le _)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_)
      exact sub_nonpos.2 (pow_le_pow_left₀ hp1.le (by linarith) m)
    linarith
  refine ⟨β0, β1, hb0, hb1, ?_, ?_⟩
  · have e : (1 - p0) ^ m * (1 - β0 - β1) = ((1 - p0) ^ m - p0 ^ m) * (p0 - β1) := by
      have E0' := E0
      simp only [hN0, pow_succ] at E0'
      linear_combination -E0'
    have h2 : 0 ≤ ((1 - p0) ^ m - p0 ^ m) * (p0 - β1) :=
      mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h0.le (by linarith) m)) (by linarith)
    rw [← e] at h2
    exact nonneg_of_mul_nonneg_right h2 (pow_pos hq0 _)
  · rintro p (rfl | rfl)
    · exact E0
    · exact E1

lemma sum_cls (p : ℝ) (m : ℕ) (Φ : ℕ → ℝ) :
    ∑ z : Fin m ⊕ Unit → ZMod 2, bern p z * Φ (cls z)
      = Ew (m + 1) p (fun j => Φ (min j (m + 1 - j))) := by
  have h := sum_bern_wgt (ι := Fin m ⊕ Unit) p (fun j => Φ (min j (m + 1 - j)))
  rwa [show Fintype.card (Fin m ⊕ Unit) = m + 1 by simp] at h

/-- Words `(x, t)`: the source bits followed by the constant `t`. -/
lemma sum_word (p : ℝ) (m : ℕ) (t : ZMod 2) (Φ : ℕ → ℝ) :
    ∑ x : Fin m → ZMod 2, bern p x * Φ (cls (Sum.elim x (fun _ : Unit => t)))
      = Ew m p (fun j => Φ (min (j + wgt (fun _ : Unit => t))
          (m + 1 - (j + wgt (fun _ : Unit => t))))) := by
  have h := sum_bern_wgt (ι := Fin m) p (fun j => Φ (min (j + wgt (fun _ : Unit => t))
    (m + 1 - (j + wgt (fun _ : Unit => t)))))
  rw [Fintype.card_fin] at h
  rw [← h]
  simp only [cls, wgt_elim]

lemma wgt_unit_zero : wgt (fun _ : Unit => (0 : ZMod 2)) = 0 := by decide

lemma wgt_unit_one : wgt (fun _ : Unit => (1 : ZMod 2)) = 1 := by decide

/-- The linear map `x ↦ (x, 0)`. -/
def pad (m : ℕ) : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m ⊕ Unit → ZMod 2) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' x y := by
    funext i
    cases i <;> simp
  map_smul' c x := by
    funext i
    cases i <;> simp

lemma pad_add (m : ℕ) (x : Fin m → ZMod 2) (f : Fin m → ZMod 2) (t : ZMod 2) :
    pad m x + Sum.elim f (fun _ => t) = Sum.elim (x + f) (fun _ => t) := by
  funext i
  cases i with
  | inl j => simp [pad]
  | inr u => simp [pad]

/-- `L(0)`. -/
lemma synSim_zero (p0 p1 : ℝ) : SynSim p0 p1 (Fin 0) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => zero_le_one, by simp,
    fun p _ g => ?_⟩
  have h : ∀ s : Fin 0 → ZMod 2, g s = g 0 := fun s => congrArg g (Subsingleton.elim _ _)
  simp only [univ_unique, sum_singleton, one_mul]
  rw [sum_congr rfl fun z _ => by rw [h (synd z)], ← sum_mul, sum_bern, one_mul,
    bern_eq_pow]
  simp [wgt]

/-- `L(1)` and `L(2)`: there are only two weight classes, so no information about the
residual word is needed. -/
lemma synSim_two_classes {p0 p1 : ℝ} {m : ℕ} (hm : m = 1 ∨ m = 2) (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond m p0 p1) : SynSim p0 p1 (Fin m) := by
  obtain ⟨β0, β1, b0, b1, bμ, hE⟩ := channel_weights (by omega) h0 h01 h1 hC
  refine synSim_of_classes (ω := Fin 3) ![β0, β1, 1 - β0 - β1]
    ![pad m, pad m, 0]
    ![0, Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)), Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))] ?_ ?_ ?_
  · intro o; fin_cases o <;> assumption
  · simp [Fin.sum_univ_three]
  intro p hp Φ
  have E := hE p hp
  have w0 : ∀ x : Fin m → ZMod 2, pad m x + 0 = Sum.elim x (fun _ => 0) := by
    intro x
    have e : (0 : Fin m ⊕ Unit → ZMod 2) = Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (0 : ZMod 2)) := by
      funext i; cases i <;> rfl
    rw [e, pad_add, add_zero]
  have w1 : ∀ x : Fin m → ZMod 2, pad m x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))
      = Sum.elim x (fun _ => 1) := by
    intro x; rw [pad_add, add_zero]
  have w2 : ∀ x : Fin m → ZMod 2, (0 : (Fin m → ZMod 2) →ₗ[ZMod 2] _) x
      + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)) = Sum.elim (0 : Fin m → ZMod 2) (fun _ : Unit => (1 : ZMod 2)) := by
    intro x; rw [LinearMap.zero_apply, zero_add]
  have c2 : cls (Sum.elim (0 : Fin m → ZMod 2) (fun _ : Unit => (1 : ZMod 2))) = 1 := by
    rcases hm with rfl | rfl <;> decide
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, w0, w1, w2]
  rw [sum_cls, sum_word, sum_word, ← sum_mul, sum_bern, c2, wgt_unit_zero, wgt_unit_one]
  rcases hm with rfl | rfl
  · simp [Ew, sum_range_succ, Nat.choose]
    linear_combination (Φ 1 - Φ 0) * E
  · simp [Ew, sum_range_succ, Nat.choose]
    linear_combination (Φ 1 - Φ 0) * E

/-- Splitting the weight of the residual constant word between a copy of source bits and two
constants: all three weights are non-negative. -/
lemma mix_weights {x0 x1 t0 t1 : ℝ} (ht : t1 < t0) (hx : x1 ≤ x0) (hA : x0 * t1 ≤ x1 * t0)
    (hB : (1 - x1) * (1 - t0) ≤ (1 - x0) * (1 - t1)) :
    ∃ lam g1 : ℝ, 0 ≤ lam ∧ 0 ≤ g1 ∧ 0 ≤ 1 - lam - g1 ∧ lam * t0 + g1 = x0 ∧
      lam * t1 + g1 = x1 := by
  have hd : 0 < t0 - t1 := by linarith
  set lam := (x0 - x1) / (t0 - t1) with hlam
  have hl : lam * (t0 - t1) = x0 - x1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨lam, x0 - lam * t0, div_nonneg (by linarith) hd.le, ?_, ?_, by ring,
    by linear_combination -hl⟩
  · refine nonneg_of_mul_nonneg_left (b := t0 - t1) ?_ hd
    have e : (x0 - lam * t0) * (t0 - t1) = x1 * t0 - x0 * t1 := by
      linear_combination (-t0) * hl
    rw [e]; linarith
  · refine nonneg_of_mul_nonneg_left (b := t0 - t1) ?_ hd
    have e : (1 - lam - (x0 - lam * t0)) * (t0 - t1)
        = (1 - x0) * (1 - t1) - (1 - x1) * (1 - t0) := by
      linear_combination (t0 - 1) * hl
    rw [e]; linarith

/-- The class identity for the middle weight class, for `m = 3, 4`. -/
lemma middle_identity {m : ℕ} {p β0 β1 a b x : ℝ} (hq : 1 - p ≠ 0)
    (hE : (1 - p) ^ m * β0 + p ^ m * β1 = (1 - p) ^ (m + 1) + p ^ (m + 1))
    (hx : ((1 - p) ^ m - p ^ m) * x = (1 - p) ^ m * b - p ^ m * a) :
    (1 - p) * a + p * b = β0 * a + β1 * b + (1 - β0 - β1) * x := by
  refine mul_left_cancel₀ (pow_ne_zero m hq) ?_
  simp only [pow_succ] at hE
  linear_combination (-(a - x)) * hE + (β1 - p) * hx

/-- The comparison behind the non-negativity of the constant weights: `1 - x / x_T` is the
product of `1 - f_{m+1}` and a non-increasing function. -/
lemma constant_compare {m : ℕ} {p0 p1 u0 u1 v0 v1 x0 x1 t0 t1 : ℝ}
    (hC : hh m (p1 / (1 - p1)) ≤ hh m (p0 / (1 - p0))) (h1 : 0 ≤ hh m (p1 / (1 - p1)))
    (hu : u1 ≤ u0) (hu1 : 0 ≤ u1) (e0 : 1 - x0 / t0 = hh m (p0 / (1 - p0)) * u0)
    (e1 : 1 - x1 / t1 = hh m (p1 / (1 - p1)) * u1) (h0 : v0 = t0) (h0' : v1 = t1)
    (ht0 : 0 < t0) (ht1 : 0 < t1) : x0 * v1 ≤ x1 * v0 := by
  subst h0 h0'
  have h : 1 - x1 / v1 ≤ 1 - x0 / v0 := by
    rw [e0, e1]; exact mul_le_mul hC hu hu1 (h1.trans hC)
  have h2 : x0 / v0 ≤ x1 / v1 := by linarith
  rwa [div_le_div_iff₀ ht0 ht1] at h2

lemma hh_nonneg (m : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ hh m r :=
  div_nonneg (mul_nonneg h0 (sub_nonneg.2 (pow_le_one₀ h0 h1))) (by linarith)

/-- Constant probability of the residual word for `m = 3`. -/
noncomputable def x3 (p : ℝ) : ℝ :=
  (1 - 4 * (p * (1 - p)) + 6 * (p * (1 - p)) ^ 2) / (1 - p * (1 - p))

/-- Constant probability of the residual word for `m = 4`. -/
noncomputable def x4 (p : ℝ) : ℝ :=
  (1 - 6 * (p * (1 - p)) + 10 * (p * (1 - p)) ^ 2) / (1 - 2 * (p * (1 - p)))

lemma product_facts {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2) :
    0 < p0 * (1 - p0) ∧ p0 * (1 - p0) ≤ p1 * (1 - p1) ∧ p1 * (1 - p1) ≤ 1 / 4 := by
  refine ⟨mul_pos h0 (by linarith), ?_, ?_⟩
  · have : 0 ≤ (p1 - p0) * (1 - p0 - p1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · nlinarith [sq_nonneg (p1 - 1 / 2)]

lemma x3_weights {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hC : Cond 3 p0 p1) :
    ∃ lam g1 : ℝ, 0 ≤ lam ∧ 0 ≤ g1 ∧ 0 ≤ 1 - lam - g1 ∧ lam * (1 - p0) + g1 = x3 p0 ∧
      lam * (1 - p1) + g1 = x3 p1 := by
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  have h0' : 0 < p1 := by linarith
  have hhC := (cond_iff_hh 3 (by linarith) h0.le (by linarith) h0'.le).1 hC
  obtain ⟨ha, hab, hb⟩ := ratio_facts h0 h01.le h1
  obtain ⟨c0, c01, c1⟩ := product_facts h0 h01 h1
  have d0 : 0 < 1 - p0 * (1 - p0) := by linarith
  have d1 : 0 < 1 - p1 * (1 - p1) := by linarith
  have eid : ∀ p : ℝ, 0 < 1 - p → 0 < 1 - p * (1 - p) → 1 - x3 p / (1 - p)
      = hh 3 (p / (1 - p))
        * ((2 + (p / (1 - p)) ^ 2) / (1 + p / (1 - p) + (p / (1 - p)) ^ 2) ^ 2) := by
    intro p hq hd
    have e1 : 1 + p / (1 - p) = 1 / (1 - p) := by field_simp; ring
    have e2 : 1 + p / (1 - p) + (p / (1 - p)) ^ 2 = (1 - p * (1 - p)) / (1 - p) ^ 2 := by
      field_simp; ring
    unfold x3 hh
    rw [e2, e1]
    have := hd.ne'
    have := hq.ne'
    field_simp
    ring
  refine mix_weights (by linarith) ?_ ?_ ?_
  · unfold x3
    rw [div_le_div_iff₀ d1 d0]
    set a := p0 * (1 - p0)
    set b := p1 * (1 - p1)
    have : 0 ≤ (b - a) * (3 - 6 * a - 6 * b + 6 * (a * b)) := by
      refine mul_nonneg (by linarith) ?_
      have : 0 ≤ a * b := mul_nonneg c0.le (c0.le.trans c01)
      linarith
    nlinarith
  · refine constant_compare hhC (hh_nonneg 3 (ha.le.trans hab) hb) ?_ (by positivity)
      (eid p0 hq0 d0) (eid p1 hq1 d1) rfl rfl hq0 hq1
    set a := p0 / (1 - p0)
    set b := p1 / (1 - p1)
    have hb0 : 0 ≤ b := ha.le.trans hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (2 + a ^ 2) * (1 + b + b ^ 2) ^ 2 - (2 + b ^ 2) * (1 + a + a ^ 2) ^ 2
        = (b - a) * (a ^ 3 * b ^ 2 + 2 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2
          + 2 * a ^ 2 * b + 4 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b + 5 * a + 2 * b ^ 3
          + 4 * b ^ 2 + 5 * b + 4) := by ring
    have : 0 ≤ (2 + a ^ 2) * (1 + b + b ^ 2) ^ 2 - (2 + b ^ 2) * (1 + a + a ^ 2) ^ 2 := by
      rw [key]
      have := ha.le
      exact mul_nonneg (by linarith) (by positivity)
    linarith
  · have e : ∀ p : ℝ, 0 < 1 - p * (1 - p) → 1 - x3 p
        = p * (3 * (1 - p) * (1 - 2 * (p * (1 - p))) / (1 - p * (1 - p))) := by
      intro p hd
      unfold x3
      have := hd.ne'
      field_simp
      ring
    rw [e p0 d0, e p1 d1, sub_sub_cancel, sub_sub_cancel]
    have key : 3 * (1 - p1) * (1 - 2 * (p1 * (1 - p1))) / (1 - p1 * (1 - p1))
        ≤ 3 * (1 - p0) * (1 - 2 * (p0 * (1 - p0))) / (1 - p0 * (1 - p0)) := by
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul (by linarith) ?_ (div_nonneg (by linarith) d1.le) (by linarith)
      rw [div_le_div_iff₀ d1 d0]
      nlinarith
    have := mul_le_mul_of_nonneg_left key (mul_nonneg h0.le h0'.le)
    linarith

lemma x4_weights {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hC : Cond 4 p0 p1) :
    ∃ lam g1 : ℝ, 0 ≤ lam ∧ 0 ≤ g1 ∧ 0 ≤ 1 - lam - g1 ∧
      lam * (1 - 3 * (p0 * (1 - p0))) + g1 = x4 p0 ∧
      lam * (1 - 3 * (p1 * (1 - p1))) + g1 = x4 p1 := by
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  have h0' : 0 < p1 := by linarith
  have hhC := (cond_iff_hh 4 (by linarith) h0.le (by linarith) h0'.le).1 hC
  obtain ⟨ha, hab, hb⟩ := ratio_facts h0 h01.le h1
  obtain ⟨c0, c01, c1⟩ := product_facts h0 h01 h1
  have c01' : p0 * (1 - p0) < p1 * (1 - p1) := by
    have : 0 < (p1 - p0) * (1 - p0 - p1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have d0 : 0 < 1 - 2 * (p0 * (1 - p0)) := by linarith
  have d1 : 0 < 1 - 2 * (p1 * (1 - p1)) := by linarith
  have t0 : 0 < 1 - 3 * (p0 * (1 - p0)) := by linarith
  have t1 : 0 < 1 - 3 * (p1 * (1 - p1)) := by linarith
  have eid : ∀ p : ℝ, 0 < 1 - p → 0 < 1 - 2 * (p * (1 - p)) → 0 < 1 - 3 * (p * (1 - p)) →
      1 - x4 p / (1 - 3 * (p * (1 - p)))
      = hh 4 (p / (1 - p)) * ((1 - p / (1 - p)) /
          ((1 + (p / (1 - p)) ^ 2) ^ 2 * (1 - p / (1 - p) + (p / (1 - p)) ^ 2))) := by
    intro p hq hd ht
    have e1 : 1 + p / (1 - p) = 1 / (1 - p) := by field_simp; ring
    have e2 : 1 + (p / (1 - p)) ^ 2 = (1 - 2 * (p * (1 - p))) / (1 - p) ^ 2 := by
      field_simp; ring
    have e3 : 1 - p / (1 - p) + (p / (1 - p)) ^ 2 = (1 - 3 * (p * (1 - p))) / (1 - p) ^ 2 := by
      field_simp; ring
    have e4 : 1 - p / (1 - p) = (1 - 2 * p) / (1 - p) := by field_simp; ring
    unfold x4 hh
    rw [e3, e2, e1, e4]
    have := hd.ne'
    have := hq.ne'
    have := ht.ne'
    generalize hD : 1 - 2 * (p * (1 - p)) = D at *
    generalize hT : 1 - 3 * (p * (1 - p)) = T at *
    rw [div_pow p]
    field_simp
    subst hD hT
    ring
  refine mix_weights (by linarith) ?_ ?_ ?_
  · unfold x4
    rw [div_le_div_iff₀ d1 d0]
    set a := p0 * (1 - p0)
    set b := p1 * (1 - p1)
    have : 0 ≤ (b - a) * (4 - 10 * a - 10 * b + 20 * (a * b)) := by
      refine mul_nonneg (by linarith) ?_
      have : 0 ≤ (1 / 4 - a) * (1 / 4 - b) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  · have hb0 : 0 ≤ p1 / (1 - p1) := ha.le.trans hab
    have den : ∀ r : ℝ, 0 < (1 + r ^ 2) ^ 2 * (1 - r + r ^ 2) := by
      intro r
      have : 0 < 1 - r + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      positivity
    refine constant_compare hhC (hh_nonneg 4 hb0 hb) ?_ (div_nonneg (by linarith) (den _).le)
      (eid p0 hq0 d0 t0) (eid p1 hq1 d1 t1) rfl rfl t0 t1
    set a := p0 / (1 - p0)
    set b := p1 / (1 - p1)
    -- `(1 - r) / (1 - r + r ^ 2)` and `1 / (1 + r ^ 2) ^ 2` both decrease
    have split : ∀ r : ℝ, (1 - r) / ((1 + r ^ 2) ^ 2 * (1 - r + r ^ 2))
        = (1 - r) / (1 - r + r ^ 2) * (1 / (1 + r ^ 2) ^ 2) := by
      intro r; rw [div_mul_div_comm, mul_one, mul_comm ((1 + r ^ 2) ^ 2)]
    have pos : ∀ r : ℝ, 0 < 1 - r + r ^ 2 := fun r => by nlinarith [sq_nonneg (r - 1 / 2)]
    rw [split, split]
    refine mul_le_mul ?_ ?_ (by positivity) (div_nonneg (by linarith) (pos _).le)
    · rw [div_le_div_iff₀ (pos _) (pos _)]
      have : 0 ≤ (b - a) * (a + b - a * b) := by
        refine mul_nonneg (by linarith) ?_
        have : a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb ha.le
        linarith
      nlinarith
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have e : ∀ p : ℝ, 0 < 1 - 2 * (p * (1 - p)) → 1 - x4 p
        = (p * (1 - p)) * (2 * (2 - 5 * (p * (1 - p))) / (1 - 2 * (p * (1 - p)))) := by
      intro p hd
      unfold x4
      rw [mul_div_assoc', eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [e p0 d0, e p1 d1, sub_sub_cancel, sub_sub_cancel]
    set a := p0 * (1 - p0)
    set b := p1 * (1 - p1)
    have key : 2 * (2 - 5 * b) / (1 - 2 * b) ≤ 2 * (2 - 5 * a) / (1 - 2 * a) := by
      rw [div_le_div_iff₀ d1 d0]
      nlinarith
    have := mul_le_mul_of_nonneg_left key (mul_nonneg c0.le (c0.le.trans c01))
    nlinarith

/-- A word with a prescribed first part and last bit, independent of the source bits. -/
lemma sum_fixed (p : ℝ) (m : ℕ) (f : Fin m → ZMod 2) (Φ : ℕ → ℝ) :
    ∑ x : Fin m → ZMod 2, bern p x *
        Φ (cls ((0 : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m ⊕ Unit → ZMod 2)) x
          + Sum.elim f (fun _ => 1)))
      = Φ (cls (Sum.elim f (fun _ : Unit => (1 : ZMod 2)))) := by
  simp only [LinearMap.zero_apply, zero_add]
  rw [← sum_mul, sum_bern, one_mul]

lemma synSim_three {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hC : Cond 3 p0 p1) : SynSim p0 p1 (Fin 3) := by
  obtain ⟨β0, β1, b0, b1, bμ, hE⟩ := channel_weights (by omega) h0 h01 h1 hC
  obtain ⟨lam, g1, l0, g0, g2, G0, G1⟩ := x3_weights h0 h01 h1 hC
  -- the copy type `(0, x_0, 0, 1)`
  let copy : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 ⊕ Unit → ZMod 2) :=
    LinearMap.pi (Sum.elim (Pi.single 1 (LinearMap.proj 0)) (fun _ => 0))
  have hcopy : ∀ x : Fin 3 → ZMod 2, copy x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))
      = Sum.elim (Pi.single 1 (x 0)) (fun _ => 1) := by
    intro x
    funext i
    cases i with
    | inl j => fin_cases j <;> simp [copy]
    | inr u => simp [copy]
  set μ := 1 - β0 - β1 with hμ
  refine synSim_of_classes (ω := Fin 5)
    ![β0, β1, μ * lam, μ * g1, μ * (1 - lam - g1)]
    ![pad 3, pad 3, copy, 0, 0]
    ![0, Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)), Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)), Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)),
      Sum.elim (Pi.single 1 1 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))] ?_ ?_ ?_
  · intro o
    fin_cases o
    exacts [b0, b1, mul_nonneg bμ l0, mul_nonneg bμ g0, mul_nonneg bμ g2]
  · simp [Fin.sum_univ_five, hμ]; ring
  intro p hp Φ
  have E := hE p hp
  have hp0 : 0 < 1 - p := by rcases hp with rfl | rfl <;> linarith
  have hG : lam * (1 - p) + g1 = x3 p := by
    rcases hp with rfl | rfl
    · exact G0
    · exact G1
  have hd : 1 - p * (1 - p) ≠ 0 := by
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    intro h; linarith
  have F1 := middle_identity (m := 3) (a := 3 * p * (1 - p) ^ 2 + p ^ 3)
    (b := (1 - p) ^ 3 + 3 * p ^ 2 * (1 - p)) (x := x3 p) hp0.ne' E (by
      unfold x3
      rw [mul_div_assoc', div_eq_iff hd]
      ring)
  rw [← hμ] at F1
  have w0 : ∀ x : Fin 3 → ZMod 2, pad 3 x + 0 = Sum.elim x (fun _ => 0) := by
    intro x
    have e : (0 : Fin 3 ⊕ Unit → ZMod 2) = Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (0 : ZMod 2)) := by
      funext i; cases i <;> rfl
    rw [e, pad_add, add_zero]
  have w1 : ∀ x : Fin 3 → ZMod 2, pad 3 x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))
      = Sum.elim x (fun _ => 1) := by
    intro x; rw [pad_add, add_zero]
  have hc : ∑ x : Fin 3 → ZMod 2, bern p x * Φ (cls (copy x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))))
      = (1 - p) * Φ 1 + p * Φ 2 := by
    simp_rw [hcopy]
    rw [sum_bern_apply p (0 : Fin 3) (fun t => Φ (cls (Sum.elim (Pi.single 1 t) (fun _ => 1))))]
    have c1 : cls (Sum.elim (Pi.single (1 : Fin 3) (0 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2)))
        = 1 := by decide
    have c2 : cls (Sum.elim (Pi.single (1 : Fin 3) (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2)))
        = 2 := by decide
    rw [c1, c2]
  have c3 : cls (Sum.elim (0 : Fin 3 → ZMod 2) (fun _ : Unit => (1 : ZMod 2))) = 1 := by decide
  have c4 : cls (Sum.elim (Pi.single (1 : Fin 3) (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2)))
      = 2 := by decide
  simp only [Fin.sum_univ_five, Matrix.cons_val]
  rw [sum_fixed, sum_fixed, hc]
  simp only [w0, w1]
  rw [sum_cls, sum_word, sum_word, c3, c4, wgt_unit_zero, wgt_unit_one]
  simp [Ew, sum_range_succ, Nat.choose]
  have F2 : 6 * p ^ 2 * (1 - p) ^ 2
      = β0 * (3 * p ^ 2 * (1 - p)) + β1 * (3 * p * (1 - p) ^ 2) + μ * (1 - x3 p) := by
    rw [hμ] at F1 ⊢
    linear_combination E - F1
  linear_combination (Φ 0) * (-1 : ℝ) * E + (Φ 1) * F1 + (Φ 2) * F2 - μ * (Φ 1 - Φ 2) * hG

lemma synSim_four {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hC : Cond 4 p0 p1) : SynSim p0 p1 (Fin 4) := by
  obtain ⟨β0, β1, b0, b1, bμ, hE⟩ := channel_weights (by omega) h0 h01 h1 hC
  obtain ⟨lam, g1, l0, g0, g2, G0, G1⟩ := x4_weights h0 h01 h1 hC
  -- the copy type `(0, x_0, x_1, x_2, 1)`
  let copy : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 ⊕ Unit → ZMod 2) :=
    LinearMap.pi (Sum.elim (Fin.cons 0 (fun j : Fin 3 => LinearMap.proj j.castSucc))
      (fun _ => 0))
  have hcopy : ∀ x : Fin 4 → ZMod 2, copy x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))
      = Sum.elim (Fin.cons 0 (x ∘ Fin.castSucc)) (fun _ => 1) := by
    intro x
    funext i
    cases i with
    | inl j => refine Fin.cases ?_ (fun j => ?_) j <;> simp [copy]
    | inr u => simp [copy]
  set μ := 1 - β0 - β1 with hμ
  refine synSim_of_classes (ω := Fin 5)
    ![β0, β1, μ * lam, μ * g1, μ * (1 - lam - g1)]
    ![pad 4, pad 4, copy, 0, 0]
    ![0, Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)), Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)), Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2)),
      Sum.elim (Pi.single 1 1 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))] ?_ ?_ ?_
  · intro o
    fin_cases o
    exacts [b0, b1, mul_nonneg bμ l0, mul_nonneg bμ g0, mul_nonneg bμ g2]
  · simp [Fin.sum_univ_five, hμ]; ring
  intro p hp Φ
  have E := hE p hp
  have hp0 : 0 < 1 - p := by rcases hp with rfl | rfl <;> linarith
  have hG : lam * (1 - 3 * (p * (1 - p))) + g1 = x4 p := by
    rcases hp with rfl | rfl
    · exact G0
    · exact G1
  have hd : 1 - 2 * (p * (1 - p)) ≠ 0 := by
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    intro h; linarith
  have F1 := middle_identity (m := 4) (a := 4 * p * (1 - p) ^ 3 + p ^ 4)
    (b := (1 - p) ^ 4 + 4 * p ^ 3 * (1 - p)) (x := x4 p) hp0.ne' E (by
      unfold x4
      rw [mul_div_assoc', div_eq_iff hd]
      ring)
  rw [← hμ] at F1
  have w0 : ∀ x : Fin 4 → ZMod 2, pad 4 x + 0 = Sum.elim x (fun _ => 0) := by
    intro x
    have e : (0 : Fin 4 ⊕ Unit → ZMod 2) = Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (0 : ZMod 2)) := by
      funext i; cases i <;> rfl
    rw [e, pad_add, add_zero]
  have w1 : ∀ x : Fin 4 → ZMod 2, pad 4 x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))
      = Sum.elim x (fun _ => 1) := by
    intro x; rw [pad_add, add_zero]
  have hc : ∑ x : Fin 4 → ZMod 2, bern p x * Φ (cls (copy x + Sum.elim (0 : Fin _ → ZMod 2) (fun _ => (1 : ZMod 2))))
      = (1 - 3 * (p * (1 - p))) * Φ 1 + 3 * (p * (1 - p)) * Φ 2 := by
    simp_rw [hcopy]
    rw [sum_marginal p (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
      (fun y => Φ (cls (Sum.elim (Fin.cons 0 y) (fun _ => 1))))]
    have hw : ∀ y : Fin 3 → ZMod 2,
        cls (Sum.elim (Fin.cons 0 y : Fin 4 → ZMod 2) (fun _ : Unit => (1 : ZMod 2)))
          = min (wgt y + 1) (5 - (wgt y + 1)) := by
      intro y
      have : wgt (Fin.cons 0 y : Fin 4 → ZMod 2) = wgt y := by
        unfold wgt
        rw [card_filter, card_filter, Fin.sum_univ_succ]
        simp
      unfold cls
      rw [wgt_elim, this, wgt_unit_one]
    simp_rw [hw]
    rw [sum_bern_wgt p (fun j => Φ (min (j + 1) (5 - (j + 1))))]
    simp [Ew, sum_range_succ, Nat.choose]
    ring
  have c3 : cls (Sum.elim (0 : Fin 4 → ZMod 2) (fun _ : Unit => (1 : ZMod 2))) = 1 := by decide
  have c4 : cls (Sum.elim (Pi.single (1 : Fin 4) (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2)))
      = 2 := by decide
  simp only [Fin.sum_univ_five, Matrix.cons_val]
  rw [sum_fixed, sum_fixed, hc]
  simp only [w0, w1]
  rw [sum_cls, sum_word, sum_word, c3, c4, wgt_unit_zero, wgt_unit_one]
  simp [Ew, sum_range_succ, Nat.choose]
  have F2 : 10 * p ^ 2 * (1 - p) ^ 3 + 10 * p ^ 3 * (1 - p) ^ 2
      = β0 * (6 * p ^ 2 * (1 - p) ^ 2 + 4 * p ^ 3 * (1 - p))
        + β1 * (4 * p * (1 - p) ^ 3 + 6 * p ^ 2 * (1 - p) ^ 2) + μ * (1 - x4 p) := by
    rw [hμ] at F1 ⊢
    linear_combination E - F1
  linear_combination (Φ 0) * (-1 : ℝ) * E + (Φ 1) * F1 + (Φ 2) * F2 - μ * (Φ 1 - Φ 2) * hG

/-- **`L(m)` for `m ≤ 4`.** -/
theorem synSim_le_four {p0 p1 : ℝ} {m : ℕ} (hm : m ≤ 4) (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) (hC : Cond m p0 p1) : SynSim p0 p1 (Fin m) := by
  match m, hm, hC with
  | 0, _, _ => exact synSim_zero p0 p1
  | 1, _, hC => exact synSim_two_classes (Or.inl rfl) h0 h01 h1 hC
  | 2, _, hC => exact synSim_two_classes (Or.inr rfl) h0 h01 h1 hC
  | 3, _, hC => exact synSim_three h0 h01 h1 hC
  | 4, _, hC => exact synSim_four h0 h01 h1 hC

/-! ## The main theorems -/

/-- **Conditional result for all `k`.** If `L(m)` holds under `C(m)` for every `m ≤ k`, then
truncation is optimal exactly under `C(k)`, for every `n > k`. -/
theorem truncationOptimal_iff_of_lemma {k n : ℕ} (hkn : k < n) {p0 p1 : ℝ} (h0 : 0 < p0)
    (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hL : ∀ m ≤ k, Cond m p0 p1 → SynSim p0 p1 (Fin m)) :
    TruncationOptimal k n p0 p1 ↔ Cond k p0 p1 :=
  ⟨cond_of_truncationOptimal hkn h0.le h01.le h1, fun hC =>
    truncationOptimal_of_synSim hkn.le fun m hm => hL m hm (cond_mono hm h0 h01.le h1 hC)⟩

/-- **Result 0 for `k ≤ 4` and every `n > k`.** -/
theorem truncationOptimal_iff_of_le_four {k n : ℕ} (hk : k ≤ 4) (hkn : k < n) {p0 p1 : ℝ}
    (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2) :
    TruncationOptimal k n p0 p1 ↔ Cond k p0 p1 :=
  truncationOptimal_iff_of_lemma hkn h0 h01 h1 fun _ hm hC =>
    synSim_le_four (hm.trans hk) h0 h01 h1 hC


/-! ## Non-existence: no other sketch can be optimal -/

section Uniqueness

variable {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))

lemma card_bits (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp

/-- The words supported on the coordinate set `S`. -/
def suppWords (S : Finset (Fin n)) : Finset (Fin n → ZMod 2) :=
  univ.filter fun z => ∀ i ∉ S, z i = 0

/-- The image of the words supported on `S`: the span of the columns of `G` indexed by `S`. -/
def img (S : Finset (Fin n)) : Finset (Fin k → ZMod 2) := (suppWords S).image G.mulVec

/-- The law of the sketch when the bits in `S` are uniform and all others are zero. -/
noncomputable def unifLaw (S : Finset (Fin n)) (v : Fin k → ZMod 2) : ℝ :=
  (1 / 2) ^ S.card * (((suppWords S).filter fun z => G.mulVec z = v).card : ℝ)

lemma mem_suppWords {S : Finset (Fin n)} {z : Fin n → ZMod 2} :
    z ∈ suppWords S ↔ ∀ i ∉ S, z i = 0 := by simp [suppWords]

lemma card_suppWords (S : Finset (Fin n)) : (suppWords S).card = 2 ^ S.card := by
  have h : suppWords S = Fintype.piFinset (fun i => if i ∈ S then univ else {0}) := by
    ext z
    rw [mem_suppWords, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  have : ∀ i : Fin n, (if i ∈ S then (univ : Finset (ZMod 2)) else {0}).card
      = if i ∈ S then 2 else 1 := by
    intro i; split <;> simp
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma img_mono {R S : Finset (Fin n)} (h : R ⊆ S) : img G R ⊆ img G S := by
  refine image_subset_image fun z hz => ?_
  rw [mem_suppWords] at hz ⊢
  exact fun i hi => hz i fun hR => hi (h hR)

lemma zero_mem_suppWords (S : Finset (Fin n)) : (0 : Fin n → ZMod 2) ∈ suppWords S := by
  simp [mem_suppWords]

lemma add_mem_suppWords {S : Finset (Fin n)} {x y : Fin n → ZMod 2} (hx : x ∈ suppWords S)
    (hy : y ∈ suppWords S) : x + y ∈ suppWords S := by
  rw [mem_suppWords] at hx hy ⊢
  intro i hi
  simp [hx i hi, hy i hi]

/-- The law under uniform bits on `S` is the uniform law on the image. -/
lemma unifLaw_eq (S : Finset (Fin n)) (v : Fin k → ZMod 2) :
    unifLaw G S v = if v ∈ img G S then ((img G S).card : ℝ)⁻¹ else 0 := by
  split_ifs with hv
  swap
  · have : (suppWords S).filter (fun z => G.mulVec z = v) = ∅ := by
      rw [filter_eq_empty_iff]
      intro z hz h
      exact hv (mem_image.2 ⟨z, hz, h⟩)
    simp [unifLaw, this]
  have fib : ∀ w ∈ img G S, ((suppWords S).filter fun z => G.mulVec z = w).card
      = ((suppWords S).filter fun z => G.mulVec z = v).card := by
    intro w hw
    obtain ⟨zw, hzw, rfl⟩ := mem_image.1 hw
    obtain ⟨zv, hzv, rfl⟩ := mem_image.1 hv
    have hself : ∀ x y : Fin n → ZMod 2, x + y + y = x := by
      intro x y; funext i
      simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have maps : ∀ a b : Fin n → ZMod 2, a ∈ suppWords S → b ∈ suppWords S →
        ∀ z ∈ (suppWords S).filter (fun z => G.mulVec z = G.mulVec a),
          z + (a + b) ∈ (suppWords S).filter (fun z => G.mulVec z = G.mulVec b) := by
      intro a b ha hb z hz
      rw [mem_filter] at hz ⊢
      refine ⟨add_mem_suppWords hz.1 (add_mem_suppWords ha hb), ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hz.2, ← add_assoc]
      funext i
      simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]
    refine card_bij' (fun z _ => z + (zw + zv)) (fun z _ => z + (zw + zv))
      (maps zw zv hzw hzv) (fun z hz => ?_) (fun z _ => hself _ _) (fun z _ => hself _ _)
    rw [add_comm zw]
    exact maps zv zw hzv hzw z hz
  have htot : 2 ^ S.card
      = (img G S).card * ((suppWords S).filter fun z => G.mulVec z = v).card := by
    rw [← card_suppWords S, card_eq_sum_card_image G.mulVec (suppWords S), ← img,
      sum_congr rfl fib, sum_const, smul_eq_mul]
  have hne : ((img G S).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem hv)
  refine eq_inv_of_mul_eq_one_left ?_
  have htot' : (2 : ℝ) ^ S.card
      = (img G S).card * ((suppWords S).filter fun z => G.mulVec z = v).card := by
    exact_mod_cast htot
  rw [unifLaw, mul_assoc, mul_comm _ ((img G S).card : ℝ), ← htot', ← mul_pow]
  norm_num

/-- Every coordinate set `S` contains a basis of the column span which extends a given
independent set `T`. -/
lemma exists_basis (T S : Finset (Fin n)) (hTS : T ⊆ S)
    (hT : Set.InjOn G.mulVec (suppWords T)) :
    ∃ B, T ⊆ B ∧ B ⊆ S ∧ img G B = img G S ∧ Set.InjOn G.mulVec (suppWords B) := by
  classical
  obtain ⟨B, hB, hmin⟩ := exists_min_image
    (S.powerset.filter fun B => T ⊆ B ∧ img G B = img G S) card
    ⟨S, by simp [hTS]⟩
  rw [mem_filter, mem_powerset] at hB
  obtain ⟨hBS, hTB, himg⟩ := hB
  have ker : ∀ z ∈ suppWords B, G.mulVec z = 0 → z = 0 := by
    intro z hz hz0
    by_contra hne
    have : ∃ i ∉ T, z i ≠ 0 := by
      by_contra h
      push Not at h
      refine hne (hT (mem_suppWords.2 h) (zero_mem_suppWords T) ?_)
      rw [hz0, Matrix.mulVec_zero]
    obtain ⟨i, hiT, hzi⟩ := this
    have hiB : i ∈ B := by
      by_contra h
      exact hzi (mem_suppWords.1 hz i h)
    have hz1 : z i = 1 := (zmod2_cases (z i)).resolve_left hzi
    have himg' : img G (B.erase i) = img G S := by
      refine himg ▸ Subset.antisymm (img_mono G (erase_subset _ _)) fun w hw => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      rcases zmod2_cases (y i) with hy0 | hy1
      · refine mem_image.2 ⟨y, mem_suppWords.2 fun j hj => ?_, rfl⟩
        by_cases hji : j = i
        · rw [hji]; exact hy0
        · exact mem_suppWords.1 hy j fun h => hj (mem_erase.2 ⟨hji, h⟩)
      · refine mem_image.2 ⟨y + z, mem_suppWords.2 fun j hj => ?_, ?_⟩
        · by_cases hji : j = i
          · rw [hji, Pi.add_apply, hy1, hz1]; rfl
          · have hjB : j ∉ B := fun h => hj (mem_erase.2 ⟨hji, h⟩)
            rw [Pi.add_apply, mem_suppWords.1 hy j hjB, mem_suppWords.1 hz j hjB, add_zero]
        · rw [Matrix.mulVec_add, hz0, add_zero]
    have := hmin (B.erase i) (by
      rw [mem_filter, mem_powerset]
      refine ⟨(erase_subset _ _).trans hBS, fun j hj => ?_, himg'⟩
      exact mem_erase.2 ⟨fun h => hiT (h ▸ hj), hTB hj⟩)
    exact (card_erase_lt_of_mem hiB).not_ge this
  refine ⟨B, hTB, hBS, himg, fun x hx y hy hxy => ?_⟩
  have h0 := ker (x + y) (add_mem_suppWords hx hy) (by
    rw [Matrix.mulVec_add, hxy]
    funext i
    simp [CharTwo.add_self_eq_zero])
  funext i
  have := congrFun h0 i
  rw [Pi.add_apply, Pi.zero_apply] at this
  exact (CharTwo.add_eq_zero.1 this)

lemma card_img_of_injOn {B : Finset (Fin n)} (h : Set.InjOn G.mulVec (suppWords B)) :
    (img G B).card = 2 ^ B.card := by
  rw [img, card_image_of_injOn h, card_suppWords]

/-- A basis of the column span has at most `k` elements. -/
lemma card_basis_le {B : Finset (Fin n)} (h : Set.InjOn G.mulVec (suppWords B)) : B.card ≤ k := by
  have h1 := card_le_univ (img G B)
  rw [card_img_of_injOn G h, card_bits] at h1
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 h1

/-- Weight of the coordinate set `S` when every coordinate is chosen with probability `t`. -/
def rho (t : ℝ) (S : Finset (Fin n)) : ℝ := t ^ S.card * (1 - t) ^ (n - S.card)

/-- A Bernoulli(`p`) bit is uniform with probability `2 p` and zero otherwise. -/
lemma bern_eq_sum_subsets (p : ℝ) (z : Fin n → ZMod 2) :
    bern p z = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      rho (2 * p) S * ((1 / 2) ^ S.card * if z ∈ suppWords S then 1 else 0) := by
  have h : ∀ i, wt p (z i)
      = 2 * p * (1 / 2) + (1 - 2 * p) * (if z i = 0 then 1 else 0) := by
    intro i
    unfold wt
    split <;> ring
  unfold bern
  simp_rw [h]
  rw [prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const, prod_mul_distrib, prod_const, prod_boole, card_univ_sdiff, Fintype.card_fin,
    mul_pow]
  have e : (∀ i ∈ univ \ S, z i = 0) ↔ z ∈ suppWords S := by
    rw [mem_suppWords]
    exact forall_congr' fun i => by simp
  simp only [e]
  unfold rho
  ring

lemma sketchLaw_eq_mix (p : ℝ) (v : Fin k → ZMod 2) :
    sketchLaw p G v = ∑ S ∈ (univ : Finset (Fin n)).powerset, rho (2 * p) S * unifLaw G S v := by
  rw [sketchLaw_eq_sum]
  simp_rw [bern_eq_sum_subsets p, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have : ∀ z : Fin n → ZMod 2,
      rho (2 * p) S * ((1 / 2) ^ S.card * (if z ∈ suppWords S then 1 else 0))
        * (if G.mulVec z = v then 1 else 0)
      = rho (2 * p) S * (1 / 2) ^ S.card
        * (if z ∈ suppWords S then (if G.mulVec z = v then 1 else 0) else 0) := by
    intro z
    by_cases hz : z ∈ suppWords S <;> simp [hz]
  simp_rw [this]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_boole, unifLaw, mul_assoc]

/-- The sets between `B` and `S`, parametrised by the part outside `B`. -/
lemma sum_between {B S : Finset (Fin n)} (h : B ⊆ S) (f : Finset (Fin n) → ℝ) :
    ∑ R ∈ S.powerset.filter (fun R => B ⊆ R), f R = ∑ T ∈ (S \ B).powerset, f (B ∪ T) := by
  refine sum_bij' (fun R _ => R \ B) (fun T _ => B ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_filter, mem_powerset] at hR
    exact mem_powerset.2 (sdiff_subset_sdiff hR.1 (Subset.refl _))
  · intro T hT
    rw [mem_powerset] at hT
    rw [mem_filter, mem_powerset]
    exact ⟨union_subset h (hT.trans sdiff_subset), subset_union_left⟩
  · intro R hR
    rw [mem_filter] at hR
    exact union_sdiff_of_subset hR.2
  · intro T hT
    rw [mem_powerset] at hT
    exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hT)
  · intro R hR
    rw [mem_filter] at hR
    simp only [union_sdiff_of_subset hR.2]

/-- Weight of `R` inside `S` when the coordinates of `S` are kept with probability `l`. -/
def keep (l : ℝ) (S R : Finset (Fin n)) : ℝ := l ^ R.card * (1 - l) ^ (S.card - R.card)

lemma sum_keep_between (l : ℝ) {B S : Finset (Fin n)} (h : B ⊆ S) :
    ∑ R ∈ S.powerset.filter (fun R => B ⊆ R), keep l S R = l ^ B.card := by
  rw [sum_between h]
  have e : ∀ T ∈ (S \ B).powerset, keep l S (B ∪ T)
      = l ^ B.card * (l ^ T.card * (1 - l) ^ ((S \ B).card - T.card)) := by
    intro T hT
    rw [mem_powerset] at hT
    have h1 : (B ∪ T).card = B.card + T.card :=
      card_union_of_disjoint (disjoint_sdiff.mono_right hT)
    have h2 : (S \ B).card = S.card - B.card := card_sdiff_of_subset h
    unfold keep
    rw [h1, h2, pow_add, mul_assoc, Nat.sub_add_eq]
  rw [sum_congr rfl e, ← mul_sum, sum_pow_mul_eq_add_pow]
  simp

/-- Coupling of two product measures on coordinate sets. -/
lemma sum_rho_coupling (t1 l : ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ R ∈ (univ : Finset (Fin n)).powerset, rho (t1 * l) R * f R
      = ∑ S ∈ (univ : Finset (Fin n)).powerset, rho t1 S *
          ∑ R ∈ S.powerset, keep l S R * f R := by
  have swap : ∑ S ∈ (univ : Finset (Fin n)).powerset, rho t1 S *
        ∑ R ∈ S.powerset, keep l S R * f R
      = ∑ R ∈ (univ : Finset (Fin n)).powerset,
          ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => R ⊆ S),
            rho t1 S * (keep l S R * f R) := by
    simp_rw [mul_sum]
    refine sum_comm' fun S R => ?_
    simp [mem_powerset]
  rw [swap]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_between (subset_univ R)]
  have e : ∀ T ∈ ((univ : Finset (Fin n)) \ R).powerset,
      rho t1 (R ∪ T) * (keep l (R ∪ T) R * f R)
      = ((t1 * l) ^ R.card * f R)
        * ((t1 * (1 - l)) ^ T.card * (1 - t1) ^ (((univ : Finset (Fin n)) \ R).card - T.card)) := by
    intro T hT
    rw [mem_powerset] at hT
    have h1 : (R ∪ T).card = R.card + T.card :=
      card_union_of_disjoint (disjoint_sdiff.mono_right hT)
    have h2 : ((univ : Finset (Fin n)) \ R).card = n - R.card := by
      rw [card_univ_sdiff, Fintype.card_fin]
    unfold rho keep
    rw [h1, h2, Nat.add_sub_cancel_left, Nat.sub_add_eq, mul_pow, mul_pow, pow_add]
    ring
  rw [sum_congr rfl e, ← mul_sum, sum_pow_mul_eq_add_pow]
  have h3 : t1 * (1 - l) + (1 - t1) = 1 - t1 * l := by ring
  have h2 : ((univ : Finset (Fin n)) \ R).card = n - R.card := by
    rw [card_univ_sdiff, Fintype.card_fin]
  rw [h3, h2]
  unfold rho
  ring

/-- The inner sum of the coupling dominates `l ^ |B|` times the value on `S`, where `B` is a
basis of the columns in `S`; any further set with positive value makes this strict. -/
lemma inner_bound (l : ℝ) (v : Fin k → ZMod 2)
    {B S : Finset (Fin n)} (hBS : B ⊆ S) (himg : img G B = img G S) :
    l ^ B.card * unifLaw G S v
      + ∑ R ∈ S.powerset.filter (fun R => ¬ B ⊆ R), keep l S R * unifLaw G R v
      = ∑ R ∈ S.powerset, keep l S R * unifLaw G R v := by
  rw [← sum_filter_add_sum_filter_not S.powerset (fun R => B ⊆ R)]
  congr 1
  rw [← sum_keep_between l hBS, sum_mul]
  refine sum_congr rfl fun R hR => ?_
  rw [mem_filter, mem_powerset] at hR
  have : img G R = img G S :=
    Subset.antisymm (img_mono G hR.1) (himg ▸ img_mono G hR.2)
  rw [unifLaw_eq, unifLaw_eq, this]

lemma unifLaw_nonneg (S : Finset (Fin n)) (v : Fin k → ZMod 2) : 0 ≤ unifLaw G S v := by
  unfold unifLaw; positivity

lemma keep_nonneg {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (S R : Finset (Fin n)) : 0 ≤ keep l S R :=
  mul_nonneg (pow_nonneg hl _) (pow_nonneg (by linarith) _)

lemma sketchLaw_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (z : Fin n → ZMod 2) :
    0 < sketchLaw p G (G.mulVec z) := by
  have hb : ∀ y : Fin n → ZMod 2, 0 < bern p y := by
    intro y
    refine prod_pos fun i _ => ?_
    unfold wt
    split <;> linarith
  refine sum_pos' (fun y _ => ?_) ⟨z, mem_univ _, ?_⟩
  · split
    · exact (hb y).le
    · exact le_rfl
  · rw [ite_eq_left rfl]; exact hb z

lemma sketchLaw_eq_zero {p : ℝ} {v : Fin k → ZMod 2} (h : ∀ z, G.mulVec z ≠ v) :
    sketchLaw p G v = 0 :=
  sum_eq_zero fun z _ => ite_eq_right (h z)

/-- **Monotone ratio.** For `0 < p ≤ 1/2`, `P_p(G Z = v) / p ^ k` does not increase with `p`. It
decreases strictly on the image of `G` if `G` is not surjective or has more than `k` non-zero
columns. -/
lemma law_ratio {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (v : Fin k → ZMod 2) :
    sketchLaw p1 G v * p0 ^ k ≤ sketchLaw p0 G v * p1 ^ k ∧
      ((∃ z, G.mulVec z = v) →
        (¬ Function.Surjective G.mulVec ∨
          k < (univ.filter fun j => G.mulVec (Pi.single j 1) ≠ 0).card) →
        sketchLaw p1 G v * p0 ^ k < sketchLaw p0 G v * p1 ^ k) := by
  classical
  have hp1 : 0 < p1 := h0.trans h01
  set l := p0 / p1 with hldef
  have hl0 : 0 < l := div_pos h0 hp1
  have hl1 : l < 1 := (div_lt_one hp1).2 h01
  have hl : 2 * p1 * l = 2 * p0 := by rw [hldef]; field_simp
  have hA : sketchLaw p0 G v = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      rho (2 * p1) S * ∑ R ∈ S.powerset, keep l S R * unifLaw G R v := by
    rw [sketchLaw_eq_mix, ← hl, sum_rho_coupling]
  have hB : sketchLaw p1 G v * l ^ k = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      rho (2 * p1) S * (l ^ k * unifLaw G S v) := by
    rw [sketchLaw_eq_mix, sum_mul]
    exact sum_congr rfl fun S _ => by ring
  have hrho : ∀ S : Finset (Fin n), 0 ≤ rho (2 * p1) S := fun S =>
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hbasis : ∀ S : Finset (Fin n), ∃ B, B ⊆ S ∧ img G B = img G S ∧
      Set.InjOn G.mulVec (suppWords B) := by
    intro S
    have : Set.InjOn G.mulVec (suppWords (∅ : Finset (Fin n))) := by
      intro x hx y hy _
      funext i
      rw [mem_suppWords.1 hx i (notMem_empty i), mem_suppWords.1 hy i (notMem_empty i)]
    obtain ⟨B, _, hB⟩ := exists_basis G ∅ S (empty_subset S) this
    exact ⟨B, hB⟩
  have hstep : ∀ S : Finset (Fin n), ∀ B, B ⊆ S → img G B = img G S → B.card ≤ k →
      l ^ k * unifLaw G S v ≤ ∑ R ∈ S.powerset, keep l S R * unifLaw G R v := by
    intro S B hBS himg hBk
    rw [← inner_bound G l v hBS himg]
    have h2 : l ^ k * unifLaw G S v ≤ l ^ B.card * unifLaw G S v :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl0.le hl1.le hBk) (unifLaw_nonneg G S v)
    exact h2.trans (le_add_of_nonneg_right (sum_nonneg fun R _ =>
      mul_nonneg (keep_nonneg hl0.le hl1.le S R) (unifLaw_nonneg G R v)))
  have hle : ∀ S ∈ (univ : Finset (Fin n)).powerset,
      rho (2 * p1) S * (l ^ k * unifLaw G S v)
        ≤ rho (2 * p1) S * ∑ R ∈ S.powerset, keep l S R * unifLaw G R v := by
    intro S _
    obtain ⟨B, hBS, himg, hinj⟩ := hbasis S
    exact mul_le_mul_of_nonneg_left (hstep S B hBS himg (card_basis_le G hinj)) (hrho S)
  have conv : ∀ a b : ℝ, a * l ^ k = a * p0 ^ k / p1 ^ k ∧
      (a * p0 ^ k / p1 ^ k ≤ b ↔ a * p0 ^ k ≤ b * p1 ^ k) ∧
      (a * p0 ^ k / p1 ^ k < b ↔ a * p0 ^ k < b * p1 ^ k) := by
    intro a b
    refine ⟨?_, div_le_iff₀ (pow_pos hp1 _), div_lt_iff₀ (pow_pos hp1 _)⟩
    rw [hldef, div_pow, mul_div_assoc]
  obtain ⟨c1, c2, c3⟩ := conv (sketchLaw p1 G v) (sketchLaw p0 G v)
  refine ⟨c2.1 ?_, fun hv hbad => c3.1 ?_⟩
  · rw [← c1, hB, hA]
    exact sum_le_sum hle
  rw [← c1, hB, hA]
  refine sum_lt_sum hle ⟨univ, mem_powerset.2 (Subset.refl _), ?_⟩
  have hrho1 : 0 < rho (2 * p1) (univ : Finset (Fin n)) := by
    unfold rho
    rw [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos (by linarith) _
  refine mul_lt_mul_of_pos_left ?_ hrho1
  have hvimg : v ∈ img G univ := by
    obtain ⟨z, hz⟩ := hv
    exact mem_image.2 ⟨z, mem_suppWords.2 fun i hi => absurd (mem_univ i) hi, hz⟩
  have hpos : ∀ R, img G R = img G univ → 0 < unifLaw G R v := by
    intro R hR
    rw [unifLaw_eq, hR, ite_eq_left hvimg]
    exact inv_pos.2 (Nat.cast_pos.2 (card_pos.2 ⟨v, hvimg⟩))
  obtain ⟨B, hBS, himg, hinj⟩ := hbasis univ
  have hBk := card_basis_le G hinj
  rcases hbad with hns | hcol
  · -- not surjective: a basis has fewer than `k` elements
    have hBlt : B.card < k := by
      refine lt_of_le_of_ne hBk fun hEq => hns fun w => ?_
      have : img G B = univ := by
        refine eq_univ_of_card _ ?_
        rw [card_img_of_injOn G hinj, card_bits, hEq]
      obtain ⟨z, _, hz⟩ := mem_image.1 (this.symm ▸ mem_univ w : w ∈ img G B)
      exact ⟨z, hz⟩
    have h2 : l ^ k * unifLaw G univ v < l ^ B.card * unifLaw G univ v :=
      mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hl0 hl1 hBlt) (hpos univ rfl)
    rw [← inner_bound G l v hBS himg]
    exact h2.trans_le (le_add_of_nonneg_right (sum_nonneg fun R _ =>
      mul_nonneg (keep_nonneg hl0.le hl1.le univ R) (unifLaw_nonneg G R v)))
  · -- more than `k` non-zero columns: there is a second basis
    obtain ⟨j, hj, hjB⟩ := exists_mem_notMem_of_card_lt_card (hBk.trans_lt hcol)
    rw [mem_filter] at hj
    have hjinj : Set.InjOn G.mulVec (suppWords {j}) := by
      have form : ∀ x ∈ suppWords ({j} : Finset (Fin n)), x = 0 ∨ x = Pi.single j 1 := by
        intro x hx
        have hx' : x = Pi.single j (x j) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · rw [Pi.single_eq_of_ne hij, mem_suppWords.1 hx i (by simpa using hij)]
        rcases zmod2_cases (x j) with h | h
        · left; rw [hx', h, Pi.single_zero]
        · right; rw [hx', h]
      intro x hx y hy hxy
      rcases form x hx with rfl | rfl <;> rcases form y hy with rfl | rfl
      · rfl
      · rw [Matrix.mulVec_zero] at hxy; exact absurd hxy.symm hj.2
      · rw [Matrix.mulVec_zero] at hxy; exact absurd hxy hj.2
      · rfl
    obtain ⟨B', hjB', _, himg', hinj'⟩ :=
      exists_basis G {j} univ (subset_univ _) hjinj
    have hne : ¬ B ⊆ B' := by
      intro hsub
      have hc : B'.card ≤ B.card := by
        have e1 := card_img_of_injOn G hinj
        have e2 := card_img_of_injOn G hinj'
        rw [himg, ← himg', e2] at e1
        exact ((Nat.pow_right_injective le_rfl) e1).le
      have := eq_of_subset_of_card_le hsub hc
      exact hjB (this ▸ hjB' (mem_singleton_self j))
    rw [← inner_bound G l v hBS himg]
    have h2 : l ^ k * unifLaw G univ v ≤ l ^ B.card * unifLaw G univ v :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl0.le hl1.le hBk)
        (unifLaw_nonneg G univ v)
    refine h2.trans_lt (lt_add_of_pos_right _ (sum_pos' (fun R _ =>
      mul_nonneg (keep_nonneg hl0.le hl1.le univ R) (unifLaw_nonneg G R v)) ⟨B', ?_, ?_⟩))
    · rw [mem_filter, mem_powerset]
      exact ⟨subset_univ _, hne⟩
    · refine mul_pos (mul_pos (pow_pos hl0 _) (pow_pos (by linarith) _)) (hpos B' himg')

/-- A sketch that is at least as informative as truncation is surjective and has at most `k`
non-zero columns. -/
lemma columns_of_sketchDominates {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (hkn : k ≤ n) (h : SketchDominates p0 p1 G (truncation k n)) :
    Function.Surjective G.mulVec ∧
      (univ.filter fun j => G.mulVec (Pi.single j 1) ≠ 0).card ≤ k := by
  classical
  by_contra hcon
  have hbad : ¬ Function.Surjective G.mulVec ∨
      k < (univ.filter fun j => G.mulVec (Pi.single j 1) ≠ 0).card := by
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl h
    · exact Or.inr (not_le.1 h)
  have hp1 : 0 < p1 := h0.trans h01
  unfold SketchDominates at h
  rw [sketchLaw_truncation hkn, sketchLaw_truncation hkn] at h
  obtain ⟨K, Kn, _, K0, K1⟩ := h
  -- the output of truncation that consists of ones only
  set a : Fin k → ZMod 2 := fun _ => 1 with ha
  have hbern : ∀ p : ℝ, bern p a = p ^ k := by
    intro p
    simp [bern, ha, wt]
  have hsum : ∑ v, K v a * (sketchLaw p0 G v * p1 ^ k - sketchLaw p1 G v * p0 ^ k) = 0 := by
    have e : ∀ v, K v a * (sketchLaw p0 G v * p1 ^ k - sketchLaw p1 G v * p0 ^ k)
        = sketchLaw p0 G v * K v a * p1 ^ k - sketchLaw p1 G v * K v a * p0 ^ k :=
      fun v => by ring
    rw [sum_congr rfl fun v _ => e v, sum_sub_distrib, ← sum_mul, ← sum_mul, K0, K1, hbern,
      hbern]
    ring
  have hzero := (sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Kn v a) (sub_nonneg.2 (law_ratio G h0 h01 h1 v).1)).1 hsum
  have hkill : ∀ v, sketchLaw p0 G v * K v a = 0 := by
    intro v
    by_cases hv : ∃ z, G.mulVec z = v
    · have hlt := (law_ratio G h0 h01 h1 v).2 hv hbad
      rcases mul_eq_zero.1 (hzero v (mem_univ _)) with h | h
      · rw [h, mul_zero]
      · exact absurd h (sub_pos.2 hlt).ne'
    · rw [sketchLaw_eq_zero G (fun z hz => hv ⟨z, hz⟩), zero_mul]
  have hK := K0 a
  rw [sum_eq_zero fun v _ => hkill v, hbern] at hK
  exact (pow_pos h0 k).ne hK

end Uniqueness

/-- **Uniqueness.** A sketch that is at least as informative as truncation reads `k`
coordinates through an invertible linear map, so it is equivalent to truncation. -/
theorem isCoordinateSketch_of_sketchDominates {k n : ℕ} (hkn : k ≤ n) {p0 p1 : ℝ}
    (h0 : 0 < p0) (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (h : SketchDominates p0 p1 G (truncation k n)) :
    IsCoordinateSketch G := by
  classical
  obtain ⟨hsurj, hcol⟩ := columns_of_sketchDominates G h0 h01 h1 hkn h
  set J := univ.filter fun j => G.mulVec (Pi.single j 1) ≠ 0 with hJ
  have hGsum : ∀ z : Fin n → ZMod 2, ∀ i, G.mulVec z i = ∑ j ∈ J, G i j * z j := by
    intro z i
    refine (sum_subset (subset_univ J) fun j _ hj => ?_).symm
    have : G.mulVec (Pi.single j 1) = 0 := by
      by_contra hne
      exact hj (mem_filter.2 ⟨mem_univ _, hne⟩)
    have h' : G i j = 0 := by
      simpa [Matrix.mulVec_single_one] using congrFun this i
    change G i j * z j = 0
    rw [h', zero_mul]
  -- `G` is surjective, so there are at least `k` non-zero columns
  have hkJ : k ≤ J.card := by
    have hsub : (univ : Finset (Fin k → ZMod 2)) ⊆ (suppWords J).image G.mulVec := by
      intro v _
      obtain ⟨z, rfl⟩ := hsurj v
      refine mem_image.2 ⟨fun j => if j ∈ J then z j else 0,
        mem_suppWords.2 fun j hj => ite_eq_right hj, ?_⟩
      funext i
      rw [hGsum, hGsum]
      exact sum_congr rfl fun j hj => by simp only [ite_eq_left hj]
    have := (card_le_card hsub).trans card_image_le
    rw [card_univ, card_bits, card_suppWords] at this
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 this
  have hJk : J.card = k := le_antisymm hcol hkJ
  let e : Fin k ≃ J := (J.equivFinOfCardEq hJk).symm
  let σ : Fin k → Fin n := fun i => (e i : Fin n)
  have hσ : Function.Injective σ := Subtype.val_injective.comp e.injective
  have hU : ∀ z : Fin n → ZMod 2, G.mulVec z = (G.submatrix id σ).mulVec (z ∘ σ) := by
    intro z
    funext i
    rw [hGsum, ← sum_coe_sort J]
    exact (Fintype.sum_equiv e _ _ fun j => rfl).symm
  refine ⟨σ, hσ, G.submatrix id σ, ?_, hU⟩
  refine Matrix.mulVec_surjective_iff_isUnit.1 fun v => ?_
  obtain ⟨z, hz⟩ := hsurj v
  exact ⟨z ∘ σ, by rw [← hU, hz]⟩

/-- Truncation is at least as informative as every coordinate sketch. -/
lemma truncation_dominates_coordinate {k n : ℕ} (hkn : k ≤ n) (p0 p1 : ℝ)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (h : IsCoordinateSketch G) :
    SketchDominates p0 p1 (truncation k n) G := by
  classical
  obtain ⟨σ, hσ, U, _, hU⟩ := h
  refine dominates_of_expect G (fun x v => if U.mulVec x = v then 1 else 0)
    (fun x v => by split <;> norm_num) (fun x => by simp) (fun p _ v => ?_) hkn
  rw [sketchLaw_eq_sum]
  simp_rw [hU]
  exact (sum_marginal p σ hσ (fun x => if U.mulVec x = v then 1 else 0)).symm

/-- **An optimal sketch exists exactly when truncation is optimal.** -/
theorem exists_optimal_iff {k n : ℕ} (hkn : k ≤ n) {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 ≤ 1 / 2) :
    (∃ G : Matrix (Fin k) (Fin n) (ZMod 2),
        ∀ G' : Matrix (Fin k) (Fin n) (ZMod 2), SketchDominates p0 p1 G G') ↔
      TruncationOptimal k n p0 p1 := by
  constructor
  · rintro ⟨G, hG⟩ G'
    have hc := isCoordinateSketch_of_sketchDominates hkn h0 h01 h1 G (hG (truncation k n))
    exact (truncation_dominates_coordinate hkn p0 p1 G hc).trans (hG G')
  · exact fun h => ⟨truncation k n, h⟩

/-- **Non-existence outside the region.** If `C(k)` fails and `n > k`, then no `k`-bit linear
sketch of `n` bits is at least as informative as all the others. -/
theorem not_exists_optimal_of_not_cond {k n : ℕ} (hkn : k < n) {p0 p1 : ℝ} (h0 : 0 < p0)
    (h01 : p0 < p1) (h1 : p1 ≤ 1 / 2) (hC : ¬ Cond k p0 p1) :
    ¬ ∃ G : Matrix (Fin k) (Fin n) (ZMod 2),
        ∀ G' : Matrix (Fin k) (Fin n) (ZMod 2), SketchDominates p0 p1 G G' :=
  fun h => hC (cond_of_truncationOptimal hkn h0.le h01.le h1
    ((exists_optimal_iff hkn.le h0 h01 h1).1 h))

/-- For `p0 < p1 < 1/2` the condition `C(k)` fails for all large `k`, so truncation is then not
optimal for any block length `n > k`. -/
theorem eventually_not_truncationOptimal {p0 p1 : ℝ} (h0 : 0 < p0) (h01 : p0 < p1)
    (h1 : p1 < 1 / 2) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n > k, ¬ TruncationOptimal k n p0 p1 := by
  have hp1 : 0 < p1 := h0.trans h01
  have hq0 : 0 < 1 - p0 := by linarith
  have hq1 : 0 < 1 - p1 := by linarith
  obtain ⟨ha, hab, _⟩ := ratio_facts h0 h01.le h1.le
  have hb1 : p1 / (1 - p1) < 1 := by rw [div_lt_one hq1]; linarith
  have hb0 : 0 ≤ p1 / (1 - p1) := ha.le.trans hab
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 h01) hp1) hb1
  refine ⟨K, fun k hk n hn h => ?_⟩
  have hC := (cond_iff_hh k (by linarith) h0.le (by linarith) hp1.le).1
    (cond_of_truncationOptimal hn h0.le h01.le h1.le h)
  have frac : ∀ p : ℝ, 0 < 1 - p → p / (1 - p) / (1 + p / (1 - p)) = p := by
    intro p hp
    have := hp.ne'
    have e : 1 + p / (1 - p) = 1 / (1 - p) := by field_simp; ring
    rw [e]; field_simp
  have split : ∀ p : ℝ, 0 < 1 - p → hh k (p / (1 - p)) = p - p * (p / (1 - p)) ^ k := by
    intro p hp
    have : hh k (p / (1 - p))
        = p / (1 - p) / (1 + p / (1 - p)) * (1 - (p / (1 - p)) ^ k) := by
      unfold hh; ring
    rw [this, frac p hp]; ring
  rw [split p0 hq0, split p1 hq1] at hC
  have h2 : (p1 / (1 - p1)) ^ k < (p1 - p0) / p1 :=
    (pow_le_pow_of_le_one hb0 hb1.le hk).trans_lt hK
  rw [lt_div_iff₀ hp1] at h2
  have h3 : 0 ≤ p0 * (p0 / (1 - p0)) ^ k := mul_nonneg h0.le (pow_nonneg ha.le _)
  nlinarith


/-! ## Reductions: order of the hypotheses, complementing all bits, the trivial cases -/

lemma Dominates.swap {α β : Type*} [Fintype α] [Fintype β] {P0 P1 : α → ℝ} {Q0 Q1 : β → ℝ}
    (h : Dominates P0 P1 Q0 Q1) : Dominates P1 P0 Q1 Q0 := by
  obtain ⟨K, h0, h1, h2, h3⟩ := h
  exact ⟨K, h0, h1, h3, h2⟩

lemma Dominates.relabel {α β : Type*} [Fintype α] [Fintype β] {P0 P1 : α → ℝ} {Q0 Q1 : β → ℝ}
    (e : α ≃ α) (f : β ≃ β) (h : Dominates P0 P1 Q0 Q1) :
    Dominates (P0 ∘ e) (P1 ∘ e) (Q0 ∘ f) (Q1 ∘ f) := by
  obtain ⟨K, h0, h1, h2, h3⟩ := h
  refine ⟨fun a b => K (e a) (f b), fun a b => h0 _ _, fun a => ?_, fun b => ?_, fun b => ?_⟩
  · rw [Equiv.sum_comp f (fun b => K (e a) b)]; exact h1 _
  · rw [Function.comp, ← h2]
    exact Equiv.sum_comp e (fun a => P0 a * K a (f b))
  · rw [Function.comp, ← h3]
    exact Equiv.sum_comp e (fun a => P1 a * K a (f b))

lemma truncationOptimal_swap {k n : ℕ} {p0 p1 : ℝ} :
    TruncationOptimal k n p0 p1 ↔ TruncationOptimal k n p1 p0 :=
  ⟨fun h G => (h G).swap, fun h G => (h G).swap⟩

/-- Complementing all input bits shifts the output of a linear sketch by a fixed vector. -/
lemma sketchLaw_compl {k n : ℕ} (p : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    sketchLaw (1 - p) G = sketchLaw p G ∘ Equiv.addRight (G.mulVec 1) := by
  funext v
  rw [Function.comp, sketchLaw_eq_sum, sketchLaw_eq_sum]
  refine (Fintype.sum_equiv (Equiv.addRight (1 : Fin n → ZMod 2)) _ _ fun z => ?_).symm
  have two : ∀ x c : ZMod 2, x + c + c = x := by decide
  have h1 : bern (1 - p) (z + 1) = bern p z := by
    unfold bern wt
    refine prod_congr rfl fun i _ => ?_
    rcases zmod2_cases (z i) with h | h
    · simp [h]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h, h11]
  have h2 : (G.mulVec (z + 1) = v) = (G.mulVec z = v + G.mulVec 1) := by
    rw [Matrix.mulVec_add]
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]
      funext i
      simp only [Pi.add_apply, two]
    · rw [h]
      funext i
      simp only [Pi.add_apply, two]
  simp only [Equiv.coe_addRight, h1]
  congr 1
  exact (ite_congr h2 (fun _ => rfl) (fun _ => rfl)).symm

lemma truncationOptimal_compl {k n : ℕ} {p0 p1 : ℝ} :
    TruncationOptimal k n (1 - p0) (1 - p1) ↔ TruncationOptimal k n p0 p1 := by
  have key : ∀ a b : ℝ, TruncationOptimal k n a b → TruncationOptimal k n (1 - a) (1 - b) := by
    intro a b h G
    have := (h G).relabel (Equiv.addRight ((truncation k n).mulVec 1))
      (Equiv.addRight (G.mulVec 1))
    unfold SketchDominates
    rwa [sketchLaw_compl, sketchLaw_compl, sketchLaw_compl, sketchLaw_compl]
  refine ⟨fun h => ?_, key p0 p1⟩
  have := key _ _ h
  rwa [sub_sub_cancel, sub_sub_cancel] at this

/-- With equal parameters there is nothing to test, and every sketch is dominated. -/
lemma truncationOptimal_self_param {k n : ℕ} (hkn : k ≤ n) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    TruncationOptimal k n p p := by
  intro G
  refine dominates_of_expect G (fun _ v => sketchLaw p G v) (fun _ v => ?_) (fun _ => ?_)
    (fun q hq v => ?_) hkn
  · refine sum_nonneg fun z _ => ?_
    split
    · exact bern_nonneg h0 h1 z
    · exact le_rfl
  · simpa [sum_bern] using sum_sketchLaw p G (fun _ => 1)
  · have : q = p := by rcases hq with h | h <;> exact h
    rw [this, ← sum_mul, sum_bern, one_mul]

/-- With `n = k` truncation reads all bits, so it is optimal. -/
theorem truncationOptimal_self_length (k : ℕ) (p0 p1 : ℝ) : TruncationOptimal k k p0 p1 := by
  intro G
  refine dominates_of_expect G (fun x v => if G.mulVec x = v then 1 else 0)
    (fun x v => by split <;> norm_num) (fun x => by simp) (fun p _ v => ?_) le_rfl
  exact (sketchLaw_eq_sum p G v).symm

/-- The success probability folded to `[0, 1/2]`. -/
noncomputable def fold (p : ℝ) : ℝ := min p (1 - p)

/-- **All pairs on the same side of `1/2`** (correlations of the same sign, neither equal to
`1` or `-1`), in the cases `k ≤ 4` or `n = k + 1`. -/
theorem truncationOptimal_iff_same_side {k n : ℕ} (hkn : k < n) (hk : k ≤ 4 ∨ n = k + 1)
    {p0 p1 : ℝ} (h0 : 0 < p0) (h0' : p0 < 1) (h1 : 0 < p1) (h1' : p1 < 1)
    (hs : 0 ≤ (1 / 2 - p0) * (1 / 2 - p1)) :
    TruncationOptimal k n p0 p1 ↔
      Cond k (min (fold p0) (fold p1)) (max (fold p0) (fold p1)) := by
  have red : TruncationOptimal k n p0 p1 ↔ TruncationOptimal k n (fold p0) (fold p1) := by
    rcases mul_nonneg_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
    · unfold fold
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    · unfold fold
      rw [min_eq_right (by linarith), min_eq_right (by linarith), truncationOptimal_compl]
  have fpos : ∀ p : ℝ, 0 < p → p < 1 → 0 < fold p ∧ fold p ≤ 1 / 2 := by
    intro p hp hp1
    unfold fold
    refine ⟨lt_min hp (by linarith), ?_⟩
    rcases le_total p (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨a0, a1⟩ := fpos p0 h0 h0'
  obtain ⟨b0, b1⟩ := fpos p1 h1 h1'
  have main : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 / 2 →
      (TruncationOptimal k n a b ↔ Cond k a b) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ => le_rfl,
        fun _ => truncationOptimal_self_param hkn.le a ha.le (by linarith)⟩
    rcases hk with hk | rfl
    · exact truncationOptimal_iff_of_le_four hk hkn ha hlt hb
    · exact truncationOptimal_succ_iff ha hlt hb
  rw [red]
  rcases le_total (fold p0) (fold p1) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact main _ _ a0 h b1
  · rw [min_eq_right h, max_eq_left h, truncationOptimal_swap]
    exact main _ _ b0 h a1


/-- Some `k`-bit linear sketch of `n` bits is at least as informative as all the others. -/
def OptimalExists (k n : ℕ) (p0 p1 : ℝ) : Prop :=
  ∃ G : Matrix (Fin k) (Fin n) (ZMod 2),
    ∀ G' : Matrix (Fin k) (Fin n) (ZMod 2), SketchDominates p0 p1 G G'

lemma optimalExists_swap {k n : ℕ} {p0 p1 : ℝ} :
    OptimalExists k n p0 p1 ↔ OptimalExists k n p1 p0 :=
  ⟨fun ⟨G, h⟩ => ⟨G, fun G' => (h G').swap⟩, fun ⟨G, h⟩ => ⟨G, fun G' => (h G').swap⟩⟩

lemma optimalExists_compl {k n : ℕ} {p0 p1 : ℝ} :
    OptimalExists k n (1 - p0) (1 - p1) ↔ OptimalExists k n p0 p1 := by
  have key : ∀ a b : ℝ, OptimalExists k n a b → OptimalExists k n (1 - a) (1 - b) := by
    rintro a b ⟨G, h⟩
    refine ⟨G, fun G' => ?_⟩
    have := (h G').relabel (Equiv.addRight (G.mulVec 1)) (Equiv.addRight (G'.mulVec 1))
    unfold SketchDominates
    rwa [sketchLaw_compl, sketchLaw_compl, sketchLaw_compl, sketchLaw_compl]
  refine ⟨fun h => ?_, key p0 p1⟩
  have := key _ _ h
  rwa [sub_sub_cancel, sub_sub_cancel] at this

/-- **No optimal sketch other than truncation, all `k ≤ n`.** For two parameters on the same
side of `1/2`, some linear sketch is optimal exactly when truncation is. -/
theorem optimalExists_iff_same_side {k n : ℕ} (hkn : k ≤ n) {p0 p1 : ℝ} (h0 : 0 < p0)
    (h0' : p0 < 1) (h1 : 0 < p1) (h1' : p1 < 1) (hs : 0 ≤ (1 / 2 - p0) * (1 / 2 - p1)) :
    OptimalExists k n p0 p1 ↔ TruncationOptimal k n p0 p1 := by
  have main : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ 1 / 2 → b ≤ 1 / 2 →
      (OptimalExists k n a b ↔ TruncationOptimal k n a b) := by
    intro a b ha hb ha2 hb2
    rcases lt_trichotomy a b with h | rfl | h
    · exact exists_optimal_iff hkn ha h hb2
    · have := truncationOptimal_self_param hkn a ha.le (by linarith)
      exact ⟨fun _ => this, fun _ => ⟨_, this⟩⟩
    · rw [optimalExists_swap, truncationOptimal_swap]
      exact exists_optimal_iff hkn hb h ha2
  rcases mul_nonneg_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
  · exact main p0 p1 h0 h1 (by linarith) (by linarith)
  · rw [← optimalExists_compl, ← truncationOptimal_compl]
    exact main _ _ (by linarith) (by linarith) (by linarith) (by linarith)

end AppliedTheorems.ParitySketchTruncation
