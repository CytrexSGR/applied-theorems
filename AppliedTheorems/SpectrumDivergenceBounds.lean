import Mathlib

/-!
# What a site frequency spectrum says about divergence: exact ranges and limits

## Model

A mutation with scaled selection coefficient `S` is represented by
`phi S y = (1 - e^(-S y)) / (1 - e^(-S))`, with `phi 0 y = y`. For `n >= 2` and `1 <= i <= n - 1`,

  `g n i S = choose n i * int_0^1 x^(i-1) (1-x)^(n-i-1) phi S (1-x) dx`

is the expected number of sites in frequency class `i` of `n` (proved: `g n i 0 = 1 / i`), and
`d S = S / (1 - e^(-S))`, `d 0 = 1`, is the expected divergence relative to the neutral rate. At
`S = -inf` all of `g` and `d` are zero. A distribution of fitness effects (DFE) on `[-inf, T]` is a
finite positive measure on the extended reals with no mass above the real number `T` (`IsDFE`). Its
data are `theta` (total mass) and `moment n i = int g n i`. The quantity to be bounded is
`divergence = int d`.

## What is proved

* Theorem 1 (`zeros_le`). A nontrivial combination of `1, g_1, ..., g_(n-1), d` has at most `n`
  zeros on `[-inf, inf)`, counted with multiplicity at finite points; without `d`, at most `n - 1`.
* Theorem 2 (`theorem2`, the predicate `MomentTheorem` spells out the conclusion). The moment cone
  over `[-inf, T]` has interior points, and for data in its interior the divergences of all DFEs with
  these data form an interval `[Dmin, Dmax]` with `Dmin < Dmax`. Each end is attained by exactly one
  DFE, which is atomic of index exactly `n` (interior atoms count 2, atoms at `-inf` or `T` count 1).
  The upper one has an atom at `T`, the lower one has none. `theorem2_patterns` lists the atoms for
  `T = 0` according to the parity of `n`.
* Theorem 3 (`theorem3`, `T = 0`). Let `r >= 4`, `r + 2 <= n`, and let two DFEs on `[-inf, 0]` agree
  in the classes `r + 1, ..., n - 1`. Then their divergences differ by at most
  `max(theta) * sum_(k > n-2-r) (2k+r+1) k (k+r+1) r! k! / (r+k+1)!`.
  `theorem3_exponential`: for `n = 2r + 2` this is at most `max(theta) * 16 n^3 / 2^n`.
* Theorem 4, folded spectrum, `h_i = g_i + g_(n-i)`, `T = 0`. A nontrivial combination of
  `1, h_1, ..., h_(n/2), d` has at most `n/2 + 1` zeros on `[-inf, 0]`, counted with multiplicity at
  points `S < 0`, and at most `n/2` without `d` (`chebSystem_fold`; `theorem4_zeros` states this for
  distinct zeros; `n/2` is rounded down). With a sign condition, also part of `chebSystem_fold`,
  this
  gives the conclusion of Theorem 2 for the folded data with index `n/2 + 1`
  (`theorem4_momentTheorem`, `foldData_eq_moments`). For even
  `n` the entry `h_(n/2)` is twice the middle class, which does not change the information.
* Theorem 5 (`g_add_g_neg`, `theorem5`). `g n i S + g n (n-i) (-S) = 1/i + 1/(n-i)`. So the DFE
  `(delta_S + delta_(-S)) / 2` has the folded counts of a neutral spectrum for every `n`, while its
  divergence is `(S/2) coth(S/2) > 1` for `S /= 0`.

## What is not proved, and what is assumed

* The population genetic model is not derived. The formulas for `g n i` and `d` are definitions
  here. They rest on: constant population size, independent sites, genic selection, no error in
  telling ancestral from derived alleles, exact expected values (no sampling noise), and known
  `theta`. Nothing is claimed for real, noisy data, and no estimator (such as of the fraction of
  adaptive substitutions) is analysed.
* Theorem 3 is only shown for `T = 0`. Its bound is not claimed to be sharp and says nothing
  useful for small `n` (the trivial bound is `max(theta)`). The assumption `r >= 4` is what makes the series converge.
  The decay statement is proved for even `n` with `r = (n-2)/2`.
* The data of Theorem 2 must lie in the interior of the moment cone; nothing is said about its
  boundary. No explicit formula for the extremal DFEs, `Dmin` or `Dmax` is given.
* The atom patterns of `theorem2_patterns` are for the unfolded spectrum only.

## Proof idea

1. Zero counting. Differentiating and multiplying by exponentials removes one term at a time
   (a Rolle argument, as in the Laplace form of Descartes' rule of signs).
2. Markov-Krein. For a system with such zero bounds and a sign condition at `T` (`ChebSystem`), a
   supporting hyperplane of the cone of all pairs (data, divergence) gives a dual polynomial; its
   zeros carry every extremal DFE, and the zero bound fixes
   the index and uniqueness (`momentTheorem_of_chebSystem`).
3. Folded case. With `S = -2t` the dual polynomial becomes an even power series whose coefficients
   are the values `P(k)` of a low degree polynomial, up to positive weights. Descartes' rule for
   exponential generating functions bounds its zeros.
4. Theorem 3. `phi S` is expanded in shifted Jacobi polynomials for the weight `(1-y)^r`. The first
   `n-1-r` coefficients are linear combinations of `g_(r+1), ..., g_(n-1)`. The others have a fixed
   sign and an explicit bound, proved with the Rodrigues formula on polynomial approximations of
   `phi S` with nonnegative coefficients, followed by dominated convergence.

## Sources

* Markov-Krein theorem: textbooks of Krein and Nudelman, and of Karlin and Studden;
  <https://en.wikipedia.org/wiki/Markov%E2%80%93Krein_theorem>. Once Theorem 1 is known, Theorem 2
  is this textbook theorem. The argument for Theorem 1 is classical (Rolle, Descartes' rule of
  signs; see Polya and Szego, part V). Theorem 5 may be folklore.
* Non-identifiability of a neutral atom: Schwartz and Desai, preprint,
  <https://bootloops.ai/mutationflow.pdf>.
* Related work on what the spectrum determines: Kousathanas and Keightley 2013,
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC3606097>; Rosen, Bhaskar, Roch and Song 2018,
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC6216588>; Bhaskar and Song 2014,
  <https://people.eecs.berkeley.edu/~yss/Pub/BS-AoS14.pdf>.
* An earlier attempt at the underlying question:
  <https://we-solve.github.io/contributions/distribution-of-fitness-effects-f7046eee/attempt-1/r1>.
-/

namespace AppliedTheorems.SpectrumDivergenceBounds

/-! ## 1. Definitions -/

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff Nat

/-- Scaled fixation probability: `(1 - e^{-Sy}) / (1 - e^{-S})`, and `y` for `S = 0`. -/
noncomputable def phi (S y : ℝ) : ℝ :=
  if S = 0 then y else (1 - Real.exp (-S * y)) / (1 - Real.exp (-S))

/-- Expected number of sites with derived count `i` in a sample of size `n`, per unit mutation
rate, at selection coefficient `S`. -/
noncomputable def g (n i : ℕ) (S : ℝ) : ℝ :=
  n.choose i * ∫ x in (0:ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) * phi S (1 - x)

/-- Substitution rate relative to the neutral rate: `S / (1 - e^{-S})`, and `1` for `S = 0`. -/
noncomputable def d (S : ℝ) : ℝ := if S = 0 then 1 else S / (1 - Real.exp (-S))

/-- Extension of a function of `S` to `[-inf, inf)` by the value `0` at `S = -inf` (lethal). -/
noncomputable def lethalZero (f : ℝ → ℝ) (S : EReal) : ℝ := if S = ⊥ then 0 else f S.toReal

@[simp] lemma lethalZero_bot (f : ℝ → ℝ) : lethalZero f ⊥ = 0 := by simp [lethalZero]

@[simp] lemma lethalZero_coe (f : ℝ → ℝ) (x : ℝ) : lethalZero f (x : EReal) = f x := by
  simp [lethalZero]

/-! ## 2. Zeros counted with multiplicity, and Rolle's theorem -/

/-- `f` has at least `K` zeros in `U`, counted with multiplicity: there are points of `U`
with prescribed orders of vanishing adding up to at least `K`. -/
def HasZeros (f : ℝ → ℝ) (U : Set ℝ) (K : ℕ) : Prop :=
  ∃ (Z : Finset ℝ) (ν : ℝ → ℕ), ↑Z ⊆ U ∧ (∀ z ∈ Z, ∀ k < ν z, iteratedDeriv k f z = 0) ∧
    K ≤ ∑ z ∈ Z, ν z

/-- Smoothness at every point of `U`. -/
def SmoothOn' (f : ℝ → ℝ) (U : Set ℝ) : Prop := ∀ x ∈ U, ContDiffAt ℝ ∞ f x

lemma smoothOn_of {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (U : Set ℝ) : SmoothOn' f U :=
  fun _ _ => h.contDiffAt

lemma SmoothOn'.mono {f : ℝ → ℝ} {U V : Set ℝ} (h : SmoothOn' f U) (hVU : V ⊆ U) :
    SmoothOn' f V := fun x hx => h x (hVU hx)

lemma HasZeros.le {f : ℝ → ℝ} {U : Set ℝ} {K K' : ℕ} (h : HasZeros f U K) (hK : K' ≤ K) :
    HasZeros f U K' := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  exact ⟨Z, ν, h1, h2, hK.trans h3⟩

lemma HasZeros.mono {f : ℝ → ℝ} {U V : Set ℝ} {K : ℕ} (h : HasZeros f U K) (hUV : U ⊆ V) :
    HasZeros f V K := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  exact ⟨Z, ν, h1.trans hUV, h2, h3⟩

lemma hasZeros_zero (f : ℝ → ℝ) (U : Set ℝ) : HasZeros f U 0 :=
  ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

/-- Witnesses can be chosen with all orders positive. -/
lemma HasZeros.pos {f : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U K) :
    ∃ (Z : Finset ℝ) (ν : ℝ → ℕ), ↑Z ⊆ U ∧ (∀ z ∈ Z, ∀ k < ν z, iteratedDeriv k f z = 0) ∧
      K ≤ ∑ z ∈ Z, ν z ∧ (∀ z ∈ Z, 1 ≤ ν z) := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  refine ⟨Z.filter (fun z => ν z ≠ 0), ν, ?_, ?_, ?_, ?_⟩
  · exact (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans h1
  · exact fun z hz => h2 z (Finset.mem_filter.1 hz).1
  · rwa [Finset.sum_filter_ne_zero]
  · exact fun z hz => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hz).2

lemma HasZeros.exists_zero {f : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U (K + 1)) :
    ∃ z ∈ U, f z = 0 := by
  obtain ⟨Z, ν, h1, h2, h3, h4⟩ := h.pos
  have : Z.Nonempty := by
    rcases Z.eq_empty_or_nonempty with rfl | h
    · simp at h3
    · exact h
  obtain ⟨z, hz⟩ := this
  exact ⟨z, h1 hz, by simpa using h2 z hz 0 (h4 z hz)⟩

/-- Simple zeros: a finite set of zeros. -/
lemma hasZeros_of_finset {f : ℝ → ℝ} {U : Set ℝ} (Z : Finset ℝ) (hZ : ↑Z ⊆ U)
    (h : ∀ z ∈ Z, f z = 0) : HasZeros f U Z.card := by
  refine ⟨Z, fun _ => 1, hZ, fun z hz k hk => ?_, by simp⟩
  simp only [Nat.lt_one_iff] at hk
  subst hk
  simpa using h z hz

/-- One more zero outside the set already used. -/
lemma HasZeros.insert_zero {f : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U K) {a : ℝ}
    (ha : a ∉ U) (hfa : f a = 0) : HasZeros f (insert a U) (K + 1) := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  have haZ : a ∉ Z := fun hz => ha (h1 hz)
  refine ⟨insert a Z, Function.update ν a 1, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]; exact insert_subset_insert h1
  · intro z hz k hk
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [Function.update_self] at hk
      obtain rfl : k = 0 := by omega
      simpa using hfa
    · have : z ≠ a := fun e => haZ (e ▸ hz)
      rw [Function.update_of_ne this] at hk
      exact h2 z hz k hk
  · rw [Finset.sum_insert haZ, Function.update_self]
    have : ∑ x ∈ Z, Function.update ν a 1 x = ∑ x ∈ Z, ν x :=
      Finset.sum_congr rfl fun x hx => Function.update_of_ne (fun e => haZ (by rwa [e] at hx)) _ _
    omega

/-- Multiplying by a smooth function keeps the zeros. -/
lemma HasZeros.mul_left {f u : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U K)
    (hf : SmoothOn' f U) (hu : SmoothOn' u U) : HasZeros (fun x => u x * f x) U K := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  refine ⟨Z, ν, h1, fun z hz k hk => ?_, h3⟩
  change iteratedDeriv k (u * f) z = 0
  rw [iteratedDeriv_mul ((hu z (h1 hz)).of_le (by exact_mod_cast le_top))
    ((hf z (h1 hz)).of_le (by exact_mod_cast le_top))]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h2 z hz (k - i) (by omega), mul_zero]

/-- A factor vanishing at a point of `U` adds one to the zero count. -/
lemma HasZeros.mul_vanishing {f u : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U K)
    (hf : SmoothOn' f U) (hu : SmoothOn' u U) {a : ℝ} (haU : a ∈ U) (hua : u a = 0) :
    HasZeros (fun x => u x * f x) U (K + 1) := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  -- extend the orders by zero and add `a`
  set ν₀ : ℝ → ℕ := fun x => if x ∈ Z then ν x else 0 with hν₀
  refine ⟨insert a Z, Function.update ν₀ a (ν₀ a + 1), ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]; exact insert_subset haU h1
  · intro z hz k hk
    have hzU : z ∈ U := by
      rcases Finset.mem_insert.1 hz with rfl | hz
      exacts [haU, h1 hz]
    have hlow : ∀ j < ν₀ z, iteratedDeriv j f z = 0 := by
      intro j hj
      by_cases hzZ : z ∈ Z
      · exact h2 z hzZ j (by simpa [hν₀, hzZ] using hj)
      · simp [hν₀, hzZ] at hj
    change iteratedDeriv k (u * f) z = 0
    rw [iteratedDeriv_mul ((hu z hzU).of_le (by exact_mod_cast le_top))
      ((hf z hzU).of_le (by exact_mod_cast le_top))]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := by simpa using Finset.mem_range_succ_iff.1 hi
    by_cases hza : z = a
    · subst hza
      rw [Function.update_self] at hk
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [hua]
      · rw [hlow (k - i) (by omega), mul_zero]
    · rw [Function.update_of_ne hza] at hk
      rw [hlow (k - i) (by omega), mul_zero]
  · have hs : ∑ z ∈ insert a Z, ν₀ z = ∑ z ∈ Z, ν z := by
      have h1' : ∑ z ∈ Z, ν₀ z = ∑ z ∈ Z, ν z :=
        Finset.sum_congr rfl fun x hx => by simp [hν₀, hx]
      by_cases haZ : a ∈ Z
      · rw [Finset.insert_eq_of_mem haZ, h1']
      · rw [Finset.sum_insert haZ, h1']; simp [hν₀, haZ]
    have hmem : a ∈ insert a Z := Finset.mem_insert_self _ _
    rw [Finset.sum_update_of_mem hmem]
    have := Finset.add_sum_erase _ ν₀ hmem
    rw [Finset.sdiff_singleton_eq_erase]
    omega

/-- Zeros of the derivative produced by Rolle's theorem. -/
lemma rolle_core {f : ℝ → ℝ} {ν : ℝ → ℕ} (Z : Finset ℝ)
    (hd : ∀ x ∈ Z, ∀ y ∈ Z, ∀ t ∈ Icc x y, DifferentiableAt ℝ f t)
    (hz : ∀ z ∈ Z, ∀ k < ν z, iteratedDeriv k f z = 0) (h1 : ∀ z ∈ Z, 1 ≤ ν z) :
    ∃ (Z' : Finset ℝ) (ν' : ℝ → ℕ),
      (∀ z ∈ Z', (z ∈ Z ∧ 2 ≤ ν z) ∨ ∃ x ∈ Z, ∃ y ∈ Z, x < z ∧ z < y) ∧
      (∀ z ∈ Z', ∀ k < ν' z, iteratedDeriv k (deriv f) z = 0) ∧
      (∑ z ∈ Z, ν z) - 1 ≤ ∑ z ∈ Z', ν' z := by
  induction Z using Finset.induction_on_max with
  | empty => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | insert a s hmax ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hmax a h)
    have haz : ∀ k < ν a - 1, iteratedDeriv k (deriv f) a = 0 := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hz a (Finset.mem_insert_self _ _) (k + 1) (by omega)
    have ha1 := h1 a (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · by_cases h2 : 2 ≤ ν a
      · refine ⟨{a}, fun _ => ν a - 1, ?_, ?_, by simp⟩
        · intro z hz'
          rw [Finset.mem_singleton] at hz'
          subst hz'
          exact Or.inl ⟨Finset.mem_insert_self _ _, h2⟩
        · intro z hz' k hk
          rw [Finset.mem_singleton] at hz'
          subst hz'
          exact haz k hk
      · refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
        simp; omega
    · obtain ⟨Z', ν', m1, m2, m3⟩ := ih
        (fun x hx y hy => hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        (fun z hz' => hz z (Finset.mem_insert_of_mem hz'))
        (fun z hz' => h1 z (Finset.mem_insert_of_mem hz'))
      set b := s.max' hs with hb
      have hbs : b ∈ s := s.max'_mem hs
      have hba : b < a := hmax b hbs
      have hfb : f b = 0 := by
        simpa using hz b (Finset.mem_insert_of_mem hbs) 0 (h1 b (Finset.mem_insert_of_mem hbs))
      have hfa : f a = 0 := by simpa using hz a (Finset.mem_insert_self _ _) 0 ha1
      have hdiff : ∀ t ∈ Icc b a, DifferentiableAt ℝ f t :=
        hd b (Finset.mem_insert_of_mem hbs) a (Finset.mem_insert_self _ _)
      obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo b a, deriv f c = 0 :=
        exists_deriv_eq_zero hba
          (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) (hfb.trans hfa.symm)
      have hZ'b : ∀ z ∈ Z', z ≤ b := by
        intro z hz'
        rcases m1 z hz' with ⟨hzs, _⟩ | ⟨x, _, y, hy, _, hzy⟩
        · exact s.le_max' z hzs
        · exact hzy.le.trans (s.le_max' y hy)
      have hcZ : c ∉ Z' := fun h => not_lt.2 (hZ'b c h) hc.1
      have haZ : a ∉ Z' := fun h => not_lt.2 (hZ'b a h) hba
      have hca : c ≠ a := hc.2.ne
      let ν'' : ℝ → ℕ := fun x => if x = c then 1 else if x = a then ν a - 1 else ν' x
      have hsumZ' : ∑ z ∈ Z', ν'' z = ∑ z ∈ Z', ν' z := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxc : x ≠ c := fun e => hcZ (e ▸ hx)
        have hxa : x ≠ a := fun e => haZ (by rwa [e] at hx)
        simp [ν'', hxc, hxa]
      have hcases : ∀ z ∈ Z', (z ∈ insert a s ∧ 2 ≤ ν z) ∨
          ∃ x ∈ insert a s, ∃ y ∈ insert a s, x < z ∧ z < y := by
        intro z hz'
        rcases m1 z hz' with ⟨hzs, h2⟩ | ⟨x, hx, y, hy, hxz, hzy⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem hzs, h2⟩
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxz, hzy⟩
      have hccase : ∃ x ∈ insert a s, ∃ y ∈ insert a s, x < c ∧ c < y :=
        ⟨b, Finset.mem_insert_of_mem hbs, a, Finset.mem_insert_self _ _, hc.1, hc.2⟩
      have hderivc : ∀ k < ν'' c, iteratedDeriv k (deriv f) c = 0 := by
        intro k hk
        simp [ν''] at hk
        subst hk
        simpa using hc0
      have hsum : ∑ z ∈ insert a s, ν z = ν a + ∑ z ∈ s, ν z := Finset.sum_insert has
      have hold : ∀ z ∈ Z', ∀ k < ν'' z, iteratedDeriv k (deriv f) z = 0 := by
        intro z hz' k hk
        have hzc : z ≠ c := fun e => hcZ (e ▸ hz')
        have hza : z ≠ a := fun e => haZ (by rwa [e] at hz')
        exact m2 z hz' k (by simpa [ν'', hzc, hza] using hk)
      by_cases h2 : 2 ≤ ν a
      · refine ⟨insert a (insert c Z'), ν'', ?_, ?_, ?_⟩
        · intro z hz'
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact Or.inl ⟨Finset.mem_insert_self _ _, h2⟩
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact Or.inr hccase
          · exact hcases z hz'
        · intro z hz' k hk
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact haz k (by simpa [ν'', hca.symm] using hk)
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact hderivc k hk
          · exact hold z hz' k hk
        · have ha' : a ∉ insert c Z' := by
            simp [hca.symm, haZ]
          rw [Finset.sum_insert ha', Finset.sum_insert hcZ, hsumZ', hsum]
          have e1 : ν'' a = ν a - 1 := by simp [ν'', hca.symm]
          have e2 : ν'' c = 1 := by simp [ν'']
          omega
      · refine ⟨insert c Z', ν'', ?_, ?_, ?_⟩
        · intro z hz'
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact Or.inr hccase
          · exact hcases z hz'
        · intro z hz' k hk
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact hderivc k hk
          · exact hold z hz' k hk
        · rw [Finset.sum_insert hcZ, hsumZ', hsum]
          have e2 : ν'' c = 1 := by simp [ν'']
          omega

lemma HasZeros.deriv {f : ℝ → ℝ} {U : Set ℝ} [hU : U.OrdConnected] {K : ℕ}
    (h : HasZeros f U K) (hf : SmoothOn' f U) : HasZeros (_root_.deriv f) U (K - 1) := by
  obtain ⟨Z, ν, h1, h2, h3, h4⟩ := h.pos
  have hsub : ∀ x ∈ Z, ∀ y ∈ Z, Icc x y ⊆ U := fun x hx y hy => hU.out (h1 hx) (h1 hy)
  obtain ⟨Z', ν', m1, m2, m3⟩ := rolle_core Z
    (fun x hx y hy t ht => (hf t (hsub x hx y hy ht)).differentiableAt (by simp)) h2 h4
  refine ⟨Z', ν', fun z hz => ?_, m2, le_trans (Nat.sub_le_sub_right h3 1) m3⟩
  rcases m1 z hz with ⟨hzZ, _⟩ | ⟨x, hx, y, hy, hxz, hzy⟩
  · exact h1 hzZ
  · exact hsub x hx y hy ⟨hxz.le, hzy.le⟩

/-- Rolle with an extra zero at the left end of a half line. -/
lemma HasZeros.deriv_anchor {f : ℝ → ℝ} {a : ℝ} {K : ℕ} (h : HasZeros f (Ioi a) K)
    (hf : SmoothOn' f (Ici a)) (hfa : f a = 0) : HasZeros (_root_.deriv f) (Ioi a) K := by
  obtain ⟨Z, ν, h1, h2, h3, h4⟩ := h.pos
  have haZ : a ∉ Z := fun hz => lt_irrefl a (h1 hz)
  set ν₀ := Function.update ν a 1 with hν₀
  have hν : ∀ z ∈ Z, ν₀ z = ν z := fun z hz =>
    Function.update_of_ne (fun (e : z = a) => haZ (e ▸ hz)) _ _
  have hge : ∀ z ∈ insert a Z, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [le_rfl, (h1 hz).le]
  obtain ⟨Z', ν', m1, m2, m3⟩ := rolle_core (f := f) (ν := ν₀) (insert a Z)
    (fun x hx y _ t ht => (hf t ((hge x hx).trans ht.1)).differentiableAt (by simp))
    (by
      intro z hz k hk
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [hν₀, Function.update_self] at hk
        obtain rfl : k = 0 := by omega
        simpa using hfa
      · rw [hν z hz] at hk
        exact h2 z hz k hk)
    (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp [hν₀]
      · rw [hν z hz]; exact h4 z hz)
  refine ⟨Z', ν', fun z hz => ?_, m2, ?_⟩
  · rcases m1 z hz with ⟨hzZ, h2z⟩ | ⟨x, hx, y, _, hxz, _⟩
    · rcases Finset.mem_insert.1 hzZ with rfl | hzZ
      · simp [hν₀] at h2z
      · exact h1 hzZ
    · exact lt_of_le_of_lt (hge x hx) hxz
  · rw [Finset.sum_insert haZ, Finset.sum_congr rfl hν] at m3
    have e1 : ν₀ a = 1 := by simp [hν₀]
    refine le_trans h3 (le_trans (le_of_eq ?_) m3)
    rw [e1, Nat.add_sub_cancel_left]

lemma SmoothOn'.deriv {f : ℝ → ℝ} {U : Set ℝ} (h : SmoothOn' f U) :
    SmoothOn' (_root_.deriv f) U := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := (h x hx).fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

/-- The operator `f ↦ f' + a f` loses at most one zero. -/
lemma HasZeros.deriv_add_mul {f : ℝ → ℝ} {U : Set ℝ} [U.OrdConnected] {K : ℕ}
    (h : HasZeros f U K) (hf : SmoothOn' f U) (a : ℝ) :
    HasZeros (fun x => _root_.deriv f x + a * f x) U (K - 1) := by
  have he : SmoothOn' (fun x => Real.exp (a * x)) U :=
    smoothOn_of (by fun_prop) U
  have he' : SmoothOn' (fun x => Real.exp (-(a * x))) U :=
    smoothOn_of (by fun_prop) U
  have hprod : SmoothOn' (fun x => Real.exp (a * x) * f x) U :=
    fun x hx => (he x hx).mul (hf x hx)
  have h2 := (h.mul_left hf he).deriv hprod
  have h3 := h2.mul_left hprod.deriv he'
  obtain ⟨Z, ν, m1, m2, m3⟩ := h3
  refine ⟨Z, ν, m1, fun z hz k hk => ?_, m3⟩
  have hev : (fun x => Real.exp (-(a * x)) * _root_.deriv (fun x => Real.exp (a * x) * f x) x)
      =ᶠ[𝓝 z] (fun x => _root_.deriv f x + a * f x) := by
    have : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x := by
      have := ((hf z (m1 hz)).of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)
      filter_upwards [this] with x hx using hx.differentiableAt (by simp)
    filter_upwards [this] with x hx
    have hde : HasDerivAt (fun x => Real.exp (a * x) * f x)
        (Real.exp (a * x) * a * f x + Real.exp (a * x) * _root_.deriv f x) x := by
      have h1 : HasDerivAt (fun x => Real.exp (a * x)) (Real.exp (a * x) * a) x := by
        simpa using ((hasDerivAt_id x).const_mul a).exp
      exact h1.mul hx.hasDerivAt
    rw [hde.deriv, Real.exp_neg]
    field_simp
    ring
  rw [← hev.iteratedDeriv_eq k]
  exact m2 z hz k hk

/-! ## 3. Integral representations, smoothness and limits -/

lemma hasDerivAt_integral_param {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (h : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..1, F x t) (∫ t in (0:ℝ)..1, F' x₀ t) x₀ := by
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => M) (s := Metric.closedBall x₀ 1)
    (Metric.closedBall_mem_nhds _ one_pos)
    (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · exact (hF.comp (Continuous.prodMk_right x₀)).intervalIntegrable _ _
  · exact (hF'.comp (Continuous.prodMk_right x₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => hM (x, t) ⟨hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ x _ => h x t

/-- Laplace transform of a polynomial density on `[0,1]`. -/
noncomputable def lap (w : ℝ[X]) (S : ℝ) : ℝ := ∫ y in (0:ℝ)..1, w.eval y * Real.exp (-(S * y))

lemma hasDerivAt_lap (w : ℝ[X]) (S : ℝ) : HasDerivAt (lap w) (lap (-X * w) S) S := by
  refine hasDerivAt_integral_param
    (F := fun S y => w.eval y * Real.exp (-(S * y)))
    (F' := fun S y => (-X * w).eval y * Real.exp (-(S * y))) ?_ ?_ (fun x t => ?_) S
  · exact (w.continuous.comp continuous_snd).mul (by fun_prop)
  · exact ((-X * w).continuous.comp continuous_snd).mul (by fun_prop)
  · have h1 : HasDerivAt (fun x : ℝ => -(x * t)) (-t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).fun_neg
    have := (h1.exp).const_mul (w.eval t)
    refine this.congr_deriv ?_
    simp only [eval_mul, eval_neg, eval_X]
    ring

lemma deriv_lap (w : ℝ[X]) : _root_.deriv (lap w) = lap (-X * w) :=
  funext fun S => (hasDerivAt_lap w S).deriv

lemma contDiff_lap (w : ℝ[X]) : ContDiff ℝ ∞ (lap w) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing w with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasDerivAt_lap w x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_lap w x).differentiableAt, by simp, ?_⟩
    rw [deriv_lap]; exact ih _

/-- `∫ t in 0..1, e^{-a t}`, that is `(1 - e^{-a}) / a`. -/
noncomputable def Eexp (a : ℝ) : ℝ := lap 1 a

lemma Eexp_eq (a : ℝ) : Eexp a = ∫ t in (0:ℝ)..1, Real.exp (-(a * t)) := by
  simp [Eexp, lap]

lemma continuous_Eexp : Continuous Eexp := (contDiff_lap 1).continuous

lemma Eexp_pos (a : ℝ) : 0 < Eexp a := by
  rw [Eexp_eq]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun t => Real.exp (-(a * t))).intervalIntegrable _ _)
    (fun _ => Real.exp_pos _) one_pos

lemma mul_integral_exp (a y : ℝ) :
    a * ∫ t in (0:ℝ)..y, Real.exp (-(a * t)) = 1 - Real.exp (-(a * y)) := by
  rw [← intervalIntegral.integral_const_mul]
  have : ∀ t ∈ uIcc (0:ℝ) y,
      HasDerivAt (fun t => -Real.exp (-(a * t))) (a * Real.exp (-(a * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).fun_neg
    exact h1.exp.neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
    ((by fun_prop : Continuous fun t => a * Real.exp (-(a * t))).intervalIntegrable _ _)]
  simp
  ring

lemma mul_Eexp (a : ℝ) : a * Eexp a = 1 - Real.exp (-a) := by
  rw [Eexp_eq, mul_integral_exp, mul_one]

lemma one_sub_exp_ne {S : ℝ} (hS : S ≠ 0) : 1 - Real.exp (-S) ≠ 0 := by
  rw [← mul_Eexp]; exact mul_ne_zero hS (Eexp_pos S).ne'

lemma d_eq (S : ℝ) : d S = (Eexp S)⁻¹ := by
  unfold d
  split
  next h => subst h; simp [Eexp_eq]
  next h =>
    rw [← mul_Eexp]
    field_simp [(Eexp_pos S).ne']

lemma mul_Eexp_mul (S y : ℝ) : y * Eexp (S * y) = ∫ t in (0:ℝ)..y, Real.exp (-(S * t)) := by
  rw [Eexp_eq]
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => Real.exp (-(S * t))) y
  simp only [mul_zero, mul_one] at this
  rw [← this]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by simp [mul_assoc]

lemma phi_eq (S y : ℝ) : phi S y = y * Eexp (S * y) / Eexp S := by
  unfold phi
  split
  next h => subst h; simp [Eexp_eq]
  next h =>
    have h1 : -S * y = -(S * y) := by ring
    rw [h1, ← mul_Eexp (S * y), ← mul_Eexp S]
    field_simp [(Eexp_pos S).ne']

lemma continuous_phi_uncurry : Continuous (Function.uncurry phi) := by
  have : Function.uncurry phi = fun p : ℝ × ℝ => p.2 * Eexp (p.1 * p.2) / Eexp p.1 := by
    funext p; exact phi_eq p.1 p.2
  rw [this]
  refine Continuous.div ?_ (continuous_Eexp.comp continuous_fst) (fun p => (Eexp_pos _).ne')
  exact continuous_snd.mul (continuous_Eexp.comp (continuous_fst.mul continuous_snd))

lemma continuous_phi (S : ℝ) : Continuous (phi S) :=
  continuous_phi_uncurry.comp (Continuous.prodMk_right S)

lemma phi_nonneg (S : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ phi S y := by
  rw [phi_eq]
  exact div_nonneg (mul_nonneg hy (Eexp_pos _).le) (Eexp_pos _).le

lemma phi_le_one (S : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : phi S y ≤ 1 := by
  rw [phi_eq, div_le_one (Eexp_pos _), mul_Eexp_mul, Eexp_eq]
  exact intervalIntegral.integral_mono_interval le_rfl hy hy1
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    ((by fun_prop : Continuous fun t => Real.exp (-(S * t))).intervalIntegrable _ _)

lemma abs_phi_le_one (S : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : |phi S y| ≤ 1 := by
  rw [abs_of_nonneg (phi_nonneg S hy)]; exact phi_le_one S hy hy1

lemma tendsto_d_atBot : Tendsto d atBot (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s * Real.exp (-s) / (1 - Real.exp (-s))) atTop (𝓝 (0 / (1 - 0))) :=
    Tendsto.div (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero) (by norm_num)
  rw [zero_div] at h1
  refine (h1.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne
  have h2 : 1 - Real.exp x ≠ 0 := by simpa using one_sub_exp_ne (neg_ne_zero.2 hx0)
  have h3 := one_sub_exp_ne hx0
  simp only [Function.comp, neg_neg, d, ite_eq_right hx0]
  rw [Real.exp_neg] at h3 ⊢
  have h4 : Real.exp x - 1 ≠ 0 := by
    intro h; apply h2; linarith
  field_simp
  ring

lemma tendsto_phi_atBot {y : ℝ} (hy1 : y < 1) :
    Tendsto (fun S => phi S y) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.exp (x * (1 - y)) - Real.exp x) / (1 - Real.exp x))
      atBot (𝓝 ((0 - 0) / (1 - 0))) := by
    refine Tendsto.div (Tendsto.sub ?_ Real.tendsto_exp_atBot)
      (tendsto_const_nhds.sub Real.tendsto_exp_atBot) (by norm_num)
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (by linarith))
  simp only [sub_zero, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne
  have h2 : 1 - Real.exp x ≠ 0 := by simpa using one_sub_exp_ne (neg_ne_zero.2 hx0)
  have h3 := one_sub_exp_ne hx0
  rw [phi, ite_eq_right hx0, div_eq_div_iff h2 h3]
  have e1 : Real.exp (x * (1 - y)) = Real.exp x * Real.exp (-x * y) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [e1]
  linear_combination (1 - Real.exp (-x * y)) * e2

/-- `∫ y in 0..1, w(y) phi S y dy`. -/
noncomputable def phiInt (w : ℝ → ℝ) (S : ℝ) : ℝ := ∫ y in (0:ℝ)..1, w y * phi S y

lemma continuous_phiInt {w : ℝ → ℝ} (hw : Continuous w) : Continuous (phiInt w) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (hw.comp continuous_snd).mul continuous_phi_uncurry

lemma tendsto_phiInt {w : ℝ → ℝ} (hw : Continuous w) : Tendsto (phiInt w) atBot (𝓝 0) := by
  have h0 : (∫ _ in (0:ℝ)..1, (0:ℝ)) = 0 := by simp
  rw [← h0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y => |w y|)
    (Eventually.of_forall fun S => ?_) (Eventually.of_forall fun S => ?_)
    (hw.abs.intervalIntegrable _ _) ?_
  · exact (hw.mul (continuous_phi S)).aestronglyMeasurable
  · refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le zero_le_one] at hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_phi_le_one S hy.1.le hy.2)
  · have : ∀ᵐ y : ℝ, y ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [this] with y hy1 hy
    rw [uIoc_of_le zero_le_one] at hy
    simpa using (tendsto_phi_atBot (lt_of_le_of_ne hy.2 hy1)).const_mul (w y)

lemma abs_phiInt_le {w : ℝ → ℝ} (hw : Continuous w) (S : ℝ) :
    |phiInt w S| ≤ ∫ y in (0:ℝ)..1, |w y| := by
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun y hy => ?_) (hw.abs.intervalIntegrable _ _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_phi_le_one S hy.1.le hy.2)

/-- `∫ y in 0..1, w(y) v^(S y) dy` for Laplace transforms `v^`. -/
noncomputable def lapInt (w v : ℝ[X]) (S : ℝ) : ℝ := ∫ y in (0:ℝ)..1, w.eval y * lap v (S * y)

lemma hasDerivAt_lapInt (w v : ℝ[X]) (S : ℝ) :
    HasDerivAt (lapInt w v) (lapInt (X * w) (-X * v) S) S := by
  refine hasDerivAt_integral_param (F := fun S y => w.eval y * lap v (S * y))
    (F' := fun S y => (X * w).eval y * lap (-X * v) (S * y)) ?_ ?_ (fun x t => ?_) S
  · exact (w.continuous.comp continuous_snd).mul
      ((contDiff_lap v).continuous.comp (continuous_fst.mul continuous_snd))
  · exact ((X * w).continuous.comp continuous_snd).mul
      ((contDiff_lap _).continuous.comp (continuous_fst.mul continuous_snd))
  · have h1 : HasDerivAt (fun x : ℝ => x * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    refine (((hasDerivAt_lap v (x * t)).comp x h1).const_mul (w.eval t)).congr_deriv ?_
    simp only [eval_mul, eval_X]
    ring

lemma contDiff_lapInt (w v : ℝ[X]) : ContDiff ℝ ∞ (lapInt w v) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing w v with
  | zero =>
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_lapInt w v x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_lapInt w v x).differentiableAt, by simp, ?_⟩
    have : _root_.deriv (lapInt w v) = lapInt (X * w) (-X * v) :=
      funext fun S => (hasDerivAt_lapInt w v S).deriv
    rw [this]; exact ih _ _

lemma contDiff_d : ContDiff ℝ ∞ d := by
  rw [show d = fun S => (Eexp S)⁻¹ from funext d_eq]
  exact (contDiff_lap 1).inv fun x => (Eexp_pos x).ne'

lemma contDiff_phiInt (w : ℝ[X]) : ContDiff ℝ ∞ (phiInt w.eval) := by
  have : phiInt w.eval = fun S => lapInt (X * w) 1 S * (Eexp S)⁻¹ := by
    funext S
    rw [phiInt, lapInt, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [phi_eq, eval_mul, eval_X, Eexp, div_eq_mul_inv]
    ring
  rw [this]
  exact (contDiff_lapInt _ _).mul ((contDiff_lap 1).inv fun x => (Eexp_pos x).ne')

/-! ## 4. Beta integrals, and the symmetry between beneficial and deleterious selection -/

lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ b = (a ! : ℝ) * b ! / (a + b + 1)! := by
  induction b generalizing a with
  | zero =>
    have : (a ! : ℝ) ≠ 0 := by positivity
    simp [integral_pow, Nat.factorial_succ]
    field_simp
  | succ b ih =>
    have hu : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
        (-((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) x := by
      intro x _
      refine (((hasDerivAt_id x).const_sub 1).pow (b + 1)).congr_deriv ?_
      simp
      ring
    have hv : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ (a + 1) / (a + 1 : ℕ)) (x ^ a) x := by
      intro x _
      refine ((hasDerivAt_pow (a + 1) x).div_const _).congr_deriv ?_
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀]
      positivity
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous fun x : ℝ => -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => x ^ a).intervalIntegrable _ _)
    rw [show (∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ (b + 1))
        = ∫ x in (0:ℝ)..1, (1 - x) ^ (b + 1) * x ^ a by simp_rw [mul_comm], h]
    have e : (∫ x in (0:ℝ)..1, -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (x ^ (a + 1) / (a + 1 : ℕ)))
        = -(((b + 1 : ℕ) : ℝ) / (a + 1 : ℕ)) * ∫ x in (0:ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e, ih (a + 1)]
    have h1 : a + 1 + b + 1 = a + (b + 1) + 1 := by ring
    rw [h1, Nat.factorial_succ a, Nat.factorial_succ b]
    have : ((a + (b + 1) + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    simp
    field_simp

lemma choose_mul_beta {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    (n.choose i : ℝ) * ∫ x in (0:ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1)
      = 1 / (i:ℝ) + 1 / ((n - i : ℕ) : ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + (b + 1) := ⟨n - a - 2, by omega⟩
  have e1 : a + 1 - 1 = a := by omega
  have e2 : a + 1 + (b + 1) - (a + 1) - 1 = b := by omega
  have e3 : a + 1 + (b + 1) - (a + 1) = b + 1 := by omega
  have e4 : a + b + 1 = a + 1 + (b + 1) - 1 := by omega
  rw [e1, e2, e3, integral_pow_mul_one_sub_pow, Nat.cast_choose ℝ (by omega : a + 1 ≤ a + 1 + (b+1)), e3]
  have h1 : (a + 1 + (b + 1))! = (a + b + 2) * (a + b + 1)! := by
    rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.factorial_succ]
  rw [h1, Nat.factorial_succ a, Nat.factorial_succ b]
  have h2 : ((a + b + 1)! : ℝ) ≠ 0 := by positivity
  have h3 : (a ! : ℝ) ≠ 0 := by positivity
  have h4 : (b ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma g_eq_phiInt (n i : ℕ) (S : ℝ) :
    g n i S = n.choose i * ∫ y in (0:ℝ)..1, ((1 - y) ^ (i - 1) * y ^ (n - i - 1)) * phi S y := by
  unfold g
  congr 1
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun y => (1 - y) ^ (i - 1) * y ^ (n - i - 1) * phi S y) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at this
  exact this

/-- At `S = 0` the expected spectrum is the neutral one, `1 / i`. -/
theorem g_neutral {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) : g n i 0 = 1 / (i:ℝ) := by
  have h : g n i 0 = n.choose i * ∫ x in (0:ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i) := by
    unfold g
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [phi, ite_true]
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + (b + 1) := ⟨n - a - 2, by omega⟩
  have e1 : a + 1 - 1 = a := by omega
  have e3 : a + 1 + (b + 1) - (a + 1) = b + 1 := by omega
  rw [h, e1, e3, integral_pow_mul_one_sub_pow, Nat.cast_choose ℝ (by omega : a + 1 ≤ a + 1 + (b+1)), e3]
  have h1 : a + 1 + (b + 1) = a + (b + 1) + 1 := by ring
  rw [h1, Nat.factorial_succ a]
  have h2 : ((a + (b + 1) + 1)! : ℝ) ≠ 0 := by positivity
  have h3 : (a ! : ℝ) ≠ 0 := by positivity
  have h4 : ((b+1)! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma phi_add_phi_neg (S y : ℝ) : phi S y + phi (-S) (1 - y) = 1 := by
  by_cases hS : S = 0
  · subst hS; simp [phi]
  have h1 := one_sub_exp_ne hS
  have h2 := one_sub_exp_ne (neg_ne_zero.2 hS)
  rw [phi, phi, ite_eq_right hS, ite_eq_right (neg_ne_zero.2 hS)]
  have e1 : Real.exp (- -S * (1 - y)) = Real.exp S * Real.exp (-S * y) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add]; simp
  rw [neg_neg] at h2 e1 ⊢
  rw [e1, div_add_div _ _ h1 h2, div_eq_one_iff_eq (mul_ne_zero h1 h2)]
  linear_combination (Real.exp (-S * y) - 1) * e2

/-- **Theorem 5.** Reversing both the sign of selection and the allele count:
`g_i(S) + g_{n-i}(-S) = 1/i + 1/(n-i)`. -/
theorem g_add_g_neg {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) (S : ℝ) :
    g n i S + g n (n - i) (-S) = 1 / (i:ℝ) + 1 / ((n - i : ℕ) : ℝ) := by
  have h : g n (n - i) (-S)
      = n.choose i * ∫ x in (0:ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) * phi (-S) x := by
    rw [g_eq_phiInt, Nat.choose_symm (by omega : i ≤ n)]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have e : n - (n - i) = i := by omega
    simp only [e]
    ring
  rw [h]
  unfold g
  rw [← mul_add, ← intervalIntegral.integral_add, ← choose_mul_beta hi hin]
  · congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have := phi_add_phi_neg S (1 - x)
    rw [sub_sub_cancel] at this
    linear_combination (x ^ (i - 1) * (1 - x) ^ (n - i - 1)) * this
  · have := continuous_phi S
    exact (by fun_prop : Continuous fun x =>
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) * phi S (1 - x)).intervalIntegrable _ _
  · have := continuous_phi (-S)
    exact (by fun_prop : Continuous fun x =>
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) * phi (-S) x).intervalIntegrable _ _

/-! ## 5. Theorem 1: the zero bound -/

/-- A combination in integral form: constant, polynomial density against `phi`, multiple of `d`. -/
noncomputable def trans (a : ℝ) (P : ℝ[X]) (cd : ℝ) (S : ℝ) : ℝ := a + phiInt P.eval S + cd * d S

lemma contDiff_trans (a : ℝ) (P : ℝ[X]) (cd : ℝ) : ContDiff ℝ ∞ (trans a P cd) :=
  (contDiff_const.add (contDiff_phiInt P)).add (contDiff_const.mul contDiff_d)

lemma tendsto_trans_atBot (a : ℝ) (P : ℝ[X]) (cd : ℝ) : Tendsto (trans a P cd) atBot (𝓝 a) := by
  have := ((tendsto_const_nhds (x := a)).add (tendsto_phiInt P.continuous)).add
    (tendsto_d_atBot.const_mul cd)
  unfold trans
  simpa using this

lemma le_d {S : ℝ} (hS : 0 < S) : S ≤ d S := by
  rw [d, ite_eq_right hS.ne']
  have h1 : 0 < 1 - Real.exp (-S) := by
    have : Real.exp (-S) < 1 := by simpa using hS
    linarith
  rw [le_div_iff₀ h1]
  nlinarith [Real.exp_pos (-S)]

lemma tendsto_trans_atTop (a : ℝ) (P : ℝ[X]) : Tendsto (trans a P 1) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_left atTop (a - ∫ y in (0:ℝ)..1, |P.eval y|) tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS
  have h1 := (abs_le.1 (abs_phiInt_le P.continuous S)).1
  have h2 := le_d hS
  simp only [trans, id_eq, one_mul]
  linarith

lemma intble (w : ℝ[X]) (S : ℝ) :
    IntervalIntegrable (fun y => w.eval y * Real.exp (-(S * y))) volume 0 1 :=
  (w.continuous.mul (by fun_prop)).intervalIntegrable _ _

lemma lap_add (v w : ℝ[X]) (S : ℝ) : lap (v + w) S = lap v S + lap w S := by
  simp only [lap, eval_add, add_mul]
  exact intervalIntegral.integral_add (intble v S) (intble w S)

lemma lap_C_mul (s : ℝ) (w : ℝ[X]) (S : ℝ) : lap (C s * w) S = s * lap w S := by
  simp only [lap, eval_mul, eval_C, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

lemma lap_neg (w : ℝ[X]) (S : ℝ) : lap (-w) S = -lap w S := by
  simpa using lap_C_mul (-1) w S

lemma lap_pos {w : ℝ[X]} (hw : w ≠ 0) (h : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ w.eval y) (S : ℝ) :
    0 < lap w S := by
  have hcl : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ w.eval y := by
    have : closure (Ioo (0:ℝ) 1) ⊆ {y | 0 ≤ w.eval y} :=
      closure_minimal h (isClosed_le continuous_const w.continuous)
    rwa [closure_Ioo zero_ne_one] at this
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo (0:ℝ) 1, c ∉ w.roots.toFinset :=
    (Ioo_infinite zero_lt_one).exists_notMem_finset _
  have hcw : w.eval c ≠ 0 := fun h0 =>
    hc0 (Multiset.mem_toFinset.2 ((mem_roots hw).2 h0))
  refine intervalIntegral.integral_pos zero_lt_one
    (w.continuous.mul (by fun_prop)).continuousOn
    (fun y hy => mul_nonneg (hcl y (Ioc_subset_Icc_self hy)) (Real.exp_pos _).le)
    ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  exact mul_pos (lt_of_le_of_ne (hcl c (Ioo_subset_Icc_self hc)) hcw.symm) (Real.exp_pos _)

lemma constant_sign_of_no_root (w : ℝ[X]) (h : ∀ y ∈ Ioo (0:ℝ) 1, w.eval y ≠ 0) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ s * w.eval y := by
  have key : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, 0 < w.eval x → 0 < w.eval y := by
    intro x hx y hy hxpos
    by_contra hy0
    have hyneg : w.eval y < 0 := lt_of_le_of_ne (not_lt.1 hy0) (h y hy)
    have hsub : uIcc x y ⊆ Ioo (0:ℝ) 1 := ordConnected_Ioo.uIcc_subset hx hy
    have : (0:ℝ) ∈ uIcc (w.eval x) (w.eval y) := by
      rw [mem_uIcc]; exact Or.inr ⟨hyneg.le, hxpos.le⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (w.continuous.continuousOn) this
    exact h z (hsub hz) hz0
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rcases lt_or_gt_of_ne (h _ half) with hneg | hpos
  · refine ⟨-1, by norm_num, fun y hy => ?_⟩
    have : w.eval y ≤ 0 := by
      by_contra hc
      exact lt_asymm hneg (key y hy _ half (not_le.1 hc))
    linarith
  · exact ⟨1, by norm_num, fun y hy => by simpa using (key _ half y hy hpos).le⟩

lemma hasZeros_lap_prod {K : ℕ} (M : Multiset ℝ) (w : ℝ[X]) (h : HasZeros (lap w) univ K) :
    HasZeros (lap (w * (M.map fun a => C a - X).prod)) univ (K - Multiset.card M) := by
  induction M using Multiset.induction generalizing w K with
  | empty => simpa using h
  | cons a M ih =>
    have h1 := h.deriv_add_mul (smoothOn_of (contDiff_lap w) _) a
    have e : (fun x => _root_.deriv (lap w) x + a * lap w x) = lap ((C a - X) * w) := by
      funext x
      rw [deriv_lap, sub_mul, sub_eq_add_neg, lap_add, lap_C_mul, neg_mul]
      ring
    rw [e] at h1
    have h2 := ih _ h1
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have e2 : w * ((C a - X) * (M.map fun a => C a - X).prod)
        = (C a - X) * w * (M.map fun a => C a - X).prod := by ring
    rw [e2]
    exact h2.le (by omega)

/-- A transform of `q * P`, with `q > 0` on `(0,1)` and `P` nonzero, has at most `deg P` zeros. -/
lemma zeros_lap_le {q P : ℝ[X]} (hq : ∀ y ∈ Ioo (0:ℝ) 1, 0 < q.eval y) (hP : P ≠ 0) {K : ℕ}
    (h : HasZeros (lap (q * P)) univ K) : K ≤ P.natDegree := by
  classical
  set R := P.roots.filter (fun a => a ∈ Ioo (0:ℝ) 1) with hR
  have hRle : R ≤ P.roots := Multiset.filter_le _ _
  obtain ⟨P1, hP1⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hP R).2 hRle
  set Pr := (R.map fun a => X - C a).prod with hPr
  have hPr0 : Pr ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hP10 : P1 ≠ 0 := by rintro rfl; exact hP (by simpa using hP1)
  have hroot : ∀ y ∈ Ioo (0:ℝ) 1, P1.eval y ≠ 0 := by
    intro y hy h0
    have h1 : P.roots = R + P1.roots := by
      rw [hP1, roots_mul (mul_ne_zero hPr0 hP10), hPr, roots_multiset_prod_X_sub_C]
    have h2 : Multiset.count y R = Multiset.count y P.roots := by
      rw [hR, Multiset.count_filter_of_pos hy]
    have h3 : 0 < Multiset.count y P1.roots :=
      Multiset.count_pos.2 ((mem_roots hP10).2 h0)
    have h4 := congrArg (Multiset.count y) h1
    rw [Multiset.count_add] at h4
    omega
  obtain ⟨s, hs, hsign⟩ := constant_sign_of_no_root P1 hroot
  have hprod : (R.map fun a => C a - X).prod = C ((-1) ^ Multiset.card R) * Pr := by
    rw [hPr]
    induction R using Multiset.induction with
    | empty => simp
    | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ, map_mul,
        map_neg, map_one]
      ring
  set V := q * P1 * Pr ^ 2 with hV
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hq (1/2) (by constructor <;> norm_num)
    simp at this
  have hsV : C s * V ≠ 0 := by
    have : s ≠ 0 := by rintro rfl; simp at hs
    exact mul_ne_zero (C_ne_zero.2 this) (mul_ne_zero (mul_ne_zero hq0 hP10) (pow_ne_zero _ hPr0))
  have hVpos : ∀ S, 0 < lap (C s * V) S := by
    refine lap_pos hsV fun y hy => ?_
    have h1 := hsign y hy
    have h2 := (hq y hy).le
    have h3 : (C s * V).eval y = q.eval y * (s * P1.eval y) * (Pr.eval y) ^ 2 := by
      simp only [hV, eval_mul, eval_C, eval_pow]; ring
    rw [h3]
    exact mul_nonneg (mul_nonneg h2 h1) (sq_nonneg _)
  have h5 := hasZeros_lap_prod R (q * P) h
  have h6 : q * P * (R.map fun a => C a - X).prod = C ((-1) ^ Multiset.card R) * V := by
    rw [hprod, hV, hP1]; ring
  rw [h6] at h5
  have h7 : K - Multiset.card R = 0 := by
    by_contra hne
    obtain ⟨z, -, hz⟩ := (h5.le (show 0 + 1 ≤ K - Multiset.card R by omega)).exists_zero
    have h8 := hVpos z
    rw [lap_C_mul] at hz h8
    rcases mul_eq_zero.1 hz with h9 | h9
    · exact pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0) h9
    · rw [h9, mul_zero] at h8
      exact lt_irrefl _ h8
  have h10 : Multiset.card R ≤ P.natDegree :=
    (Multiset.card_le_card hRle).trans (card_roots' P)
  omega

lemma hasDerivAt_exp_neg (S : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-S)) S := by
  simpa using (hasDerivAt_neg S).exp

/-- Zeros of the derivative form `alpha e^{-S} + beta + lap (X * P)`. -/
lemma zeros_deriv_form {P : ℝ[X]} (hP : P ≠ 0) (α β : ℝ) {K : ℕ}
    (h : HasZeros (fun x => α * Real.exp (-x) + β + lap (X * P) x) univ K) :
    K ≤ P.natDegree + (if α = 0 then 0 else 1) + (if β = 0 then 0 else 1) := by
  -- the last step, with the constant already removed
  have step : ∀ (γ s : ℝ) (a K : ℕ), s ≠ 0 →
      HasZeros (fun x => γ * Real.exp (-x) + lap (C s * (X ^ a * P)) x) univ K →
      K ≤ P.natDegree + (if γ = 0 then 0 else 1) := by
    intro γ s a K hs hz
    have fin : ∀ (b K' : ℕ), HasZeros (lap (C s * ((X ^ a * (1 - X) ^ b) * P))) univ K' →
        K' ≤ P.natDegree := by
      intro b K' hz'
      refine zeros_lap_le (q := X ^ a * (1 - X) ^ b) (fun y hy => ?_) hP ?_
      · have : 0 < 1 - y := by linarith [hy.2]
        have := hy.1
        simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
        positivity
      · have := hz'.mul_left (u := fun _ => s⁻¹) (smoothOn_of (contDiff_lap _) _)
          (smoothOn_of contDiff_const _)
        refine (show (fun x => s⁻¹ * lap (C s * (X ^ a * (1 - X) ^ b * P)) x)
          = lap (X ^ a * (1 - X) ^ b * P) from funext fun x => ?_) ▸ this
        rw [lap_C_mul, inv_mul_cancel_left₀ hs]
    by_cases hγ : γ = 0
    · simp only [hγ, zero_mul, zero_add, ite_true, add_zero] at hz ⊢
      refine fin 0 K ?_
      simpa using hz
    · have hsm : ContDiff ℝ ∞ (fun x => γ * Real.exp (-x) + lap (C s * (X ^ a * P)) x) :=
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).add (contDiff_lap _)
      have h1 := hz.deriv_add_mul (smoothOn_of hsm _) 1
      have e : (fun x => _root_.deriv
            (fun x => γ * Real.exp (-x) + lap (C s * (X ^ a * P)) x) x
            + 1 * (γ * Real.exp (-x) + lap (C s * (X ^ a * P)) x))
          = lap (C s * ((X ^ a * (1 - X) ^ 1) * P)) := by
        funext x
        have hd := ((hasDerivAt_exp_neg x).const_mul γ).fun_add (hasDerivAt_lap (C s * (X ^ a * P)) x)
        rw [hd.deriv]
        have e2 : C s * (X ^ a * (1 - X) ^ 1 * P)
            = C s * (X ^ a * P) + -X * (C s * (X ^ a * P)) := by ring
        rw [e2, lap_add]
        ring
      rw [e] at h1
      have := fin 1 _ h1
      rw [ite_eq_right hγ]
      omega
  by_cases hβ : β = 0
  · have := step α 1 1 K one_ne_zero (by simpa [hβ] using h)
    simp [hβ]
    omega
  · have hsm : ContDiff ℝ ∞ (fun x => α * Real.exp (-x) + β + lap (X * P) x) :=
      ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).add contDiff_const).add
        (contDiff_lap _)
    have h1 := h.deriv (smoothOn_of hsm _)
    have e : _root_.deriv (fun x => α * Real.exp (-x) + β + lap (X * P) x)
        = fun x => -α * Real.exp (-x) + lap (C (-1) * (X ^ 2 * P)) x := by
      funext x
      have hd := (((hasDerivAt_exp_neg x).const_mul α).add_const β).fun_add
        (hasDerivAt_lap (X * P) x)
      rw [hd.deriv]
      have e2 : -X * (X * P) = C (-1) * (X ^ 2 * P) := by
        simp only [map_neg, map_one]; ring
      rw [e2]
      ring
    rw [e] at h1
    have := step (-α) (-1) 2 _ (by norm_num) h1
    simp only [neg_eq_zero] at this
    rw [ite_eq_right hβ]
    omega

lemma one_sub_exp_mul_phi (S y : ℝ) :
    (1 - Real.exp (-S)) * phi S y = 1 - Real.exp (-(S * y)) := by
  rw [phi_eq, ← mul_Eexp S, ← mul_Eexp (S * y)]
  field_simp [(Eexp_pos S).ne']

lemma one_sub_exp_mul_d (S : ℝ) : (1 - Real.exp (-S)) * d S = S := by
  rw [d_eq, ← mul_Eexp S]
  field_simp [(Eexp_pos S).ne']

lemma one_sub_exp_mul_trans (a : ℝ) (P : ℝ[X]) (cd S : ℝ) :
    (1 - Real.exp (-S)) * trans a P cd S
      = a * (1 - Real.exp (-S)) + ((∫ y in (0:ℝ)..1, P.eval y) - lap P S) + cd * S := by
  have h1 : (1 - Real.exp (-S)) * phiInt P.eval S = (∫ y in (0:ℝ)..1, P.eval y) - lap P S := by
    rw [phiInt, lap, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _) (intble P S)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    change (1 - Real.exp (-S)) * (P.eval y * phi S y) = _
    rw [mul_left_comm, one_sub_exp_mul_phi]
    ring
  have h2 := one_sub_exp_mul_d S
  unfold trans
  linear_combination h1 + cd * h2

/-- Theorem 1 in integral form. -/
theorem zeros_trans_le {n : ℕ} (hn : 2 ≤ n) {a cd : ℝ} {P : ℝ[X]} (hdeg : P.natDegree ≤ n - 2)
    (hne : a ≠ 0 ∨ P ≠ 0 ∨ cd ≠ 0) {K : ℕ} (h : HasZeros (trans a P cd) univ K) :
    K + (if a = 0 then 1 else 0) ≤ n - 1 + (if cd = 0 then 0 else 1) := by
  have hsm := smoothOn_of (contDiff_trans a P cd) univ
  have hu : ContDiff ℝ ∞ (fun S : ℝ => 1 - Real.exp (-S)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  have hH := h.mul_vanishing hsm (smoothOn_of hu _) (mem_univ (0:ℝ)) (by simp)
  have hHsm : ContDiff ℝ ∞ (fun S => (1 - Real.exp (-S)) * trans a P cd S) :=
    hu.mul (contDiff_trans a P cd)
  have hH' := hH.deriv (smoothOn_of hHsm _)
  have e : _root_.deriv (fun S => (1 - Real.exp (-S)) * trans a P cd S)
      = fun x => a * Real.exp (-x) + cd + lap (X * P) x := by
    funext x
    rw [show (fun S => (1 - Real.exp (-S)) * trans a P cd S)
        = fun S => a * (1 - Real.exp (-S)) + ((∫ y in (0:ℝ)..1, P.eval y) - lap P S) + cd * S
        from funext (one_sub_exp_mul_trans a P cd)]
    have hd := ((((hasDerivAt_exp_neg x).const_sub 1).const_mul a).fun_add
      ((hasDerivAt_lap P x).const_sub (∫ y in (0:ℝ)..1, P.eval y))).fun_add
      ((hasDerivAt_id x).const_mul cd)
    simp only [id_eq] at hd
    rw [hd.deriv, neg_mul X P, lap_neg]
    ring
  rw [e, Nat.add_sub_cancel] at hH'
  by_cases hP : P = 0
  · have hlap : ∀ x, lap (X * P) x = 0 := by simp [hP, lap]
    simp only [hlap, add_zero] at hH'
    have hne' : a ≠ 0 ∨ cd ≠ 0 := by
      rcases hne with h | h | h
      exacts [Or.inl h, absurd hP h, Or.inr h]
    by_cases ha : a = 0
    · have hcd : cd ≠ 0 := hne'.resolve_left (not_not_intro ha)
      have hK : K = 0 := by
        by_contra hK
        obtain ⟨z, -, hz⟩ := (hH'.le (show 0 + 1 ≤ K by omega)).exists_zero
        exact hcd (by simpa [ha] using hz)
      rw [ite_eq_left ha, ite_eq_right hcd]; omega
    by_cases hcd : cd = 0
    · have hK : K = 0 := by
        by_contra hK
        obtain ⟨z, -, hz⟩ := (hH'.le (show 0 + 1 ≤ K by omega)).exists_zero
        rw [hcd, add_zero] at hz
        exact mul_ne_zero ha (Real.exp_pos _).ne' hz
      rw [ite_eq_right ha, ite_eq_left hcd]; omega
    · have hsm' : ContDiff ℝ ∞ (fun x => a * Real.exp (-x) + cd) :=
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).add contDiff_const
      have h1 := hH'.deriv (smoothOn_of hsm' _)
      have e1 : _root_.deriv (fun x => a * Real.exp (-x) + cd) = fun x => -a * Real.exp (-x) := by
        funext x
        rw [(((hasDerivAt_exp_neg x).const_mul a).add_const cd).deriv]; ring
      rw [e1] at h1
      have hK : K - 1 = 0 := by
        by_contra hK
        obtain ⟨z, -, hz⟩ := (h1.le (show 0 + 1 ≤ K - 1 by omega)).exists_zero
        exact mul_ne_zero (neg_ne_zero.2 ha) (Real.exp_pos _).ne' hz
      rw [ite_eq_right ha, ite_eq_right hcd]; omega
  · have := zeros_deriv_form hP a cd hH'
    split_ifs at this ⊢ <;> omega

/-! ## 6. The combinations of `1, g_1, ..., g_{n-1}, d` -/

/-- The data functions: the constant `1` (index `0`) and `g_1, ..., g_{n-1}`. -/
noncomputable def basis (n : ℕ) (i : Fin n) : EReal → ℝ :=
  if (i:ℕ) = 0 then fun _ => 1 else lethalZero (g n i)

/-- The linear combination `sum_i c_i u_i + c_d D`. -/
noncomputable def comb {N : ℕ} (u : Fin N → EReal → ℝ) (D : EReal → ℝ) (c : Fin N → ℝ) (cd : ℝ)
    (S : EReal) : ℝ := (∑ i, c i * u i S) + cd * D S

/-- The Bernstein density of a combination of `g_1, ..., g_{n-1}`. -/
noncomputable def dens (n : ℕ) (c : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, if (i:ℕ) = 0 then 0
    else C (c i * n.choose i) * ((1 - X) ^ ((i:ℕ) - 1) * X ^ (n - (i:ℕ) - 1))

lemma comb_basis_coe {n : ℕ} [NeZero n] (c : Fin n → ℝ) (cd : ℝ) (x : ℝ) :
    comb (basis n) (lethalZero d) c cd (x : EReal) = trans (c 0) (dens n c) cd x := by
  unfold comb trans
  rw [lethalZero_coe]
  congr 1
  have h0 : c 0 = ∑ i : Fin n, if (i:ℕ) = 0 then c i else 0 := by
    simp [Fin.val_eq_zero_iff]
  have h1 : phiInt (dens n c).eval x
      = ∑ i : Fin n, if (i:ℕ) = 0 then 0 else c i * g n i x := by
    unfold phiInt dens
    simp only [eval_finsetSum, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split
      · simp
      · rw [g_eq_phiInt]
        rw [← mul_assoc (c i), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
        ring
    · intro i _
      exact ((Polynomial.continuous _).mul (continuous_phi x)).intervalIntegrable _ _
  rw [h0, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold basis
  split <;> simp

lemma comb_basis_bot {n : ℕ} [NeZero n] (c : Fin n → ℝ) (cd : ℝ) :
    comb (basis n) (lethalZero d) c cd ⊥ = c 0 := by
  unfold comb
  rw [lethalZero_bot, mul_zero, add_zero, Finset.sum_eq_single 0]
  · simp [basis]
  · intro i _ hi
    have : (i:ℕ) ≠ 0 := by simpa [Fin.val_eq_zero_iff] using hi
    simp [basis, this]
  · simp

lemma natDegree_dens_le {n : ℕ} (c : Fin n → ℝ) : (dens n c).natDegree ≤ n - 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  split
  · simp
  next hi =>
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 : ((1 - X : ℝ[X]) ^ ((i:ℕ) - 1)).natDegree ≤ (i:ℕ) - 1 := by
      refine natDegree_pow_le.trans ?_
      have : (1 - X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left ((i:ℕ) - 1) this
    have h2 := natDegree_X_pow_le (R := ℝ) (n - (i:ℕ) - 1)
    have := i.isLt
    omega

lemma bernstein_indep (m : ℕ) (b : ℕ → ℝ)
    (h : ∑ j ∈ Finset.range (m+1), C (b j) * ((1 - X) ^ j * X ^ (m - j)) = 0) :
    ∀ j ≤ m, b j = 0 := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using h
  | succ m ih =>
    have hlast : b (m+1) = 0 := by
      have h0 := congrArg (eval 0) h
      rw [eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero] at h0
      · simpa using h0
      · intro j hj
        have : m + 1 - j ≠ 0 := by
          have := Finset.mem_range.1 hj; omega
        simp [zero_pow this]
    have h1 : X * ∑ j ∈ Finset.range (m+1), C (b j) * ((1 - X) ^ j * X ^ (m - j)) = 0 := by
      rw [Finset.sum_range_succ, hlast] at h
      simp only [map_zero, zero_mul, add_zero] at h
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : m + 1 - j = (m - j) + 1 := by
        have := Finset.mem_range.1 hj; omega
      rw [this, pow_succ]; ring
    intro j hj
    rcases Nat.lt_or_ge j (m+1) with hj' | hj'
    · exact ih ((mul_eq_zero.1 h1).resolve_left X_ne_zero) j (by omega)
    · obtain rfl : j = m + 1 := by omega
      exact hlast

lemma dens_eq_zero {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ} (h : dens n c = 0) :
    ∀ i : Fin n, (i:ℕ) ≠ 0 → c i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set b : ℕ → ℝ := fun j => if hj : j + 1 < m + 2 then c ⟨j+1, hj⟩ * (m+2).choose (j+1) else 0
    with hb
  have h1 : ∑ j ∈ Finset.range (m+1), C (b j) * ((1 - X) ^ j * X ^ (m - j)) = 0 := by
    rw [← h, dens, Fin.sum_univ_succ (n := m + 1)]
    simp only [Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.add_one_ne_zero, ite_false]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j:ℕ) + 1 < m + 2 := by have := j.isLt; omega
    have e1 : (j:ℕ) + 1 - 1 = j := by omega
    have e2 : m + 2 - ((j:ℕ) + 1) - 1 = m - j := by omega
    rw [e1, e2, hb]
    simp only [dite_eq_left hj]
    rfl
  intro i hi
  have hi' := i.isLt
  have h2 := bernstein_indep m b h1 ((i:ℕ) - 1) (by omega)
  have hj : (i:ℕ) - 1 + 1 < m + 2 := by omega
  have e : (⟨(i:ℕ) - 1 + 1, hj⟩ : Fin (m+2)) = i := Fin.ext (by simp; omega)
  have e2 : (i:ℕ) - 1 + 1 = i := by omega
  simp only [hb, dite_eq_left hj, e2] at h2
  have h3 : ((m+2).choose (i:ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hi'.le).ne'
  exact (mul_eq_zero.1 h2).resolve_right h3

/-- **Theorem 1.** A nonzero combination of `1, g_1, ..., g_{n-1}, d` has at most `n` zeros on
`[-inf, inf)`, counted with multiplicity at finite points (`Z` with orders `ν`); without `d`
(`cd = 0`) at most `n - 1`. -/
theorem zeros_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : Fin n → ℝ) (cd : ℝ) (hne : c ≠ 0 ∨ cd ≠ 0)
    (Z : Finset ℝ) (ν : ℝ → ℕ)
    (hZ : ∀ z ∈ Z, ∀ k < ν z,
      iteratedDeriv k (fun x : ℝ => comb (basis n) (lethalZero d) c cd x) z = 0) :
    (∑ z ∈ Z, ν z) + (if comb (basis n) (lethalZero d) c cd ⊥ = 0 then 1 else 0)
      ≤ n - 1 + (if cd = 0 then 0 else 1) := by
  rw [comb_basis_bot]
  simp only [comb_basis_coe] at hZ
  refine zeros_trans_le hn (natDegree_dens_le c) ?_ ⟨Z, ν, subset_univ _, hZ, le_rfl⟩
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨h0, hP, hcd⟩ := hcon
  have hc : c = 0 := by
    funext i
    by_cases hi : (i:ℕ) = 0
    · rw [Fin.val_eq_zero_iff] at hi; subst hi; exact h0
    · exact dens_eq_zero hn hP i hi
  exact (hne.resolve_left (not_not_intro hc)) hcd

/-! ## 7. Distributions of fitness effects and the moment cone -/

/-- A DFE on `[-inf, T]`: a finite positive measure on the extended reals with no mass above `T`. -/
def IsDFE (T : ℝ) (μ : Measure EReal) : Prop := IsFiniteMeasure μ ∧ μ (Ioi (T:EReal)) = 0

/-- The data of a DFE: the integrals of the data functions `u i`. -/
noncomputable def moments {N : ℕ} (u : Fin N → EReal → ℝ) (μ : Measure EReal) : Fin N → ℝ :=
  fun i => ∫ S, u i S ∂μ

/-- The moment cone over `[-inf, T]`. -/
def momentCone {N : ℕ} (u : Fin N → EReal → ℝ) (T : ℝ) : Set (Fin N → ℝ) :=
  {v | ∃ μ, IsDFE T μ ∧ moments u μ = v}

/-- Index of a support: endpoint atoms (`-inf` and `T`) count 1, interior atoms count 2. -/
noncomputable def indexOf (T : ℝ) (Z : Finset EReal) : ℕ :=
  ∑ z ∈ Z, if z = ⊥ ∨ z = (T:EReal) then 1 else 2

/-- `μ` is atomic, and its atoms are exactly the points of `Z`, all in `[-inf, T]`. -/
def AtomicOn (T : ℝ) (μ : Measure EReal) (Z : Finset EReal) : Prop :=
  (∀ z ∈ Z, z ≤ (T:EReal)) ∧ (∀ z ∈ Z, μ {z} ≠ 0) ∧ μ (↑Z : Set EReal)ᶜ = 0

/-- `μ` has data `v` and divergence `y`, has its atoms at `Z`, and is the only such DFE. -/
def ExtremalDFE {N : ℕ} (T : ℝ) (u : Fin N → EReal → ℝ) (D : EReal → ℝ) (v : Fin N → ℝ) (y : ℝ)
    (Z : Finset EReal) : Prop :=
  ∃ μ, IsDFE T μ ∧ moments u μ = v ∧ ∫ S, D S ∂μ = y ∧ AtomicOn T μ Z ∧
    ∀ μ', IsDFE T μ' → moments u μ' = v → ∫ S, D S ∂μ' = y → μ' = μ

/-- What the general argument needs from the functions `u i` and `D`. `zeros` is the extended
Chebyshev property (endpoints `-inf` and `T` counted once), `orient` fixes the sign of `D` against
the span of the `u i`. -/
structure ChebSystem {N : ℕ} (T : ℝ) (u : Fin N → EReal → ℝ) (D : EReal → ℝ) : Prop where
  pos : 0 < N
  cont : ∀ i, ContinuousOn (u i) (Iic (T:EReal))
  contD : ContinuousOn D (Iic (T:EReal))
  smooth : ∀ i, ContDiff ℝ ∞ fun x : ℝ => u i x
  smoothD : ContDiff ℝ ∞ fun x : ℝ => D x
  one : ∀ i : Fin N, (i:ℕ) = 0 → ∀ S, u i S = 1
  zeros : ∀ (c : Fin N → ℝ) (cd : ℝ), c ≠ 0 ∨ cd ≠ 0 → ∀ (Z : Finset ℝ) (ν : ℝ → ℕ),
    (∀ z ∈ Z, z < T) →
    (∀ z ∈ Z, ∀ k < ν z, iteratedDeriv k (fun x : ℝ => comb u D c cd x) z = 0) →
    (∑ z ∈ Z, ν z) + (if comb u D c cd ⊥ = 0 then 1 else 0)
      + (if comb u D c cd (T:EReal) = 0 then 1 else 0) + (if cd = 0 then 1 else 0) ≤ N
  orient : ∀ (c : Fin N → ℝ) (I : Finset ℝ),
    (∀ x ∈ I, x < T ∧ comb u D c 1 x = 0 ∧ deriv (fun y : ℝ => comb u D c 1 y) x = 0) →
    N ≤ 2 * I.card + (if comb u D c 1 ⊥ = 0 then 1 else 0)
      + (if comb u D c 1 (T:EReal) = 0 then 1 else 0) →
    ((∀ S ≤ (T:EReal), 0 ≤ comb u D c 1 S) → comb u D c 1 (T:EReal) ≠ 0) ∧
    ((∀ S ≤ (T:EReal), comb u D c 1 S ≤ 0) → comb u D c 1 (T:EReal) = 0)

/-- Compactness of the convex hull of a compact set in finite dimension. -/
lemma isCompact_convexHull' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · simp
  set m := Module.finrank ℝ E + 1 with hm
  set Δ : Set (Fin m → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} with hΔ
  have hΔc : IsCompact Δ := by
    have hcl : IsClosed Δ := by
      have : Δ = (⋂ j, {w | 0 ≤ w j}) ∩ {w | ∑ j, w j = 1} := by
        ext w; simp [hΔ, Set.mem_iInter]
      rw [this]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
    refine (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
      hcl fun w hw j _ => ⟨hw.1 j, ?_⟩
    calc w j ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
      _ = 1 := hw.2
  have key : convexHull ℝ s = (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i, p.1 i • p.2 i) ''
      (Δ ×ˢ univ.pi fun _ => s) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
        rw [Fintype.card_fin]
        exact hai.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      set w' := Function.extend e w 0 with hw'
      set z' := Function.extend e z (fun _ => z0) with hz'
      have hwe : ∀ i, w' (e i) = w i := fun i => e.injective.extend_apply _ _ _
      have hze : ∀ i, z' (e i) = z i := fun i => e.injective.extend_apply _ _ _
      have h0 : ∀ j, j ∉ range e → w' j = 0 := fun j hj => by
        rw [hw', Function.extend_apply' _ _ _ (by simpa using hj)]; rfl
      refine ⟨(w', z'), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          change 0 ≤ w' (e i)
          rw [hwe]; exact (hw i).le
        · exact (h0 j hj).ge
      · change ∑ j, w' j = 1
        rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w w' h0 fun i => (hwe i).symm).symm
      · change z' j ∈ s
        by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hze]; exact hz (mem_range_self i)
        · rw [hz', Function.extend_apply' _ _ _ (by simpa using hj)]; exact hz0
      · symm
        refine Fintype.sum_of_injective e e.injective (fun i => w i • z i)
          (fun j => w' j • z' j) (fun j hj => ?_) fun i => ?_
        · change w' j • z' j = 0
          rw [h0 j hj, zero_smul]
        · rw [hwe, hze]
    · rintro x ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (mem_univ i))
  rw [key]
  refine (hΔc.prod (isCompact_univ_pi fun _ => hs)).image ?_
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-- A continuous function on `(-inf, t)` which keeps a strict sign on a punctured neighbourhood
of each of its zeros does not change sign. -/
lemma sign_const_of_even_zeros {f : ℝ → ℝ} {t : ℝ} (hc : ContinuousOn f (Iio t))
    (hb : ∀ b < t, f b = 0 → ∃ s : ℝ, ∀ᶠ y in 𝓝[≠] b, 0 < s * f y) :
    (∀ x < t, 0 ≤ f x) ∨ (∀ x < t, f x ≤ 0) := by
  have hsign : ∀ s : ℝ, IsOpen {x : ℝ | ∀ᶠ y in 𝓝[≠] x, 0 < s * f y} := by
    intro s
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, y ≠ x → 0 < s * f y := eventually_nhdsWithin_iff.1 hx
    filter_upwards [eventually_eventually_nhds.2 h1, h1] with z hz hz1
    rcases eq_or_ne z x with rfl | hne
    · exact hx
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hz, isOpen_ne.mem_nhds hne] with y hy hyne
      exact hy hyne
  set P := {x : ℝ | ∀ᶠ y in 𝓝[≠] x, 0 < 1 * f y} with hP
  set M := {x : ℝ | ∀ᶠ y in 𝓝[≠] x, 0 < (-1) * f y} with hM
  have hdisj : Disjoint P M := by
    rw [Set.disjoint_left]
    intro x h1 h2
    have h1' : ∀ᶠ y in 𝓝[≠] x, 0 < 1 * f y := h1
    have h2' : ∀ᶠ y in 𝓝[≠] x, 0 < (-1) * f y := h2
    obtain ⟨y, hy1, hy2⟩ := (h1'.and h2').exists
    linarith
  have hcover : Iio t ⊆ P ∪ M := by
    intro x hx
    by_cases h0 : f x = 0
    · obtain ⟨s, hs⟩ := hb x hx h0
      rcases lt_trichotomy s 0 with h | h | h
      · refine Or.inr (hs.mono fun y hy => ?_)
        have : f y < 0 := neg_of_mul_pos_right hy h.le
        linarith
      · obtain ⟨y, hy⟩ := hs.exists
        simp [h] at hy
      · refine Or.inl (hs.mono fun y hy => ?_)
        have : 0 < f y := pos_of_mul_pos_right hy h.le
        linarith
    · have hcont : ContinuousAt f x := hc.continuousAt (Iio_mem_nhds hx)
      rcases lt_or_gt_of_ne h0 with h | h
      · refine Or.inr (eventually_nhdsWithin_of_eventually_nhds ?_)
        filter_upwards [hcont.eventually (gt_mem_nhds h)] with y hy
        linarith
      · refine Or.inl (eventually_nhdsWithin_of_eventually_nhds ?_)
        filter_upwards [hcont.eventually (lt_mem_nhds h)] with y hy
        linarith
  have hlim : ∀ x < t, Tendsto f (𝓝[≠] x) (𝓝 (f x)) := fun x hx =>
    (hc.continuousAt (Iio_mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  rcases isPreconnected_Iio.subset_or_subset (hsign 1) (hsign (-1)) hdisj hcover with h | h
  · refine Or.inl fun x hx => ge_of_tendsto (hlim x hx) ((show ∀ᶠ y in 𝓝[≠] x, 0 < 1 * f y from h hx).mono
      fun y hy => ?_)
    linarith
  · refine Or.inr fun x hx => le_of_tendsto (hlim x hx)
      ((show ∀ᶠ y in 𝓝[≠] x, 0 < (-1) * f y from h hx).mono fun y hy => ?_)
    linarith

/-- A zero with vanishing first and nonvanishing second derivative is a strict local extremum. -/
lemma strict_sign_of_double_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ} (h0 : f x = 0)
    (h1 : deriv f x = 0) (h2 : deriv (deriv f) x ≠ 0) :
    ∀ᶠ y in 𝓝[≠] x, 0 < deriv (deriv f) x * f y := by
  set s := deriv (deriv f) x with hs
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf').2
  have hd : ∀ y, HasDerivAt (fun z => s * f z) (s * deriv f y) y := fun y =>
    ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul s
  have hd' : ∀ y, HasDerivAt (fun z => s * deriv f z) (s * deriv (deriv f) y) y := fun y =>
    ((hf'.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul s
  have hpos : ∀ᶠ y in 𝓝 x, 0 < s * deriv (deriv f) y := by
    refine ((hf''.continuous.const_mul s).tendsto x).eventually (lt_mem_nhds ?_)
    rw [← hs]; exact mul_self_pos.2 h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  have hmono : StrictMonoOn (fun z => s * deriv f z) (Metric.ball x δ) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (HasDerivAt.continuousOn fun y _ => hd' y) fun y hy => ?_
    rw [(hd' y).deriv]
    exact hball y (interior_subset hy)
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin]
    with y hy hne
  have hne' : y ≠ x := hne
  have hseg : uIcc x y ⊆ Metric.ball x δ :=
    (convex_ball x δ).ordConnected.uIcc_subset hx hy
  rcases lt_or_gt_of_ne hne' with h | h
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun z => s * f z) (fun z => s * deriv f z)
      h (HasDerivAt.continuousOn fun z _ => hd z) fun z _ => hd z
    have hcb : c ∈ Metric.ball x δ := hseg (by
      rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hc)
    have hneg : s * deriv f c < 0 := by
      have := hmono hcb hx hc.2
      simpa [h1] using this
    rw [hcd, h0, mul_zero, zero_sub, div_neg_iff] at hneg
    rcases hneg with h' | h'
    · linarith [h'.2]
    · linarith [h'.1]
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun z => s * f z) (fun z => s * deriv f z)
      h (HasDerivAt.continuousOn fun z _ => hd z) fun z _ => hd z
    have hcb : c ∈ Metric.ball x δ := hseg (by
      rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hc)
    have hcpos : 0 < s * deriv f c := by
      have := hmono hx hcb hc.1
      simpa [h1] using this
    rw [hcd, h0, mul_zero, sub_zero] at hcpos
    exact (div_pos_iff_of_pos_right (sub_pos.2 h)).1 hcpos

/-! ## 8. The general moment problem for an extended Chebyshev system -/

section Cheb

variable {N : ℕ} {T : ℝ} {u : Fin N → EReal → ℝ} {D : EReal → ℝ}

lemma comb_zero (c : Fin N → ℝ) (S : EReal) : comb u D c 0 S = ∑ i, c i * u i S := by
  simp [comb]

/-- The interior points of a finite subset of `[-inf, T]`. -/
noncomputable def inner' (T : ℝ) (Z : Finset EReal) : Finset ℝ :=
  (Z.filter fun z => ¬(z = ⊥ ∨ z = (T:EReal))).image EReal.toReal

lemma coe_toReal_of_le {z : EReal} (hz : z ≤ (T:EReal)) (hb : z ≠ ⊥) : ((z.toReal : ℝ) : EReal) = z :=
  EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top T) hz) hb

lemma mem_inner' {Z : Finset EReal} (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) {x : ℝ} (hx : x ∈ inner' T Z) :
    (x:EReal) ∈ Z ∧ x < T := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hzZ, hne⟩ := Finset.mem_filter.1 hz
  rw [not_or] at hne
  have h := coe_toReal_of_le (hZ z hzZ) hne.1
  refine ⟨by rwa [h], ?_⟩
  have : (z.toReal : EReal) < (T:EReal) := by
    rw [h]; exact lt_of_le_of_ne (hZ z hzZ) hne.2
  exact_mod_cast this

lemma mem_inner_of {Z : Finset EReal} (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) {z : EReal} (hz : z ∈ Z)
    (hne : ¬(z = ⊥ ∨ z = (T:EReal))) : z.toReal ∈ inner' T Z ∧ ((z.toReal : ℝ) : EReal) = z := by
  refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz, hne⟩), ?_⟩
  rw [not_or] at hne
  exact coe_toReal_of_le (hZ z hz) hne.1

lemma indexOf_eq {Z : Finset EReal} (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) :
    indexOf T Z = Z.card + (inner' T Z).card := by
  have hcard : (inner' T Z).card = (Z.filter fun z => ¬(z = ⊥ ∨ z = (T:EReal))).card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rw [Finset.coe_filter] at ha hb
    have h1 := ha.2; have h2 := hb.2
    rw [not_or] at h1 h2
    rw [← coe_toReal_of_le (hZ a ha.1) h1.1, ← coe_toReal_of_le (hZ b hb.1) h2.1, hab]
  rw [hcard, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z = ⊥ ∨ z = (T:EReal)
  · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
  · rw [ite_eq_right h, ite_eq_left h]

/-- If a nonzero dual polynomial (without `D`) vanishes on a finite set `Z` in `[-inf, T]`, then
`Z` has at most `N - 1` points. -/
lemma card_zeros_le (h : ChebSystem T u D) {c : Fin N → ℝ} (hc : c ≠ 0) (Z : Finset EReal)
    (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) (hz : ∀ z ∈ Z, comb u D c 0 z = 0) : Z.card + 1 ≤ N := by
  have key := h.zeros c 0 (Or.inl hc) (inner' T Z) (fun _ => 1)
    (fun x hx => (mem_inner' hZ hx).2) (fun x hx k hk => by
      obtain rfl : k = 0 := by omega
      simpa using hz _ (mem_inner' hZ hx).1)
  have hsub : Z ⊆ (inner' T Z).image (fun x : ℝ => (x:EReal))
      ∪ ((if comb u D c 0 ⊥ = 0 then {⊥} else ∅)
        ∪ (if comb u D c 0 (T:EReal) = 0 then {(T:EReal)} else ∅)) := by
    intro z hzZ
    by_cases hne : z = ⊥ ∨ z = (T:EReal)
    · rcases hne with rfl | rfl
      · simp [hz _ hzZ]
      · simp [hz _ hzZ]
    · obtain ⟨h1, h2⟩ := mem_inner_of hZ hzZ hne
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h1, h2⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le
    (if comb u D c 0 ⊥ = 0 then ({⊥} : Finset EReal) else ∅)
    (if comb u D c 0 (T:EReal) = 0 then {(T:EReal)} else ∅)
  have h3 := Finset.card_image_le (s := inner' T Z) (f := fun x : ℝ => (x:EReal))
  have h4 : (if comb u D c 0 ⊥ = 0 then ({⊥} : Finset EReal) else ∅).card
      = if comb u D c 0 ⊥ = 0 then 1 else 0 := by split_ifs <;> simp
  have h5 : (if comb u D c 0 (T:EReal) = 0 then ({(T:EReal)} : Finset EReal) else ∅).card
      = if comb u D c 0 (T:EReal) = 0 then 1 else 0 := by split_ifs <;> simp
  rw [Finset.sum_const, smul_eq_mul, mul_one, ite_eq_left rfl] at key
  omega

/-- Values can be prescribed on any set of at most `N` points of `[-inf, T]`. -/
lemma exists_interp (h : ChebSystem T u D) (Z : Finset EReal) (hZ : ∀ z ∈ Z, z ≤ (T:EReal))
    (hcard : Z.card ≤ N) (w : EReal → ℝ) : ∃ c : Fin N → ℝ, ∀ z ∈ Z, comb u D c 0 z = w z := by
  have hinf : Set.Infinite (Iic (T:EReal)) := by
    have : Set.Infinite ((fun x : ℝ => (x:EReal)) '' Iic T) :=
      (Iic_infinite T).image EReal.coe_injective.injOn
    refine this.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 hx
  obtain ⟨Z', hZZ', hZ', hcard'⟩ : ∃ Z' : Finset EReal, Z ⊆ Z' ∧ (∀ z ∈ Z', z ≤ (T:EReal)) ∧
      Z'.card = N := by
    obtain ⟨t, ht, htc⟩ := (hinf.sdiff Z.finite_toSet).exists_subset_card_eq (N - Z.card)
    refine ⟨Z ∪ t, Finset.subset_union_left, fun z hz => ?_, ?_⟩
    · rcases Finset.mem_union.1 hz with hz | hz
      exacts [hZ z hz, (ht hz).1]
    · rw [Finset.card_union_of_disjoint, htc]
      · omega
      · exact Finset.disjoint_left.2 fun a ha hat => (ht hat).2 ha
  let L : (Fin N → ℝ) →ₗ[ℝ] (Z' → ℝ) :=
    { toFun := fun c z => ∑ i, c i * u i z
      map_add' := fun a b => by
        ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext z; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have := card_zeros_le h hne Z' hZ' fun z hz => by
      rw [comb_zero]; exact congrFun hc ⟨z, hz⟩
    omega
  have hsurj : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    simp [hcard']
  obtain ⟨c, hc⟩ := hsurj fun z => w z
  refine ⟨c, fun z hz => ?_⟩
  rw [comb_zero]
  exact congrFun hc ⟨z, hZZ' hz⟩

lemma contDiff_comb (h : ChebSystem T u D) (c : Fin N → ℝ) (cd : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ => comb u D c cd x :=
  (ContDiff.sum fun i _ => contDiff_const.mul (h.smooth i)).add (contDiff_const.mul h.smoothD)

lemma continuousOn_comb (h : ChebSystem T u D) (c : Fin N → ℝ) (cd : ℝ) :
    ContinuousOn (comb u D c cd) (Iic (T:EReal)) :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h.cont i)).add
    (continuousOn_const.mul h.contD)

/-! ### Integrals against a DFE -/

lemma ae_le_of_isDFE {μ : Measure EReal} (hμ : IsDFE T μ) : ∀ᵐ S ∂μ, S ∈ Iic (T:EReal) := by
  rw [ae_iff]
  have : {a : EReal | ¬a ∈ Iic (T:EReal)} = Ioi (T:EReal) := by
    ext a; simp
  rw [this]; exact hμ.2

lemma aesm_of_continuousOn {μ : Measure EReal} (hμ : IsDFE T μ) {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] {f : EReal → E}
    (hf : ContinuousOn f (Iic (T:EReal))) : AEStronglyMeasurable f μ := by
  have := hf.aestronglyMeasurable (μ := μ) measurableSet_Iic
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_le_of_isDFE hμ)] at this

lemma integrable_of_continuousOn {μ : Measure EReal} (hμ : IsDFE T μ) {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] {f : EReal → E}
    (hf : ContinuousOn f (Iic (T:EReal))) : Integrable f μ := by
  have := hμ.1
  obtain ⟨C, hC⟩ := (isClosed_Iic.isCompact (s := Iic (T:EReal))).exists_bound_of_continuousOn hf
  exact Integrable.of_bound (aesm_of_continuousOn hμ hf) C ((ae_le_of_isDFE hμ).mono hC)

lemma integral_comb (h : ChebSystem T u D) {μ : Measure EReal} (hμ : IsDFE T μ) (c : Fin N → ℝ)
    (cd : ℝ) : ∫ S, comb u D c cd S ∂μ = (∑ i, c i * moments u μ i) + cd * ∫ S, D S ∂μ := by
  have hi : ∀ i, Integrable (fun S => c i * u i S) μ := fun i =>
    (integrable_of_continuousOn hμ (h.cont i)).const_mul _
  unfold comb
  rw [integral_add (integrable_finsetSum _ fun i _ => hi i)
    ((integrable_of_continuousOn hμ h.contD).const_mul _), integral_finsetSum _ fun i _ => hi i,
    integral_const_mul]
  simp only [integral_const_mul, moments]

/-- A measure concentrated on a finite set integrates by summation. -/
lemma integral_of_concentrated {μ : Measure EReal} [IsFiniteMeasure μ] {Z : Finset EReal}
    (hμ : μ (↑Z : Set EReal)ᶜ = 0) (f : EReal → ℝ) : ∫ S, f S ∂μ = ∑ z ∈ Z, μ.real {z} * f z := by
  have h : μ.restrict (↑Z : Set EReal) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ)
  conv_lhs => rw [← h]
  rw [setIntegral_finset Z IntegrableOn.finset]
  simp

/-! ### Representing fewer than index `N` puts the data on the boundary -/

/-- For a support of index below `N` there is a nonzero nonnegative dual polynomial on `[-inf, T]`
vanishing on it. -/
lemma exists_nonneg_vanishing (h : ChebSystem T u D) (Z : Finset EReal)
    (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) (hidx : indexOf T Z + 1 ≤ N) :
    ∃ c : Fin N → ℝ, c ≠ 0 ∧ (∀ S ≤ (T:EReal), 0 ≤ comb u D c 0 S) ∧
      ∀ z ∈ Z, comb u D c 0 z = 0 := by
  set I := inner' T Z with hI
  have hidx' : Z.card + I.card + 1 ≤ N := by rw [← indexOf_eq hZ]; exact hidx
  set r := N - 1 - (Z.card + I.card) with hr
  obtain ⟨t0, ht0T, ht0⟩ : ∃ t0 < T, ∀ x ∈ I, x < t0 := by
    set I' := insert (T - 1) I with hI'
    have hne : I'.Nonempty := Finset.insert_nonempty _ _
    have hmax : I'.max' hne < T := by
      rw [Finset.max'_lt_iff]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · linarith
      · exact (mem_inner' hZ hx).2
    refine ⟨(I'.max' hne + T) / 2, by linarith, fun x hx => ?_⟩
    have := I'.le_max' x (Finset.mem_insert_of_mem hx)
    linarith
  -- the sign condition near the right end, for the parameter `ε`
  have main : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Fin N → ℝ, ‖c‖ = 1 ∧ (∀ z ∈ Z, comb u D c 0 z = 0) ∧
      ∀ x : ℝ, x < T - ε * (T - t0) * (r / (r+1)) → 0 ≤ comb u D c 0 x := by
    intro ε hε hε1
    set δ := ε * (T - t0) / (r+1) with hδ
    have hr1 : (0:ℝ) < r + 1 := by positivity
    have hδ0 : 0 < δ := div_pos (mul_pos hε (by linarith)) hr1
    have hτ : T - ε * (T - t0) * (r / (r+1)) = T - δ * r := by
      rw [hδ]; ring
    have hτt0 : t0 < T - δ * r := by
      have h1 : δ * r < δ * (r+1) := mul_lt_mul_of_pos_left (by linarith) hδ0
      have h2 : δ * (r+1) = ε * (T - t0) := by rw [hδ]; field_simp
      have h3 : ε * (T - t0) ≤ T - t0 := mul_le_of_le_one_left (by linarith) hε1
      linarith
    set p : Fin r → ℝ := fun j => T - δ * ((j:ℕ) + 1) with hp
    have hpT : ∀ j, p j < T := fun j => by
      have : 0 < δ * (((j:ℕ):ℝ) + 1) := mul_pos hδ0 (by positivity)
      simp only [hp]; linarith
    have hpτ : ∀ j, T - δ * r ≤ p j := fun j => by
      have : (((j:ℕ):ℝ) + 1) ≤ r := by exact_mod_cast j.isLt
      have := mul_le_mul_of_nonneg_left this hδ0.le
      simp only [hp]; linarith
    have hpinj : Function.Injective p := fun a b hab => by
      simp only [hp, sub_right_inj] at hab
      have h1 := mul_left_cancel₀ hδ0.ne' hab
      exact Fin.ext (by exact_mod_cast add_right_cancel h1)
    let L : (Fin N → ℝ) →ₗ[ℝ] ((Z ⊕ Fin r ⊕ I) → ℝ) :=
      { toFun := fun c => Sum.elim (fun z => ∑ i, c i * u i z)
          (Sum.elim (fun j => ∑ i, c i * u i (p j : ℝ))
            (fun x => ∑ i, c i * deriv (fun y : ℝ => u i y) x))
        map_add' := fun a b => by
          ext (z | j | x) <;> simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s a => by
          ext (z | j | x) <;> simp [Finset.mul_sum, mul_assoc] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe,
        Fintype.card_fin]
      omega
    obtain ⟨c0, hc0, hc0ne⟩ := (Submodule.ne_bot_iff _).1 hker
    set c := ‖c0‖⁻¹ • c0 with hc
    have hn0 : ‖c0‖ ≠ 0 := norm_ne_zero_iff.2 hc0ne
    have hcn : ‖c‖ = 1 := by
      rw [hc, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
    have hcne : c ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
    have hLc : L c = 0 := by
      rw [hc, map_smul, LinearMap.mem_ker.1 hc0, smul_zero]
    set F := fun x : ℝ => comb u D c 0 x with hF
    have hFs : ContDiff ℝ ∞ F := contDiff_comb h c 0
    have hZ0 : ∀ z ∈ Z, comb u D c 0 z = 0 := fun z hz => by
      rw [comb_zero]; exact congrFun hLc (Sum.inl ⟨z, hz⟩)
    have hp0 : ∀ j, F (p j) = 0 := fun j => by
      simp only [hF, comb_zero]; exact congrFun hLc (Sum.inr (Sum.inl j))
    have hI0 : ∀ x ∈ I, F x = 0 := fun x hx => hZ0 _ (mem_inner' hZ hx).1
    have hd0 : ∀ x ∈ I, deriv F x = 0 := fun x hx => by
      have e : F = fun y : ℝ => ∑ i, c i * u i y := funext fun y => comb_zero _ _
      have : HasDerivAt F (∑ i, c i * deriv (fun y : ℝ => u i y) x) x := by
        rw [e]
        exact HasDerivAt.fun_sum fun i _ =>
          (((h.smooth i).differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (c i)
      rw [this.deriv]
      exact congrFun hLc (Sum.inr (Sum.inr ⟨x, hx⟩))
    -- the multiplicity count
    have count : ∀ (W : Finset ℝ) (ν : ℝ → ℕ), (∀ z ∈ W, z < T) →
        (∀ z ∈ W, ∀ k < ν z, iteratedDeriv k F z = 0) →
        (∑ z ∈ W, ν z) ≤ 2 * I.card + r := by
      intro W ν hW hν
      have key := h.zeros c 0 (Or.inl hcne) W ν hW hν
      have hb : (if (⊥:EReal) ∈ Z then 1 else 0) ≤ (if comb u D c 0 ⊥ = 0 then 1 else 0 : ℕ) := by
        split_ifs with h1 h2
        exacts [le_rfl, absurd (hZ0 _ h1) h2, Nat.zero_le _, le_rfl]
      have ht : (if (T:EReal) ∈ Z then 1 else 0) ≤
          (if comb u D c 0 (T:EReal) = 0 then 1 else 0 : ℕ) := by
        split_ifs with h1 h2
        exacts [le_rfl, absurd (hZ0 _ h1) h2, Nat.zero_le _, le_rfl]
      have hcard : Z.card ≤ I.card + (if (⊥:EReal) ∈ Z then 1 else 0)
          + (if (T:EReal) ∈ Z then 1 else 0) := by
        have hsub : Z ⊆ I.image (fun x : ℝ => (x:EReal))
            ∪ ((if (⊥:EReal) ∈ Z then {⊥} else ∅)
              ∪ (if (T:EReal) ∈ Z then {(T:EReal)} else ∅)) := by
          intro z hz
          by_cases hne : z = ⊥ ∨ z = (T:EReal)
          · rcases hne with rfl | rfl <;> simp [hz]
          · obtain ⟨h1, h2⟩ := mem_inner_of hZ hz hne
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h1, h2⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le
          (if (⊥:EReal) ∈ Z then ({⊥} : Finset EReal) else ∅)
          (if (T:EReal) ∈ Z then {(T:EReal)} else ∅)
        have h3 := Finset.card_image_le (s := I) (f := fun x : ℝ => (x:EReal))
        have h4 : (if (⊥:EReal) ∈ Z then ({⊥} : Finset EReal) else ∅).card
            = if (⊥:EReal) ∈ Z then 1 else 0 := by split_ifs <;> simp
        have h5 : (if (T:EReal) ∈ Z then ({(T:EReal)} : Finset EReal) else ∅).card
            = if (T:EReal) ∈ Z then 1 else 0 := by split_ifs <;> simp
        omega
      rw [ite_eq_left rfl] at key
      omega
    set J := Finset.univ.image p with hJ
    have hJc : J.card = r := by
      rw [hJ, Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin]
    have hIJ : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hxJ
      have h1 := ht0 _ hxI
      have h2 := hpτ j
      linarith
    have hIJT : ∀ z ∈ I ∪ J, z < T := fun z hz => by
      rcases Finset.mem_union.1 hz with hz | hz
      · exact (mem_inner' hZ hz).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
        exact hpT j
    have hsum : ∀ (g : ℝ → ℕ), (∀ z ∈ I, g z = 2) → (∀ z ∈ J, g z = 1) →
        ∑ z ∈ I ∪ J, g z = 2 * I.card + r := fun g h1 h2 => by
      rw [Finset.sum_union hIJ, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
      simp [hJc, mul_comm]
    have hval : ∀ z ∈ I ∪ J, F z = 0 := fun z hz => by
      rcases Finset.mem_union.1 hz with hz | hz
      · exact hI0 z hz
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
        exact hp0 j
    have hsecond : ∀ x ∈ I, deriv (deriv F) x ≠ 0 := by
      intro x hx h2
      set ν : ℝ → ℕ := fun z => if z = x then 3 else if z ∈ I then 2 else 1 with hν
      have := count (I ∪ J) ν hIJT fun z hz k hk => by
        simp only [hν] at hk
        have h0 := hval z hz
        split_ifs at hk with h3 h4
        · subst h3
          rcases k with _ | _ | _ | k
          · simpa using h0
          · rw [iteratedDeriv_one]; exact hd0 z hx
          · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2
          · omega
        · rcases k with _ | _ | k
          · simpa using h0
          · rw [iteratedDeriv_one]; exact hd0 z h4
          · omega
        · obtain rfl : k = 0 := by omega
          simpa using h0
      have hlt : ∑ z ∈ I ∪ J, (fun z => if z ∈ I then 2 else 1) z < ∑ z ∈ I ∪ J, ν z := by
        refine Finset.sum_lt_sum (fun z _ => ?_) ⟨x, Finset.mem_union_left _ hx, ?_⟩
        · simp only [hν]
          split_ifs <;> omega
        · simp [hν, hx]
      rw [hsum _ (fun z hz => ite_eq_left hz)
        (fun z hz => ite_eq_right (Finset.disjoint_right.1 hIJ hz))] at hlt
      omega
    have hzeros : ∀ y < T - δ * r, F y = 0 → y ∈ I := by
      intro y hy hy0
      by_contra hyI
      have hyJ : y ∉ J := fun hyJ => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hyJ
        have := hpτ j
        linarith
      have hyIJ : y ∉ I ∪ J := by simp [hyI, hyJ]
      have hyT : y < T := by
        have : 0 ≤ δ * r := mul_nonneg hδ0.le (Nat.cast_nonneg r)
        linarith
      set ν : ℝ → ℕ := fun z => if z ∈ I then 2 else 1 with hν
      have := count (insert y (I ∪ J)) ν (fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [hyT, hIJT z hz]) fun z hz k hk => by
        simp only [hν] at hk
        have h0 : F z = 0 := by
          rcases Finset.mem_insert.1 hz with rfl | hz
          exacts [hy0, hval z hz]
        split_ifs at hk with h4
        · rcases k with _ | _ | k
          · simpa using h0
          · rw [iteratedDeriv_one]; exact hd0 z h4
          · omega
        · obtain rfl : k = 0 := by omega
          simpa using h0
      rw [Finset.sum_insert hyIJ, hsum ν (fun z hz => ite_eq_left hz)
        (fun z hz => ite_eq_right (Finset.disjoint_right.1 hIJ hz))] at this
      simp only [hν, ite_eq_right hyI] at this
      omega
    have hsign := sign_const_of_even_zeros (f := F) (t := T - δ * r) hFs.continuous.continuousOn
      fun b hbt hb0 => by
        have hbI := hzeros b hbt hb0
        exact ⟨_, strict_sign_of_double_zero hFs hb0 (hd0 b hbI) (hsecond b hbI)⟩
    rw [hτ]
    rcases hsign with hs | hs
    · exact ⟨c, hcn, hZ0, hs⟩
    · have hneg : ∀ S, comb u D (-c) 0 S = -comb u D c 0 S := fun S => by
        simp [comb_zero, neg_mul]
      refine ⟨-c, by rw [norm_neg, hcn], fun z hz => by rw [hneg, hZ0 z hz, neg_zero],
        fun x hx => ?_⟩
      rw [hneg]
      exact neg_nonneg.2 (hs x hx)
  have hε : ∀ n : ℕ, (0:ℝ) < 1/((n:ℝ)+1) ∧ (1:ℝ)/((n:ℝ)+1) ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  choose c hcn hcZ hcpos using fun n : ℕ => main _ (hε n).1 (hε n).2
  obtain ⟨a, ha, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : Fin N → ℝ) 1).tendsto_subseq
    (x := c) fun n => by simp [hcn n]
  have han : ‖a‖ = 1 := by simpa using ha
  have hval : ∀ S, Tendsto (fun n => comb u D (c (ψ n)) 0 S) atTop (𝓝 (comb u D a 0 S)) := by
    intro S
    simp only [comb_zero]
    exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hlim i).mul_const _
  have hbelow : ∀ x : ℝ, x < T → 0 ≤ comb u D a 0 x := by
    intro x hx
    have hτlim : Tendsto (fun n : ℕ => T - 1/((ψ n : ℝ)+1) * (T - t0) * (r / (r+1)))
        atTop (𝓝 T) := by
      have h0 : Tendsto (fun n : ℕ => 1/((ψ n : ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
      have := (h0.mul_const (T - t0)).mul_const ((r:ℝ) / (r+1))
      simpa using tendsto_const_nhds.sub this
    refine ge_of_tendsto (hval x) ?_
    filter_upwards [hτlim.eventually (lt_mem_nhds hx)] with n hn
    exact hcpos (ψ n) x hn
  have hcont := continuousOn_comb h a 0
  have hmaps : ∀ x : ℝ, x < T → (x:EReal) ∈ Iic (T:EReal) := fun x hx =>
    EReal.coe_le_coe_iff.2 hx.le
  have hlimit : ∀ (S : EReal), S ≤ (T:EReal) → ∀ l : Filter ℝ, l.NeBot → (∀ᶠ x in l, x < T) →
      Tendsto (fun x : ℝ => (x:EReal)) l (𝓝 S) → 0 ≤ comb u D a 0 S := by
    intro S hS l _ hev ht
    refine ge_of_tendsto (((hcont S hS).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, hev.mono hmaps⟩)) (hev.mono hbelow)
  refine ⟨a, ?_, ?_, fun z hz => ?_⟩
  · intro h0; rw [h0, norm_zero] at han; exact zero_ne_one han
  · intro S hS
    induction S with
    | bot =>
      exact hlimit ⊥ bot_le atBot inferInstance (eventually_lt_atBot T)
        EReal.tendsto_coe_atBot
    | coe x =>
      have hxT : x ≤ T := EReal.coe_le_coe_iff.1 hS
      rcases hxT.lt_or_eq with hx | hx
      · exact hbelow x hx
      · subst hx
        exact hlimit _ le_rfl (𝓝[<] x) inferInstance self_mem_nhdsWithin
          ((continuous_coe_real_ereal.tendsto x).mono_left nhdsWithin_le_nhds)
    | top => exact absurd (top_le_iff.1 hS) (EReal.coe_ne_top T)
  · refine tendsto_nhds_unique (hval z) ?_
    simp only [hcZ _ z hz]
    exact tendsto_const_nhds

/-- Data represented by a DFE whose support has index below `N` are not interior. -/
lemma le_indexOf_of_interior (h : ChebSystem T u D) {μ : Measure EReal} (hμ : IsDFE T μ)
    {Z : Finset EReal} (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) (hμZ : μ (↑Z : Set EReal)ᶜ = 0)
    (hv : moments u μ ∈ interior (momentCone u T)) : N ≤ indexOf T Z := by
  by_contra hlt
  obtain ⟨c, hc, hpos, hzero⟩ := exists_nonneg_vanishing h Z hZ (by omega)
  have := hμ.1
  have h0 : ∑ i, c i * moments u μ i = 0 := by
    have := integral_comb h hμ c 0
    rw [zero_mul, add_zero] at this
    rw [← this, integral_of_concentrated hμZ]
    exact Finset.sum_eq_zero fun z hz => by rw [hzero z hz, mul_zero]
  have hcont : Tendsto (fun e : ℝ => moments u μ - e • c) (𝓝[>] 0) (𝓝 (moments u μ)) := by
    have : Continuous fun e : ℝ => moments u μ - e • c := by fun_prop
    have h1 := this.tendsto 0
    simp only [zero_smul, sub_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, he0⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hv)).and
    self_mem_nhdsWithin).exists
  have he0' : 0 < e := he0
  obtain ⟨ν, hν, hνm⟩ := he
  have h1 : 0 ≤ ∑ i, c i * moments u ν i := by
    have h2 := integral_comb h hν c 0
    rw [zero_mul, add_zero] at h2
    rw [← h2]
    exact integral_nonneg_of_ae ((ae_le_of_isDFE hν).mono fun S hS => hpos S hS)
  rw [hνm] at h1
  have h3 : ∑ i, c i * (moments u μ - e • c) i = -(e * ∑ i, c i ^ 2) := by
    calc ∑ i, c i * (moments u μ - e • c) i
        = ∑ i, c i * moments u μ i - e * ∑ i, c i ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = -(e * ∑ i, c i ^ 2) := by rw [h0, zero_sub]
  rw [h3] at h1
  have h4 : 0 < ∑ i, c i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have := mul_pos he0' h4
  linarith

end Cheb

/-! ## 9. The two extreme DFEs -/

section Cheb

open scoped Pointwise

variable {N : ℕ} {T : ℝ} {u : Fin N → EReal → ℝ} {D : EReal → ℝ}

/-- The data curve. -/
def curve (u : Fin N → EReal → ℝ) (D : EReal → ℝ) (S : EReal) : (Fin N → ℝ) × ℝ :=
  (fun i => u i S, D S)

/-- The compact base of the cone. -/
def base (T : ℝ) (u : Fin N → EReal → ℝ) (D : EReal → ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  convexHull ℝ (curve u D '' Iic (T:EReal))

/-- The cone of all pairs (data, divergence). -/
def cone' (T : ℝ) (u : Fin N → EReal → ℝ) (D : EReal → ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ base T u D, p = r • q}

lemma continuousOn_curve (h : ChebSystem T u D) : ContinuousOn (curve u D) (Iic (T:EReal)) :=
  (continuousOn_pi.2 h.cont).prodMk h.contD

lemma isCompact_base (h : ChebSystem T u D) : IsCompact (base T u D) :=
  isCompact_convexHull' ((isClosed_Iic.isCompact).image_of_continuousOn (continuousOn_curve h))

lemma curve_mem_base {S : EReal} (hS : S ≤ (T:EReal)) : curve u D S ∈ base T u D :=
  subset_convexHull ℝ _ ⟨S, hS, rfl⟩

lemma curve_mem_cone {S : EReal} (hS : S ≤ (T:EReal)) : curve u D S ∈ cone' T u D :=
  ⟨1, zero_le_one, _, curve_mem_base hS, (one_smul ℝ _).symm⟩

lemma smul_mem_cone {p : (Fin N → ℝ) × ℝ} (hp : p ∈ cone' T u D) {s : ℝ} (hs : 0 ≤ s) :
    s • p ∈ cone' T u D := by
  obtain ⟨r, hr, q, hq, rfl⟩ := hp
  exact ⟨s * r, mul_nonneg hs hr, q, hq, smul_smul _ _ _⟩

lemma zero_mem_cone : (0 : (Fin N → ℝ) × ℝ) ∈ cone' T u D :=
  ⟨0, le_rfl, _, curve_mem_base le_rfl, (zero_smul ℝ _).symm⟩

lemma add_mem_cone {p p' : (Fin N → ℝ) × ℝ} (hp : p ∈ cone' T u D) (hp' : p' ∈ cone' T u D) :
    p + p' ∈ cone' T u D := by
  obtain ⟨r, hr, q, hq, rfl⟩ := hp
  obtain ⟨r', hr', q', hq', rfl⟩ := hp'
  rcases (add_nonneg hr hr').lt_or_eq with h | h
  · refine ⟨r + r', h.le, (r / (r+r')) • q + (r' / (r+r')) • q', ?_, ?_⟩
    · exact convex_convexHull ℝ _ hq hq' (div_nonneg hr h.le) (div_nonneg hr' h.le)
        (by rw [← add_div, div_self h.ne'])
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  · have h1 : r = 0 := by linarith
    have h2 : r' = 0 := by linarith
    rw [h1, h2, zero_smul, zero_smul, add_zero]
    exact zero_mem_cone

lemma convex_cone' : Convex ℝ (cone' T u D) := fun _ hp _ hp' _ _ ha hb _ =>
  add_mem_cone (smul_mem_cone hp ha) (smul_mem_cone hp' hb)

lemma fst_zero_of_mem_base (h : ChebSystem T u D) {q : (Fin N → ℝ) × ℝ} (hq : q ∈ base T u D) :
    q.1 ⟨0, h.pos⟩ = 1 := by
  have hconv : Convex ℝ {p : (Fin N → ℝ) × ℝ | p.1 ⟨0, h.pos⟩ = 1} := by
    intro a ha b hb s t _ _ hst
    change s * a.1 ⟨0, h.pos⟩ + t * b.1 ⟨0, h.pos⟩ = 1
    rw [show a.1 ⟨0, h.pos⟩ = 1 from ha, show b.1 ⟨0, h.pos⟩ = 1 from hb, mul_one, mul_one, hst]
  refine convexHull_min ?_ hconv hq
  rintro _ ⟨S, _, rfl⟩
  exact h.one ⟨0, h.pos⟩ rfl S

/-- Every DFE gives a point of the cone. -/
lemma mem_cone_of_dfe (h : ChebSystem T u D) {μ : Measure EReal} (hμ : IsDFE T μ) :
    (moments u μ, ∫ S, D S ∂μ) ∈ cone' T u D := by
  have := hμ.1
  rcases eq_or_ne μ 0 with rfl | hne
  · have : (moments u (0 : Measure EReal), ∫ S, D S ∂(0 : Measure EReal))
        = (0 : (Fin N → ℝ) × ℝ) := by
      refine Prod.ext (funext fun i => ?_) ?_ <;> simp [moments]
    rw [this]; exact zero_mem_cone
  have : NeZero μ := ⟨hne⟩
  set r := μ.real univ with hr
  have hr0 : 0 < r := measureReal_univ_pos
  set ν := (μ univ)⁻¹ • μ with hν
  have hνμ : ν (Ioi (T:EReal)) = 0 := by
    rw [hν, Measure.smul_apply, hμ.2, smul_zero]
  have hνD : IsDFE T ν := ⟨by rw [hν]; infer_instance, hνμ⟩
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hcurve : ContinuousOn (curve u D) (Iic (T:EReal)) := continuousOn_curve h
  have hint : Integrable (curve u D) ν := integrable_of_continuousOn hνD hcurve
  have hmem : ∫ S, curve u D S ∂ν ∈ base T u D :=
    (convex_convexHull ℝ _).integral_mem (isCompact_base h).isClosed
      ((ae_le_of_isDFE hνD).mono fun S hS => curve_mem_base hS) hint
  have hpair : ∫ S, curve u D S ∂μ = (moments u μ, ∫ S, D S ∂μ) := by
    unfold curve
    rw [integral_pair (integrable_of_continuousOn hμ (continuousOn_pi.2 h.cont))
      (integrable_of_continuousOn hμ h.contD)]
    refine Prod.ext (funext fun i => ?_) rfl
    exact eval_integral (fun j => integrable_of_continuousOn hμ (h.cont j)) i
  have hsc : ∫ S, curve u D S ∂μ = r • ∫ S, curve u D S ∂ν := by
    have h1 : μ = μ univ • ν := by
      rw [hν, smul_smul, ENNReal.mul_inv_cancel (by simpa using hne) (measure_ne_top _ _), one_smul]
    conv_lhs => rw [h1]
    rw [integral_smul_measure]
    rfl
  exact ⟨r, hr0.le, _, hmem, by rw [← hpair, hsc]⟩

/-- Every point of the cone comes from a DFE. -/
lemma dfe_of_mem_cone {p : (Fin N → ℝ) × ℝ} (hp : p ∈ cone' T u D) :
    ∃ μ, IsDFE T μ ∧ moments u μ = p.1 ∧ ∫ S, D S ∂μ = p.2 := by
  obtain ⟨r, hr, q, hq, rfl⟩ := hp
  obtain ⟨ι, _, z, w, hz, _, hw, _, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hq
  have hS : ∀ j, ∃ S : EReal, S ≤ (T:EReal) ∧ curve u D S = z j := fun j => by
    obtain ⟨S, hS, h⟩ := hz (mem_range_self j)
    exact ⟨S, hS, h⟩
  choose S hST hSz using hS
  set μ : Measure EReal := ∑ j, ENNReal.ofReal (r * w j) • Measure.dirac (S j) with hμ
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.2 fun j _ => ?_
    simp
  have hμD : IsDFE T μ := by
    refine ⟨hfin, ?_⟩
    rw [hμ, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      indicator_of_notMem (notMem_Ioi.2 (hST j)), smul_zero]
  have hint : ∀ f : EReal → ℝ, ∫ x, f x ∂μ = ∑ j, r * w j * f (S j) := fun f => by
    rw [hμ, integral_finsetSum_measure fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (mul_nonneg hr (hw j).le), smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨μ, hμD, funext fun i => ?_, ?_⟩
  · change ∫ x, u i x ∂μ = (r • ∑ j, w j • z j).1 i
    rw [hint]
    simp only [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hSz j]; simp [curve, mul_assoc]
  · rw [hint]
    simp only [Prod.smul_snd, Prod.snd_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hSz j]; simp [curve, mul_assoc]

/-- The linear functional `(v, y) ↦ c·v + cd y` written out. -/
lemma clm_eq (f : ((Fin N → ℝ) × ℝ) →L[ℝ] ℝ) (p : (Fin N → ℝ) × ℝ) :
    f p = (∑ i, p.1 i * f (Pi.single i 1, 0)) + p.2 * f (0, 1) := by
  have h : p = (∑ i, p.1 i • ((Pi.single i 1 : Fin N → ℝ), (0:ℝ))) + p.2 • ((0 : Fin N → ℝ), (1:ℝ))
      := by
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [h]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

lemma interior_cone_nonempty (h : ChebSystem T u D) : (interior (cone' T u D)).Nonempty := by
  rw [(convex_cone' (T := T) (u := u) (D := D)).interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ zero_mem_cone⟩,
    direction_affineSpan]
  by_contra hne
  have hsub : ∀ p ∈ cone' T u D, p ∈ vectorSpan ℝ (cone' T u D) := fun p hp => by
    have := vsub_mem_vectorSpan ℝ hp (zero_mem_cone (T := T) (u := u) (D := D))
    simpa using this
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_of_ne le_top hne)
  set c : Fin N → ℝ := fun i => f (Pi.single i 1, 0) with hc
  set cd := f (0, 1) with hcd
  have hf' : ∀ p : (Fin N → ℝ) × ℝ, f p = (∑ i, p.1 i * c i) + p.2 * cd := fun p =>
    clm_eq (LinearMap.toContinuousLinearMap f) p
  have h0 : c ≠ 0 ∨ cd ≠ 0 := by
    by_contra h0
    rw [not_or, not_not, not_not] at h0
    refine hf (LinearMap.ext fun p => ?_)
    rw [hf', h0.1, h0.2]
    simp
  have hzero : ∀ S : EReal, S ≤ (T:EReal) → comb u D c cd S = 0 := fun S hS => by
    have h1 : f (curve u D S) = 0 := hker (hsub _ (curve_mem_cone hS))
    rw [hf'] at h1
    unfold comb
    simpa only [curve, mul_comm] using h1
  obtain ⟨W, hW, hWc⟩ := (Iio_infinite T).exists_subset_card_eq (N+1)
  have key := h.zeros c cd h0 W (fun _ => 1) (fun z hz => hW hz) fun z hz k hk => by
    obtain rfl : k = 0 := by omega
    rw [iteratedDeriv_zero]
    exact hzero _ (EReal.coe_le_coe_iff.2 (le_of_lt (hW hz)))
  rw [Finset.sum_const, smul_eq_mul, mul_one, hWc] at key
  omega

lemma isOpenMap_fst' : IsOpenMap (Prod.fst : (Fin N → ℝ) × ℝ → Fin N → ℝ) := isOpenMap_fst

lemma momentCone_eq (h : ChebSystem T u D) : momentCone u T = Prod.fst '' cone' T u D := by
  ext v
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨_, mem_cone_of_dfe h hμ, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨μ, hμ, hm, _⟩ := dfe_of_mem_cone hp
    exact ⟨μ, hμ, hm⟩

lemma interior_momentCone_nonempty (h : ChebSystem T u D) :
    (interior (momentCone u T)).Nonempty := by
  obtain ⟨p, hp⟩ := interior_cone_nonempty h
  refine ⟨p.1, interior_maximal ?_ (isOpenMap_fst' _ isOpen_interior) (mem_image_of_mem _ hp)⟩
  rw [momentCone_eq h]
  exact image_mono interior_subset

/-- The set of divergences compatible with interior data is a nondegenerate interval, and there is a
divergence strictly inside it belonging to the interior of the cone. -/
lemma fiber_Icc (h : ChebSystem T u D) {v : Fin N → ℝ} (hv : v ∈ interior (momentCone u T)) :
    ∃ Dmin Dmax y1, Dmin < Dmax ∧ {y | (v, y) ∈ cone' T u D} = Icc Dmin Dmax ∧
      (v, y1) ∈ interior (cone' T u D) := by
  obtain ⟨z, hz⟩ := interior_cone_nonempty h
  have hcont : Tendsto (fun e : ℝ => v - e • z.1) (𝓝[>] 0) (𝓝 v) := by
    have : Continuous fun e : ℝ => v - e • z.1 := by fun_prop
    have h1 := this.tendsto 0
    simp only [zero_smul, sub_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, he0⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hv)).and
    self_mem_nhdsWithin).exists
  have he0' : 0 < e := he0
  have he' : v - e • z.1 ∈ momentCone u T := he
  rw [momentCone_eq h] at he'
  obtain ⟨p, hp, hp1⟩ := he'
  have hez : e • z ∈ interior (cone' T u D) := by
    have hopen : IsOpen (e • interior (cone' T u D)) := isOpen_interior.smul₀ he0'.ne'
    refine interior_maximal ?_ hopen (smul_mem_smul_set hz)
    rintro _ ⟨a, ha, rfl⟩
    exact smul_mem_cone (interior_subset ha) he0'.le
  have hsum : p + e • z ∈ interior (cone' T u D) := by
    have hopen : IsOpen ((fun x => p + x) '' interior (cone' T u D)) :=
      (isOpenMap_add_left p) _ isOpen_interior
    refine interior_maximal ?_ hopen (mem_image_of_mem _ hez)
    rintro _ ⟨a, ha, rfl⟩
    exact add_mem_cone hp (interior_subset ha)
  set y1 := p.2 + e * z.2 with hy1
  have hmem : (v, y1) ∈ interior (cone' T u D) := by
    have : (v, y1) = p + e • z := by
      refine Prod.ext ?_ (by simp [hy1])
      simp [hp1]
    rwa [this]
  set F := {y | (v, y) ∈ cone' T u D} with hF
  have hy1F : y1 ∈ F := by
    have h1 : (v, y1) ∈ cone' T u D := interior_subset hmem
    exact h1
  -- the fiber is compact
  have hv0 : ∀ y, (v, y) ∈ cone' T u D → 0 ≤ v ⟨0, h.pos⟩ ∧
      ∃ q ∈ base T u D, (v, y) = v ⟨0, h.pos⟩ • q := by
    rintro y ⟨r, hr, q, hq, hpq⟩
    have : v ⟨0, h.pos⟩ = r := by
      have := congrArg (fun p : (Fin N → ℝ) × ℝ => p.1 ⟨0, h.pos⟩) hpq
      simpa [fst_zero_of_mem_base h hq] using this
    rw [this]
    exact ⟨hr, q, hq, hpq⟩
  have hcompact : IsCompact F := by
    have h0 := (hv0 _ hy1F).1
    have : F = (fun q : (Fin N → ℝ) × ℝ => v ⟨0, h.pos⟩ * q.2) ''
        (base T u D ∩ {q | v ⟨0, h.pos⟩ • q.1 = v}) := by
      ext y
      constructor
      · intro hy
        obtain ⟨_, q, hq, hpq⟩ := hv0 y hy
        refine ⟨q, ⟨hq, ?_⟩, ?_⟩
        · exact (congrArg Prod.fst hpq).symm
        · exact (congrArg Prod.snd hpq).symm
      · rintro ⟨q, ⟨hq, hqv⟩, rfl⟩
        refine ⟨_, h0, q, hq, ?_⟩
        exact Prod.ext hqv.symm rfl
    rw [this]
    refine ((isCompact_base h).inter_right ?_).image (by fun_prop)
    exact isClosed_eq (by fun_prop) continuous_const
  have hconvex : Convex ℝ F := by
    intro a ha b hb s t hs ht hst
    have := convex_cone' (T := T) (u := u) (D := D) ha hb hs ht hst
    have e' : s • (v, a) + t • (v, b) = (v, s • a + t • b) := by
      refine Prod.ext ?_ rfl
      change s • v + t • v = v
      rw [← add_smul, hst, one_smul]
    rwa [e'] at this
  have hIcc := eq_Icc_of_connected_compact ⟨⟨y1, hy1F⟩, hconvex.isPreconnected⟩ hcompact
  -- two different points
  have hnhds : ∀ᶠ y in 𝓝 y1, y ∈ F := by
    have : Continuous fun y : ℝ => (v, y) := by fun_prop
    exact (this.tendsto y1).eventually (mem_interior_iff_mem_nhds.1 hmem)
  obtain ⟨y2, hy2, hgt⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi y1 ∈ 𝓝[>] y1)).exists
  refine ⟨sInf F, sSup F, y1, ?_, hIcc, hmem⟩
  have h1 : y1 ∈ Icc (sInf F) (sSup F) := hIcc ▸ hy1F
  have h2 : y2 ∈ Icc (sInf F) (sSup F) := hIcc ▸ hy2
  exact lt_of_le_of_lt h1.1 (lt_of_lt_of_le hgt h2.2)

/-- A supporting functional at a boundary point `(v, Y)` of the cone, where some `(v, y1)` is an
interior point, gives a dual polynomial. -/
lemma exists_dual {v : Fin N → ℝ} {y1 Y : ℝ}
    (hmem : (v, y1) ∈ interior (cone' T u D)) (hY : (v, Y) ∈ cone' T u D)
    (hbd : (v, Y) ∉ interior (cone' T u D)) :
    ∃ c : Fin N → ℝ, ∑ i, c i * v i = Y ∧ y1 ≠ Y ∧
      ∀ S ≤ (T:EReal), (Y - y1) * comb u D (-c) 1 S ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    (convex_cone' (T := T) (u := u) (D := D)).interior isOpen_interior hbd
  have hle : ∀ p ∈ cone' T u D, f p ≤ f (v, Y) := by
    intro p hp
    have hcl : p ∈ closure (interior (cone' T u D)) := by
      rw [(convex_cone' (T := T) (u := u) (D := D)).closure_interior_eq_closure_of_nonempty_interior
        ⟨_, hmem⟩]
      exact subset_closure hp
    exact le_on_closure (f := f) (g := fun _ => f (v, Y)) (fun a ha => (hf a ha).le)
      f.continuous.continuousOn continuousOn_const hcl
  have h0 : f (v, Y) = 0 := by
    have h1 := hle 0 zero_mem_cone
    have h2 := hle ((2:ℝ) • (v, Y)) (smul_mem_cone hY zero_le_two)
    rw [map_zero] at h1
    rw [map_smul, smul_eq_mul] at h2
    linarith
  set a : Fin N → ℝ := fun i => f (Pi.single i 1, 0) with ha
  set b := f (0, 1) with hb
  have hf' : ∀ p : (Fin N → ℝ) × ℝ, f p = (∑ i, p.1 i * a i) + p.2 * b := clm_eq f
  have h1 := hf _ hmem
  have hsub : f (v, y1) - f (v, Y) = (y1 - Y) * b := by
    rw [hf', hf']; dsimp only; ring
  have hsign : (y1 - Y) * b < 0 := by rw [← hsub]; linarith
  have hb0 : b ≠ 0 := by
    intro h0'; rw [h0', mul_zero] at hsign; exact lt_irrefl _ hsign
  have hne : y1 ≠ Y := by
    intro h0'; rw [h0', sub_self, zero_mul] at hsign; exact lt_irrefl _ hsign
  set c : Fin N → ℝ := fun i => -(a i / b) with hc
  have hsum : ∀ w : Fin N → ℝ, ∑ i, w i * a i = -(b * ∑ i, c i * w i) := fun w => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]; field_simp
  have hcv : ∑ i, c i * v i = Y := by
    rw [hf'] at h0
    dsimp only at h0
    rw [hsum] at h0
    have : b * (Y - ∑ i, c i * v i) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb0
    · linarith
  refine ⟨c, hcv, hne, fun S hS => ?_⟩
  have h2 := hle _ (curve_mem_cone hS)
  rw [h0, hf'] at h2
  simp only [curve] at h2
  rw [hsum] at h2
  have h3 : b * comb u D (-c) 1 S ≤ 0 := by
    have : comb u D (-c) 1 S = D S - ∑ i, c i * u i S := by
      simp only [comb, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, one_mul]; ring
    rw [this]; linear_combination h2
  have h4 : 0 ≤ (y1 - Y) * comb u D (-c) 1 S * (b * b) := by
    have := mul_nonneg_of_nonpos_of_nonpos hsign.le h3
    linear_combination this
  have h5 : 0 ≤ (y1 - Y) * comb u D (-c) 1 S :=
    nonneg_of_mul_nonneg_left h4 (mul_self_pos.2 hb0)
  linear_combination h5

/-- The extreme divergence `Y` with a one-signed dual polynomial is attained by exactly one DFE,
of index `N`. -/
lemma extremal_of_dual (h : ChebSystem T u D) {v : Fin N → ℝ} (hv : v ∈ interior (momentCone u T))
    {Y : ℝ} (hY : (v, Y) ∈ cone' T u D) {c : Fin N → ℝ} (hcv : ∑ i, c i * v i = Y)
    (hsign : (∀ S ≤ (T:EReal), 0 ≤ comb u D (-c) 1 S) ∨ (∀ S ≤ (T:EReal), comb u D (-c) 1 S ≤ 0)) :
    ∃ Z, ExtremalDFE T u D v Y Z ∧ indexOf T Z = N ∧
      ((∀ S ≤ (T:EReal), 0 ≤ comb u D (-c) 1 S) → (T:EReal) ∉ Z) ∧
      ((∀ S ≤ (T:EReal), comb u D (-c) 1 S ≤ 0) → (T:EReal) ∈ Z) := by
  set F := comb u D (-c) 1 with hF
  set G := fun x : ℝ => comb u D (-c) 1 x with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_comb h _ _
  have hmaps : ∀ x : ℝ, x < T → (x:EReal) ≤ (T:EReal) := fun x hx => EReal.coe_le_coe_iff.2 hx.le
  have hd0 : ∀ x < T, G x = 0 → deriv G x = 0 := by
    intro x hx h0
    have hev : ∀ᶠ y in 𝓝 x, y < T := Iio_mem_nhds hx
    rcases hsign with hs | hs
    · have : IsLocalMin G x := hev.mono fun y hy => by
        rw [h0]; exact hs _ (hmaps y hy)
      exact this.deriv_eq_zero
    · have : IsLocalMax G x := hev.mono fun y hy => by
        rw [h0]; exact hs _ (hmaps y hy)
      exact this.deriv_eq_zero
  have hcount : ∀ (I : Finset ℝ), (∀ x ∈ I, x < T ∧ G x = 0) →
      2 * I.card + (if F ⊥ = 0 then 1 else 0) + (if F (T:EReal) = 0 then 1 else 0) ≤ N := by
    intro I hI
    have key := h.zeros (-c) 1 (Or.inr one_ne_zero) I (fun _ => 2) (fun x hx => (hI x hx).1)
      fun x hx k hk => by
        obtain ⟨h1, h2⟩ := hI x hx
        rcases k with _ | _ | k
        · simpa using h2
        · rw [iteratedDeriv_one]; exact hd0 x h1 h2
        · omega
    rw [Finset.sum_const, smul_eq_mul, ite_eq_right (one_ne_zero (α := ℝ)), add_zero] at key
    rw [mul_comm]
    exact key
  have hfin : {x : ℝ | x < T ∧ G x = 0}.Finite := by
    by_contra hinf
    obtain ⟨W, hW, hWc⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq (N+1)
    have := hcount W fun x hx => hW hx
    omega
  set I := hfin.toFinset with hI
  have hImem : ∀ x, x ∈ I ↔ x < T ∧ G x = 0 := fun x => by rw [hI, Finite.mem_toFinset]; rfl
  set Z0 : Finset EReal := I.image (fun x : ℝ => (x:EReal))
    ∪ ((if F ⊥ = 0 then {⊥} else ∅) ∪ (if F (T:EReal) = 0 then {(T:EReal)} else ∅)) with hZ0
  have hZ0mem : ∀ S, S ∈ Z0 ↔ S ≤ (T:EReal) ∧ F S = 0 := by
    intro S
    constructor
    · intro hS
      rcases Finset.mem_union.1 hS with hS | hS
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hS
        obtain ⟨h1, h2⟩ := (hImem x).1 hx
        exact ⟨hmaps x h1, h2⟩
      rcases Finset.mem_union.1 hS with hS | hS
      · split_ifs at hS with h0
        · rw [Finset.mem_singleton.1 hS]; exact ⟨bot_le, h0⟩
        · simp at hS
      · split_ifs at hS with h0
        · rw [Finset.mem_singleton.1 hS]; exact ⟨le_rfl, h0⟩
        · simp at hS
    · rintro ⟨hS, h0⟩
      by_cases hne : S = ⊥ ∨ S = (T:EReal)
      · rcases hne with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h0]))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h0]))
      · rw [not_or] at hne
        have e := coe_toReal_of_le hS hne.1
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨S.toReal, (hImem _).2 ⟨?_, ?_⟩, e⟩)
        · have : (S.toReal : EReal) < (T:EReal) := by
            rw [e]; exact lt_of_le_of_ne hS hne.2
          exact_mod_cast this
        · change F (S.toReal) = 0
          rw [e]; exact h0
  have hZ0T : ∀ S ∈ Z0, S ≤ (T:EReal) := fun S hS => ((hZ0mem S).1 hS).1
  have hinner : inner' T Z0 = I := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := mem_inner' hZ0T hx
      exact (hImem x).2 ⟨h2, ((hZ0mem _).1 h1).2⟩
    · intro hx
      obtain ⟨h1, h2⟩ := (hImem x).1 hx
      have hm : (x:EReal) ∈ Z0 := (hZ0mem _).2 ⟨hmaps x h1, h2⟩
      have := (mem_inner_of hZ0T hm (by
        rw [not_or]
        exact ⟨EReal.coe_ne_bot x, fun e => h1.ne (EReal.coe_eq_coe_iff.1 e)⟩)).1
      simpa using this
  have hcard : Z0.card ≤ I.card + (if F ⊥ = 0 then 1 else 0)
      + (if F (T:EReal) = 0 then 1 else 0) := by
    have h1 := (Finset.card_union_le (I.image (fun x : ℝ => (x:EReal)))
      ((if F ⊥ = 0 then {⊥} else ∅) ∪ (if F (T:EReal) = 0 then {(T:EReal)} else ∅)))
    have h2 := Finset.card_union_le
      (if F ⊥ = 0 then ({⊥} : Finset EReal) else ∅)
      (if F (T:EReal) = 0 then {(T:EReal)} else ∅)
    have h3 := Finset.card_image_le (s := I) (f := fun x : ℝ => (x:EReal))
    have h4 : (if F ⊥ = 0 then ({⊥} : Finset EReal) else ∅).card
        = if F ⊥ = 0 then 1 else 0 := by split_ifs <;> simp
    have h5 : (if F (T:EReal) = 0 then ({(T:EReal)} : Finset EReal) else ∅).card
        = if F (T:EReal) = 0 then 1 else 0 := by split_ifs <;> simp
    rw [hZ0]
    omega
  have hidxle : indexOf T Z0 ≤ N := by
    rw [indexOf_eq hZ0T, hinner]
    have := hcount I fun x hx => (hImem x).1 hx
    omega
  -- every DFE with these data and divergence lives on `Z0`
  have hconc : ∀ μ, IsDFE T μ → moments u μ = v → ∫ S, D S ∂μ = Y →
      μ (↑Z0 : Set EReal)ᶜ = 0 := by
    intro μ hμ hm hD
    have h0 : ∫ S, F S ∂μ = 0 := by
      rw [hF, integral_comb h hμ, hm, hD, one_mul]
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hcv, neg_add_cancel]
    have hint : Integrable F μ := integrable_of_continuousOn hμ (continuousOn_comb h _ _)
    have hae : ∀ᵐ S ∂μ, F S = 0 := by
      rcases hsign with hs | hs
      · exact (integral_eq_zero_iff_of_nonneg_ae
          ((ae_le_of_isDFE hμ).mono fun S hS => hs S hS) hint).1 h0
      · have h1 : ∫ S, -F S ∂μ = 0 := by rw [integral_neg, h0, neg_zero]
        have h2 := (integral_eq_zero_iff_of_nonneg_ae
          ((ae_le_of_isDFE hμ).mono fun S hS => neg_nonneg.2 (hs S hS)) hint.neg).1 h1
        exact h2.mono fun S hS => neg_eq_zero.1 hS
    have : ∀ᵐ S ∂μ, S ∈ (↑Z0 : Set EReal) := by
      filter_upwards [hae, ae_le_of_isDFE hμ] with S h1 h2
      exact (hZ0mem S).2 ⟨h2, h1⟩
    exact ae_iff.1 this
  obtain ⟨μ, hμ, hm, hD⟩ := dfe_of_mem_cone hY
  have hm' : moments u μ = v := hm
  have hD' : ∫ S, D S ∂μ = Y := hD
  have hμZ := hconc μ hμ hm' hD'
  have := hμ.1
  classical
  set Z1 := Z0.filter fun z => μ {z} ≠ 0 with hZ1
  have hμZ1 : μ (↑Z1 : Set EReal)ᶜ = 0 := by
    have hsub : (↑Z1 : Set EReal)ᶜ ⊆ (↑Z0 : Set EReal)ᶜ ∪
        ⋃ z ∈ Z0.filter (fun z => μ {z} = 0), {z} := by
      intro x hx
      by_cases hx0 : x ∈ Z0
      · refine Or.inr (mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hx0, ?_⟩, rfl⟩)
        by_contra hne
        exact hx (Finset.mem_filter.2 ⟨hx0, hne⟩)
      · exact Or.inl hx0
    refine measure_mono_null hsub (measure_union_null hμZ ?_)
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun z hz =>
      (Finset.mem_filter.1 hz).2
  have hZ1T : ∀ z ∈ Z1, z ≤ (T:EReal) := fun z hz => hZ0T z (Finset.mem_filter.1 hz).1
  have hN1 : N ≤ indexOf T Z1 := le_indexOf_of_interior h hμ hZ1T hμZ1 (hm' ▸ hv)
  have hZ10 : Z1 = Z0 := by
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun z hz => ?_
    by_contra hz1
    have hlt : indexOf T Z1 < indexOf T Z0 := by
      refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hz hz1 ?_ fun _ _ _ => by
        positivity
      split_ifs <;> omega
    omega
  have hidx : indexOf T Z0 = N := le_antisymm hidxle (hZ10 ▸ hN1)
  have hatoms : ∀ z ∈ Z0, μ {z} ≠ 0 := fun z hz => by
    rw [← hZ10] at hz
    exact (Finset.mem_filter.1 hz).2
  refine ⟨Z0, ⟨μ, hμ, hm', hD', ⟨hZ0T, hatoms, hμZ⟩, fun μ' hμ' hm'' hD'' => ?_⟩, hidx,
    fun hs hT => ?_, fun hs => ?_⟩
  · have hμ'Z := hconc μ' hμ' hm'' hD''
    have := hμ'.1
    have hcardN : Z0.card ≤ N := by
      rw [← hidx, indexOf_eq hZ0T]; omega
    have hmass : ∀ z ∈ Z0, μ' {z} = μ {z} := by
      intro z hz
      obtain ⟨c', hc'⟩ := exists_interp h Z0 hZ0T hcardN fun x => if x = z then 1 else 0
      have hval : ∀ (ρ : Measure EReal), IsDFE T ρ → moments u ρ = v →
          ρ (↑Z0 : Set EReal)ᶜ = 0 → ρ.real {z} = ∑ i, c' i * v i := by
        intro ρ hρ hρm hρZ
        have := hρ.1
        have h1 := integral_comb h hρ c' 0
        rw [zero_mul, add_zero, hρm, integral_of_concentrated hρZ] at h1
        rw [← h1, Finset.sum_eq_single_of_mem z hz]
        · rw [hc' z hz, ite_eq_left rfl, mul_one]
        · intro b hb hbz
          rw [hc' b hb, ite_eq_right hbz, mul_zero]
      have h1 := hval μ' hμ' hm'' hμ'Z
      have h2 := hval μ hμ hm' hμZ
      rw [← h2] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
    have hdec : ∀ (ρ : Measure EReal), ρ (↑Z0 : Set EReal)ᶜ = 0 → ∀ s,
        ρ s = ∑ z ∈ Z0.filter (· ∈ s), ρ {z} := by
      intro ρ hρ s
      rw [sum_measure_singleton]
      refine measure_congr ?_
      have : ∀ᵐ x ∂ρ, x ∈ (↑Z0 : Set EReal) := ae_iff.2 hρ
      filter_upwards [this] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · exact Finset.mem_filter.2 ⟨hx, h⟩
      · exact (Finset.mem_filter.1 h).2
    refine Measure.ext fun s _ => ?_
    rw [hdec μ' hμ'Z s, hdec μ hμZ s]
    exact Finset.sum_congr rfl fun z hz => hmass z (Finset.mem_filter.1 hz).1
  · have h0 := ((hZ0mem _).1 hT).2
    refine (h.orient (-c) I (fun x hx => ?_) ?_).1 hs h0
    · obtain ⟨h1, h2⟩ := (hImem x).1 hx
      exact ⟨h1, h2, hd0 x h1 h2⟩
    · change N ≤ 2 * I.card + (if F ⊥ = 0 then 1 else 0) + (if F (T:EReal) = 0 then 1 else 0)
      have := hidx
      rw [indexOf_eq hZ0T, hinner] at this
      omega
  · refine (hZ0mem _).2 ⟨le_rfl, (h.orient (-c) I (fun x hx => ?_) ?_).2 hs⟩
    · obtain ⟨h1, h2⟩ := (hImem x).1 hx
      exact ⟨h1, h2, hd0 x h1 h2⟩
    · change N ≤ 2 * I.card + (if F ⊥ = 0 then 1 else 0) + (if F (T:EReal) = 0 then 1 else 0)
      have := hidx
      rw [indexOf_eq hZ0T, hinner] at this
      omega

/-- The conclusion of the moment theorem for the data functions `u` and the objective `D` over
`[-inf, T]`, for data in the interior of the moment cone: both extremal DFEs have index `N`. -/
def MomentTheorem (T : ℝ) (u : Fin N → EReal → ℝ) (D : EReal → ℝ) : Prop :=
  (interior (momentCone u T)).Nonempty ∧ ∀ v ∈ interior (momentCone u T),
    ∃ Dmin Dmax : ℝ, ∃ Zmin Zmax : Finset EReal, Dmin < Dmax ∧
      {y | ∃ μ, IsDFE T μ ∧ moments u μ = v ∧ ∫ S, D S ∂μ = y} = Icc Dmin Dmax ∧
      ExtremalDFE T u D v Dmin Zmin ∧ indexOf T Zmin = N ∧ (T:EReal) ∉ Zmin ∧
      ExtremalDFE T u D v Dmax Zmax ∧ indexOf T Zmax = N ∧ (T:EReal) ∈ Zmax

/-- The moment theorem for an extended Chebyshev system. -/
theorem momentTheorem_of_chebSystem (h : ChebSystem T u D) : MomentTheorem T u D := by
  refine ⟨interior_momentCone_nonempty h, fun v hv => ?_⟩
  obtain ⟨Dmin, Dmax, y1, hlt, hIcc, hmem⟩ := fiber_Icc h hv
  have hfib : ∀ y, (v, y) ∈ cone' T u D ↔ y ∈ Icc Dmin Dmax := fun y => by
    rw [← hIcc]; rfl
  have hnot : ∀ Y, Y = Dmin ∨ Y = Dmax → (v, Y) ∉ interior (cone' T u D) := by
    intro Y hY hint
    have hnhds : ∀ᶠ y in 𝓝 Y, y ∈ Icc Dmin Dmax := by
      have : Continuous fun y : ℝ => (v, y) := by fun_prop
      exact ((this.tendsto Y).eventually (mem_interior_iff_mem_nhds.1 hint)).mono
        fun y hy => (hfib y).1 hy
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
    rcases hY with rfl | rfl
    · have h1 := (hsub (a := (a + Y)/2) ⟨by linarith [hab.1], by linarith [hab.1, hab.2]⟩).1
      linarith [hab.1]
    · have h1 := (hsub (a := (b + Y)/2) ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩).2
      linarith [hab.2]
  have hmin : (v, Dmin) ∈ cone' T u D := (hfib _).2 (left_mem_Icc.2 hlt.le)
  have hmax : (v, Dmax) ∈ cone' T u D := (hfib _).2 (right_mem_Icc.2 hlt.le)
  have hy1 := (hfib y1).1 (interior_subset hmem)
  obtain ⟨c, hcv, hne, hs⟩ := exists_dual hmem hmin (hnot _ (Or.inl rfl))
  obtain ⟨c', hcv', hne', hs'⟩ := exists_dual hmem hmax (hnot _ (Or.inr rfl))
  have hpos : ∀ S ≤ (T:EReal), 0 ≤ comb u D (-c) 1 S := fun S hS => by
    have h1 : Dmin - y1 < 0 := sub_neg.2 (lt_of_le_of_ne hy1.1 (Ne.symm hne))
    exact nonneg_of_mul_nonpos_right (hs S hS) h1
  have hneg : ∀ S ≤ (T:EReal), comb u D (-c') 1 S ≤ 0 := fun S hS => by
    have h1 : 0 < Dmax - y1 := sub_pos.2 (lt_of_le_of_ne hy1.2 hne')
    exact nonpos_of_mul_nonpos_right (hs' S hS) h1
  obtain ⟨Zmin, e1, i1, t1, _⟩ := extremal_of_dual h hv hmin hcv (Or.inl hpos)
  obtain ⟨Zmax, e2, i2, _, t2⟩ := extremal_of_dual h hv hmax hcv' (Or.inr hneg)
  refine ⟨Dmin, Dmax, Zmin, Zmax, hlt, ?_, e1, i1, t1 hpos, e2, i2, t2 hneg⟩
  ext y
  constructor
  · rintro ⟨μ, hμ, hm, rfl⟩
    exact (hfib _).1 (hm ▸ mem_cone_of_dfe h hμ)
  · intro hy
    obtain ⟨μ, hμ, hm, hD⟩ := dfe_of_mem_cone ((hfib y).2 hy)
    exact ⟨μ, hμ, hm, hD⟩

end Cheb

/-! ## 10. Theorem 2: the unfolded site frequency spectrum -/

lemma continuousOn_lethalZero {f : ℝ → ℝ} (hf : Continuous f) (h0 : Tendsto f atBot (𝓝 0))
    (T : ℝ) : ContinuousOn (lethalZero f) (Iic (T:EReal)) := by
  intro S hS0
  refine ContinuousAt.continuousWithinAt ?_
  induction S with
  | bot =>
    rw [ContinuousAt, lethalZero_bot, Metric.tendsto_nhds]
    intro e he
    obtain ⟨M, hM⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 e he)
    filter_upwards [EReal.nhds_bot_basis.mem_of_mem (i := M) trivial] with S hS
    induction S with
    | bot => simpa using he
    | coe x =>
      have : x < M := EReal.coe_lt_coe_iff.1 hS
      simpa using hM x this.le
    | top => exact absurd (show (⊤:EReal) < M from hS) (not_lt.2 le_top)
  | coe x =>
    have h1 : lethalZero f ∘ (fun y : ℝ => (y:EReal)) = f := funext fun y => lethalZero_coe f y
    rw [← EReal.isOpenEmbedding_coe.continuousAt_iff, h1]
    exact hf.continuousAt
  | top => exact absurd (top_le_iff.1 hS0) (EReal.coe_ne_top T)

/-- The data functions of the spectrum: `g n i` as a multiple of a weighted integral. -/
lemma g_eq_phiInt_poly (n i : ℕ) : g n i
    = fun S => (n.choose i : ℝ) * phiInt (((1 - X) ^ (i - 1) * X ^ (n - i - 1) : ℝ[X]).eval) S := by
  funext S
  rw [g_eq_phiInt, phiInt]
  congr 1
  exact intervalIntegral.integral_congr fun y _ => by simp

lemma contDiff_g (n i : ℕ) : ContDiff ℝ ∞ (g n i) := by
  rw [g_eq_phiInt_poly]
  exact contDiff_const.mul (contDiff_phiInt _)

lemma tendsto_g_atBot (n i : ℕ) : Tendsto (g n i) atBot (𝓝 0) := by
  rw [g_eq_phiInt_poly]
  have := (tendsto_phiInt ((((1 - X) ^ (i - 1) * X ^ (n - i - 1) : ℝ[X])).continuous)).const_mul
    (n.choose i : ℝ)
  rwa [mul_zero] at this

lemma continuousOn_g (n i : ℕ) (T : ℝ) : ContinuousOn (lethalZero (g n i)) (Iic (T:EReal)) :=
  continuousOn_lethalZero (contDiff_g n i).continuous (tendsto_g_atBot n i) T

lemma continuousOn_d (T : ℝ) : ContinuousOn (lethalZero d) (Iic (T:EReal)) :=
  continuousOn_lethalZero contDiff_d.continuous tendsto_d_atBot T

lemma chebSystem_basis (n : ℕ) (hn : 2 ≤ n) (T : ℝ) :
    ChebSystem T (basis n) (lethalZero d) := by
  have : NeZero n := ⟨by omega⟩
  -- the zero bound for all real zeros
  have bound : ∀ (c : Fin n → ℝ) (cd : ℝ), c ≠ 0 ∨ cd ≠ 0 → ∀ (W : Finset ℝ) (ν : ℝ → ℕ),
      (∀ z ∈ W, ∀ k < ν z,
        iteratedDeriv k (fun x : ℝ => comb (basis n) (lethalZero d) c cd x) z = 0) →
      (∑ z ∈ W, ν z) + (if comb (basis n) (lethalZero d) c cd ⊥ = 0 then 1 else 0)
        + (if cd = 0 then 1 else 0) ≤ n := by
    intro c cd hne W ν hW
    have := zeros_le hn c cd hne W ν hW
    split_ifs at this ⊢ <;> omega
  refine
    { pos := by omega
      cont := fun i => ?_
      contD := continuousOn_d T
      smooth := fun i => ?_
      smoothD := ?_
      one := fun i hi S => by simp [basis, hi]
      zeros := ?_
      orient := ?_ }
  · unfold basis
    split_ifs
    · exact continuousOn_const
    · exact continuousOn_g _ _ T
  · unfold basis
    split_ifs
    · exact contDiff_const
    · simpa only [lethalZero_coe] using contDiff_g n i
  · simpa only [lethalZero_coe] using contDiff_d
  · intro c cd hne Z ν hZT hZ
    by_cases hT : comb (basis n) (lethalZero d) c cd (T:EReal) = 0
    · have hTZ : T ∉ Z := fun h => lt_irrefl T (hZT T h)
      have hν : ∀ z ∈ Z, Function.update ν T 1 z = ν z := fun z hz =>
        Function.update_of_ne (fun e : z = T => hTZ (e ▸ hz)) _ _
      have := bound c cd hne (insert T Z) (Function.update ν T 1) fun z hz k hk => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [Function.update_self] at hk
          obtain rfl : k = 0 := by omega
          simpa using hT
        · rw [hν z hz] at hk
          exact hZ z hz k hk
      have hs : ∑ z ∈ Z, Function.update ν T 1 z = ∑ z ∈ Z, ν z := Finset.sum_congr rfl hν
      rw [Finset.sum_insert hTZ, Function.update_self, hs] at this
      rw [ite_eq_left hT]
      omega
    · have := bound c cd hne Z ν hZ
      rw [ite_eq_right hT]
      omega
  · intro c I hI hN
    set F := fun x : ℝ => comb (basis n) (lethalZero d) c 1 x with hF
    have hFs : ContDiff ℝ ∞ F := by
      have : F = fun x => trans (c 0) (dens n c) 1 x := funext fun x => comb_basis_coe c 1 x
      rw [this]; exact contDiff_trans _ _ _
    have hlim : Tendsto F atTop atTop := by
      have : F = fun x => trans (c 0) (dens n c) 1 x := funext fun x => comb_basis_coe c 1 x
      rw [this]; exact tendsto_trans_atTop _ _
    have hFT : comb (basis n) (lethalZero d) c 1 (T:EReal) = F T := rfl
    have hIT : T ∉ I := fun h => lt_irrefl T (hI T h).1
    -- no zero other than the given ones
    have hno : ∀ y, y ∉ I → y ≠ T → F y ≠ 0 := by
      intro y hyI hyT hy0
      set J := if F T = 0 then insert T I else I with hJ
      have hyJ : y ∉ J := by
        rw [hJ]; split_ifs
        · simp [hyI, hyT]
        · exact hyI
      set ν : ℝ → ℕ := fun z => if z ∈ I then 2 else 1 with hν
      have := bound c 1 (Or.inr one_ne_zero) (insert y J) ν fun z hz k hk => by
        change iteratedDeriv k F z = 0
        simp only [hν] at hk
        split_ifs at hk with hzI
        · obtain ⟨_, h1, h2⟩ := hI z hzI
          rcases k with _ | _ | k
          · simpa using h1
          · rw [iteratedDeriv_one]; exact h2
          · omega
        · obtain rfl : k = 0 := by omega
          rw [iteratedDeriv_zero]
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hy0
          · rw [hJ] at hz
            split_ifs at hz with h0
            · rcases Finset.mem_insert.1 hz with rfl | hz
              exacts [h0, absurd hz hzI]
            · exact absurd hz hzI
      have hsumI : ∑ z ∈ I, ν z = 2 * I.card := by
        rw [Finset.sum_congr rfl (fun z hz => by simp only [hν, ite_eq_left hz] :
          ∀ z ∈ I, ν z = 2)]
        simp [mul_comm]
      have hsumJ : ∑ z ∈ J, ν z = 2 * I.card + (if F T = 0 then 1 else 0) := by
        rw [hJ]; split_ifs
        · rw [Finset.sum_insert hIT, hsumI]
          simp only [hν, ite_eq_right hIT]
          omega
        · rw [hsumI, add_zero]
      rw [Finset.sum_insert hyJ, hsumJ, ite_eq_right (one_ne_zero (α := ℝ))] at this
      simp only [hν, ite_eq_right hyI] at this
      rw [hFT] at hN
      omega
    -- a sign change to the right of `T` is impossible
    have hright : ∀ y, T < y → F y < 0 → False := by
      intro y hTy hy
      obtain ⟨M, hM1, hM2⟩ := ((hlim.eventually_gt_atTop 0).and (eventually_gt_atTop y)).exists
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hM2.le hFs.continuous.continuousOn
        (show (0:ℝ) ∈ Ioo (F y) (F M) from ⟨hy, hM1⟩)
      refine hno z (fun hzI => ?_) (by linarith [hz.1]) hz0
      linarith [(hI z hzI).1, hz.1]
    constructor
    · intro hpos hT0
      rw [hFT] at hT0
      have hFle : ∀ x < T, 0 ≤ F x := fun x hx => hpos _ (EReal.coe_le_coe_iff.2 hx.le)
      have hder : HasDerivAt F (deriv F T) T :=
        (hFs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hslope := hasDerivAt_iff_tendsto_slope.1 hder
      have hle : deriv F T ≤ 0 := by
        refine le_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE T)) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x < T := hx
        rw [slope_def_field, hT0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hFle x hx') (by linarith)
      rcases hle.lt_or_eq with hlt | heq
      · have : ∀ᶠ x in 𝓝[>] T, slope F T x < 0 :=
          (hslope.mono_left (nhdsGT_le_nhdsNE T)).eventually (gt_mem_nhds hlt)
        obtain ⟨y, hy, hyT⟩ := (this.and self_mem_nhdsWithin).exists
        have hyT' : T < y := hyT
        rw [slope_def_field, hT0, sub_zero, div_neg_iff] at hy
        rcases hy with h | h
        · linarith [h.2]
        · exact hright y hyT' h.1
      · -- a double zero at `T`
        set ν : ℝ → ℕ := fun _ => 2
        have := bound c 1 (Or.inr one_ne_zero) (insert T I) ν fun z hz k hk => by
          change iteratedDeriv k F z = 0
          have h12 : F z = 0 ∧ deriv F z = 0 := by
            rcases Finset.mem_insert.1 hz with rfl | hz
            exacts [⟨hT0, heq⟩, (hI z hz).2]
          rcases k with _ | _ | k
          · simpa using h12.1
          · rw [iteratedDeriv_one]; exact h12.2
          · simp only [ν] at hk; omega
        rw [Finset.sum_const, Finset.card_insert_of_notMem hIT, smul_eq_mul,
          ite_eq_right (one_ne_zero (α := ℝ))] at this
        rw [hFT, ite_eq_left hT0] at hN
        omega
    · intro hneg
      by_contra hT0
      rw [hFT] at hT0
      have hle : F T ≤ 0 := hneg _ le_rfl
      have hlt : F T < 0 := lt_of_le_of_ne hle hT0
      obtain ⟨y, hy, hyT⟩ : ∃ y, F y < 0 ∧ T < y := by
        have h1 : ∀ᶠ y in 𝓝[>] T, F y < 0 :=
          (hFs.continuous.tendsto T).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hlt)
        obtain ⟨y, hy, hyT⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨y, hy, hyT⟩
      exact hright y hyT hy

/-- `theta`: the total mass of the DFE. -/
noncomputable def theta (μ : Measure EReal) : ℝ := μ.real univ

/-- Expected number of sites in frequency class `i` out of `n`. -/
noncomputable def moment (n i : ℕ) (μ : Measure EReal) : ℝ := ∫ S, lethalZero (g n i) S ∂μ

/-- Expected divergence, relative to the neutral rate. -/
noncomputable def divergence (μ : Measure EReal) : ℝ := ∫ S, lethalZero d S ∂μ

/-- The observed data `(theta, m_1, ..., m_(n-1))`. -/
noncomputable def data (n : ℕ) (μ : Measure EReal) : Fin n → ℝ :=
  fun i => if (i:ℕ) = 0 then theta μ else moment n i μ

lemma data_eq_moments (n : ℕ) (μ : Measure EReal) : data n μ = moments (basis n) μ := by
  funext i
  unfold data moments basis
  split_ifs
  · simp [theta]
  · rfl

/-- **Theorem 2.** For data in the interior of the moment cone over `[-inf, T]`, the divergences of
all DFEs with these data form a nondegenerate interval; each end is attained by exactly one DFE,
which is atomic of index `n`; the upper one has an atom at `T`, the lower one has none. The cone has
interior points. -/
theorem theorem2 (n : ℕ) (hn : 2 ≤ n) (T : ℝ) : MomentTheorem T (basis n) (lethalZero d) :=
  momentTheorem_of_chebSystem (chebSystem_basis n hn T)

/-- Splitting the index into interior and endpoint atoms. -/
lemma indexOf_split {T : ℝ} {Z : Finset EReal} (hZ : ∀ z ∈ Z, z ≤ (T:EReal)) :
    indexOf T Z = 2 * (inner' T Z).card + (if (⊥:EReal) ∈ Z then 1 else 0)
      + (if (T:EReal) ∈ Z then 1 else 0) := by
  have h1 : Z.card = (inner' T Z).card + (if (⊥:EReal) ∈ Z then 1 else 0)
      + (if (T:EReal) ∈ Z then 1 else 0) := by
    have hcard : (inner' T Z).card = (Z.filter fun z => ¬(z = ⊥ ∨ z = (T:EReal))).card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      rw [Finset.coe_filter] at ha hb
      have h1 := ha.2; have h2 := hb.2
      rw [not_or] at h1 h2
      rw [← coe_toReal_of_le (hZ a ha.1) h1.1, ← coe_toReal_of_le (hZ b hb.1) h2.1, hab]
    have hends : (Z.filter fun z => z = ⊥ ∨ z = (T:EReal)).card
        = (if (⊥:EReal) ∈ Z then 1 else 0) + (if (T:EReal) ∈ Z then 1 else 0) := by
      rw [Finset.filter_or, Finset.card_union_of_disjoint, Finset.filter_eq', Finset.filter_eq']
      · split_ifs <;> simp
      · refine Finset.disjoint_left.2 fun a ha hb => ?_
        rw [Finset.mem_filter] at ha hb
        exact EReal.bot_ne_coe T (ha.2.symm.trans hb.2)
    have := Finset.card_filter_add_card_filter_not (s := Z) (fun z => z = ⊥ ∨ z = (T:EReal))
    omega
  rw [indexOf_eq hZ, h1]; omega

/-- **Theorem 2 at `T = 0`, support patterns.** The lower DFE has `n / 2` interior atoms, no atom at
`0`, and an atom at `-inf` exactly if `n` is odd. The upper DFE has `(n - 1) / 2` interior atoms, an
atom at `0`, and an atom at `-inf` exactly if `n` is even. -/
theorem theorem2_patterns (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℝ)
    (hv : v ∈ interior (momentCone (basis n) 0)) :
    ∃ Dmin Dmax : ℝ, ∃ Zmin Zmax : Finset EReal, Dmin < Dmax ∧
      {y | ∃ μ, IsDFE 0 μ ∧ moments (basis n) μ = v ∧ divergence μ = y} = Icc Dmin Dmax ∧
      ExtremalDFE 0 (basis n) (lethalZero d) v Dmin Zmin ∧
      (inner' 0 Zmin).card = n / 2 ∧ ((⊥:EReal) ∈ Zmin ↔ Odd n) ∧ (0:EReal) ∉ Zmin ∧
      ExtremalDFE 0 (basis n) (lethalZero d) v Dmax Zmax ∧
      (inner' 0 Zmax).card = (n - 1) / 2 ∧ ((⊥:EReal) ∈ Zmax ↔ Even n) ∧ (0:EReal) ∈ Zmax := by
  obtain ⟨_, h⟩ := theorem2 n hn 0
  obtain ⟨Dmin, Dmax, Zmin, Zmax, hlt, hI, e1, i1, t1, e2, i2, t2⟩ := h v hv
  have supp : ∀ (y : ℝ) (Z : Finset EReal), ExtremalDFE 0 (basis n) (lethalZero d) v y Z →
      ∀ z ∈ Z, z ≤ ((0:ℝ):EReal) := by
    rintro y Z ⟨μ, _, _, _, hat, _⟩
    exact hat.1
  have s1 := indexOf_split (supp _ _ e1)
  have s2 := indexOf_split (supp _ _ e2)
  rw [i1, ite_eq_right t1] at s1
  rw [i2, ite_eq_left t2] at s2
  rw [EReal.coe_zero] at t1 t2
  refine ⟨Dmin, Dmax, Zmin, Zmax, hlt, hI, e1, ?_, ?_, t1, e2, ?_, ?_, t2⟩
  · split_ifs at s1 <;> omega
  · rw [Nat.odd_iff]
    split_ifs at s1 with h
    · exact iff_of_true h (by omega)
    · exact iff_of_false h (by omega)
  · split_ifs at s2 <;> omega
  · rw [Nat.even_iff]
    split_ifs at s2 with h
    · exact iff_of_true h (by omega)
    · exact iff_of_false h (by omega)

/-! ## 11. Exponential generating functions and Descartes' rule of signs -/

lemma HasZeros.congr {f g : ℝ → ℝ} {U : Set ℝ} {K : ℕ} (h : HasZeros f U K) (hU : IsOpen U)
    (hfg : EqOn f g U) : HasZeros g U K := by
  obtain ⟨Z, ν, h1, h2, h3⟩ := h
  refine ⟨Z, ν, h1, fun z hz k hk => ?_, h3⟩
  have : f =ᶠ[𝓝 z] g := (hfg.eventuallyEq_of_mem (hU.mem_nhds (h1 hz)))
  rw [← this.iteratedDeriv_eq k]
  exact h2 z hz k hk

/-- Coefficient sequences with at most geometric growth. -/
def Geom (a : ℕ → ℝ) : Prop := ∃ M B : ℝ, 0 ≤ B ∧ ∀ k, |a k| ≤ M * B ^ k

/-- The exponential generating function of `a`. -/
noncomputable def egf (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, a k * t ^ k / (k.factorial : ℝ)

lemma Geom.M_nonneg {a : ℕ → ℝ} {M B : ℝ} (h : ∀ k, |a k| ≤ M * B ^ k) : 0 ≤ M := by
  have := (abs_nonneg _).trans (h 0)
  simpa using this

lemma geom_of_bounded {a : ℕ → ℝ} {M : ℝ} (h : ∀ k, |a k| ≤ M) : Geom a :=
  ⟨M, 1, zero_le_one, fun k => by simpa using h k⟩

lemma Geom.add {a b : ℕ → ℝ} (ha : Geom a) (hb : Geom b) : Geom (fun k => a k + b k) := by
  obtain ⟨M, B, hB, h⟩ := ha
  obtain ⟨M', B', hB', h'⟩ := hb
  refine ⟨M + M', max B B', hB.trans (le_max_left _ _), fun k => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((h k).trans ?_) ((h' k).trans ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le_max_left _ _) k) (Geom.M_nonneg h)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB' (le_max_right _ _) k) (Geom.M_nonneg h')

lemma Geom.shift {a : ℕ → ℝ} (ha : Geom a) : Geom (fun k => a (k+1)) := by
  obtain ⟨M, B, hB, h⟩ := ha
  exact ⟨M * B, B, hB, fun k => (h (k+1)).trans_eq (by ring)⟩

lemma Geom.weight {a : ℕ → ℝ} (ha : Geom a) (q : ℕ) : Geom (fun k => ((k:ℝ) - q) * a k) := by
  obtain ⟨M, B, hB, h⟩ := ha
  have hM := Geom.M_nonneg h
  refine ⟨((q:ℝ)+1) * M, 2 * B, by positivity, fun k => ?_⟩
  rw [abs_mul]
  have h1 : |(k:ℝ) - q| ≤ ((q:ℝ)+1) * 2^k := by
    have h2 : (k:ℝ) + 1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h3 : |(k:ℝ) - q| ≤ (k:ℝ) + q := by
      rw [abs_le]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have : (0:ℝ) ≤ q := Nat.cast_nonneg q
      constructor <;> linarith
    have h4 : (k:ℝ) + q ≤ ((q:ℝ)+1) * ((k:ℝ)+1) := by
      have : (0:ℝ) ≤ (k:ℝ) * q := by positivity
      linarith
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  calc |(k:ℝ) - q| * |a k| ≤ (((q:ℝ)+1) * 2^k) * (M * B^k) :=
        mul_le_mul h1 (h k) (abs_nonneg _) (by positivity)
    _ = ((q:ℝ)+1) * M * (2*B)^k := by rw [mul_pow]; ring

lemma egf_term_le {a : ℕ → ℝ} {M B : ℝ} (h : ∀ k, |a k| ≤ M * B ^ k) {t R : ℝ} (ht : |t| ≤ R)
    (hB : 0 ≤ B) (k : ℕ) : ‖a k * t ^ k / (k.factorial : ℝ)‖ ≤ M * ((B * R) ^ k / k.factorial) := by
  have hM := Geom.M_nonneg h
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc', mul_pow,
    ← mul_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul (h k) (pow_le_pow_left₀ (abs_nonneg _) ht k) (by positivity)
    (mul_nonneg hM (pow_nonneg hB k))

lemma Geom.summable {a : ℕ → ℝ} (ha : Geom a) (t : ℝ) :
    Summable fun k => a k * t ^ k / (k.factorial : ℝ) := by
  obtain ⟨M, B, hB, h⟩ := ha
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial (B * |t|)).mul_left M)
    fun k => egf_term_le h le_rfl hB k

lemma egf_add {a b : ℕ → ℝ} (ha : Geom a) (hb : Geom b) (t : ℝ) :
    egf (fun k => a k + b k) t = egf a t + egf b t := by
  unfold egf
  rw [← (ha.summable t).tsum_add (hb.summable t)]
  exact tsum_congr fun k => by ring

lemma hasDerivAt_egf {a : ℕ → ℝ} (ha : Geom a) (t : ℝ) :
    HasDerivAt (egf a) (egf (fun k => a (k+1)) t) t := by
  obtain ⟨M, B, hB, h⟩ := ha
  set R := |t| + 1 with hR
  set g' : ℕ → ℝ → ℝ := fun k y => a k * ((k:ℝ) * y^(k-1)) / (k.factorial : ℝ) with hg'
  have hshift : ∀ (k : ℕ) (y : ℝ), g' (k+1) y = a (k+1) * y^k / (k.factorial : ℝ) := by
    intro k y
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [hg', Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hsh : Geom (fun k => a (k+1)) := Geom.shift ⟨M, B, hB, h⟩
  obtain ⟨M', B', hB', h'⟩ := hsh
  set v : ℕ → ℝ := fun k => Nat.casesOn k 0 (fun j => M' * ((B' * R)^j / j.factorial)) with hv
  have hvs : Summable v := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (B' * R)).mul_left M'
  have hbound : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0:ℝ) R → ‖g' k y‖ ≤ v k := by
    intro k y hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    cases k with
    | zero => simp [hg', hv]
    | succ j =>
      rw [hshift]
      exact egf_term_le h' hy.le hB' j
  have htR : t ∈ Metric.ball (0:ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hR]; linarith
  have key : HasDerivAt (fun y => ∑' k, a k * y^k / (k.factorial : ℝ)) (∑' k, g' k t) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun k y => a k * y^k / (k.factorial : ℝ))
      (g' := g') (u := v) hvs Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun k y _ => ?_) hbound htR (Geom.summable ⟨M, B, hB, h⟩ t) htR
    exact ((hasDerivAt_pow k y).const_mul (a k)).div_const _
  have e : ∑' k, g' k t = egf (fun k => a (k+1)) t := by
    have hs : Summable fun k => g' k t :=
      Summable.of_norm_bounded hvs fun k => hbound k t htR
    rw [hs.tsum_eq_zero_add]
    have h0 : g' 0 t = 0 := by simp [hg']
    rw [h0, zero_add]
    exact tsum_congr fun k => hshift k t
  rw [e] at key
  exact key

lemma deriv_egf {a : ℕ → ℝ} (ha : Geom a) : deriv (egf a) = egf (fun k => a (k+1)) :=
  funext fun t => (hasDerivAt_egf ha t).deriv

lemma contDiff_egf {a : ℕ → ℝ} (ha : Geom a) : ContDiff ℝ ∞ (egf a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing a with
  | zero =>
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_egf ha t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_egf ha t).differentiableAt, by simp, ?_⟩
    rw [deriv_egf ha]
    exact ih ha.shift

/-- Near `0+` an exponential generating function has the sign of its first nonzero coefficient. -/
lemma egf_sign_near_zero (p : ℕ) : ∀ a : ℕ → ℝ, Geom a → (∀ k < p, a k = 0) → a p ≠ 0 →
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a p * egf a t := by
  induction p with
  | zero =>
    intro a ha _ hp
    have h0 : egf a 0 = a 0 := by
      unfold egf
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [zero_pow hk]
    have hlim : Tendsto (fun t => a 0 * egf a t) (𝓝 0) (𝓝 (a 0 * a 0)) := by
      have := ((contDiff_egf ha).continuous.tendsto 0).const_mul (a 0)
      rwa [h0] at this
    exact (hlim.eventually (lt_mem_nhds (mul_self_pos.2 hp))).filter_mono nhdsWithin_le_nhds
  | succ p ih =>
    intro a ha hlt hp
    have ih' := ih (fun k => a (k+1)) ha.shift (fun k hk => hlt (k+1) (by omega)) hp
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ih'
    have h0 : egf a 0 = 0 := by
      unfold egf
      have : ∀ k : ℕ, a k * (0:ℝ) ^ k / (k.factorial : ℝ) = 0 := by
        intro k
        cases k with
        | zero => simp [hlt 0 (by omega)]
        | succ j => simp
      simp only [this, tsum_zero]
    refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (egf a) (egf (fun k => a (k+1))) ht.1
      (contDiff_egf ha).continuous.continuousOn fun x _ => hasDerivAt_egf ha x
    have hcpos : 0 < a (p+1) * egf (fun k => a (k+1)) c := hsub ⟨hc.1, hc.2.trans ht.2⟩
    rw [hcd, h0, sub_zero, sub_zero, mul_div_assoc'] at hcpos
    exact (div_pos_iff_of_pos_right ht.1).1 hcpos

/-- `j 0 < j 1 < ... < j Z` is a sequence of indices along which `a` alternates in sign. -/
def Alt (a : ℕ → ℝ) (Z : ℕ) (j : ℕ → ℕ) : Prop :=
  a (j 0) ≠ 0 ∧ ∀ i < Z, j i < j (i+1) ∧ a (j i) * a (j (i+1)) < 0

lemma Alt.ne {a : ℕ → ℝ} {Z : ℕ} {j : ℕ → ℕ} (h : Alt a Z j) : ∀ i ≤ Z, a (j i) ≠ 0 := by
  intro i hi
  cases i with
  | zero => exact h.1
  | succ i =>
    intro h0
    have := (h.2 i (by omega)).2
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this

lemma Alt.lt {a : ℕ → ℝ} {Z : ℕ} {j : ℕ → ℕ} (h : Alt a Z j) {i i' : ℕ} (hi : i < i')
    (hi' : i' ≤ Z) : j i < j i' := by
  induction i' with
  | zero => omega
  | succ n ih =>
    have h1 := (h.2 n (by omega)).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | h2
    · exact (ih h2 (by omega)).trans h1
    · rw [h2]; exact h1

/-- Extending an alternating sequence at the front. -/
lemma Alt.cons {a : ℕ → ℝ} {Z : ℕ} {j : ℕ → ℕ} (h : Alt a Z j) {p : ℕ} (hp : p < j 0)
    (hs : a p * a (j 0) < 0) :
    Alt a (Z+1) (fun i => Nat.casesOn i p j) := by
  refine ⟨fun h0 => ?_, fun i hi => ?_⟩
  · change a p = 0 at h0
    rw [h0, zero_mul] at hs
    exact lt_irrefl _ hs
  cases i with
  | zero => exact ⟨hp, hs⟩
  | succ i => exact h.2 i (by omega)

/-- Descartes' rule of signs for exponential generating functions: if the coefficients grow at most
geometrically, are not all zero, and the function has `Z` positive zeros (with multiplicity), then
the
coefficient sequence has at least `Z` sign changes. -/
lemma descartes (Z : ℕ) : ∀ a : ℕ → ℝ, Geom a → (∃ k, a k ≠ 0) → HasZeros (egf a) (Ioi 0) Z →
    ∃ j, Alt a Z j := by
  induction Z with
  | zero =>
    intro a _ ⟨k, hk⟩ _
    exact ⟨fun _ => k, hk, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ Z ih =>
    intro a ha hne hz
    classical
    set p := Nat.find hne with hp
    have hap : a p ≠ 0 := Nat.find_spec hne
    have hbefore : ∀ k < p, a k = 0 := fun k hk => not_not.1 (Nat.find_min hne hk)
    have hsc : ∃ q, a p * a q < 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨t, ht, h0⟩ := hz.exists_zero
      have ht0 : 0 < t := ht
      have hs := (ha.summable t).mul_left (a p)
      have hpos : 0 < a p * egf a t := by
        unfold egf
        rw [← tsum_mul_left]
        refine hs.tsum_pos (fun k => ?_) p ?_
        · have : a p * (a k * t^k / k.factorial) = (a p * a k) * t^k / k.factorial := by ring
          rw [this]
          exact div_nonneg (mul_nonneg (hno k) (pow_nonneg ht0.le _)) (Nat.cast_nonneg _)
        · have : a p * (a p * t^p / p.factorial) = (a p * a p) * t^p / p.factorial := by ring
          rw [this]
          exact div_pos (mul_pos (mul_self_pos.2 hap) (pow_pos ht0 _))
            (by exact_mod_cast Nat.factorial_pos p)
      rw [h0, mul_zero] at hpos
      exact lt_irrefl _ hpos
    set q := Nat.find hsc with hq
    have hapq : a p * a q < 0 := Nat.find_spec hsc
    have hqmin : ∀ k < q, 0 ≤ a p * a k := fun k hk => not_lt.1 (Nat.find_min hsc hk)
    have hpq : p < q := by
      rcases lt_trichotomy p q with h | h | h
      · exact h
      · rw [← h] at hapq
        exact absurd hapq (not_lt.2 (mul_self_nonneg _))
      · rw [hbefore q h, mul_zero] at hapq
        exact absurd hapq (lt_irrefl _)
    set a' : ℕ → ℝ := fun k => ((k:ℝ) - q) * a k with ha'
    have ha'g : Geom a' := ha.weight q
    have ha'ne : ∃ k, a' k ≠ 0 := by
      refine ⟨p, mul_ne_zero (sub_ne_zero.2 ?_) hap⟩
      exact_mod_cast hpq.ne
    -- the identity `egf a' = t * egf a.shift - q * egf a`
    have hid : ∀ t : ℝ, egf a' t = t * egf (fun k => a (k+1)) t - q * egf a t := by
      intro t
      have hterm : ∀ k : ℕ, a' k * t^k / k.factorial
          = (k:ℝ) * (a k * t^k / k.factorial) - q * (a k * t^k / k.factorial) := fun k => by
        simp only [ha']; ring
      have hsA := ha.summable t
      have hs' := ha'g.summable t
      have hsk : Summable fun k : ℕ => (k:ℝ) * (a k * t^k / k.factorial) := by
        refine (hs'.add (hsA.mul_left (q:ℝ))).congr fun k => ?_
        rw [hterm]; ring
      have h1 : egf a' t = (∑' k : ℕ, (k:ℝ) * (a k * t^k / k.factorial)) - q * egf a t := by
        unfold egf
        rw [← tsum_mul_left, ← hsk.tsum_sub (hsA.mul_left (q:ℝ))]
        exact tsum_congr hterm
      have h2 : (∑' k : ℕ, (k:ℝ) * (a k * t^k / k.factorial))
          = t * egf (fun k => a (k+1)) t := by
        rw [hsk.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        unfold egf
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        have hk : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [h1, h2]
    -- Rolle
    have hza' : HasZeros (egf a') (Ioi 0) Z := by
      have hu1 : SmoothOn' (fun t : ℝ => (t^q)⁻¹) (Ioi 0) := fun t ht =>
        ((contDiff_id.pow q).contDiffAt).inv (pow_ne_zero _ (ne_of_gt ht))
      have hu2 : SmoothOn' (fun t : ℝ => t^(q+1)) (Ioi 0) :=
        smoothOn_of (contDiff_id.pow (q+1)) _
      have h1 := hz.mul_left (smoothOn_of (contDiff_egf ha) _) hu1
      have hs1 : SmoothOn' (fun x : ℝ => (x^q)⁻¹ * egf a x) (Ioi 0) := fun t ht =>
        (hu1 t ht).mul (contDiff_egf ha).contDiffAt
      have h2 := h1.deriv hs1
      rw [Nat.add_sub_cancel] at h2
      have h3 := h2.mul_left hs1.deriv hu2
      refine h3.congr isOpen_Ioi fun t ht => ?_
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hd : HasDerivAt (fun x : ℝ => (x^q)⁻¹ * egf a x)
          (-((q:ℝ) * t^(q-1)) / (t^q)^2 * egf a t
            + (t^q)⁻¹ * egf (fun k => a (k+1)) t) t :=
        ((hasDerivAt_pow q t).inv (pow_ne_zero _ ht0)).mul (hasDerivAt_egf ha t)
      have hq1 : 1 ≤ q := by omega
      have e1 : t^q = t^(q-1) * t := by
        rw [← pow_succ, Nat.sub_add_cancel hq1]
      have htq : t^(q-1) ≠ 0 := pow_ne_zero _ ht0
      simp only
      rw [hd.deriv, hid, pow_succ, e1]
      field_simp
      ring
    obtain ⟨j', hj'⟩ := ih a' ha'g ha'ne hza'
    have hne' := hj'.ne
    have hjq : ∀ i ≤ Z, j' i ≠ q := fun i hi h => by
      apply hne' i hi
      rw [h]; simp [ha']
    have hapos : 0 < a p * a p := mul_self_pos.2 hap
    -- signs of `a` at the indices of the chain for `a'`
    have hlow : ∀ i ≤ Z, j' i < q → 0 < a p * a (j' i) ∧ a p * a' (j' i) < 0 := by
      intro i hi h
      have h1 : a (j' i) ≠ 0 := fun h0 => hne' i hi (by simp [ha', h0])
      have h2 : 0 < a p * a (j' i) :=
        lt_of_le_of_ne (hqmin _ h) (mul_ne_zero hap h1).symm
      refine ⟨h2, ?_⟩
      have h3 : ((j' i : ℕ):ℝ) - q < 0 := sub_neg.2 (by exact_mod_cast h)
      have : a p * a' (j' i) = (((j' i : ℕ):ℝ) - q) * (a p * a (j' i)) := by
        simp only [ha']; ring
      rw [this]
      exact mul_neg_of_neg_of_pos h3 h2
    have hhigh : ∀ i ≤ Z, q < j' i → ∃ w : ℝ, 0 < w ∧ a' (j' i) = w * a (j' i) := by
      intro i _ h
      exact ⟨_, sub_pos.2 (by exact_mod_cast h), rfl⟩
    have hstep : ∀ i < Z, q < j' i → a (j' i) * a (j' (i+1)) < 0 := by
      intro i hi h
      have h' : q < j' (i+1) := h.trans (hj'.2 i hi).1
      obtain ⟨w1, hw1, e1⟩ := hhigh i hi.le h
      obtain ⟨w2, hw2, e2⟩ := hhigh (i+1) hi h'
      have := (hj'.2 i hi).2
      rw [e1, e2] at this
      have h3 : w1 * a (j' i) * (w2 * a (j' (i+1))) = (w1*w2) * (a (j' i) * a (j' (i+1))) := by ring
      rw [h3] at this
      exact neg_of_mul_neg_right this (mul_pos hw1 hw2).le
    rcases lt_or_gt_of_ne (hjq 0 (Nat.zero_le _)) with h0 | h0
    · -- one index of the chain lies below `q`
      have h1 : ∀ i < Z, q < j' (i+1) := by
        intro i hi
        rcases lt_or_gt_of_ne (hjq 1 (by omega)) with h | h
        · have e0 := (hlow 0 (Nat.zero_le _) h0).2
          have e1 := (hlow 1 (by omega) h).2
          have := (hj'.2 0 (by omega)).2
          have h2 : 0 < (a p * a' (j' 0)) * (a p * a' (j' 1)) := mul_pos_of_neg_of_neg e0 e1
          have h3 : (a p * a' (j' 0)) * (a p * a' (j' 1))
              = (a p * a p) * (a' (j' 0) * a' (j' 1)) := by ring
          rw [h3] at h2
          exact absurd (mul_neg_of_pos_of_neg hapos this) (not_lt.2 h2.le)
        · rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact h
          · exact h.trans (hj'.lt (by omega) (by omega))
      set j : ℕ → ℕ := fun i => Nat.casesOn i (j' 0) fun i => Nat.casesOn i q fun i => j' (i+1)
        with hj
      have s0 := (hlow 0 (Nat.zero_le _) h0).1
      have s0q : a (j' 0) * a q < 0 := by
        have : (a p * a (j' 0)) * (a p * a q) = (a p * a p) * (a (j' 0) * a q) := by ring
        have h2 := mul_neg_of_pos_of_neg s0 hapq
        rw [this] at h2
        exact neg_of_mul_neg_right h2 hapos.le
      refine ⟨j, fun h => ?_, fun i hi => ?_⟩
      · change a (j' 0) = 0 at h
        rw [h, mul_zero] at s0
        exact lt_irrefl _ s0
      rcases i with _ | _ | i
      · exact ⟨h0, s0q⟩
      · change q < j' 1 ∧ a q * a (j' 1) < 0
        have hZ : 0 < Z := by omega
        have h1q := h1 0 hZ
        refine ⟨h1q, ?_⟩
        obtain ⟨w, hw, e⟩ := hhigh 1 hZ h1q
        have h01 := (hj'.2 0 hZ).2
        have e0 := (hlow 0 (Nat.zero_le _) h0).2
        have h2 := mul_pos_of_neg_of_neg e0 h01
        have h3 : (a p * a' (j' 0)) * (a' (j' 0) * a' (j' 1))
            = (a' (j' 0) * a' (j' 0)) * (a p * a' (j' 1)) := by ring
        rw [h3] at h2
        have h4 : 0 < a p * a' (j' 1) := pos_of_mul_pos_right h2 (mul_self_nonneg _)
        rw [e] at h4
        have h5 : a p * (w * a (j' 1)) = w * (a p * a (j' 1)) := by ring
        rw [h5] at h4
        have h6 : 0 < a p * a (j' 1) := pos_of_mul_pos_right h4 hw.le
        have h7 : (a p * a q) * (a p * a (j' 1)) = (a p * a p) * (a q * a (j' 1)) := by ring
        have h8 := mul_neg_of_neg_of_pos hapq h6
        rw [h7] at h8
        exact neg_of_mul_neg_right h8 hapos.le
      · change j' (i+1) < j' (i+2) ∧ a (j' (i+1)) * a (j' (i+2)) < 0
        have hi' : i + 1 < Z := by omega
        exact ⟨(hj'.2 (i+1) hi').1, hstep (i+1) hi' (h1 i (by omega))⟩
    · -- all indices of the chain lie above `q`
      have habove : ∀ i ≤ Z, q < j' i := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact h0
        · exact h0.trans (hj'.lt hi0 hi)
      have hj'a : Alt a Z j' :=
        ⟨fun h => hne' 0 (Nat.zero_le _) (by simp [ha', h]),
          fun i hi => ⟨(hj'.2 i hi).1, hstep i hi (habove i hi.le)⟩⟩
      rcases lt_or_gt_of_ne (mul_ne_zero hap (hj'a.1)) with hs | hs
      · exact ⟨_, hj'a.cons (hpq.trans h0) hs⟩
      · have hq0 : a q * a (j' 0) < 0 := by
          have h7 : (a p * a q) * (a p * a (j' 0)) = (a p * a p) * (a q * a (j' 0)) := by ring
          have h8 := mul_neg_of_neg_of_pos hapq hs
          rw [h7] at h8
          exact neg_of_mul_neg_right h8 hapos.le
        have h2 := (hj'a.cons h0 hq0).cons (p := p) hpq hapq
        exact ⟨_, h2.1, fun i hi => h2.2 i (by omega)⟩

/-- A chain of sign changes of a polynomial on the integers gives as many roots. -/
lemma roots_of_alt {N : ℕ → ℝ} {P : ℝ[X]} {w : ℕ → ℝ} (hw : ∀ k, 0 < w k)
    (hPN : ∀ k : ℕ, P.eval (k:ℝ) = w k * N k) {Z : ℕ} {j : ℕ → ℕ} (h : Alt N Z j) :
    ∃ W : Finset ℝ, W.card = Z ∧ ∀ x ∈ W, P.eval x = 0 ∧ (j 0 : ℝ) < x := by
  have hroot : ∀ i < Z, ∃ x ∈ Ioo (j i : ℝ) (j (i+1) : ℝ), P.eval x = 0 := by
    intro i hi
    obtain ⟨hlt, hs⟩ := h.2 i hi
    have hlt' : (j i : ℝ) ≤ (j (i+1) : ℝ) := by exact_mod_cast hlt.le
    have h0 : P.eval (j i : ℝ) * P.eval (j (i+1) : ℝ) < 0 := by
      rw [hPN, hPN]
      have : w (j i) * N (j i) * (w (j (i+1)) * N (j (i+1)))
          = (w (j i) * w (j (i+1))) * (N (j i) * N (j (i+1))) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos (hw _) (hw _)) hs
    rcases mul_neg_iff.1 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hlt' P.continuous.continuousOn ⟨h2, h1⟩
    · exact intermediate_value_Ioo hlt' P.continuous.continuousOn ⟨h1, h2⟩
  choose! r hr hr0 using hroot
  have hmono : ∀ i i', i < i' → i' < Z → r i < r i' := by
    intro i i' hii hi'
    refine (hr i (hii.trans hi')).2.trans_le (le_trans ?_ (hr i' hi').1.le)
    rcases (Nat.succ_le_of_lt hii).lt_or_eq with h1 | h1
    · exact_mod_cast (h.lt h1 hi'.le).le
    · rw [← h1]
  refine ⟨(Finset.range Z).image r, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' e
    rw [Finset.coe_range] at hi hi'
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact absurd e (hmono i i' h1 hi').ne
    · exact h1
    · exact absurd e (hmono i' i h1 hi).ne'
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    refine ⟨hr0 i hi, lt_of_le_of_lt ?_ (hr i hi).1⟩
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact le_rfl
    · exact_mod_cast (h.lt h1 hi.le).le

lemma card_le_natDegree_of_roots {P : ℝ[X]} (hP : P ≠ 0) (W : Finset ℝ)
    (hW : ∀ x ∈ W, P.eval x = 0) : W.card ≤ P.natDegree := by
  refine le_trans (Finset.card_le_card fun x hx => ?_)
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hW x hx

/-! ## 12. Theorem 4: the folded site frequency spectrum -/

/-- Folded expected count `g_i + g_(n-i)` (for `i = n - i` this is twice the middle class). -/
noncomputable def hfold (n i : ℕ) (S : ℝ) : ℝ := g n i S + g n (n - i) S

/-- The data functions of the folded spectrum: `1` and `h_i` for `1 <= i <= n / 2`. -/
noncomputable def basisF (n : ℕ) (i : Fin (n/2+1)) : EReal → ℝ :=
  if (i:ℕ) = 0 then fun _ => 1 else lethalZero (hfold n i)

/-- The two Bernstein terms belonging to the folded class `i`. -/
noncomputable def qfold (n i : ℕ) : ℝ[X] :=
  (1 - X) ^ (i - 1) * X ^ (n - i - 1) + (1 - X) ^ (n - i - 1) * X ^ (i - 1)

/-- The density of a folded dual polynomial. -/
noncomputable def densF (n : ℕ) (c : Fin (n/2+1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n/2+1), if (i:ℕ) = 0 then 0 else C (c i * (n.choose i : ℝ)) * qfold n i

lemma intervalIntegrable_mul_phi (w : ℝ[X]) (S : ℝ) :
    IntervalIntegrable (fun y => w.eval y * phi S y) volume 0 1 :=
  (w.continuous.mul (continuous_phi S)).intervalIntegrable 0 1

lemma phiInt_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ[X]) (S : ℝ) :
    phiInt (∑ i ∈ s, w i).eval S = ∑ i ∈ s, phiInt (w i).eval S := by
  unfold phiInt
  rw [← intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_mul_phi (w i) S]
  exact intervalIntegral.integral_congr fun y _ => by
    simp only [eval_finsetSum, Finset.sum_mul]

lemma phiInt_C_mul (a : ℝ) (w : ℝ[X]) (S : ℝ) : phiInt (C a * w).eval S = a * phiInt w.eval S := by
  unfold phiInt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ => by simp only [eval_mul, eval_C, mul_assoc]

lemma phiInt_add (v w : ℝ[X]) (S : ℝ) :
    phiInt (v + w).eval S = phiInt v.eval S + phiInt w.eval S := by
  unfold phiInt
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_phi v S)
    (intervalIntegrable_mul_phi w S)]
  exact intervalIntegral.integral_congr fun y _ => by simp only [eval_add, add_mul]

lemma fin_half_le (n : ℕ) (i : Fin (n/2+1)) : (i:ℕ) ≤ n/2 := Nat.le_of_lt_succ i.isLt

lemma hfold_eq (n i : ℕ) (hi : i ≤ n) (S : ℝ) :
    hfold n i S = n.choose i * phiInt (qfold n i).eval S := by
  unfold hfold qfold
  rw [g_eq_phiInt_poly, g_eq_phiInt_poly, phiInt_add]
  simp only [Nat.choose_symm hi, Nat.sub_sub_self hi]
  ring

lemma comb_basisF_coe {n : ℕ} (c : Fin (n/2+1) → ℝ) (cd x : ℝ) :
    comb (basisF n) (lethalZero d) c cd (x : EReal) = trans (c 0) (densF n c) cd x := by
  unfold comb trans densF
  rw [lethalZero_coe, phiInt_sum]
  congr 1
  have h0 : c 0 = ∑ i : Fin (n/2+1), if (i:ℕ) = 0 then c i else 0 := by
    simp [Fin.val_eq_zero_iff]
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold basisF
  by_cases hi : (i:ℕ) = 0
  · simp [hi, phiInt]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, zero_add, lethalZero_coe,
      hfold_eq n i (by have := fin_half_le n i; omega), phiInt_C_mul]
    ring

lemma comb_basisF_bot {n : ℕ} (c : Fin (n/2+1) → ℝ) (cd : ℝ) :
    comb (basisF n) (lethalZero d) c cd ⊥ = c 0 := by
  unfold comb
  rw [lethalZero_bot, mul_zero, add_zero, Finset.sum_eq_single 0]
  · simp [basisF]
  · intro i _ hi
    have : (i:ℕ) ≠ 0 := by simpa [Fin.val_eq_zero_iff] using hi
    unfold basisF
    rw [ite_eq_right this, lethalZero_bot, mul_zero]
  · simp

lemma densF_symm (n : ℕ) (c : Fin (n/2+1) → ℝ) : (densF n c).comp (1 - X) = densF n c := by
  have h1 : (1 - X : ℝ[X]).comp (1 - X) = X := by
    rw [sub_comp, one_comp, X_comp]; ring
  unfold densF
  rw [sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [zero_comp]
  · rw [mul_comp, C_comp]
    congr 1
    unfold qfold
    simp only [add_comp, mul_comp, pow_comp, h1, X_comp]
    ring

lemma natDegree_densF_le {n : ℕ} (c : Fin (n/2+1) → ℝ) : (densF n c).natDegree ≤ n - 2 := by
  unfold densF
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  split_ifs with hi
  · simp
  have hi' := fin_half_le n i
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  have key : ∀ a b : ℕ, a + b ≤ n - 2 → ((1 - X : ℝ[X]) ^ a * X ^ b).natDegree ≤ n - 2 := by
    intro a b hab
    refine natDegree_mul_le.trans (le_trans (Nat.add_le_add ?_ (natDegree_X_pow_le b)) hab)
    exact natDegree_pow_le.trans (by
      calc a * (1 - X : ℝ[X]).natDegree ≤ a * 1 := Nat.mul_le_mul_left _ h1
        _ = a := mul_one a)
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold qfold
  exact (natDegree_add_le _ _).trans (max_le (key _ _ (by omega)) (key _ _ (by omega)))

/-- The folded Bernstein pairs are linearly independent. -/
lemma densF_eq_zero {n : ℕ} (hn : 2 ≤ n) (c : Fin (n/2+1) → ℝ) (h : densF n c = 0) :
    ∀ i : Fin (n/2+1), (i:ℕ) ≠ 0 → c i = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i1, hi1, hc1⟩ := hcon
  classical
  set s := Finset.univ.filter fun i : Fin (n/2+1) => (i:ℕ) ≠ 0 ∧ c i ≠ 0 with hs
  have hne : s.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hc1⟩⟩
  set i0 := s.min' hne with hi0
  obtain ⟨_, h00, hc0⟩ := Finset.mem_filter.1 (s.min'_mem hne)
  rw [← hi0] at h00 hc0
  have hmin : ∀ i : Fin (n/2+1), (i:ℕ) ≠ 0 → c i ≠ 0 → (i0:ℕ) ≤ i := fun i h1 h2 =>
    Fin.le_def.1 (s.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
  set Q : ℝ[X] := ∑ i : Fin (n/2+1), if (i:ℕ) = 0 ∨ c i = 0 then 0 else
    C (c i * (n.choose i : ℝ)) * ((1 - X) ^ ((i:ℕ) - i0) * X ^ (n - i - 1)
      + (1 - X) ^ (n - i - i0) * X ^ ((i:ℕ) - 1)) with hQ
  have hfac : densF n c = (1 - X) ^ ((i0:ℕ) - 1) * Q := by
    rw [hQ, densF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : (i:ℕ) = 0
    · simp [h1]
    by_cases h2 : c i = 0
    · simp [h1, h2]
    rw [ite_eq_right h1, ite_eq_right (not_or.2 ⟨h1, h2⟩)]
    have h3 := hmin i h1 h2
    have h4 := fin_half_le n i
    have e1 : (i:ℕ) - 1 = ((i0:ℕ) - 1) + ((i:ℕ) - i0) := by omega
    have e2 : n - (i:ℕ) - 1 = ((i0:ℕ) - 1) + (n - i - i0) := by omega
    unfold qfold
    conv_lhs => arg 2; arg 1; arg 1; rw [e1]
    conv_lhs => arg 2; arg 2; arg 1; rw [e2]
    rw [pow_add, pow_add]
    ring
  have hX : (1 - X : ℝ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] => p.eval 0) h0
    simp at this
  rw [hfac, mul_eq_zero] at h
  have hQ0 : Q = 0 := h.resolve_left (pow_ne_zero _ hX)
  have hQ1 := congrArg (fun p : ℝ[X] => p.eval 1) hQ0
  simp only [eval_zero] at hQ1
  rw [hQ, eval_finsetSum, Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)] at hQ1
  · rw [ite_eq_right (not_or.2 ⟨h00, hc0⟩)] at hQ1
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      one_pow, mul_one, pow_zero, Nat.sub_self] at hQ1
    have h4 := fin_half_le n i0
    have hch : (n.choose i0 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : (i0:ℕ) ≤ n)).ne'
    have hpos : (0:ℝ) < 1 + (0:ℝ) ^ (n - (i0:ℕ) - i0) := by
      have : (0:ℝ) ≤ (0:ℝ) ^ (n - (i0:ℕ) - i0) := pow_nonneg le_rfl _
      linarith
    rcases mul_eq_zero.1 hQ1 with h5 | h5
    · exact (mul_ne_zero hc0 hch) h5
    · exact hpos.ne' h5
  · intro i _ hi
    split_ifs with h1
    · rw [eval_zero]
    rw [not_or] at h1
    have h3 := hmin i h1.1 h1.2
    have h4 := fin_half_le n i
    have h5 : (i0:ℕ) < i := lt_of_le_of_ne h3 fun e => hi (Fin.ext e.symm)
    have e1 : (i:ℕ) - i0 ≠ 0 := by omega
    have e2 : n - (i:ℕ) - i0 ≠ 0 := by omega
    simp [zero_pow e1, zero_pow e2]

/-- The density in the variable `w = 1 - 2y`, halved. -/
noncomputable def Rpoly (P : ℝ[X]) : ℝ[X] := C (1/2) * P.comp (C (1/2) * (1 - X))

lemma eval_Rpoly (P : ℝ[X]) (w : ℝ) : (Rpoly P).eval w = 1/2 * P.eval ((1 - w)/2) := by
  simp only [Rpoly, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X]
  congr 2
  ring

lemma eval_symm {P : ℝ[X]} (hP : P.comp (1 - X) = P) (y : ℝ) : P.eval (1 - y) = P.eval y := by
  conv_rhs => rw [← hP]
  simp [eval_comp]

lemma eval_Rpoly_even {P : ℝ[X]} (hP : P.comp (1 - X) = P) {n m : ℕ} (hdeg : P.natDegree ≤ n - 2)
    (hm : n ≤ 2*m+1) (hm1 : 1 ≤ m) (w : ℝ) :
    (Rpoly P).eval w = ∑ j ∈ Finset.range m, (Rpoly P).coeff (2*j) * w^(2*j) := by
  set R := Rpoly P with hR
  have hRdeg : R.natDegree < 2*m := by
    have h1 : R.natDegree ≤ P.natDegree := by
      refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      have : (C (1/2) * (1 - X) : ℝ[X]).natDegree ≤ 1 := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
        simp
      exact (Nat.mul_le_mul_left _ this).trans_eq (mul_one _)
    omega
  have heven : ∀ x : ℝ, R.eval (-x) = R.eval x := by
    intro x
    rw [hR, eval_Rpoly, eval_Rpoly]
    congr 1
    rw [← eval_symm hP ((1 - x)/2)]
    congr 1
    ring
  have hsum : ∀ x : ℝ, R.eval x = ∑ k ∈ Finset.range (2*m), R.coeff k * x^k := fun x =>
    eval_eq_sum_range' hRdeg x
  have h2 : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ k ∈ Finset.range (2*m), (f k * w^k + f k * (-w)^k)
      = 2 * ∑ j ∈ Finset.range m, f (2*j) * w^(2*j) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Even.neg_pow (even_two_mul m),
        Odd.neg_pow (odd_two_mul_add_one m)]
      ring
  have h3 := h2 R.coeff m
  rw [Finset.sum_add_distrib, ← hsum, ← hsum, heven] at h3
  linarith

/-- Rewriting a symmetric density as an integral over `w` in `[0, 1]`. -/
lemma phiInt_eq_Rpoly {P : ℝ[X]} (hP : P.comp (1 - X) = P) (S : ℝ) :
    phiInt P.eval S
      = ∫ w in (0:ℝ)..1, (Rpoly P).eval w * (phi S ((1 - w)/2) + phi S ((1 + w)/2)) := by
  set f := fun y => P.eval y * phi S y with hf
  have hfc : Continuous f := P.continuous.mul (continuous_phi S)
  have h1 : ∫ w in (0:ℝ)..1, (1/2) * f ((1 - w)/2) = ∫ y in (0:ℝ)..(1/2), f y := by
    have := intervalIntegral.integral_comp_sub_mul (f := f) (a := 0) (b := 1)
      (c := (1/2:ℝ)) (by norm_num) (1/2)
    rw [intervalIntegral.integral_const_mul]
    have e : ∀ w : ℝ, (1 - w)/2 = 1/2 - 1/2 * w := fun w => by ring
    simp only [e]
    rw [this, smul_eq_mul]
    norm_num
    ring
  have h2 : ∫ w in (0:ℝ)..1, (1/2) * f ((1 + w)/2) = ∫ y in (1/2:ℝ)..1, f y := by
    have := intervalIntegral.integral_comp_add_mul (f := f) (a := 0) (b := 1)
      (c := (1/2:ℝ)) (by norm_num) (1/2)
    rw [intervalIntegral.integral_const_mul]
    have e : ∀ w : ℝ, (1 + w)/2 = 1/2 + 1/2 * w := fun w => by ring
    simp only [e]
    rw [this, smul_eq_mul]
    norm_num
    ring
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hfc.intervalIntegrable a b
  have hc1 : Continuous fun w : ℝ => (1/2) * f ((1 - w)/2) := by fun_prop
  have hc2 : Continuous fun w : ℝ => (1/2) * f ((1 + w)/2) := by fun_prop
  change ∫ y in (0:ℝ)..1, f y = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1), ← h1, ← h2,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  have e : P.eval ((1 + w)/2) = P.eval ((1 - w)/2) := by
    rw [← eval_symm hP ((1 - w)/2)]
    congr 1
    ring
  simp only [hf, eval_Rpoly, e]
  ring

/-- The elementary identities behind the substitution `S = -2 t`. -/
lemma phi_pair (t w : ℝ) (ht : t ≠ 0) :
    Real.exp t * Real.sinh t * (phi (-2*t) ((1 - w)/2) + phi (-2*t) ((1 + w)/2))
      = Real.exp t * Real.cosh (w*t) - 1 := by
  have hS : -2*t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h1 : (1:ℝ) - Real.exp t ^ 2 ≠ 0 := by
    intro h
    have h2 : Real.exp (2*t) = 1 := by
      rw [two_mul, Real.exp_add]; linear_combination -h
    rw [Real.exp_eq_one_iff] at h2
    exact ht (by linarith)
  have e0 : Real.exp (-(-2*t)) = Real.exp t ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have e1 : Real.exp (-(-2*t) * ((1 - w)/2)) = Real.exp t / Real.exp (w*t) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e2 : Real.exp (-(-2*t) * ((1 + w)/2)) = Real.exp t * Real.exp (w*t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hW : Real.exp (w*t) ≠ 0 := (Real.exp_pos _).ne'
  unfold phi
  rw [ite_eq_right hS, ite_eq_right hS, e0, e1, e2, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    Real.exp_neg]
  field_simp
  ring

lemma d_pair (t : ℝ) (ht : t ≠ 0) : Real.exp t * Real.sinh t * d (-2*t) = t := by
  have hS : -2*t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h1 : (1:ℝ) - Real.exp t ^ 2 ≠ 0 := by
    intro h
    have h2 : Real.exp (2*t) = 1 := by
      rw [two_mul, Real.exp_add]; linear_combination -h
    rw [Real.exp_eq_one_iff] at h2
    exact ht (by linarith)
  have e0 : Real.exp (-(-2*t)) = Real.exp t ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  unfold d
  rw [ite_eq_right hS, e0, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

lemma hasSum_cosh' (x : ℝ) :
    HasSum (fun k : ℕ => if Even k then x^k / (k.factorial : ℝ) else 0) (Real.cosh x) := by
  have h : ∀ y : ℝ, HasSum (fun k : ℕ => y^k / (k.factorial : ℝ)) (Real.exp y) := fun y => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  rw [Real.cosh_eq]
  refine (((h x).add (h (-x))).div_const 2).congr_fun fun k => ?_
  split_ifs with hk
  · rw [hk.neg_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 hk).neg_pow]; ring

/-- The even moments of a continuous weight. -/
noncomputable def evenMoment (r : ℝ → ℝ) (k : ℕ) : ℝ :=
  if Even k then ∫ w in (0:ℝ)..1, r w * w^k else 0

lemma abs_evenMoment_le {r : ℝ → ℝ} (hr : Continuous r) (k : ℕ) :
    |evenMoment r k| ≤ ∫ w in (0:ℝ)..1, |r w| := by
  unfold evenMoment
  split_ifs
  · rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun w hw => ?_) (hr.abs.intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1.le hw.2)
  · rw [abs_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun w _ => abs_nonneg _

lemma integral_mul_cosh {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    ∫ w in (0:ℝ)..1, r w * Real.cosh (w*t) = egf (evenMoment r) t := by
  set F : ℕ → ℝ → ℝ := fun k w =>
    r w * (if Even k then (w*t)^k / (k.factorial : ℝ) else 0) with hF
  have key : HasSum (fun k => ∫ w in (0:ℝ)..1, F k w)
      (∫ w in (0:ℝ)..1, r w * Real.cosh (w*t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k w => |r w| * (|t|^k / (k.factorial : ℝ))) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF]
      split_ifs <;> fun_prop
    · refine Eventually.of_forall fun w hw => ?_
      rw [uIoc_of_le zero_le_one] at hw
      simp only [hF, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs
      · rw [abs_div, abs_pow, Nat.abs_cast, abs_mul, abs_of_pos hw.1]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ k) (Nat.cast_nonneg _)
        · exact mul_nonneg hw.1.le (abs_nonneg _)
        · exact mul_le_of_le_one_left (abs_nonneg _) hw.2
      · rw [abs_zero]; positivity
    · refine Eventually.of_forall fun w _ => ?_
      exact (Real.summable_pow_div_factorial |t|).mul_left _
    · have : (fun w => ∑' k : ℕ, |r w| * (|t|^k / (k.factorial : ℝ)))
          = fun w => |r w| * ∑' k : ℕ, |t|^k / (k.factorial : ℝ) := funext fun w => tsum_mul_left
      rw [this]
      exact (hr.abs.mul continuous_const).intervalIntegrable _ _
    · refine Eventually.of_forall fun w _ => ?_
      exact (hasSum_cosh' (w*t)).mul_left (r w)
  rw [← key.tsum_eq]
  unfold egf evenMoment
  refine tsum_congr fun k => ?_
  simp only [hF]
  split_ifs
  · rw [mul_div_assoc, show (∫ w in (0:ℝ)..1, r w * w^k) * (t^k / (k.factorial : ℝ))
        = ∫ w in (0:ℝ)..1, (r w * w^k) * (t^k / (k.factorial : ℝ)) from
      (intervalIntegral.integral_mul_const _ _).symm]
    exact intervalIntegral.integral_congr fun w _ => by simp only [mul_pow]; ring
  · simp

/-- **Theorem 4.** A nonzero combination of `1, h_1, ..., h_m` and `d`, `m = n / 2`, has at most
`m + 1` zeros on `[-inf, 0]`, and at most `m` if `d` does not occur. Zeros at points `S < 0` are
counted with multiplicity, the endpoints `0` and `-inf` once. -/
theorem chebSystem_fold (n : ℕ) (hn : 2 ≤ n) : ChebSystem 0 (basisF n) (lethalZero d) := by
  set m := n/2 with hm
  have hm1 : 1 ≤ m := by omega
  -- the common analytic representation
  have main : ∀ (c : Fin (m+1) → ℝ) (cd : ℝ),
      (c 0 = 0 ∧ Rpoly (densF n c) = 0 → ∀ i, c i = 0) ∧
      (¬(c 0 = 0 ∧ Rpoly (densF n c) = 0) →
        ∃ (Pr : ℝ[X]) (a : ℕ → ℝ) (N w : ℕ → ℝ) (G : ℝ → ℝ),
          Pr ≠ 0 ∧ Pr.natDegree + (if c 0 = 0 then 1 else 0) ≤ m ∧ (∀ k, 0 < w k) ∧
          (∀ k : ℕ, Pr.eval (k:ℝ) = w k * N k) ∧ (∀ k, a k = N ((k+1)/2)) ∧ Geom a ∧
          (∀ t, G t = Real.exp t * Real.sinh t * trans (c 0) (densF n c) cd (-2*t)) ∧
          (∀ t, HasDerivAt G (cd + Real.exp t * egf a t) t) ∧
          cd + N 0 = trans (c 0) (densF n c) cd 0) := by
    intro c cd
    set P := densF n c with hP
    set R := Rpoly P with hR
    have hsymm : P.comp (1 - X) = P := densF_symm n c
    constructor
    · rintro ⟨h0, hR0⟩
      have hP0 : P = 0 := by
        refine Polynomial.funext fun y => ?_
        have h1 := eval_Rpoly P (1 - 2*y)
        rw [← hR, hR0, eval_zero] at h1
        have e : (1 - (1 - 2*y))/2 = y := by ring
        rw [e] at h1
        rw [eval_zero]; linarith
      intro i
      by_cases hi : (i:ℕ) = 0
      · rw [show i = 0 from Fin.ext hi]; exact h0
      · exact densF_eq_zero hn c hP0 i hi
    intro hne
    set r : ℕ → ℝ := fun j => R.coeff (2*j) with hr
    have hRe : ∀ x, R.eval x = ∑ j ∈ Finset.range m, r j * x^(2*j) := fun x =>
      eval_Rpoly_even hsymm (natDegree_densF_le c) (by omega) hm1 x
    set lin : ℕ → ℝ[X] := fun j => C 2 * X + C (2*(j:ℝ)+1) with hlin
    have hlin_eval : ∀ j (x : ℝ), (lin j).eval x = 2*x + 2*(j:ℝ) + 1 := fun j x => by
      simp only [hlin, eval_add, eval_mul, eval_C, eval_X]; ring
    have hlin_deg : ∀ j, (lin j).natDegree ≤ 1 := fun j => natDegree_linear_le
    set Pr : ℝ[X] := C (c 0) * ∏ l ∈ Finset.range m, lin l
      + ∑ j ∈ Finset.range m, C (r j) * ∏ l ∈ (Finset.range m).erase j, lin l with hPr
    set N : ℕ → ℝ := fun k => c 0 + ∑ j ∈ Finset.range m, r j / (2*(k:ℝ) + 2*(j:ℝ) + 1) with hN
    set w : ℕ → ℝ := fun k => ∏ l ∈ Finset.range m, (lin l).eval (k:ℝ) with hw
    have hwpos : ∀ k, 0 < w k := fun k => Finset.prod_pos fun l _ => by
      rw [hlin_eval]; positivity
    have hPN : ∀ k : ℕ, Pr.eval (k:ℝ) = w k * N k := by
      intro k
      simp only [hPr, hN, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [hw]; ring
      refine Finset.sum_congr rfl fun j hj => ?_
      have h1 := Finset.mul_prod_erase (Finset.range m) (fun l => (lin l).eval (k:ℝ)) hj
      have h2 : 0 < 2*(k:ℝ) + 2*(j:ℝ) + 1 := by positivity
      simp only [hw]
      rw [← h1, hlin_eval j]
      field_simp
    have hPr0 : Pr ≠ 0 := by
      intro h0
      have hr0 : ∀ j < m, r j = 0 := by
        intro j hj
        have h1 := congrArg (fun p : ℝ[X] => p.eval (-(2*(j:ℝ)+1)/2)) h0
        simp only [hPr, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eval_zero] at h1
        have hz : (lin j).eval (-(2*(j:ℝ)+1)/2) = 0 := by rw [hlin_eval]; ring
        rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) hz, mul_zero, zero_add,
          Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)] at h1
        · refine (mul_eq_zero.1 h1).resolve_right ?_
          refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
          rw [hlin_eval]
          have hlj := Finset.ne_of_mem_erase hl
          intro h2
          have : (l:ℝ) = j := by linarith
          exact hlj (by exact_mod_cast this)
        · intro i _ hij
          rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_range.2 hj⟩) hz,
            mul_zero]
      have hR0 : R = 0 := by
        refine Polynomial.funext fun x => ?_
        rw [hRe, eval_zero]
        exact Finset.sum_eq_zero fun j hj => by rw [hr0 j (Finset.mem_range.1 hj), zero_mul]
      have hc0 : c 0 = 0 := by
        have h1 := hPN 0
        rw [h0, eval_zero] at h1
        have h2 : N 0 = 0 := (mul_eq_zero.1 h1.symm).resolve_left (hwpos 0).ne'
        simp only [hN] at h2
        rwa [Finset.sum_eq_zero (fun j hj => by rw [hr0 j (Finset.mem_range.1 hj), zero_div]),
          add_zero] at h2
      exact hne ⟨hc0, hR0⟩
    have hprod_deg : ∀ s : Finset ℕ, (∏ l ∈ s, lin l).natDegree ≤ s.card := fun s => by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ => hlin_deg l).trans ?_
      simp
    have hdeg : Pr.natDegree + (if c 0 = 0 then 1 else 0) ≤ m := by
      have h2 : (∑ j ∈ Finset.range m,
          C (r j) * ∏ l ∈ (Finset.range m).erase j, lin l).natDegree ≤ m - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        refine (natDegree_C_mul_le _ _).trans ((hprod_deg _).trans ?_)
        rw [Finset.card_erase_of_mem hj, Finset.card_range]
      split_ifs with h0
      · rw [hPr, h0, C_0, zero_mul, zero_add]; omega
      · rw [add_zero, hPr]
        refine (natDegree_add_le _ _).trans (max_le ?_ (h2.trans (Nat.sub_le _ _)))
        exact (natDegree_C_mul_le _ _).trans ((hprod_deg _).trans (Finset.card_range m).le)
    -- the power series
    have hRc : Continuous fun x => R.eval x := R.continuous
    set e := evenMoment (fun x => R.eval x) with he
    have heg : Geom e := geom_of_bounded (abs_evenMoment_le hRc)
    set a : ℕ → ℝ := fun k => N ((k+1)/2) with ha
    have hNint : ∀ k : ℕ, N k = c 0 + ∫ x in (0:ℝ)..1, R.eval x * x^(2*k) := by
      intro k
      simp only [hN]
      congr 1
      have h1 : (fun x => R.eval x * x^(2*k))
          = fun x => ∑ j ∈ Finset.range m, r j * x^(2*j+2*k) := funext fun x => by
        rw [hRe, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
      rw [h1, intervalIntegral.integral_finsetSum fun j _ =>
        (show Continuous fun x : ℝ => r j * x^(2*j+2*k) by fun_prop).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    have hasplit : ∀ k, a k = c 0 + (e k + e (k+1)) := by
      intro k
      simp only [ha, hNint, he, evenMoment]
      rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h1 : (k+1)/2 = i := by omega
        have h2 : Even k := ⟨i, hi⟩
        have h3 : ¬Even (k+1) := by rw [Nat.even_add_one]; exact not_not_intro h2
        rw [ite_eq_left h2, ite_eq_right h3, add_zero, h1, show 2*i = k by omega]
      · have h1 : (k+1)/2 = i+1 := by omega
        have h2 : ¬Even k := Nat.not_even_iff_odd.2 ⟨i, hi⟩
        have h3 : Even (k+1) := ⟨i+1, by omega⟩
        rw [ite_eq_right h2, ite_eq_left h3, zero_add, h1, show 2*(i+1) = k+1 by omega]
    set cst : ℕ → ℝ := fun _ => c 0 with hcst
    have hcg : Geom cst := geom_of_bounded (M := |c 0|) fun _ => le_rfl
    have hag : Geom a := by
      have : a = fun k => cst k + (e k + e (k+1)) := funext hasplit
      rw [this]; exact hcg.add (heg.add heg.shift)
    have hcst_egf : ∀ t, egf cst t = c 0 * Real.exp t := by
      intro t
      unfold egf
      rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun k => by rw [hcst]; ring
    have haegf : ∀ t, egf a t = c 0 * Real.exp t + (egf e t + egf (fun k => e (k+1)) t) := by
      intro t
      have : a = fun k => cst k + (e k + e (k+1)) := funext hasplit
      rw [this, egf_add hcg (heg.add heg.shift), egf_add heg heg.shift, hcst_egf]
    set K := ∫ x in (0:ℝ)..1, R.eval x with hK
    set G : ℝ → ℝ := fun t => c 0 * (Real.exp t * Real.exp t - 1) / 2
      + (Real.exp t * egf e t - K) + cd * t with hG
    have hGd : ∀ t, HasDerivAt G (cd + Real.exp t * egf a t) t := by
      intro t
      have h1 := (((Real.hasDerivAt_exp t).mul (Real.hasDerivAt_exp t)).sub_const 1
        |>.const_mul (c 0)).div_const 2
      have h2 := ((Real.hasDerivAt_exp t).mul (hasDerivAt_egf heg t)).sub_const K
      have h3 := (hasDerivAt_id t).const_mul cd
      refine ((h1.add h2).add h3).congr_deriv ?_
      rw [haegf]; ring
    have hGF : ∀ t, G t = Real.exp t * Real.sinh t * trans (c 0) P cd (-2*t) := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · have h1 : egf e 0 = K := by
          rw [he, ← integral_mul_cosh hRc]
          simp [hK]
        simp [hG, h1]
      have hsinh : Real.exp t * Real.sinh t = (Real.exp t * Real.exp t - 1)/2 := by
        have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        rw [Real.sinh_eq]; linear_combination (-1/2 : ℝ) * this
      have h1 : Real.exp t * Real.sinh t * phiInt P.eval (-2*t) = Real.exp t * egf e t - K := by
        rw [phiInt_eq_Rpoly hsymm, ← hR, ← intervalIntegral.integral_const_mul, he,
          ← integral_mul_cosh hRc, ← intervalIntegral.integral_const_mul, hK,
          ← intervalIntegral.integral_sub
            ((show Continuous fun x => Real.exp t * (R.eval x * Real.cosh (x*t)) by
              fun_prop).intervalIntegrable _ _) (hRc.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun x _ => ?_
        linear_combination (R.eval x) * phi_pair t x ht
      have h2 := d_pair t ht
      simp only [hG, trans]
      linear_combination -h1 - cd * h2 - (c 0) * hsinh
    have h0 : cd + N 0 = trans (c 0) P cd 0 := by
      have h1 : phiInt P.eval 0 = K := by
        rw [phiInt_eq_Rpoly hsymm, ← hR, hK]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have : phi 0 ((1 - x)/2) + phi 0 ((1 + x)/2) = 1 := by
          simp only [phi, ite_true]; ring
        simp only [this, mul_one]
      have h2 : d 0 = 1 := by simp [d]
      rw [trans, h1, h2, mul_one, hNint]
      simp only [mul_zero, pow_zero, mul_one]
      ring
    exact ⟨Pr, a, N, w, G, hPr0, hdeg, hwpos, hPN, fun _ => rfl, hag, hGF, hGd, h0⟩
  -- consequences for the number of zeros
  have facts : ∀ (Pr : ℝ[X]) (a N w : ℕ → ℝ), Pr ≠ 0 → (∀ k, 0 < w k) →
      (∀ k : ℕ, Pr.eval (k:ℝ) = w k * N k) → (∀ k, a k = N ((k+1)/2)) → Geom a →
      (∀ K, HasZeros (egf a) (Ioi 0) K → K + (if N 0 = 0 then 1 else 0) ≤ Pr.natDegree) ∧
      (∀ K, HasZeros (egf fun k => a k + a (k+1)) (Ioi 0) K → K ≤ Pr.natDegree) ∧
      (HasZeros (egf fun k => a k + a (k+1)) (Ioi 0) Pr.natDegree → N 0 < 0 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), egf (fun k => a k + a (k+1)) t < 0) := by
    intro Pr a N w hPr hw hPN haN hag
    set b : ℕ → ℝ := fun k => a k + a (k+1) with hb
    have hbg : Geom b := hag.add hag.shift
    have hNne : ∃ i, N (i+1) ≠ 0 := by
      by_contra h
      push Not at h
      refine hPr (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
      refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((i+1 : ℕ):ℝ))
        (fun i j hij => by simpa using hij) fun i => ?_
      change Pr.eval ((i+1 : ℕ):ℝ) = 0
      rw [hPN, h i, mul_zero]
    obtain ⟨i, hi⟩ := hNne
    have ha_ne : ∃ k, a k ≠ 0 := ⟨2*i+1, by
      rw [haN, show (2*i+1+1)/2 = i+1 by omega]; exact hi⟩
    have hb_ne : ∃ k, b k ≠ 0 := ⟨2*i+1, by
      have : b (2*i+1) = N (i+1) + N (i+1) := by
        simp only [hb, haN]
        rw [show (2*i+1+1)/2 = i+1 by omega, show (2*i+1+1+1)/2 = i+1 by omega]
      rw [this, ← two_mul]
      exact mul_ne_zero two_ne_zero hi⟩
    have transfer : ∀ K j, Alt b K j → ∃ κ, Alt N K κ ∧ 0 < N (κ 0) * b (j 0) := by
      intro K j hj
      have hne := hj.ne
      have pick : ∀ i, ∃ q : ℕ, i ≤ K → (j i + 1)/2 ≤ q ∧ q ≤ (j i + 2)/2 ∧ 0 < N q * b (j i) := by
        intro i
        by_cases hiK : i ≤ K
        swap
        · exact ⟨0, fun h => absurd h hiK⟩
        have h0 := mul_self_pos.2 (hne i hiK)
        have h1 : b (j i) = N ((j i + 1)/2) + N ((j i + 2)/2) := by
          simp only [hb, haN]
        have h2 : b (j i) * b (j i)
            = N ((j i + 1)/2) * b (j i) + N ((j i + 2)/2) * b (j i) := by
          rw [← add_mul, ← h1]
        rcases lt_or_ge 0 (N ((j i + 1)/2) * b (j i)) with h3 | h3
        · exact ⟨_, fun _ => ⟨le_rfl, by omega, h3⟩⟩
        · exact ⟨_, fun _ => ⟨by omega, le_rfl, by linarith⟩⟩
      choose κ hκ using pick
      refine ⟨κ, ⟨?_, fun i hiK => ?_⟩, (hκ 0 (Nat.zero_le _)).2.2⟩
      · intro h
        have := (hκ 0 (Nat.zero_le _)).2.2
        rw [h, zero_mul] at this
        exact lt_irrefl _ this
      obtain ⟨l1, u1, s1⟩ := hκ i hiK.le
      obtain ⟨l2, u2, s2⟩ := hκ (i+1) hiK
      have h1 := (hj.2 i hiK).1
      have hneg : N (κ i) * N (κ (i+1)) < 0 := by
        have h2 := mul_pos s1 s2
        have h3 : N (κ i) * b (j i) * (N (κ (i+1)) * b (j (i+1)))
            = (N (κ i) * N (κ (i+1))) * (b (j i) * b (j (i+1))) := by ring
        rw [h3] at h2
        exact neg_of_mul_pos_left h2 (hj.2 i hiK).2.le
      refine ⟨lt_of_le_of_ne (by omega) fun e => ?_, hneg⟩
      rw [e] at hneg
      exact absurd hneg (not_lt.2 (mul_self_nonneg _))
    have hb_le : ∀ K, HasZeros (egf b) (Ioi 0) K → K ≤ Pr.natDegree := by
      intro K hK
      obtain ⟨j, hj⟩ := descartes K b hbg hb_ne hK
      obtain ⟨κ, hκ, _⟩ := transfer K j hj
      obtain ⟨W, hW, hWr⟩ := roots_of_alt hw hPN hκ
      rw [← hW]
      exact card_le_natDegree_of_roots hPr W fun x hx => (hWr x hx).1
    refine ⟨fun K hK => ?_, hb_le, fun hK hN0 => ?_⟩
    · obtain ⟨j, hj⟩ := descartes K a hag ha_ne hK
      have hne := hj.ne
      have hκ : Alt N K (fun i => (j i + 1)/2) := by
        refine ⟨by rw [← haN]; exact hj.1, fun i hiK => ?_⟩
        obtain ⟨hlt, hs⟩ := hj.2 i hiK
        rw [haN, haN] at hs
        change (j i + 1)/2 < (j (i+1) + 1)/2 ∧ N ((j i + 1)/2) * N ((j (i+1) + 1)/2) < 0
        refine ⟨lt_of_le_of_ne (by omega) fun e => ?_, hs⟩
        rw [e] at hs
        exact absurd hs (not_lt.2 (mul_self_nonneg _))
      obtain ⟨W, hW, hWr⟩ := roots_of_alt hw hPN hκ
      split_ifs with h0
      · have hpos : (0:ℝ) < (((j 0 + 1)/2 : ℕ) : ℝ) := by
          have : (j 0 + 1)/2 ≠ 0 := fun e => hκ.1 (by
            change N ((j 0 + 1)/2) = 0
            rw [e]; exact h0)
          exact_mod_cast Nat.pos_of_ne_zero this
        have h0W : (0:ℝ) ∉ W := fun h => by
          have := (hWr 0 h).2
          linarith
        have := card_le_natDegree_of_roots hPr (insert 0 W) fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · have := hPN 0
            rwa [Nat.cast_zero, h0, mul_zero] at this
          · exact (hWr x hx).1
        rwa [Finset.card_insert_of_notMem h0W, hW] at this
      · rw [add_zero, ← hW]
        exact card_le_natDegree_of_roots hPr W fun x hx => (hWr x hx).1
    · obtain ⟨j, hj⟩ := descartes _ b hbg hb_ne hK
      classical
      set p := Nat.find hb_ne with hp
      have hbp : b p ≠ 0 := Nat.find_spec hb_ne
      have hbefore : ∀ k < p, b k = 0 := fun k hk => not_not.1 (Nat.find_min hb_ne hk)
      have hpj : p ≤ j 0 := Nat.find_min' hb_ne hj.1
      have hsame : 0 < b p * b (j 0) := by
        rcases lt_or_gt_of_ne (mul_ne_zero hbp hj.1) with h | h
        swap
        · exact h
        have hlt : p < j 0 := lt_of_le_of_ne hpj fun e => by
          rw [e] at h
          exact absurd h (not_lt.2 (mul_self_nonneg _))
        have := hb_le _ (show HasZeros (egf b) (Ioi 0) Pr.natDegree from hK)
        obtain ⟨κ, hκ, _⟩ := transfer _ _ (hj.cons hlt h)
        obtain ⟨W, hW, hWr⟩ := roots_of_alt hw hPN hκ
        have := card_le_natDegree_of_roots hPr W fun x hx => (hWr x hx).1
        omega
      obtain ⟨κ, hκ, hs⟩ := transfer _ j hj
      obtain ⟨W, hW, hWr⟩ := roots_of_alt hw hPN hκ
      have hbj : b (j 0) < 0 := by
        by_contra hcon
        have hbj : 0 < b (j 0) := lt_of_le_of_ne (not_lt.1 hcon) hj.1.symm
        have hNκ : 0 < N (κ 0) := pos_of_mul_pos_left hs hbj.le
        have hκ0 : κ 0 ≠ 0 := fun e => by rw [e] at hNκ; linarith
        have h1 : Pr.eval ((0:ℕ):ℝ) < 0 := by
          rw [hPN]; exact mul_neg_of_pos_of_neg (hw 0) hN0
        have h2 : 0 < Pr.eval ((κ 0 : ℕ):ℝ) := by
          rw [hPN]; exact mul_pos (hw _) hNκ
        rw [Nat.cast_zero] at h1
        obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (Nat.cast_nonneg (κ 0))
          Pr.continuous.continuousOn ⟨h1, h2⟩
        have hxW : x ∉ W := fun h => by
          have := (hWr x h).2
          linarith [hx.2]
        have := card_le_natDegree_of_roots hPr (insert x W) fun y hy => by
          rcases Finset.mem_insert.1 hy with rfl | hy
          exacts [hx0, (hWr y hy).1]
        rw [Finset.card_insert_of_notMem hxW, hW] at this
        omega
      have hbpneg : b p < 0 := neg_of_mul_pos_left hsame hbj.le
      filter_upwards [egf_sign_near_zero p b hbg hbefore hbp] with t ht
      exact neg_of_mul_pos_right ht hbpneg.le
  -- the zeros of `F (-2 t)` for `t > 0`
  have pull : ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → ∀ (Z : Finset ℝ) (ν : ℝ → ℕ), (∀ z ∈ Z, z < 0) →
      (∀ z ∈ Z, ∀ k < ν z, iteratedDeriv k F z = 0) →
      HasZeros (fun t => F (-2*t)) (Ioi 0) (∑ z ∈ Z, ν z) := by
    intro F hF Z ν hZ hν
    have hinj : Set.InjOn (fun z : ℝ => -z/2) Z := fun a _ b _ h => by
      simp only at h; linarith
    have e : ∀ z : ℝ, -2 * (-z/2) = z := fun z => by ring
    refine ⟨Z.image (fun z => -z/2), fun t => ν (-2*t), ?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.coe_image] at ht
      obtain ⟨z, hz, rfl⟩ := ht
      have := hZ z hz
      change 0 < -z/2
      linarith
    · intro t ht k hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
      change k < ν (-2 * (-z/2)) at hk
      rw [e] at hk
      rw [iteratedDeriv_comp_const_mul (hF.of_le (mod_cast le_top))]
      simp only [e, hν z hz k hk, mul_zero]
    · rw [Finset.sum_image hinj]
      simp only [e, le_refl]
  -- assembling
  have hFs : ∀ (c : Fin (m+1) → ℝ) (cd : ℝ),
      (fun x : ℝ => comb (basisF n) (lethalZero d) c cd x) = trans (c 0) (densF n c) cd :=
    fun c cd => funext fun x => comb_basisF_coe c cd x
  have hF0 : ∀ (c : Fin (m+1) → ℝ) (cd : ℝ), comb (basisF n) (lethalZero d) c cd ((0:ℝ):EReal)
      = trans (c 0) (densF n c) cd 0 := fun c cd => comb_basisF_coe c cd 0
  -- the degenerate case
  have degen : ∀ (c : Fin (m+1) → ℝ) (cd : ℝ), (∀ i, c i = 0) → ∀ x : ℝ,
      trans (c 0) (densF n c) cd x = cd * d x := by
    intro c cd h x
    have : densF n c = 0 := by
      unfold densF
      exact Finset.sum_eq_zero fun i _ => by simp [h]
    rw [this, h 0]
    simp [trans, phiInt]
  have hdne : ∀ x : ℝ, d x ≠ 0 := fun x => by
    rw [d_eq]; exact inv_ne_zero (Eexp_pos x).ne'
  -- the zero bound
  have zeros : ∀ (c : Fin (m+1) → ℝ) (cd : ℝ), c ≠ 0 ∨ cd ≠ 0 → ∀ (Z : Finset ℝ) (ν : ℝ → ℕ),
      (∀ z ∈ Z, z < 0) → (∀ z ∈ Z, ∀ k < ν z,
        iteratedDeriv k (fun x : ℝ => comb (basisF n) (lethalZero d) c cd x) z = 0) →
      (∑ z ∈ Z, ν z) + (if c 0 = 0 then 1 else 0)
        + (if trans (c 0) (densF n c) cd 0 = 0 then 1 else 0) + (if cd = 0 then 1 else 0)
        ≤ m + 1 := by
    intro c cd hne Z ν hZ hν
    rw [hFs] at hν
    by_cases hdeg : c 0 = 0 ∧ Rpoly (densF n c) = 0
    · have hc := (main c cd).1 hdeg
      have hcd : cd ≠ 0 := hne.resolve_left (not_not_intro (funext hc))
      have hsum : ∑ z ∈ Z, ν z = 0 := Finset.sum_eq_zero fun z hz => by
        by_contra h
        have := hν z hz 0 (Nat.pos_of_ne_zero h)
        rw [iteratedDeriv_zero, degen c cd hc] at this
        exact mul_ne_zero hcd (hdne z) this
      have h0 : trans (c 0) (densF n c) cd 0 ≠ 0 := by
        rw [degen c cd hc]; exact mul_ne_zero hcd (hdne 0)
      rw [hsum, ite_eq_left hdeg.1, ite_eq_right h0, ite_eq_right hcd]
      omega
    obtain ⟨Pr, a, N, w, G, hPr, hPd, hw, hPN, haN, hag, hGF, hGd, h0⟩ := (main c cd).2 hdeg
    obtain ⟨f1, f2, _⟩ := facts Pr a N w hPr hw hPN haN hag
    set F := trans (c 0) (densF n c) cd with hF
    have hFc : ContDiff ℝ ∞ F := contDiff_trans _ _ _
    have hf := pull F hFc Z ν hZ hν
    set Zp := ∑ z ∈ Z, ν z with hZp
    have hGz : HasZeros G (Ioi 0) Zp := by
      have h1 := hf.mul_left (u := fun t => Real.exp t * Real.sinh t)
        (smoothOn_of (hFc.comp (contDiff_const.mul contDiff_id)) _)
        (smoothOn_of (Real.contDiff_exp.mul Real.contDiff_sinh) _)
      rwa [show G = fun t => Real.exp t * Real.sinh t * F (-2*t) from funext hGF]
    have hGs : ContDiff ℝ ∞ G := by
      rw [show G = fun t => Real.exp t * Real.sinh t * F (-2*t) from funext hGF]
      exact (Real.contDiff_exp.mul Real.contDiff_sinh).mul
        (hFc.comp (contDiff_const.mul contDiff_id))
    have hG0 : G 0 = 0 := by rw [hGF]; simp
    set g1 := fun t => cd + Real.exp t * egf a t with hg1
    have hg1z : HasZeros g1 (Ioi 0) Zp := by
      have := hGz.deriv_anchor (smoothOn_of hGs _) hG0
      rwa [show deriv G = g1 from funext fun t => (hGd t).deriv] at this
    have hg1s : ContDiff ℝ ∞ g1 :=
      contDiff_const.add (Real.contDiff_exp.mul (contDiff_egf hag))
    have hg1d : ∀ t, HasDerivAt g1 (Real.exp t * egf (fun k => a k + a (k+1)) t) t := by
      intro t
      refine (((Real.hasDerivAt_exp t).mul (hasDerivAt_egf hag t)).const_add cd).congr_deriv ?_
      rw [egf_add hag hag.shift]; ring
    have hg10 : g1 0 = F 0 := by
      have : egf a 0 = N 0 := by
        unfold egf
        rw [tsum_eq_single 0]
        · simp [haN]
        · intro k hk; simp [zero_pow hk]
      rw [← h0, hg1]; simp [this]
    have hexp : SmoothOn' (fun t => Real.exp (-t)) (Ioi 0) :=
      smoothOn_of (Real.contDiff_exp.comp contDiff_neg) _
    have hee : ∀ t y : ℝ, Real.exp (-t) * (Real.exp t * y) = y := fun t y => by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    -- zeros of `egf a` when `cd = 0`
    have hA : cd = 0 → HasZeros g1 (Ioi 0) Zp → HasZeros (egf a) (Ioi 0) Zp := by
      intro hcd h
      have h1 := h.mul_left (smoothOn_of hg1s _) hexp
      have : (fun x => Real.exp (-x) * g1 x) = egf a := funext fun t => by
        simp only [hg1, hcd, zero_add, hee]
      rwa [this] at h1
    -- zeros of the derivative series
    have hB : ∀ K, HasZeros (deriv g1) (Ioi 0) K →
        HasZeros (egf fun k => a k + a (k+1)) (Ioi 0) K := by
      intro K h
      have h1 := h.mul_left (smoothOn_of hg1s _).deriv hexp
      have : (fun x => Real.exp (-x) * deriv g1 x) = egf fun k => a k + a (k+1) :=
        funext fun t => by rw [(hg1d t).deriv, hee]
      rwa [this] at h1
    have goal' : Zp + (if F 0 = 0 then 1 else 0) ≤ Pr.natDegree + (if cd = 0 then 0 else 1) := by
      by_cases hF00 : F 0 = 0
      · rw [ite_eq_left hF00]
        by_cases hcd : cd = 0
        · rw [ite_eq_left hcd, add_zero]
          have hN0 : N 0 = 0 := by rw [hF00, hcd, zero_add] at h0; exact h0
          have := f1 _ (hA hcd hg1z)
          rwa [ite_eq_left hN0] at this
        · rw [ite_eq_right hcd]
          have := hg1z.deriv_anchor (smoothOn_of hg1s _) (hg10.trans hF00)
          have := f2 _ (hB _ this)
          omega
      · rw [ite_eq_right hF00, add_zero]
        by_cases hcd : cd = 0
        · rw [ite_eq_left hcd, add_zero]
          have := f1 _ (hA hcd hg1z)
          omega
        · rw [ite_eq_right hcd]
          have := f2 _ (hB _ (hg1z.deriv (smoothOn_of hg1s _)))
          omega
    split_ifs at hPd goal' ⊢ <;> omega
  refine
    { pos := by omega
      cont := fun i => ?_
      contD := continuousOn_d 0
      smooth := fun i => ?_
      smoothD := by simpa only [lethalZero_coe] using contDiff_d
      one := fun i hi S => by simp [basisF, hi]
      zeros := fun c cd hne Z ν hZ hν => by
        rw [comb_basisF_bot, hF0]
        exact zeros c cd hne Z ν hZ hν
      orient := ?_ }
  · unfold basisF
    split_ifs
    · exact continuousOn_const
    · refine continuousOn_lethalZero ?_ ?_ 0
      · exact (contDiff_g _ _).continuous.add (contDiff_g _ _).continuous
      · have := (tendsto_g_atBot n i).add (tendsto_g_atBot n (n - i))
        rwa [add_zero] at this
  · unfold basisF
    split_ifs
    · exact contDiff_const
    · simpa only [lethalZero_coe] using
        (show ContDiff ℝ ∞ (hfold n i) from (contDiff_g _ _).add (contDiff_g _ _))
  · intro c I hI hfull
    rw [comb_basisF_bot, hF0] at hfull
    rw [hF0]
    have hI' : ∀ x ∈ I, x < 0 ∧ trans (c 0) (densF n c) 1 x = 0 ∧
        deriv (trans (c 0) (densF n c) 1) x = 0 := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hI x hx
      rw [hFs] at h3
      exact ⟨h1, by rwa [comb_basisF_coe] at h2, h3⟩
    have hle : ∀ x : ℝ, x ≤ 0 → (x:EReal) ≤ ((0:ℝ):EReal) := fun x hx => EReal.coe_le_coe_iff.2 hx
    have hmult : ∀ x ∈ I, ∀ k < 2, iteratedDeriv k
        (fun y : ℝ => comb (basisF n) (lethalZero d) c 1 y) x = 0 := by
      intro x hx k hk
      rw [hFs]
      rcases k with _ | _ | k
      · simpa using (hI' x hx).2.1
      · rw [iteratedDeriv_one]; exact (hI' x hx).2.2
      · omega
    have hbound := zeros c 1 (Or.inr one_ne_zero) I (fun _ => 2) (fun x hx => (hI' x hx).1) hmult
    rw [Finset.sum_const, smul_eq_mul, ite_eq_right (one_ne_zero (α := ℝ)), add_zero] at hbound
    by_cases hdeg : c 0 = 0 ∧ Rpoly (densF n c) = 0
    · have hc := (main c 1).1 hdeg
      have h0 : trans (c 0) (densF n c) 1 0 = 1 := by
        rw [degen c 1 hc]; simp [d]
      have hIe : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have := (hI' x hx).2.1
        rw [degen c 1 hc, one_mul] at this
        exact hdne x this
      rw [hIe, Finset.card_empty, ite_eq_left hdeg.1, h0, ite_eq_right (one_ne_zero (α := ℝ))]
        at hfull
      omega
    obtain ⟨Pr, a, N, w, G, hPr, hPd, hw, hPN, haN, hag, hGF, hGd, h0⟩ := (main c 1).2 hdeg
    obtain ⟨f1, f2, f3⟩ := facts Pr a N w hPr hw hPN haN hag
    set F := trans (c 0) (densF n c) 1 with hF
    have hFc : ContDiff ℝ ∞ F := contDiff_trans _ _ _
    have hpull := pull F hFc I (fun _ => 2) (fun x hx => (hI' x hx).1) fun x hx k hk => by
      rw [hF, ← hFs]; exact hmult x hx k hk
    rw [Finset.sum_const, smul_eq_mul] at hpull
    have hGz : HasZeros G (Ioi 0) (I.card * 2) := by
      have h1 := hpull.mul_left (u := fun t => Real.exp t * Real.sinh t)
        (smoothOn_of (hFc.comp (contDiff_const.mul contDiff_id)) _)
        (smoothOn_of (Real.contDiff_exp.mul Real.contDiff_sinh) _)
      rwa [show G = fun t => Real.exp t * Real.sinh t * F (-2*t) from funext hGF]
    have hGs : ContDiff ℝ ∞ G := by
      rw [show G = fun t => Real.exp t * Real.sinh t * F (-2*t) from funext hGF]
      exact (Real.contDiff_exp.mul Real.contDiff_sinh).mul
        (hFc.comp (contDiff_const.mul contDiff_id))
    have hG0 : G 0 = 0 := by rw [hGF]; simp
    set g1 := fun t => (1:ℝ) + Real.exp t * egf a t with hg1
    have hg1z : HasZeros g1 (Ioi 0) (I.card * 2) := by
      have := hGz.deriv_anchor (smoothOn_of hGs _) hG0
      rwa [show deriv G = g1 from funext fun t => (hGd t).deriv] at this
    have hg1s : ContDiff ℝ ∞ g1 :=
      contDiff_const.add (Real.contDiff_exp.mul (contDiff_egf hag))
    have hg1d : ∀ t, HasDerivAt g1 (Real.exp t * egf (fun k => a k + a (k+1)) t) t := by
      intro t
      refine (((Real.hasDerivAt_exp t).mul (hasDerivAt_egf hag t)).const_add 1).congr_deriv ?_
      rw [egf_add hag hag.shift]; ring
    have hg10 : g1 0 = F 0 := by
      have : egf a 0 = N 0 := by
        unfold egf
        rw [tsum_eq_single 0]
        · simp [haN]
        · intro k hk; simp [zero_pow hk]
      rw [← h0, hg1]; simp [this]
    have hB : ∀ K, HasZeros (deriv g1) (Ioi 0) K →
        HasZeros (egf fun k => a k + a (k+1)) (Ioi 0) K := by
      intro K h
      have h1 := h.mul_left (smoothOn_of hg1s _).deriv
        (smoothOn_of (show ContDiff ℝ ∞ fun t : ℝ => Real.exp (-t) from
          Real.contDiff_exp.comp contDiff_neg) _)
      have : (fun x => Real.exp (-x) * deriv g1 x) = egf fun k => a k + a (k+1) :=
        funext fun t => by
          rw [(hg1d t).deriv, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rwa [this] at h1
    have hupper : I.card * 2 + (if F 0 = 0 then 1 else 0) ≤ Pr.natDegree + 1 := by
      split_ifs with h
      · have := f2 _ (hB _ (hg1z.deriv_anchor (smoothOn_of hg1s _) (hg10.trans h)))
        omega
      · have := f2 _ (hB _ (hg1z.deriv (smoothOn_of hg1s _)))
        omega
    have hfull' : I.card * 2 + (if F 0 = 0 then 1 else 0) = Pr.natDegree + 1 := by
      split_ifs at hfull hbound hPd hupper ⊢ <;> omega
    have hneg : HasZeros (egf fun k => a k + a (k+1)) (Ioi 0) Pr.natDegree → N 0 < 0 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), deriv g1 t < 0 := fun h hN => by
      filter_upwards [f3 h hN] with t ht
      rw [(hg1d t).deriv]
      exact mul_neg_of_pos_of_neg (Real.exp_pos t) ht
    constructor
    · intro hpos hF00
      have hN0 : N 0 = -1 := by rw [hF00] at h0; linarith
      rw [ite_eq_left hF00] at hfull'
      have hK : I.card * 2 = Pr.natDegree := by omega
      have h1 := hg1z.deriv_anchor (smoothOn_of hg1s _) (hg10.trans hF00)
      rw [hK] at h1
      have h2 := hneg (hB _ h1) (by rw [hN0]; norm_num)
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
      have hδ0 : (0:ℝ) < δ := hδ
      have hg1neg : ∀ t ∈ Ioo (0:ℝ) δ, g1 t < 0 := by
        intro t ht
        obtain ⟨x, hx, hxd⟩ := exists_deriv_eq_slope g1 ht.1 hg1s.continuous.continuousOn
          (hg1s.differentiable (by simp)).differentiableOn
        have h3 : deriv g1 x < 0 := hsub ⟨hx.1, hx.2.trans ht.2⟩
        rw [hxd, hg10, hF00, sub_zero, sub_zero, div_neg_iff] at h3
        rcases h3 with h3 | h3
        · linarith [h3.2, ht.1]
        · exact h3.1
      set t := δ/2 with ht
      have ht0 : 0 < t := by positivity
      have htδ : t < δ := by rw [ht]; linarith
      obtain ⟨x, hx, hxd⟩ := exists_deriv_eq_slope G ht0 hGs.continuous.continuousOn
        (hGs.differentiable (by simp)).differentiableOn
      have h3 : deriv G x < 0 := by
        rw [(hGd x).deriv]
        exact hg1neg x ⟨hx.1, hx.2.trans htδ⟩
      rw [hxd, hG0, sub_zero, sub_zero, div_neg_iff] at h3
      have hGt : G t < 0 := by
        rcases h3 with h3 | h3
        · linarith [h3.2]
        · exact h3.1
      have hFt : 0 ≤ F (-2*t) := by
        have := hpos _ (hle (-2*t) (by linarith))
        rwa [comb_basisF_coe] at this
      rw [hGF] at hGt
      have : 0 ≤ Real.exp t * Real.sinh t * F (-2*t) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.2 ht0).le) hFt
      linarith
    · intro hnp
      by_contra hF00
      have hF0neg : F 0 < 0 := by
        refine lt_of_le_of_ne ?_ hF00
        have := hnp _ (hle 0 le_rfl)
        rwa [comb_basisF_coe] at this
      rw [ite_eq_right hF00, add_zero] at hfull'
      have hN0 : N 0 < 0 := by linarith
      rw [hfull'] at hg1z
      obtain ⟨W, ν, hW, hν, hsum, hνpos⟩ := hg1z.pos
      have hWne : W.Nonempty := by
        rcases W.eq_empty_or_nonempty with h | h
        · rw [h, Finset.sum_empty] at hsum; omega
        · exact h
      set z1 := W.min' hWne with hz1
      have hz1W : z1 ∈ W := W.min'_mem hWne
      have hz10 : 0 < z1 := hW hz1W
      have hgz1 : g1 z1 = 0 := by
        have := hν z1 hz1W 0 (hνpos z1 hz1W)
        simpa using this
      have hIci : HasZeros g1 (Ici z1) (Pr.natDegree + 1) :=
        ⟨W, ν, fun x hx => W.min'_le x hx, hν, hsum⟩
      have hd1 := hIci.deriv (smoothOn_of hg1s _)
      rw [Nat.add_sub_cancel] at hd1
      have hd2 : HasZeros (deriv g1) (Ioi 0) Pr.natDegree :=
        hd1.mono fun x hx => lt_of_lt_of_le hz10 hx
      have h2 := hneg (hB _ hd2) hN0
      -- an extra zero of the derivative before `z1`
      obtain ⟨x, hx, hxd⟩ := exists_deriv_eq_slope g1 hz10 hg1s.continuous.continuousOn
        (hg1s.differentiable (by simp)).differentiableOn
      have hxpos : 0 < deriv g1 x := by
        rw [hxd, hgz1, hg10, zero_sub, sub_zero]
        exact div_pos (neg_pos.2 hF0neg) hz10
      obtain ⟨y, hy, hyx⟩ : ∃ y, deriv g1 y < 0 ∧ y ∈ Ioo 0 x :=
        (h2.and (Ioo_mem_nhdsGT hx.1)).exists
      have hdc : Continuous (deriv g1) := hg1s.continuous_deriv (mod_cast le_top)
      obtain ⟨y', hy', hy'0⟩ := intermediate_value_Ioo hyx.2.le hdc.continuousOn ⟨hy, hxpos⟩
      have hy'z : y' ∉ Ici z1 := fun h => by
        have := h.trans_lt (hy'.2.trans hx.2)
        exact lt_irrefl _ this
      have h3 := hd1.insert_zero hy'z hy'0
      have h4 : HasZeros (deriv g1) (Ioi 0) (Pr.natDegree + 1) := by
        refine h3.mono fun t ht => ?_
        rcases ht with rfl | ht
        exacts [hyx.1.trans hy'.1, lt_of_lt_of_le hz10 ht]
      have := f2 _ (hB _ h4)
      omega

/-! ## 13. Theorem 4, consequences -/

/-- **Theorem 4 (zero bound).** For `T = 0`, a nontrivial combination of `1, h_i, d` that vanishes
on a finite set `Z` of points of `[-inf, 0]` has `#Z <= n / 2 + 1`, and `#Z <= n / 2` if `d` does
not occur. -/
theorem theorem4_zeros (n : ℕ) (hn : 2 ≤ n) (c : Fin (n/2+1) → ℝ) (cd : ℝ) (hne : c ≠ 0 ∨ cd ≠ 0)
    (Z : Finset EReal) (hZ : ∀ z ∈ Z, z ≤ (0:EReal))
    (hz : ∀ z ∈ Z, comb (basisF n) (lethalZero d) c cd z = 0) :
    Z.card + (if cd = 0 then 1 else 0) ≤ n/2 + 1 := by
  rw [← EReal.coe_zero] at hZ
  have key := (chebSystem_fold n hn).zeros c cd hne (inner' 0 Z) (fun _ => 1)
    (fun x hx => (mem_inner' hZ hx).2) (fun x hx k hk => by
      obtain rfl : k = 0 := by omega
      simpa using hz _ (mem_inner' hZ hx).1)
  set F := comb (basisF n) (lethalZero d) c cd with hF
  have hsub : Z ⊆ (inner' 0 Z).image (fun x : ℝ => (x:EReal))
      ∪ ((if F ⊥ = 0 then {⊥} else ∅) ∪ (if F ((0:ℝ):EReal) = 0 then {((0:ℝ):EReal)} else ∅)) := by
    intro z hzZ
    by_cases hne' : z = ⊥ ∨ z = ((0:ℝ):EReal)
    · rcases hne' with rfl | rfl
      · rw [ite_eq_left (hz _ hzZ)]; simp
      · rw [ite_eq_left (hz _ hzZ)]; simp
    · obtain ⟨h1, h2⟩ := mem_inner_of hZ hzZ hne'
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h1, h2⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (if F ⊥ = 0 then ({⊥} : Finset EReal) else ∅)
    (if F ((0:ℝ):EReal) = 0 then {((0:ℝ):EReal)} else ∅)
  have h3 := Finset.card_image_le (s := inner' 0 Z) (f := fun x : ℝ => (x:EReal))
  have h4 : (if F ⊥ = 0 then ({⊥} : Finset EReal) else ∅).card = if F ⊥ = 0 then 1 else 0 := by
    split_ifs <;> simp
  have h5 : (if F ((0:ℝ):EReal) = 0 then ({((0:ℝ):EReal)} : Finset EReal) else ∅).card
      = if F ((0:ℝ):EReal) = 0 then 1 else 0 := by split_ifs <;> simp
  rw [Finset.sum_const, smul_eq_mul, mul_one] at key
  omega

/-- **Theorem 4 (extremal DFEs).** The conclusion of Theorem 2 holds over `[-inf, 0]` for the folded
data, with index `n / 2 + 1`. -/
theorem theorem4_momentTheorem (n : ℕ) (hn : 2 ≤ n) :
    MomentTheorem 0 (basisF n) (lethalZero d) :=
  momentTheorem_of_chebSystem (chebSystem_fold n hn)

/-- The folded data `(theta, m_1 + m_(n-1), ..., m_(n/2) + m_(n - n/2))`. -/
noncomputable def foldData (n : ℕ) (μ : Measure EReal) : Fin (n/2+1) → ℝ :=
  fun i => if (i:ℕ) = 0 then theta μ else moment n i μ + moment n (n - i) μ

/-- `foldData` is the vector of moments of the folded basis, so `theorem4_momentTheorem` speaks
about the folded spectrum. For even `n` the last entry counts the middle class twice. -/
lemma foldData_eq_moments {T : ℝ} (n : ℕ) {μ : Measure EReal} (hμ : IsDFE T μ) :
    foldData n μ = moments (basisF n) μ := by
  funext i
  unfold foldData moments basisF
  split_ifs
  · simp [theta]
  · unfold moment
    rw [← integral_add (integrable_of_continuousOn hμ (continuousOn_g _ _ T))
      (integrable_of_continuousOn hμ (continuousOn_g _ _ T))]
    refine integral_congr_ae (Eventually.of_forall fun S => ?_)
    simp only [lethalZero, hfold]
    split_ifs <;> simp

/-! ## 14. Theorem 5: a symmetric mixture of `S` and `-S` has the folded spectrum of neutrality -/

/-- Half of the sites have selection coefficient `S`, half `-S`. -/
noncomputable def symmetricPair (S : ℝ) : Measure EReal :=
  (2⁻¹ : ENNReal) • Measure.dirac (S:EReal) + (2⁻¹ : ENNReal) • Measure.dirac ((-S : ℝ) : EReal)

lemma integral_symmetricPair (S : ℝ) (f : EReal → ℝ) :
    ∫ z, f z ∂(symmetricPair S) = (f (S:EReal) + f ((-S : ℝ) : EReal)) / 2 := by
  have h : ∀ a : EReal, Integrable f ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold symmetricPair
  rw [integral_add_measure (h _) (h _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma isDFE_symmetricPair (S : ℝ) : IsDFE |S| (symmetricPair S) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    simp [symmetricPair]
  · have h1 : ¬ ((|S| : ℝ) : EReal) < (S : EReal) := by
      rw [not_lt, EReal.coe_le_coe_iff]; exact le_abs_self S
    have h2 : ¬ ((|S| : ℝ) : EReal) < ((-S : ℝ) : EReal) := by
      rw [not_lt, EReal.coe_le_coe_iff]; exact neg_le_abs S
    unfold symmetricPair
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply, Measure.dirac_apply,
      indicator_of_notMem (show (S:EReal) ∉ Ioi ((|S| : ℝ) : EReal) from h1),
      indicator_of_notMem (show ((-S : ℝ):EReal) ∉ Ioi ((|S| : ℝ) : EReal) from h2)]
    simp

lemma sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (y * Real.sinh y) y := by
    intro y
    have := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hm : StrictMonoOn (fun t => t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_pos hy (Real.sinh_pos_iff.2 hy)
  have := hm self_mem_Ici hx.le hx
  simp at this
  linarith

lemma one_lt_mul_cosh_div_sinh {x : ℝ} (hx : x ≠ 0) : 1 < x * Real.cosh x / Real.sinh x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 := sinh_lt_mul_cosh (neg_pos.2 h)
    have h2 := Real.sinh_pos_iff.2 (neg_pos.2 h)
    have e : x * Real.cosh x / Real.sinh x = (-x) * Real.cosh (-x) / Real.sinh (-x) := by
      rw [Real.cosh_neg, Real.sinh_neg, neg_mul, neg_div_neg_eq]
    rw [e, one_lt_div h2]
    exact h1
  · rw [one_lt_div (Real.sinh_pos_iff.2 h)]
    exact sinh_lt_mul_cosh h

lemma d_add_d_neg {S : ℝ} (hS : S ≠ 0) :
    (d S + d (-S)) / 2 = (S/2) * Real.cosh (S/2) / Real.sinh (S/2) := by
  unfold d
  rw [ite_eq_right hS, ite_eq_right (neg_ne_zero.2 hS), neg_neg, Real.cosh_eq, Real.sinh_eq]
  have ha : Real.exp (S/2) ≠ 0 := (Real.exp_pos _).ne'
  have e1 : Real.exp S = Real.exp (S/2) * Real.exp (S/2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-S) = (Real.exp (S/2))⁻¹ * (Real.exp (S/2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(S/2)) = (Real.exp (S/2))⁻¹ := Real.exp_neg _
  have h1 : Real.exp (S/2) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; exact div_ne_zero hS two_ne_zero
  have h2 : Real.exp (S/2) ≠ -1 := by have := Real.exp_pos (S/2); linarith
  rw [e1, e2, e3]
  set a := Real.exp (S/2)
  have h3 : a * a - 1 ≠ 0 := by
    rw [show a * a - 1 = (a - 1) * (a + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.2 h1) (fun h => h2 (by linarith))
  have h4 : 1 - a⁻¹ * a⁻¹ ≠ 0 := by
    have : 1 - a⁻¹ * a⁻¹ = (a * a - 1) / (a * a) := by field_simp
    rw [this]; exact div_ne_zero h3 (mul_ne_zero ha ha)
  have h5 : 1 - a * a ≠ 0 := fun h => h3 (by linarith)
  have h6 : a - a⁻¹ ≠ 0 := by
    have : a - a⁻¹ = (a * a - 1) / a := by field_simp
    rw [this]; exact div_ne_zero h3 ha
  field_simp
  rw [show (1 - a ^ 2 : ℝ) = -(a ^ 2 - 1) by ring, div_neg, neg_neg]
  ring

/-- **Theorem 5.** For every `n` the DFE `(delta_S + delta_(-S)) / 2` has total mass one and exactly
the folded counts of a neutral spectrum (`delta_0`), while its divergence is
`(S/2) coth(S/2) > 1` (neutral: `1`) when `S /= 0`. -/
theorem theorem5 {S : ℝ} (hS : S ≠ 0) :
    theta (symmetricPair S) = 1 ∧
    (∀ n i : ℕ, 1 ≤ i → i + 1 ≤ n →
      moment n i (symmetricPair S) + moment n (n - i) (symmetricPair S)
        = 1 / (i:ℝ) + 1 / ((n - i : ℕ) : ℝ)) ∧
    (∀ n i : ℕ, 1 ≤ i → i + 1 ≤ n →
      moment n i (Measure.dirac 0) + moment n (n - i) (Measure.dirac 0)
        = 1 / (i:ℝ) + 1 / ((n - i : ℕ) : ℝ)) ∧
    divergence (symmetricPair S) = (S/2) * Real.cosh (S/2) / Real.sinh (S/2) ∧
    1 < divergence (symmetricPair S) ∧ divergence (Measure.dirac 0) = 1 := by
  have hdiv : divergence (symmetricPair S) = (S/2) * Real.cosh (S/2) / Real.sinh (S/2) := by
    unfold divergence
    rw [integral_symmetricPair, lethalZero_coe, lethalZero_coe, d_add_d_neg hS]
  have h0 : ∀ f : ℝ → ℝ, ∫ z, lethalZero f z ∂(Measure.dirac (0:EReal)) = f 0 := by
    intro f
    rw [integral_dirac, ← EReal.coe_zero, lethalZero_coe]
  refine ⟨?_, fun n i hi hin => ?_, fun n i hi hin => ?_, hdiv, ?_, ?_⟩
  · have := integral_symmetricPair S (fun _ => 1)
    rw [integral_const, smul_eq_mul, mul_one] at this
    unfold theta
    rw [this]; norm_num
  · unfold moment
    rw [integral_symmetricPair, integral_symmetricPair]
    simp only [lethalZero_coe]
    have h1 := g_add_g_neg hi hin S
    have h2 := g_add_g_neg hi hin (-S)
    rw [neg_neg] at h2
    linarith
  · unfold moment
    rw [h0, h0, g_neutral hi hin, g_neutral (by omega) (by omega)]
  · rw [hdiv]; exact one_lt_mul_cosh_div_sinh (div_ne_zero hS two_ne_zero)
  · unfold divergence
    rw [h0]; simp [d]


/-! ## 15. Theorem 3: shifted Jacobi polynomials -/

/-- The shifted Jacobi polynomial of degree `k` for the weight `(1 - y)^r`, normalised by
`J(0) = 1`. -/
noncomputable def jac (r k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k+1),
    C ((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) * X^j * (1 - X)^(k-j)

lemma iterate_derivative_one_sub_X_pow (m k : ℕ) :
    derivative^[k] ((1 - X : ℝ[X]) ^ m)
      = (-1)^k * ((m.descFactorial k : ℝ[X]) * (1 - X) ^ (m - k)) := by
  have h : ∀ j : ℕ, (1 - X : ℝ[X]) ^ j = (X ^ j : ℝ[X]).comp (1 - X) := fun j => by
    rw [X_pow_comp]
  rw [h m, iterate_derivative_comp_one_sub_X, iterate_derivative_X_pow_eq_natCast_mul, mul_comp,
    natCast_comp, ← h]

/-- Rodrigues formula. -/
lemma jac_rodrigues (r k : ℕ) :
    derivative^[k] ((1 - X) ^ (r+k) * X ^ k) = C (k ! : ℝ) * (1 - X) ^ r * jac r k := by
  rw [iterate_derivative_mul, ← Finset.sum_range_reflect, jac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have e1 : k + 1 - 1 - j = k - j := by omega
  have e2 : k - (k - j) = j := by omega
  have e3 : r + k - j = r + (k - j) := by omega
  have key : (r+k).descFactorial j * k.descFactorial (k - j) = (r+k).choose j * k ! := by
    have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le k j)
    rw [e2] at h1
    rw [Nat.descFactorial_eq_factorial_mul_choose (r+k) j, ← h1]; ring
  rw [e1, e2, iterate_derivative_one_sub_X_pow, iterate_derivative_X_pow_eq_natCast_mul, e2,
    Nat.choose_symm hj', e3, pow_add, nsmul_eq_mul]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  have key' : (((r+k).descFactorial j : ℕ) : ℝ[X]) * ((k.descFactorial (k - j) : ℕ) : ℝ[X])
      = (((r+k).choose j : ℕ) : ℝ[X]) * ((k ! : ℕ) : ℝ[X]) := by
    exact_mod_cast congrArg (fun a : ℕ => (a : ℝ[X])) key
  linear_combination ((k.choose j : ℝ[X]) * (-1)^j * (1 - X)^r * (1 - X)^(k-j) * X^j) * key'

lemma jac_eval_zero (r k : ℕ) : (jac r k).eval 0 = 1 := by
  rw [jac, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

lemma jac_zero (r : ℕ) : jac r 0 = 1 := by simp [jac]

lemma jac_deriv_zero (r k : ℕ) : (derivative (jac r k)).eval 0 = -((k:ℝ) * (k + r + 1)) := by
  cases k with
  | zero => simp [jac_zero]
  | succ m =>
    rw [jac, derivative_sum, eval_finsetSum, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∀ j ∈ Finset.range m,
        (derivative (C ((-1)^(j+1+1) * ((m+1).choose (j+1+1) : ℝ)
          * ((r+(m+1)).choose (j+1+1) : ℝ)) * X^(j+1+1) * (1 - X)^(m+1-(j+1+1)))).eval 0 = 0 := by
      intro j _
      simp [derivative_mul, derivative_pow]
    rw [Finset.sum_eq_zero hrest]
    simp [derivative_mul, derivative_pow, Nat.choose_one_right]
    ring

lemma natDegree_one_sub_X_le : (1 - X : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans ?_
  simp

lemma natDegree_jac_le (r k : ℕ) : (jac r k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_C_mul_X_pow_le ((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) j
  have h2 := natDegree_pow_le_of_le (k-j) natDegree_one_sub_X_le
  omega

lemma coeff_one_sub_X_pow_self (m : ℕ) : ((1 - X : ℝ[X]) ^ m).coeff m = (-1)^m := by
  have h : (1 - X : ℝ[X]) ^ m = C ((-1)^m) * (X - C 1) ^ m := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    congr 1
    ring
  rw [h, coeff_C_mul]
  have hm : ((X - C (1:ℝ)) ^ m).Monic := (monic_X_sub_C 1).pow m
  have := hm.coeff_natDegree
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this
  rw [this, mul_one]

lemma coeff_jac (r k : ℕ) : (jac r k).coeff k = (-1)^k * ((r+k+k).choose k : ℝ) := by
  have h1 : ∀ j ∈ Finset.range (k+1),
      (C ((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) * X^j * (1 - X)^(k-j)).coeff k
        = (-1)^k * (((r+k).choose j : ℝ) * (k.choose (k-j) : ℝ)) := by
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have h2 : (X^j * (1 - X : ℝ[X])^(k-j)).coeff k = (-1)^(k-j) := by
      have h3 := coeff_X_pow_mul ((1 - X : ℝ[X])^(k-j)) j (k-j)
      rw [Nat.sub_add_cancel hj', coeff_one_sub_X_pow_self] at h3
      exact h3
    have h4 : (-1:ℝ)^j * (-1)^(k-j) = (-1)^k := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [mul_assoc, coeff_C_mul, h2, Nat.choose_symm hj', ← h4]
    ring
  rw [jac, finsetSum_coeff, Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have h5 := Nat.add_choose_eq (r+k) k k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h5
  exact_mod_cast h5.symm

lemma iterate_derivative_of_natDegree_le {p : ℝ[X]} {k : ℕ} (h : p.natDegree ≤ k) :
    derivative^[k] p = C ((k ! : ℝ) * p.coeff k) := by
  have h1 : (derivative^[k] p).natDegree ≤ 0 :=
    (natDegree_iterate_derivative p k).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h1, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- The inner product with weight `(1 - y)^r`. -/
noncomputable def ip (r : ℕ) (p q : ℝ[X]) : ℝ := ∫ y in (0:ℝ)..1, p.eval y * q.eval y * (1 - y)^r

/-- `k` integrations by parts. -/
lemma integral_mul_rodrigues (r k : ℕ) (p : ℝ[X]) :
    (∫ y in (0:ℝ)..1, p.eval y * (derivative^[k] ((1 - X) ^ (r+k) * X ^ k)).eval y)
      = (-1)^k * ∫ y in (0:ℝ)..1, (derivative^[k] p).eval y * ((1 - y)^(r+k) * y^k) := by
  set w : ℝ[X] := (1 - X) ^ (r+k) * X ^ k with hw
  have h0 : ∀ j < k, (derivative^[j] w).eval 0 = 0 := by
    intro j hj
    have hd : (X : ℝ[X]) ^ (k - j) ∣ derivative^[j] w :=
      pow_sub_dvd_iterate_derivative_of_pow_dvd j (dvd_mul_left _ _)
    obtain ⟨s, hs⟩ := hd
    rw [hs, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have h1 : ∀ j < k, (derivative^[j] w).eval 1 = 0 := by
    intro j hj
    have hd : (1 - X : ℝ[X]) ^ (k - j) ∣ derivative^[j] w :=
      pow_sub_dvd_iterate_derivative_of_pow_dvd j
        ((pow_dvd_pow _ (Nat.le_add_left k r)).mul_right _)
    obtain ⟨s, hs⟩ := hd
    rw [hs, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega),
      zero_mul]
  have main : ∀ m ≤ k, (∫ y in (0:ℝ)..1, p.eval y * (derivative^[k] w).eval y)
      = (-1)^m * ∫ y in (0:ℝ)..1, (derivative^[m] p).eval y * (derivative^[k-m] w).eval y := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [ih (by omega)]
      have hsplit : derivative^[k-m] w = derivative (derivative^[k-(m+1)] w) := by
        rw [show k - m = (k-(m+1)) + 1 by omega, Function.iterate_succ_apply']
      have hsp : derivative^[m+1] p = derivative (derivative^[m] p) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsplit, hsp]
      have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
        (u := fun y => (derivative^[m] p).eval y)
        (v := fun y => (derivative^[k-(m+1)] w).eval y)
        (u' := fun y => (derivative (derivative^[m] p)).eval y)
        (v' := fun y => (derivative (derivative^[k-(m+1)] w)).eval y)
        (fun y _ => Polynomial.hasDerivAt _ _) (fun y _ => Polynomial.hasDerivAt _ _)
        ((Polynomial.continuous _).intervalIntegrable _ _)
        ((Polynomial.continuous _).intervalIntegrable _ _)
      rw [ibp, h0 _ (by omega), h1 _ (by omega), pow_succ]
      ring
  have := main k le_rfl
  rw [Nat.sub_self] at this
  rw [this]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp [hw]

lemma ip_jac (r k : ℕ) (p : ℝ[X]) :
    ip r p (jac r k)
      = (-1)^k / k ! * ∫ y in (0:ℝ)..1, (derivative^[k] p).eval y * ((1 - y)^(r+k) * y^k) := by
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have h : (k ! : ℝ) * ip r p (jac r k)
      = ∫ y in (0:ℝ)..1, p.eval y * (derivative^[k] ((1 - X) ^ (r+k) * X ^ k)).eval y := by
    unfold ip
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [jac_rodrigues, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    ring
  rw [integral_mul_rodrigues] at h
  rw [div_mul_eq_mul_div, eq_div_iff hk, ← h, mul_comm]

lemma ip_comm (r : ℕ) (p q : ℝ[X]) : ip r p q = ip r q p := by
  unfold ip
  exact intervalIntegral.integral_congr fun y _ => by simp only [mul_comm (p.eval y)]

lemma ip_jac_jac_lt (r : ℕ) {j k : ℕ} (h : j < k) : ip r (jac r j) (jac r k) = 0 := by
  rw [ip_jac, iterate_derivative_eq_zero (lt_of_le_of_lt (natDegree_jac_le r j) h)]
  simp

lemma ip_jac_self (r k : ℕ) : ip r (jac r k) (jac r k) = 1 / (2*(k:ℝ) + r + 1) := by
  rw [ip_jac, iterate_derivative_of_natDegree_le (natDegree_jac_le r k), coeff_jac]
  have h : (∫ y in (0:ℝ)..1, (C ((k ! : ℝ) * ((-1)^k * ((r+k+k).choose k : ℝ)))).eval y
        * ((1 - y)^(r+k) * y^k))
      = (k ! : ℝ) * ((-1)^k * ((r+k+k).choose k : ℝ))
        * ((k ! : ℝ) * (r+k)! / (k + (r+k) + 1)!) := by
    rw [← integral_pow_mul_one_sub_pow k (r+k), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [eval_C]; ring
  rw [h]
  have e1 : k + (r+k) + 1 = (r+k+k) + 1 := by omega
  have e2 : r+k+k - k = r+k := by omega
  rw [e1, Nat.factorial_succ, Nat.cast_choose ℝ (show k ≤ r+k+k by omega), e2]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((r+k)! : ℝ) ≠ 0 := by positivity
  have h3 : ((r+k+k)! : ℝ) ≠ 0 := by positivity
  have h4 : (2*(k:ℝ) + r + 1) ≠ 0 := by positivity
  have h5 : ((-1:ℝ)^k) * (-1)^k = 1 := by rw [← mul_pow]; simp
  have h6 : (((r+k+k+1 : ℕ)) : ℝ) = 2*(k:ℝ) + r + 1 := by push_cast; ring
  rw [Nat.cast_mul, h6]
  field_simp
  linear_combination h5

lemma ip_sum_left (r : ℕ) {ι : Type*} (s : Finset ι) (b : ι → ℝ) (w : ι → ℝ[X]) (q : ℝ[X]) :
    ip r (∑ i ∈ s, C (b i) * w i) q = ∑ i ∈ s, b i * ip r (w i) q := by
  unfold ip
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma exists_jac_expansion (r M : ℕ) :
    ∀ p : ℝ[X], p.natDegree ≤ M → ∃ b : ℕ → ℝ, p = ∑ k ∈ Finset.range (M+1), C (b k) * jac r k := by
  induction M with
  | zero =>
    intro p hp
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Finset.sum_range_one, jac_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ M ih =>
    intro p hp
    have hlc : (jac r (M+1)).coeff (M+1) ≠ 0 := by
      rw [coeff_jac]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      exact_mod_cast (Nat.choose_pos (show M+1 ≤ r+(M+1)+(M+1) by omega)).ne'
    set c := p.coeff (M+1) / (jac r (M+1)).coeff (M+1) with hc
    have hq : (p - C c * jac r (M+1)).natDegree ≤ M := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with h | h
      · rw [← h, Nat.succ_eq_add_one, hc, div_mul_cancel₀ _ hlc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_jac_le r (M+1)) h)]
        ring
    obtain ⟨b, hb⟩ := ih _ hq
    refine ⟨Function.update b (M+1) c, ?_⟩
    have hsum : ∑ k ∈ Finset.range (M+1), C (Function.update b (M+1) c k) * jac r k
        = ∑ k ∈ Finset.range (M+1), C (b k) * jac r k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ M+1 := by have := Finset.mem_range.1 hk; omega
      rw [Function.update_of_ne this]
    rw [Finset.sum_range_succ, hsum, Function.update_self, ← hb]
    ring

lemma jac_expansion (r M : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ M) :
    p = ∑ k ∈ Finset.range (M+1), C ((2*(k:ℝ) + r + 1) * ip r p (jac r k)) * jac r k := by
  obtain ⟨b, hb⟩ := exists_jac_expansion r M p hp
  conv_lhs => rw [hb]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 2
  have h : ip r p (jac r k) = b k * (1 / (2*(k:ℝ) + r + 1)) := by
    conv_lhs => rw [hb]
    rw [ip_sum_left, Finset.sum_eq_single k, ip_jac_self]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · rw [ip_jac_jac_lt r h, mul_zero]
      · rw [ip_comm, ip_jac_jac_lt r h, mul_zero]
    · exact fun h => absurd hk h
  have h4 : (2*(k:ℝ) + r + 1) ≠ 0 := by positivity
  rw [h]; field_simp

/-! ## 16. Theorem 3: approximating `phi_S` by polynomials -/

/-- The bound for the `k`-th Jacobi coefficient of `phi_S`. -/
noncomputable def jbound (r k : ℕ) : ℝ := (2*(k:ℝ) + r + 1) * r ! * k ! / (r+k+1)!

/-- The `k`-th term of the tail in Theorem 3. -/
noncomputable def tailTerm (r k : ℕ) : ℝ :=
  (2*(k:ℝ) + r + 1) * k * (k + r + 1) * r ! * k ! / (r+k+1)!

lemma tailTerm_eq (r k : ℕ) : tailTerm r k = jbound r k * ((k:ℝ) * (k + r + 1)) := by
  unfold tailTerm jbound; ring

lemma tailTerm_nonneg (r k : ℕ) : 0 ≤ tailTerm r k := by unfold tailTerm; positivity

lemma jac_coeff_bound (r k : ℕ) (p : ℝ[X])
    (h : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ (derivative^[k] p).eval y
      ∧ (derivative^[k] p).eval y * (1 - y)^k ≤ k !) :
    0 ≤ (-1)^k * ((2*(k:ℝ) + r + 1) * ip r p (jac r k))
      ∧ (-1)^k * ((2*(k:ℝ) + r + 1) * ip r p (jac r k)) ≤ jbound r k := by
  set I := ∫ y in (0:ℝ)..1, (derivative^[k] p).eval y * ((1 - y)^(r+k) * y^k) with hI
  have h5 : ((-1:ℝ)^k) * (-1)^k = 1 := by rw [← mul_pow]; simp
  have e : (-1)^k * ((2*(k:ℝ) + r + 1) * ip r p (jac r k)) = (2*(k:ℝ) + r + 1) / k ! * I := by
    rw [ip_jac, ← hI]
    linear_combination ((2*(k:ℝ) + r + 1) * I / k !) * h5
  have hI0 : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg zero_le_one fun y hy => ?_
    have h1 : 0 ≤ 1 - y := by linarith [hy.2]
    exact mul_nonneg (h y hy).1 (mul_nonneg (pow_nonneg h1 _) (pow_nonneg hy.1 _))
  have hI1 : I ≤ (k ! : ℝ) * ((k ! : ℝ) * r ! / (k + r + 1)!) := by
    rw [← integral_pow_mul_one_sub_pow k r, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have h1 : 0 ≤ 1 - y := by linarith [hy.2]
    have h2 := mul_le_mul_of_nonneg_right (h y hy).2
      (mul_nonneg (pow_nonneg h1 r) (pow_nonneg hy.1 k))
    calc (derivative^[k] p).eval y * ((1 - y)^(r+k) * y^k)
        = (derivative^[k] p).eval y * (1 - y)^k * ((1 - y)^r * y^k) := by rw [pow_add]; ring
      _ ≤ (k ! : ℝ) * ((1 - y)^r * y^k) := h2
      _ = (k ! : ℝ) * (y^k * (1 - y)^r) := by ring
  rw [e]
  refine ⟨mul_nonneg (by positivity) hI0, ?_⟩
  refine (mul_le_mul_of_nonneg_left hI1 (by positivity)).trans_eq ?_
  unfold jbound
  rw [show k + r + 1 = r + k + 1 by omega]
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- Partial sums of `exp (s y)`. -/
noncomputable def expTrunc (s : ℝ) (M : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (M+1), C (s^m / m !) * X^m

lemma eval_expTrunc (s y : ℝ) (M : ℕ) :
    (expTrunc s M).eval y = ∑ m ∈ Finset.range (M+1), (s*y)^m / m ! := by
  unfold expTrunc
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow]; ring

lemma natDegree_expTrunc_le (s : ℝ) (M : ℕ) : (expTrunc s M).natDegree ≤ M := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hm))

lemma derivative_expTrunc (s : ℝ) (M : ℕ) :
    derivative (expTrunc s (M+1)) = C s * expTrunc s M := by
  unfold expTrunc
  rw [derivative_sum, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : derivative (C (s^0 / (0 ! : ℝ)) * X^0) = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, ← mul_assoc (C s), ← C_mul]
  congr 2
  rw [Nat.factorial_succ, pow_succ]
  have h1 : (m ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma iterate_derivative_expTrunc (s : ℝ) (M k : ℕ) (hk : k ≤ M) :
    derivative^[k] (expTrunc s M) = C (s^k) * expTrunc s (M - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), derivative_C_mul,
      show M - k = (M - (k+1)) + 1 by omega, derivative_expTrunc, ← mul_assoc, ← C_mul, pow_succ]

/-- Polynomials approximating `phi_S` for `S <= 0`, of degree at most `M + 1`. -/
noncomputable def approx (S : ℝ) (M : ℕ) : ℝ[X] :=
  if S = 0 then X else C (1 / (Real.exp (-S) - 1)) * (expTrunc (-S) (M+1) - 1)

lemma natDegree_approx_le (S : ℝ) (M : ℕ) : (approx S M).natDegree ≤ M + 1 := by
  unfold approx
  split_ifs
  · rw [natDegree_X]; omega
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    rw [natDegree_one]
    exact max_le (natDegree_expTrunc_le _ _) (Nat.zero_le _)

lemma exp_neg_sub_one_pos {S : ℝ} (hS : S < 0) : 0 < Real.exp (-S) - 1 := by
  have := Real.one_lt_exp_iff.2 (neg_pos.2 hS)
  linarith

lemma derivative_approx_zero {S : ℝ} (hS : S ≤ 0) (M : ℕ) :
    (derivative (approx S M)).eval 0 = d S := by
  unfold approx d
  split_ifs with h
  · simp
  have h1 := (exp_neg_sub_one_pos (lt_of_le_of_ne hS h)).ne'
  have h2 := one_sub_exp_ne h
  rw [derivative_C_mul, derivative_sub, derivative_one, sub_zero, derivative_expTrunc]
  simp only [eval_mul, eval_C, eval_expTrunc, mul_zero]
  rw [Finset.sum_range_succ']
  simp
  field_simp
  ring

lemma one_le_sum_exp {x : ℝ} (hx : 0 ≤ x) (M : ℕ) : 1 ≤ ∑ m ∈ Finset.range (M+1), x^m / m ! := by
  have h := Finset.single_le_sum (f := fun m => x^m / (m ! : ℝ)) (s := Finset.range (M+1))
    (fun i _ => by positivity) (Finset.mem_range.2 (Nat.succ_pos M))
  simpa using h

lemma eval_approx_mem {S : ℝ} (hS : S ≤ 0) (M : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ (approx S M).eval y ∧ (approx S M).eval y ≤ 1 := by
  unfold approx
  split_ifs with h
  · simpa using hy
  have h1 := exp_neg_sub_one_pos (lt_of_le_of_ne hS h)
  have hs : 0 ≤ -S := by linarith
  have hsy : 0 ≤ -S * y := mul_nonneg hs hy.1
  rw [eval_mul, eval_C, eval_sub, eval_one, eval_expTrunc, one_div_mul_eq_div]
  have h2 := one_le_sum_exp hsy (M+1)
  have h3 := Real.sum_le_exp_of_nonneg hsy (M+1+1)
  have h4 : Real.exp (-S * y) ≤ Real.exp (-S) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hs hy.2)
  exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩

lemma pow_le_factorial_mul_exp_sub_one {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    t^k ≤ k ! * (Real.exp t - 1) := by
  have h1 := Real.sum_le_exp_of_nonneg ht (k+1)
  have h2 : ∑ i ∈ ({0, k} : Finset ℕ), t^i / (i ! : ℝ) ≤ ∑ i ∈ Finset.range (k+1), t^i / (i ! : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  rw [Finset.sum_pair (by omega)] at h2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  have h3 : t^k / (k ! : ℝ) ≤ Real.exp t - 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

lemma derivative_approx_bound {S : ℝ} (hS : S ≤ 0) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ (derivative^[k] (approx S M)).eval y
      ∧ (derivative^[k] (approx S M)).eval y * (1 - y)^k ≤ k ! := by
  have hy1 : 0 ≤ 1 - y := by linarith [hy.2]
  unfold approx
  split_ifs with h
  · rcases eq_or_lt_of_le hk with h1 | h1
    · subst h1
      simp only [Function.iterate_one, derivative_X, eval_one, pow_one, one_mul,
        Nat.factorial_one, Nat.cast_one]
      exact ⟨zero_le_one, by linarith [hy.1]⟩
    · rw [iterate_derivative_eq_zero (show (X : ℝ[X]).natDegree < k by rw [natDegree_X]; omega)]
      simp
  have h1 := exp_neg_sub_one_pos (lt_of_le_of_ne hS h)
  have hs : 0 ≤ -S := by linarith
  have hsy : 0 ≤ -S * y := mul_nonneg hs hy.1
  rw [iterate_derivative_C_mul, iterate_derivative_sub, iterate_derivative_one (by omega),
    sub_zero]
  rcases le_or_gt k (M+1) with hkM | hkM
  swap
  · rw [iterate_derivative_eq_zero (lt_of_le_of_lt (natDegree_expTrunc_le _ _) hkM)]
    simp
  rw [iterate_derivative_expTrunc _ _ _ hkM]
  simp only [eval_mul, eval_C, eval_expTrunc]
  set E := ∑ m ∈ Finset.range (M+1-k+1), (-S*y)^m / (m ! : ℝ) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => by positivity
  have hE1 : E ≤ Real.exp (-S * y) := Real.sum_le_exp_of_nonneg hsy _
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hs _) hE0), ?_⟩
  set t := -S * (1 - y) with ht
  have ht0 : 0 ≤ t := mul_nonneg hs hy1
  have hkey := pow_le_factorial_mul_exp_sub_one ht0 hk
  have hprod : Real.exp t * Real.exp (-S * y) = Real.exp (-S) := by
    rw [← Real.exp_add, ht]; ring_nf
  have h2 : 1 ≤ Real.exp (-S * y) := Real.one_le_exp hsy
  have e : 1 / (Real.exp (-S) - 1) * ((-S)^k * E) * (1 - y)^k = t^k * E / (Real.exp (-S) - 1) := by
    rw [ht, mul_pow]; ring
  rw [e, div_le_iff₀ h1]
  calc t^k * E ≤ (k ! * (Real.exp t - 1)) * Real.exp (-S * y) :=
        mul_le_mul hkey hE1 hE0 ((pow_nonneg ht0 _).trans hkey)
    _ = k ! * (Real.exp (-S) - Real.exp (-S * y)) := by rw [← hprod]; ring
    _ ≤ k ! * (Real.exp (-S) - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma tendsto_eval_approx {S : ℝ} (hS : S ≤ 0) (y : ℝ) :
    Tendsto (fun M => (approx S M).eval y) atTop (𝓝 (phi S y)) := by
  unfold approx phi
  split_ifs with h
  · simp
  have h1 := (exp_neg_sub_one_pos (lt_of_le_of_ne hS h)).ne'
  have h2 := one_sub_exp_ne h
  have hexp : Tendsto (fun M => ∑ m ∈ Finset.range (M+1+1), (-S*y)^m / (m ! : ℝ)) atTop
      (𝓝 (Real.exp (-S*y))) := by
    have h3 := (NormedSpace.expSeries_div_hasSum_exp (-S*y)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h3
    exact h3.comp (tendsto_add_atTop_nat 2)
  have e : (1 - Real.exp (-S * y)) / (1 - Real.exp (-S))
      = 1 / (Real.exp (-S) - 1) * (Real.exp (-S*y) - 1) := by
    field_simp
    ring
  rw [e]
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_expTrunc]
  exact (hexp.sub_const 1).const_mul _


/-! ## 17. Theorem 3: the Jacobi expansion of the divergence -/

/-- The `k`-th Jacobi coefficient of `phi_S` for the weight `(1 - y)^r`. -/
noncomputable def acoef (r k : ℕ) (S : ℝ) : ℝ :=
  (2*(k:ℝ) + r + 1) * phiInt (jac r k * (1 - X)^r).eval S

lemma tendsto_ip_approx (r k : ℕ) {S : ℝ} (hS : S ≤ 0) :
    Tendsto (fun M => ip r (approx S M) (jac r k)) atTop
      (𝓝 (phiInt (jac r k * (1 - X)^r).eval S)) := by
  have e : phiInt (jac r k * (1 - X)^r).eval S
      = ∫ y in (0:ℝ)..1, phi S y * (jac r k).eval y * (1 - y)^r := by
    unfold phiInt
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]; ring
  rw [e]
  unfold ip
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y => |(jac r k).eval y| * |(1 - y)^r|)
    (Eventually.of_forall fun M => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun M => Eventually.of_forall fun y hy => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Eventually.of_forall fun y _ => ((tendsto_eval_approx hS y).mul_const _).mul_const _)
  rw [uIoc_of_le zero_le_one] at hy
  have h := eval_approx_mem hS M (y := y) ⟨hy.1.le, hy.2⟩
  have h1 : |(approx S M).eval y| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h1) (abs_nonneg _)

lemma acoef_bound (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {S : ℝ} (hS : S ≤ 0) :
    0 ≤ (-1)^k * acoef r k S ∧ (-1)^k * acoef r k S ≤ jbound r k := by
  have ht : Tendsto (fun M => (-1)^k * ((2*(k:ℝ) + r + 1) * ip r (approx S M) (jac r k))) atTop
      (𝓝 ((-1)^k * acoef r k S)) :=
    ((tendsto_ip_approx r k hS).const_mul _).const_mul _
  have h := fun M => jac_coeff_bound r k (approx S M)
    (fun y hy => derivative_approx_bound hS M hk hy)
  exact ⟨ge_of_tendsto' ht fun M => (h M).1, le_of_tendsto' ht fun M => (h M).2⟩

lemma summable_tailTerm (r : ℕ) (hr : 4 ≤ r) : Summable (tailTerm r) := by
  have hs : Summable fun k : ℕ => ((r:ℝ)+3) * r ! * (1 / ((k+1 : ℕ):ℝ)^2) :=
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (tailTerm_nonneg r) (fun k => ?_) hs
  have hfac : (k ! : ℝ) * ((k:ℝ)+1)^r ≤ (k+r)! := by
    exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := k) (n := r)
  have hk1 : (1:ℝ) ≤ (k:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hpow : ((k:ℝ)+1)^4 ≤ ((k:ℝ)+1)^r := pow_le_pow_right₀ hk1 hr
  have h1 : (k ! : ℝ) * ((k:ℝ)+1)^4 ≤ (k+r)! :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hfac
  have h2 : tailTerm r k = (2*(k:ℝ) + r + 1) * k * r ! * k ! / (k+r)! := by
    unfold tailTerm
    rw [show r+k+1 = (k+r)+1 by omega, Nat.factorial_succ]
    have h3 : ((k+r)! : ℝ) ≠ 0 := by positivity
    have h4 : (k:ℝ) + r + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have h5 : (2*(k:ℝ) + r + 1) * k ≤ ((r:ℝ)+3) * ((k:ℝ)+1)^2 := by
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    nlinarith [mul_nonneg hr0 hk0, mul_nonneg (mul_nonneg hr0 hk0) hk0, mul_nonneg hk0 hk0]
  rw [h2, div_le_iff₀ (by positivity)]
  have h6 : ((r:ℝ)+3) * r ! * (1 / ((k+1 : ℕ):ℝ)^2) * (k+r)!
      = ((r:ℝ)+3) * r ! * ((k+r)! / ((k:ℝ)+1)^2) := by push_cast; ring
  rw [h6]
  have h7 : (k ! : ℝ) * ((k:ℝ)+1)^2 ≤ (k+r)! / ((k:ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (k ! : ℝ) * ((k:ℝ)+1)^2 * ((k:ℝ)+1)^2 = (k ! : ℝ) * ((k:ℝ)+1)^4 := by ring
      _ ≤ _ := h1
  calc (2*(k:ℝ) + r + 1) * k * r ! * k !
      = ((2*(k:ℝ) + r + 1) * k) * (r ! * k !) := by ring
    _ ≤ (((r:ℝ)+3) * ((k:ℝ)+1)^2) * (r ! * k !) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = ((r:ℝ)+3) * r ! * ((k ! : ℝ) * ((k:ℝ)+1)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

/-- The divergence of a single selection coefficient `S <= 0` as a series in its Jacobi
coefficients. -/
lemma hasSum_d (r : ℕ) (hr : 4 ≤ r) {S : ℝ} (hS : S ≤ 0) :
    HasSum (fun k => acoef r k S * -((k:ℝ) * (k + r + 1))) (d S) := by
  set f : ℕ → ℕ → ℝ := fun M k => if k ∈ Finset.range (M+1+1) then
    (2*(k:ℝ) + r + 1) * ip r (approx S M) (jac r k) * -((k:ℝ) * (k + r + 1)) else 0 with hf
  set G : ℕ → ℝ := fun k => acoef r k S * -((k:ℝ) * (k + r + 1)) with hG
  have habs : ∀ (k : ℕ) (a : ℝ), (1 ≤ k → 0 ≤ (-1)^k * a ∧ (-1)^k * a ≤ jbound r k) →
      ‖a * -((k:ℝ) * (k + r + 1))‖ ≤ tailTerm r k := by
    intro k a ha
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [tailTerm]
    have h := ha hk
    have h1 : |a| = (-1)^k * a := by
      rw [← abs_of_nonneg h.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : 0 ≤ (k:ℝ) * (k + r + 1) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h2, tailTerm_eq, h1]
    exact mul_le_mul_of_nonneg_right h.2 h2
  have hbound : ∀ M k, ‖f M k‖ ≤ tailTerm r k := by
    intro M k
    simp only [hf]
    split_ifs
    · exact habs k _ fun hk => jac_coeff_bound r k (approx S M)
        (fun y hy => derivative_approx_bound hS M hk hy)
    · rw [norm_zero]; exact tailTerm_nonneg r k
  have hlim : ∀ k, Tendsto (fun M => f M k) atTop (𝓝 (G k)) := by
    intro k
    have h := ((tendsto_ip_approx r k hS).const_mul (2*(k:ℝ) + r + 1)).mul_const
      (-((k:ℝ) * (k + r + 1)))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with M hM
    simp only [hf]
    rw [ite_eq_left (Finset.mem_range.2 (by omega))]
  have hsum : ∀ M, ∑' k, f M k = d S := by
    intro M
    rw [tsum_eq_sum (s := Finset.range (M+1+1)) fun k hk => by simp only [hf]; exact ite_eq_right hk,
      ← derivative_approx_zero hS M]
    conv_rhs => rw [jac_expansion r (M+1) (approx S M) (natDegree_approx_le S M)]
    rw [derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hf]
    rw [ite_eq_left hk, derivative_C_mul, eval_mul, eval_C, jac_deriv_zero]
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) (g := G)
    (summable_tailTerm r hr) hlim (Eventually.of_forall hbound)
  have hGd : ∑' k, G k = d S := by
    refine tendsto_nhds_unique hT ?_
    simp only [hsum]
    exact tendsto_const_nhds
  have hGs : Summable G :=
    Summable.of_norm_bounded (summable_tailTerm r hr) fun k =>
      habs k _ fun hk => acoef_bound r hk hS
  have := hGs.hasSum
  rwa [hGd] at this

/-! ## 18. Theorem 3: the moments fix the low Jacobi coefficients -/

/-- The first `n - 1 - r` Jacobi coefficients are linear combinations of the observed spectrum
`g_(r+1), ..., g_(n-1)`. -/
lemma jac_mem_span (n r k : ℕ) (hn : r + 2 ≤ n) (hk : k ≤ n - 2 - r) :
    jac r k * (1 - X)^r ∈ Submodule.span ℝ
      ((fun i => (1 - X : ℝ[X])^(i-1) * X^(n-i-1)) '' Set.Icc (r+1) (n-1)) := by
  set V := Submodule.span ℝ
    ((fun i => (1 - X : ℝ[X])^(i-1) * X^(n-i-1)) '' Set.Icc (r+1) (n-1)) with hV
  set N := n - 2 - r with hN
  rw [jac, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hone : ((X : ℝ[X]) + (1 - X))^(N-k) = 1 := by
    rw [show (X : ℝ[X]) + (1 - X) = 1 by ring, one_pow]
  have e : C ((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) * X^j * (1 - X)^(k-j) * (1 - X)^r
      = ∑ l ∈ Finset.range (N-k+1),
          (((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) * ((N-k).choose l : ℝ))
            • ((1 - X : ℝ[X])^(k-j+r+(N-k-l)) * X^(j+l)) := by
    set A := C ((-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)) * X^j * (1 - X)^(k-j)
      * (1 - X)^r with hA
    calc A = A * ((X : ℝ[X]) + (1 - X))^(N-k) := by rw [hone, mul_one]
      _ = _ := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hA, smul_eq_C_mul, C_mul (a := (-1)^j * (k.choose j : ℝ) * ((r+k).choose j : ℝ)),
          map_natCast C ((N-k).choose l), pow_add, pow_add, pow_add]
        ring
  rw [e]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hl' : l ≤ N - k := Nat.le_of_lt_succ (Finset.mem_range.1 hl)
  refine ⟨n - 1 - (j+l), ⟨by omega, by omega⟩, ?_⟩
  show (1 - X : ℝ[X])^(n-1-(j+l)-1) * X^(n-(n-1-(j+l))-1) = _
  rw [show n-1-(j+l)-1 = k-j+r+(N-k-l) by omega, show n-(n-1-(j+l))-1 = j+l by omega]

lemma integrable_phiInt {T : ℝ} {μ : Measure EReal} (hμ : IsDFE T μ) (q : ℝ[X]) :
    Integrable (lethalZero (phiInt q.eval)) μ :=
  integrable_of_continuousOn hμ (continuousOn_lethalZero (contDiff_phiInt q).continuous
    (tendsto_phiInt q.continuous) T)

lemma integral_acoef_eq (n r k : ℕ) (hn : r + 2 ≤ n) (hk : k ≤ n - 2 - r) {μ ν : Measure EReal}
    (hμ : IsDFE 0 μ) (hν : IsDFE 0 ν)
    (h : ∀ i, r+1 ≤ i → i ≤ n-1 → moment n i μ = moment n i ν) :
    ∫ z, lethalZero (acoef r k) z ∂μ = ∫ z, lethalZero (acoef r k) z ∂ν := by
  have key : ∀ q ∈ Submodule.span ℝ
      ((fun i => (1 - X : ℝ[X])^(i-1) * X^(n-i-1)) '' Set.Icc (r+1) (n-1)),
      ∫ z, lethalZero (phiInt q.eval) z ∂μ = ∫ z, lethalZero (phiInt q.eval) z ∂ν := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i, hi, rfl⟩ := hq
      have hc : (n.choose i : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show i ≤ n by have := hi.2; omega)).ne'
      have e : ∀ z, lethalZero (g n i) z
          = (n.choose i : ℝ) * lethalZero (phiInt ((1 - X : ℝ[X])^(i-1) * X^(n-i-1)).eval) z := by
        intro z
        unfold lethalZero
        split_ifs
        · rw [mul_zero]
        · rw [g_eq_phiInt_poly]
      have hm := h i hi.1 hi.2
      unfold moment at hm
      simp only [e, integral_const_mul] at hm
      exact mul_left_cancel₀ hc hm
    | zero =>
      have e : ∀ z, lethalZero (phiInt (0 : ℝ[X]).eval) z = 0 := by
        intro z; unfold lethalZero phiInt; simp
      simp only [e, integral_zero]
    | add a b _ _ iha ihb =>
      have e : ∀ z, lethalZero (phiInt (a+b).eval) z
          = lethalZero (phiInt a.eval) z + lethalZero (phiInt b.eval) z := by
        intro z
        unfold lethalZero
        split_ifs
        · rw [add_zero]
        · exact phiInt_add _ _ _
      simp only [e]
      rw [integral_add (integrable_phiInt hμ a) (integrable_phiInt hμ b),
        integral_add (integrable_phiInt hν a) (integrable_phiInt hν b), iha, ihb]
    | smul c a _ iha =>
      have e : ∀ z, lethalZero (phiInt (c • a).eval) z = c * lethalZero (phiInt a.eval) z := by
        intro z
        unfold lethalZero
        split_ifs
        · rw [mul_zero]
        · rw [smul_eq_C_mul]; exact phiInt_C_mul _ _ _
      simp only [e, integral_const_mul, iha]
  have e : ∀ z, lethalZero (acoef r k) z
      = (2*(k:ℝ) + r + 1) * lethalZero (phiInt (jac r k * (1 - X)^r).eval) z := by
    intro z
    unfold lethalZero acoef
    split_ifs
    · rw [mul_zero]
    · rfl
  simp only [e, integral_const_mul]
  rw [key _ (jac_mem_span n r k hn hk)]

/-! ## 19. Theorem 3 -/

/-- The divergence as a series of integrated Jacobi coefficients. -/
lemma hasSum_divergence (r : ℕ) (hr : 4 ≤ r) {μ : Measure EReal} (hμ : IsDFE 0 μ) :
    Summable (fun k => (∫ z, lethalZero (acoef r k) z ∂μ) * -((k:ℝ) * (k + r + 1)))
    ∧ divergence μ
      = ∑' k : ℕ, (∫ z, lethalZero (acoef r k) z ∂μ) * -((k:ℝ) * (k + r + 1)) := by
  have := hμ.1
  set F : ℕ → EReal → ℝ := fun k z => lethalZero (acoef r k) z * -((k:ℝ) * (k + r + 1)) with hF
  have hint : ∀ k, Integrable (F k) μ := by
    intro k
    have e : ∀ z, lethalZero (acoef r k) z
        = (2*(k:ℝ) + r + 1) * lethalZero (phiInt (jac r k * (1 - X)^r).eval) z := by
      intro z
      unfold lethalZero acoef
      split_ifs
      · rw [mul_zero]
      · rfl
    simp only [hF, e]
    exact ((integrable_phiInt hμ _).const_mul _).mul_const _
  have hae : ∀ᵐ z ∂μ, z ≤ (0:EReal) := by
    have := ae_le_of_isDFE hμ
    rwa [EReal.coe_zero] at this
  have hz : ∀ z : EReal, z ≤ 0 → z ≠ ⊥ → z.toReal ≤ 0 ∧ z ≠ ⊤ := by
    intro z hz hb
    have ht : z ≠ ⊤ := ne_top_of_le_ne_top EReal.zero_ne_top hz
    refine ⟨?_, ht⟩
    have := EReal.coe_toReal ht hb
    rw [← this, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz
    exact hz
  have hpt : ∀ᵐ z ∂μ, (∀ k, ‖F k z‖ ≤ tailTerm r k) ∧ HasSum (fun k => F k z) (lethalZero d z) := by
    filter_upwards [hae] with z hz0
    by_cases hb : z = ⊥
    · subst hb
      refine ⟨fun k => ?_, ?_⟩
      · simp only [hF, lethalZero_bot, zero_mul, norm_zero]; exact tailTerm_nonneg r k
      · simp only [hF, lethalZero_bot, zero_mul]; exact hasSum_zero
    have hS := (hz z hz0 hb).1
    have e : ∀ f : ℝ → ℝ, lethalZero f z = f z.toReal := fun f => by
      unfold lethalZero; rw [ite_eq_right hb]
    simp only [hF, e]
    refine ⟨fun k => ?_, hasSum_d r hr hS⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [tailTerm]
    have h := acoef_bound r hk hS
    have h1 : |acoef r k z.toReal| = (-1)^k * acoef r k z.toReal := by
      rw [← abs_of_nonneg h.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : 0 ≤ (k:ℝ) * (k + r + 1) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h2, tailTerm_eq, h1]
    exact mul_le_mul_of_nonneg_right h.2 h2
  have hnorm : Summable fun k => ∫ z, ‖F k z‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_tailTerm r hr).mul_left (μ.real univ))
    have h := integral_mono_ae (hint k).norm (integrable_const (tailTerm r k))
      (hpt.mono fun z h => h.1 k)
    rwa [integral_const, smul_eq_mul] at h
  have hsum := hasSum_integral_of_summable_integral_norm hint hnorm
  have e1 : ∫ z, (∑' k, F k z) ∂μ = divergence μ :=
    integral_congr_ae (hpt.mono fun z h => h.2.tsum_eq)
  rw [e1] at hsum
  have e2 : (fun k => ∫ z, F k z ∂μ)
      = fun k : ℕ => (∫ z, lethalZero (acoef r k) z ∂μ) * -((k:ℝ) * (k + r + 1)) := by
    funext k
    exact integral_mul_const _ _
  rw [e2] at hsum
  exact ⟨hsum.summable, hsum.tsum_eq.symm⟩

lemma integral_acoef_bound (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {μ : Measure EReal} (hμ : IsDFE 0 μ) :
    0 ≤ (-1)^k * ∫ z, lethalZero (acoef r k) z ∂μ
      ∧ (-1)^k * ∫ z, lethalZero (acoef r k) z ∂μ ≤ theta μ * jbound r k := by
  have := hμ.1
  have hae : ∀ᵐ z ∂μ, 0 ≤ (-1)^k * lethalZero (acoef r k) z
      ∧ (-1)^k * lethalZero (acoef r k) z ≤ jbound r k := by
    have h0 := ae_le_of_isDFE hμ
    rw [EReal.coe_zero] at h0
    filter_upwards [h0] with z hz'
    have hz : z ≤ (0:EReal) := hz'
    unfold lethalZero
    split_ifs with hb
    · rw [mul_zero]; exact ⟨le_rfl, by unfold jbound; positivity⟩
    have ht : z ≠ ⊤ := ne_top_of_le_ne_top EReal.zero_ne_top hz
    rw [← EReal.coe_toReal ht hb, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz
    exact acoef_bound r hk hz
  have hint : Integrable (lethalZero (acoef r k)) μ := by
    have e : lethalZero (acoef r k)
        = fun z => (2*(k:ℝ) + r + 1) * lethalZero (phiInt (jac r k * (1 - X)^r).eval) z := by
      funext z
      unfold lethalZero acoef
      split_ifs
      · rw [mul_zero]
      · rfl
    rw [e]
    exact (integrable_phiInt hμ _).const_mul _
  rw [← integral_const_mul]
  refine ⟨integral_nonneg_of_ae (hae.mono fun z h => h.1), ?_⟩
  have h := integral_mono_ae (hint.const_mul _) (integrable_const (jbound r k))
    (hae.mono fun z h => h.2)
  rwa [integral_const, smul_eq_mul] at h

/-- **Theorem 3.** Let `r >= 4`, `r + 2 <= n`, and let two DFEs on `[-inf, 0]` have the same
expected counts in the frequency classes `r + 1, ..., n - 1`. Then their divergences differ by at
most `max(theta) * sum_(k > n - 2 - r) (2k+r+1) k (k+r+1) r! k! / (r+k+1)!`. -/
theorem theorem3 (n r : ℕ) (hr : 4 ≤ r) (hn : r + 2 ≤ n) {μ ν : Measure EReal} (hμ : IsDFE 0 μ)
    (hν : IsDFE 0 ν) (h : ∀ i, r+1 ≤ i → i ≤ n-1 → moment n i μ = moment n i ν) :
    Summable (tailTerm r) ∧
    |divergence μ - divergence ν|
      ≤ max (theta μ) (theta ν) * ∑' k : ℕ, (if n - 2 - r < k then tailTerm r k else 0) := by
  have hsT := summable_tailTerm r hr
  refine ⟨hsT, ?_⟩
  obtain ⟨sμ, eμ⟩ := hasSum_divergence r hr hμ
  obtain ⟨sν, eν⟩ := hasSum_divergence r hr hν
  have hite : Summable fun k : ℕ => if n - 2 - r < k then tailTerm r k else 0 := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsT
    · split_ifs
      · exact tailTerm_nonneg r k
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact tailTerm_nonneg r k
  rw [eμ, eν, ← sμ.tsum_sub sν, ← Real.norm_eq_abs, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hite.mul_left _).hasSum fun k => ?_
  split_ifs with hk
  swap
  · rw [integral_acoef_eq n r k hn (not_lt.1 hk) hμ hν h, sub_self, norm_zero, mul_zero]
  have hk1 : 1 ≤ k := by omega
  have h1 := integral_acoef_bound r hk1 hμ
  have h2 := integral_acoef_bound r hk1 hν
  set a := ∫ z, lethalZero (acoef r k) z ∂μ
  set b := ∫ z, lethalZero (acoef r k) z ∂ν
  have hj : 0 ≤ jbound r k := by unfold jbound; positivity
  have h3 : |(-1)^k * a - (-1)^k * b| ≤ max (theta μ) (theta ν) * jbound r k := by
    have h4 := mul_le_mul_of_nonneg_right (le_max_left (theta μ) (theta ν)) hj
    have h5 := mul_le_mul_of_nonneg_right (le_max_right (theta μ) (theta ν)) hj
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h3
  have h6 : 0 ≤ (k:ℝ) * (k + r + 1) := by positivity
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h6, tailTerm_eq, 
  ← mul_assoc (max (theta μ) (theta ν))]
  exact mul_le_mul_of_nonneg_right h3 h6


/-! ## 20. Theorem 3: exponential decay of the bound for `r` about `n / 2` -/

lemma tailTerm_eq' (r k : ℕ) :
    tailTerm r k = (2*(k:ℝ) + r + 1) * k * r ! * k ! / (k+r)! := by
  unfold tailTerm
  rw [show r+k+1 = (k+r)+1 by omega, Nat.factorial_succ]
  have h3 : ((k+r)! : ℝ) ≠ 0 := by positivity
  have h4 : (k:ℝ) + r + 1 ≠ 0 := by positivity
  push_cast
  field_simp

lemma tsum_tail_le (r : ℕ) (hr : 4 ≤ r) :
    ∑' k : ℕ, (if r < k then tailTerm r k else 0)
      ≤ 2 * r ! * (r+1)! / (((r:ℝ) - 3) * (2*r-2)!) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  set c : ℝ := 2 * (m+4)! / ((m:ℝ)+1) with hc
  set f : ℕ → ℝ := fun k => (k ! : ℝ) / (k+m+1)! with hf
  have hc0 : 0 ≤ c := by positivity
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have hstep : ∀ k, m + 4 < k → tailTerm (m+4) k ≤ c * (f k - f (k+1)) := by
    intro k hk
    have hdiff : f k - f (k+1) = ((m:ℝ)+1) * k ! / (k+m+2)! := by
      simp only [hf]
      rw [show k+1+m+1 = (k+m+1)+1 by omega, show k+m+2 = (k+m+1)+1 by omega,
        Nat.factorial_succ (k+m+1), Nat.factorial_succ k]
      have h1 : ((k+m+1)! : ℝ) ≠ 0 := by positivity
      have h2 : (k:ℝ) + m + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hfac : ((k+(m+4))! : ℝ) = ((k:ℝ)+m+4) * ((k:ℝ)+m+3) * (k+m+2)! := by
      rw [show k+(m+4) = (k+m+2)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpoly : (2*(k:ℝ) + ((m+4 : ℕ):ℝ) + 1) * k ≤ 2 * (((k:ℝ)+m+4) * ((k:ℝ)+m+3)) := by
      have hm0 := Nat.cast_nonneg (α := ℝ) m
      have hk0 := Nat.cast_nonneg (α := ℝ) k
      push_cast
      nlinarith [mul_nonneg hm0 hk0, mul_nonneg hm0 hm0]
    have e : c * (f k - f (k+1))
        = 2 * (m+4)! * k ! / (k+m+2)! := by
      rw [hdiff, hc]
      have h1 : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [e, tailTerm_eq', div_le_div_iff₀ (by positivity) (by positivity), hfac]
    have h := mul_le_mul_of_nonneg_right hpoly
      (show (0:ℝ) ≤ (m+4)! * k ! * (k+m+2)! by positivity)
    calc (2*(k:ℝ) + ((m+4 : ℕ):ℝ) + 1) * k * (m+4)! * k ! * (k+m+2)!
        = (2*(k:ℝ) + ((m+4 : ℕ):ℝ) + 1) * k * ((m+4)! * k ! * (k+m+2)!) := by ring
      _ ≤ 2 * (((k:ℝ)+m+4) * ((k:ℝ)+m+3)) * ((m+4)! * k ! * (k+m+2)!) := h
      _ = _ := by ring
  have hpart : ∀ M, ∑ k ∈ Finset.range M, (if m+4 < k then tailTerm (m+4) k else 0)
      ≤ c * (f (m+5) - f (max M (m+5))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      split_ifs with h
      · have h1 : max M (m+5) = M := by omega
        have h2 : max (M+1) (m+5) = M+1 := by omega
        rw [h1] at ih
        rw [h2]
        have h3 := hstep M h
        linear_combination ih + h3
      · have h1 : max M (m+5) = m+5 := by omega
        have h2 : max (M+1) (m+5) = m+5 := by omega
        rw [h1] at ih
        rw [h2, add_zero]
        exact ih
  refine Real.tsum_le_of_sum_range_le (fun k => ?_) fun M => ?_
  · split_ifs
    · exact tailTerm_nonneg _ _
    · exact le_rfl
  refine (hpart M).trans ?_
  have h1 : c * (f (m+5) - f (max M (m+5))) ≤ c * f (m+5) :=
    mul_le_mul_of_nonneg_left (by linarith [hf0 (max M (m+5))]) hc0
  refine h1.trans_eq ?_
  have e1 : m+4+1 = m+5 := by omega
  have e2 : 2*(m+4)-2 = m+5+m+1 := by omega
  have e3 : ((m+4 : ℕ) : ℝ) - 3 = (m:ℝ)+1 := by push_cast; ring
  rw [hc, e1, e2, e3]
  simp only [hf]
  have h2 : (m:ℝ)+1 ≠ 0 := by positivity
  have h3 : ((m+5+m+1)! : ℝ) ≠ 0 := by positivity
  field_simp

lemma tail_closed_le (r : ℕ) (hr : 4 ≤ r) :
    2 * r ! * (r+1)! / (((r:ℝ) - 3) * (2*r-2)!) ≤ 16 * (2*(r:ℝ)+2)^3 / 2^(2*r+2) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have h3 : (0:ℝ) < (r:ℝ) - 3 := by linarith
  have hcb : (4:ℝ)^r < r * (Nat.centralBinom r : ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom r hr
  set B : ℝ := (Nat.centralBinom r : ℝ) with hB
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast Nat.centralBinom_pos r
  have hfac : ((2*r)! : ℝ) = B * (r ! : ℝ) * (r ! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2*r by omega)
    rw [show 2*r - r = r by omega] at h
    rw [hB, Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast h.symm
  have hfac2 : ((2*r)! : ℝ) = (2*(r:ℝ)) * (2*(r:ℝ)-1) * (2*r-2)! := by
    have e : 2*r = (2*r-2)+1+1 := by omega
    conv_lhs => rw [e, Nat.factorial_succ, Nat.factorial_succ]
    have c1 : ((2*r-2 : ℕ) : ℝ) = 2*(r:ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [c1]
    ring
  have h1 : (0:ℝ) < 2*(r:ℝ)-1 := by linarith
  have h0 : (0:ℝ) < r := by linarith
  have hr1 : (r ! : ℝ) ≠ 0 := by positivity
  have e : 2 * r ! * (r+1)! / (((r:ℝ) - 3) * (2*r-2)!)
      = 4 * r * (r+1) * (2*r-1) / (((r:ℝ) - 3) * B) := by
    have h4 : ((2*r-2)! : ℝ) = B * (r ! : ℝ) * (r ! : ℝ) / ((2*(r:ℝ)) * (2*(r:ℝ)-1)) := by
      rw [eq_div_iff (by positivity), ← hfac, hfac2]; ring
    rw [h4, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e, div_le_div_iff₀ (mul_pos h3 hB0) (by positivity)]
  have h4 : (2:ℝ)^(2*r+2) = 4 * 4^r := by
    rw [pow_add, pow_mul]; norm_num [mul_comm]
  rw [h4]
  have hP : 0 ≤ 16 * (r:ℝ) * (r+1) * (2*r-1) := by positivity
  have h5 : 16 * (r:ℝ) * (r+1) * (2*r-1) * 4^r ≤ 16 * r * (r+1) * (2*r-1) * (r * B) :=
    mul_le_mul_of_nonneg_left hcb.le hP
  have h6 : (r:ℝ) * (2*r-1) ≤ 2 * (r+1)^2 := by nlinarith
  have h7 : (r:ℝ) ≤ 4 * (r - 3) := by linarith
  have h8 : 16 * (r:ℝ) * (r+1) * (2*r-1) * (r * B)
      ≤ 16 * (2*(r:ℝ)+2)^3 * ((r - 3) * B) := by
    have h9 : (r:ℝ) * (r+1) * (2*r-1) ≤ 2 * (r+1)^3 := by
      have := mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ r+1 by positivity)
      nlinarith
    have h10 := mul_le_mul h9 h7 h0.le (by positivity)
    have h11 := mul_le_mul_of_nonneg_right h10 (show (0:ℝ) ≤ 16 * B by positivity)
    nlinarith [h11]
  calc 4 * (r:ℝ) * (r+1) * (2*r-1) * (4 * 4^r)
      = 16 * (r:ℝ) * (r+1) * (2*r-1) * 4^r := by ring
    _ ≤ _ := h5.trans h8

/-- **Theorem 3, exponential form.** For `n = 2r + 2` with `r >= 4`: two DFEs on `[-inf, 0]` with
equal expected counts in the classes `r + 1, ..., n - 1` (the upper half of the spectrum) have
divergences that differ by at most `max(theta) * 16 n^3 / 2^n`. -/
theorem theorem3_exponential (r : ℕ) (hr : 4 ≤ r) {μ ν : Measure EReal} (hμ : IsDFE 0 μ)
    (hν : IsDFE 0 ν) (h : ∀ i, r+1 ≤ i → i ≤ 2*r+1 → moment (2*r+2) i μ = moment (2*r+2) i ν) :
    |divergence μ - divergence ν|
      ≤ max (theta μ) (theta ν) * (16 * (2*(r:ℝ)+2)^3 / 2^(2*r+2)) := by
  have h1 := (theorem3 (2*r+2) r hr (by omega) hμ hν fun i hi hi' => h i hi (by omega)).2
  rw [show 2*r+2-2-r = r by omega] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ((tsum_tail_le r hr).trans (tail_closed_le r hr)) ?_)
  exact le_max_of_le_left ENNReal.toReal_nonneg


end AppliedTheorems.SpectrumDivergenceBounds
