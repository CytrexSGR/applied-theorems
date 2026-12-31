import Mathlib

/-!
# Local maxima of NK fitness landscapes

A fitness landscape on `α^L` (`N = |L|` genes with `a = |α|` alleles each) is a sum of random
contributions. Each contribution depends on at most `m` genes, through a table of independent entries.
There may be any number of contributions, any overlap between them, and a different law for each. Then

  `E #(strict local maxima) ≤ a^N ((a-1)m+1)^(-N/m)`                      (`expected_le`)

and if `m` divides `N`, disjoint blocks of `m` genes attain this for all atomless laws
(`expected_blocks`), so they are the maximum over all structures and laws (`blocks_are_maximal`).
For two alleles and `m = K+1` the bound reads `2^N (K+2)^(-N/(K+1))` (`expected_le_two`).
For the growth rate as `N → ∞` it was conjectured by Schmiegelt and Krug (J. Stat. Phys. 2014),
for finite `N` see formula (33) in Krug and Oros (arXiv 2311.17432).

Proof. Fix a string `x` and condition on the contributions at `x`. For different single mutations the
events "this mutation lowers the fitness" use different table entries, so they are independent, and for a
mutation of gene `j` the probability is `F_j(S_j)`, where `S_j` is the sum of the contributions that see
`j` and `F_j` is the (strict) distribution function of such a sum. Each contribution occurs in `S_j` for
at most `m` genes `j`. Finner's inequality (`finner`) gives
`P(x is a local maximum) ≤ ∏_j (E F_j(S_j)^((a-1)m))^(1/m)`, and `E F_j(S_j)^M ≤ 1/(M+1)`, the
probability that one of `M+1` independent copies beats all others.
-/

namespace AppliedTheorems.NKLandscape

open Finset MeasureTheory
open scoped ENNReal

section NK

/-- restricting an independent family to distinct indices gives an independent family -/
lemma pi_restrict {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X] (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (e : J → I) (he : Function.Injective e) :
    Measure.map (fun (w : I → X) j => w (e j)) (Measure.pi ν) = Measure.pi fun j => ν (e j) := by
  classical
  have hm : Measurable (fun (w : I → X) j => w (e j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (w : I → X) j => w (e j)) ⁻¹' Set.univ.pi s
      = Set.univ.pi (Function.extend e s (fun _ => Set.univ)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h k
      by_cases hk : ∃ j, e j = k
      · obtain ⟨j, rfl⟩ := hk
        rw [he.extend_apply]; exact h j
      · rw [Function.extend_apply' _ _ _ hk]; trivial
    · intro h j
      have := h (e j)
      rwa [he.extend_apply] at this
  rw [this, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun k hk => ?_) (fun j => ?_)
  · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hk)]
    exact measure_univ
  · rw [he.extend_apply]

variable {ι L α : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  [Fintype α] [DecidableEq α] {m : ℕ}

/-- table index: contribution `i` together with a pattern of alleles on the genes `B i` it depends on -/
abbrev Idx (α : Type*) (B : ι → Finset L) := Σ i : ι, (B i → α)

def fitness (B : ι → Finset L) (w : Idx α B → ℝ) (x : L → α) : ℝ :=
  ∑ i, w ⟨i, fun k => x k.1⟩

/-- no single mutation (gene `j` gets another allele `b`) reaches the same or a higher fitness -/
def IsLocalMax (B : ι → Finset L) (w : Idx α B → ℝ) (x : L → α) : Prop :=
  ∀ j b, b ≠ x j → fitness B w (Function.update x j b) < fitness B w x

open Classical in
noncomputable def numMax (B : ι → Finset L) (w : Idx α B → ℝ) : ℕ :=
  (univ.filter (IsLocalMax B w)).card

/-- expected number of strict local maxima, all table entries independent, those of contribution `i`
with law `μ i` -/
noncomputable def expectedMax (α : Type*) [Fintype α] [DecidableEq α] (B : ι → Finset L)
    (μ : ι → Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (numMax B w : ℝ≥0∞) ∂(Measure.pi fun k : Idx α B => μ k.1)

variable (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- probability that a fresh sum over `A` is below the sum over `A` of `c` -/
noncomputable def below (A : Finset ι) (c : ι → ℝ) : ℝ≥0∞ :=
  (Measure.pi μ) {y | ∑ i ∈ A, y i < ∑ i ∈ A, c i}

lemma meas_sum (A : Finset ι) : Measurable (fun y : ι → ℝ => ∑ i ∈ A, y i) :=
  Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

lemma meas_below (A : Finset ι) : Measurable (below μ A) := by
  have : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | ∑ i ∈ A, p.2 i < ∑ i ∈ A, p.1 i} :=
    measurableSet_lt ((meas_sum A).comp measurable_snd) ((meas_sum A).comp measurable_fst)
  exact measurable_measure_prodMk_left this

lemma meas_localMax (B : ι → Finset L) (x : L → α) :
    MeasurableSet {w : Idx α B → ℝ | IsLocalMax B w x} := by
  have hf : ∀ x, Measurable (fun w : Idx α B → ℝ => fitness B w x) := fun x =>
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply _)
  have : {w : Idx α B → ℝ | IsLocalMax B w x}
      = ⋂ j, ⋂ b, ⋂ (_ : b ≠ x j), {w | fitness B w (Function.update x j b) < fitness B w x} := by
    ext w; simp [IsLocalMax]
  rw [this]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun b => MeasurableSet.iInter
    (fun _ => measurableSet_lt (hf _) (hf _))))

/-- the single mutations of `x` -/
abbrev Mut (x : L → α) := Σ j : L, {b : α // b ≠ x j}

lemma prob_localMax (B : ι → Finset L) (x : L → α) :
    (Measure.pi fun k : Idx α B => μ k.1) {w | IsLocalMax B w x}
      = ∫⁻ c, ∏ j, below μ (univ.filter fun i => j ∈ B i) c ^ (Fintype.card α - 1) ∂(Measure.pi μ) := by
  classical
  set A : L → Finset ι := fun j => univ.filter fun i => j ∈ B i with hA
  have memA : ∀ j i, i ∈ A j ↔ j ∈ B i := by simp [hA]
  let J := ι ⊕ (Σ p : Mut x, A p.1)
  let e : J → Idx α B := Sum.elim (fun i => ⟨i, fun k => x k.1⟩)
    (fun p => ⟨p.2.1, fun k => Function.update x p.1.1 p.1.2.1 k.1⟩)
  have he : Function.Injective e := by
    rintro (i | ⟨⟨j, b, hb⟩, i, hi⟩) (i' | ⟨⟨j', b', hb'⟩, i', hi'⟩) h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg Sum.inl (congrArg Sigma.fst h)
    · exfalso
      simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      obtain rfl : i = i' := congrArg Sigma.fst h
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have h3 := congrFun h2 ⟨j', (memA _ _).1 hi'⟩
      simp only [Function.update_self] at h3
      exact hb' h3.symm
    · exfalso
      simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      obtain rfl : i = i' := congrArg Sigma.fst h
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have h3 := congrFun h2 ⟨j, (memA _ _).1 hi⟩
      simp only [Function.update_self] at h3
      exact hb h3
    · simp only [e, Sum.elim_inr] at h
      obtain rfl : i = i' := congrArg Sigma.fst h
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have h3 := congrFun h2 ⟨j, (memA _ _).1 hi⟩
      simp only [Function.update_self] at h3
      have hj : j = j' := by
        by_contra hne
        rw [Function.update_of_ne hne] at h3
        exact hb h3
      subst hj
      rw [Function.update_self] at h3
      subst h3
      rfl
  set E : Set (J → ℝ) :=
    {z | ∀ p : Mut x, ∑ i : A p.1, z (Sum.inr ⟨p, i⟩) < ∑ i ∈ A p.1, z (Sum.inl i)} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ p : Mut x, {z | ∑ i : A p.1, z (Sum.inr ⟨p, i⟩) < ∑ i ∈ A p.1, z (Sum.inl i)} := by
      ext z; simp only [hE, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    exact MeasurableSet.iInter (fun p => measurableSet_lt
      (Finset.measurable_sum _ (fun i _ => measurable_pi_apply _))
      (Finset.measurable_sum _ (fun i _ => measurable_pi_apply _)))
  have pre : {w : Idx α B → ℝ | IsLocalMax B w x} = (fun w j => w (e j)) ⁻¹' E := by
    ext w
    have key : ∀ (j : L) (b : α), (fitness B w (Function.update x j b) < fitness B w x)
        ↔ ∑ i : A j, w ⟨i.1, fun k => Function.update x j b k.1⟩ < ∑ i ∈ A j, w ⟨i, fun k => x k.1⟩ := by
      intro j b
      have split : ∀ y : L → α, fitness B w y
          = ∑ i ∈ A j, w ⟨i, fun k => y k.1⟩
            + ∑ i ∈ univ.filter (fun i => ¬ j ∈ B i), w ⟨i, fun k => y k.1⟩ :=
        fun y => (sum_filter_add_sum_filter_not univ (fun i => j ∈ B i) _).symm
      have rest : ∑ i ∈ univ.filter (fun i => ¬ j ∈ B i), w ⟨i, fun k => Function.update x j b k.1⟩
          = ∑ i ∈ univ.filter (fun i => ¬ j ∈ B i), w ⟨i, fun k => x k.1⟩ := by
        refine sum_congr rfl (fun i hi => ?_)
        have hi' : j ∉ B i := (mem_filter.1 hi).2
        have : (fun k : B i => Function.update x j b k.1) = (fun k : B i => x k.1) := by
          funext k
          have : k.1 ≠ j := fun h => hi' (h ▸ k.2)
          exact Function.update_of_ne this _ _
        rw [this]
      rw [split, split x, rest, add_lt_add_iff_right,
        ← sum_coe_sort (A j) (fun i => w ⟨i, fun k => Function.update x j b k.1⟩)]
    simp only [IsLocalMax, hE, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro h ⟨j, b, hb⟩
      exact (key j b).1 (h j b hb)
    · intro h j b hb
      exact (key j b).2 (h ⟨j, b, hb⟩)
  set ν := Measure.pi μ with hν
  let f : (ι → ℝ) × (Mut x → ι → ℝ) → (J → ℝ) := fun q =>
    Sum.elim q.1 (fun p => q.2 p.1 p.2.1)
  have hf : Measurable f := by
    refine Measurable.of_eval (fun k => ?_)
    rcases k with i | ⟨p, i⟩
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i.1).comp ((measurable_pi_apply p).comp measurable_snd)
  have push : Measure.map f (ν.prod (Measure.pi fun _ : Mut x => ν))
      = Measure.pi fun k : J => μ (e k).1 := by
    refine (Measure.pi_eq (fun s hs => ?_)).symm
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
    have : f ⁻¹' Set.univ.pi s = (Set.univ.pi fun i => s (Sum.inl i)) ×ˢ
        (Set.univ.pi fun p : Mut x => Set.univ.pi fun i =>
          if h : i ∈ A p.1 then s (Sum.inr ⟨p, ⟨i, h⟩⟩) else Set.univ) := by
      ext ⟨c, Y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => h (Sum.inl i), fun p i => ?_⟩
        split_ifs with hi
        · exact h (Sum.inr ⟨p, ⟨i, hi⟩⟩)
        · trivial
      · rintro ⟨h1, h2⟩ (i | ⟨p, i, hi⟩)
        · exact h1 i
        · have := h2 p i
          rw [dite_eq_left hi] at this
          exact this
    rw [this, Measure.prod_prod, hν]
    simp only [Measure.pi_pi]
    rw [Fintype.prod_sum_type]
    congr 1
    rw [Fintype.prod_sigma (fun q : Σ p : Mut x, A p.1 => _)]
    refine Finset.prod_congr rfl (fun (p : Mut x) _ => ?_)
    symm
    refine Fintype.prod_of_injective (fun i : A p.1 => i.1) Subtype.val_injective _ _
      (fun i hi => ?_) (fun i => ?_)
    · have : i ∉ A p.1 := fun h => hi ⟨⟨i, h⟩, rfl⟩
      rw [dite_eq_right this]; exact measure_univ
    · rw [dite_eq_left i.2]; rfl
  have hm : Measurable (fun (w : Idx α B → ℝ) (j : J) => w (e j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  rw [pre, ← Measure.map_apply hm hEm, pi_restrict (fun k : Idx α B => μ k.1) e he, ← push,
    Measure.map_apply hf hEm, Measure.prod_apply (hf hEm)]
  refine lintegral_congr (fun c => ?_)
  have : Prod.mk c ⁻¹' (f ⁻¹' E)
      = Set.univ.pi fun p : Mut x => {y : ι → ℝ | ∑ i ∈ A p.1, y i < ∑ i ∈ A p.1, c i} := by
    ext Y
    simp only [Set.mem_preimage, hE, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' (fun p => ?_)
    rw [← sum_coe_sort (A p.1) (fun i => Y p i)]
    rfl
  rw [this, Measure.pi_pi, Fintype.prod_sigma]
  refine prod_congr rfl (fun j _ => ?_)
  change ∏ _y : {b : α // b ≠ x j}, below μ (A j) c = below μ (A j) c ^ (Fintype.card α - 1)
  rw [prod_const, card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- the event that copy `k` beats all others -/
def Win {m : ℕ} (A : Finset ι) (k : Fin (m+1)) : Set (Fin (m+1) → ι → ℝ) :=
  {z | ∀ l, l ≠ k → ∑ i ∈ A, z l i < ∑ i ∈ A, z k i}

lemma meas_win (A : Finset ι) (k : Fin (m+1)) : MeasurableSet (Win A k) := by
  have : Win A k = ⋂ l, ⋂ (_ : l ≠ k), {z | ∑ i ∈ A, z l i < ∑ i ∈ A, z k i} := by
    ext z; simp [Win]
  rw [this]
  exact MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun _ =>
    measurableSet_lt ((meas_sum A).comp (measurable_pi_apply l))
      ((meas_sum A).comp (measurable_pi_apply k))))

local notation "ν" => Measure.pi μ

lemma win_symm (A : Finset ι) (k : Fin (m+1)) :
    (Measure.pi fun _ : Fin (m+1) => ν) (Win A k) = (Measure.pi fun _ : Fin (m+1) => ν) (Win A 0) := by
  set s := Equiv.swap (0 : Fin (m+1)) k with hs
  have hm : Measurable (fun (z : Fin (m+1) → ι → ℝ) j => z (s j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  have pre : (fun (z : Fin (m+1) → ι → ℝ) j => z (s j)) ⁻¹' Win A 0 = Win A k := by
    ext z
    have s0 : s 0 = k := Equiv.swap_apply_left _ _
    simp only [Set.mem_preimage, Win, Set.mem_ofPred_eq, s0]
    constructor
    · intro h l hl
      have := h (s l) (fun h0 => hl (by
        have := congrArg s h0
        rwa [hs, Equiv.swap_apply_self, Equiv.swap_apply_left] at this))
      rwa [hs, Equiv.swap_apply_self] at this
    · intro h l hl
      exact h (s l) (fun h0 => hl (s.injective (h0.trans s0.symm)))
  rw [← pre, ← Measure.map_apply hm (meas_win A 0), pi_restrict (fun _ => ν) s s.injective]

lemma win_disj (A : Finset ι) : Pairwise (Function.onFun Disjoint (Win (ι := ι) (m := m) A)) := by
  intro k l h
  rw [Function.onFun, Set.disjoint_left]
  intro z hk hl
  exact lt_asymm (hk l h.symm) (hl k h)

lemma win_zero (A : Finset ι) :
    (Measure.pi fun _ : Fin (m+1) => ν) (Win A 0) = ∫⁻ c, below μ A c ^ m ∂ν := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0
  set T : Set ((ι → ℝ) × (Fin m → ι → ℝ)) := {q | ∀ l, ∑ i ∈ A, q.2 l i < ∑ i ∈ A, q.1 i} with hT
  have hTm : MeasurableSet T := by
    have : T = ⋂ l, {q | ∑ i ∈ A, q.2 l i < ∑ i ∈ A, q.1 i} := by ext q; simp [hT]
    rw [this]
    exact MeasurableSet.iInter (fun l => measurableSet_lt
      ((meas_sum A).comp ((measurable_pi_apply l).comp measurable_snd))
      ((meas_sum A).comp measurable_fst))
  have pre : Win A 0 = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ι → ℝ) 0) ⁻¹' T := by
    ext z
    simp only [Win, hT, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h l
      exact h l.succ (Fin.succ_ne_zero l)
    · intro h l hl
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl
      exact h m
  rw [pre, mp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
  refine lintegral_congr (fun c => ?_)
  have : Prod.mk c ⁻¹' T = Set.univ.pi fun _ : Fin m => {y : ι → ℝ | ∑ i ∈ A, y i < ∑ i ∈ A, c i} := by
    ext Y; simp [hT]
  rw [this, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin]
  rfl

lemma int_below_le (A : Finset ι) : ∫⁻ c, below μ A c ^ m ∂ν ≤ ((m:ℝ≥0∞)+1)⁻¹ := by
  rw [← win_zero]
  have h1 : ∑ k, (Measure.pi fun _ : Fin (m+1) => ν) (Win A k) ≤ 1 := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (win_disj A) (meas_win A)]
    exact prob_le_one
  rw [sum_congr rfl (fun k _ => win_symm μ A k), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm] at h1
  have := ENNReal.le_inv_iff_mul_le.2 h1
  simpa using this

/-- a function of the coordinates that ignores coordinate `i` -/
def Ignores (g : (ι → ℝ) → ℝ≥0∞) (i : ι) : Prop := ∀ x v, g (Function.update x i v) = g x

lemma lmarginal_ignores {g : (ι → ℝ) → ℝ≥0∞} {i : ι} (hg : Ignores g i) (s : Finset ι) (hi : i ∉ s) :
    Ignores (∫⋯∫⁻_s, g ∂μ) i := by
  intro x v
  unfold lmarginal
  refine lintegral_congr (fun y => ?_)
  have : Function.updateFinset (Function.update x i v) s y
      = Function.update (Function.updateFinset x s y) i v := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [Function.updateFinset, hi]
    · simp [Function.updateFinset, Function.update_of_ne hk]
  rw [this, hg]

/-- Finner's inequality for equal exponents `p` on a product of probability measures on the real
line: if every
coordinate occurs in at most `1/p` of the functions, then `∫ ∏ g_j ^ p ≤ ∏ (∫ g_j) ^ p`. -/
lemma finner {J : Type*} [Fintype J] [DecidableEq J] (g : J → (ι → ℝ) → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (D : ι → Finset J) (hD : ∀ i j, j ∉ D i → Ignores (g j) i) (p : ℝ) (hp : 0 ≤ p)
    (hc : ∀ i, ((D i).card : ℝ) * p ≤ 1) :
    ∫⁻ c, ∏ j, g j c ^ p ∂ν ≤ ∏ j, (∫⁻ c, g j c ∂ν) ^ p := by
  have hF : Measurable (fun c => ∏ j, g j c ^ p) :=
    Finset.measurable_fun_prod _ (fun j _ => (hg j).pow_const p)
  have key : ∀ s : Finset ι, ∀ x, (∫⋯∫⁻_s, (fun c => ∏ j, g j c ^ p) ∂μ) x
      ≤ ∏ j, ((∫⋯∫⁻_s, g j ∂μ) x) ^ p := by
    intro s
    induction s using Finset.induction with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hF hi]
      refine (lintegral_mono (fun v => ih (Function.update x i v))).trans ?_
      have hG : ∀ j, Measurable fun v => (∫⋯∫⁻_s, g j ∂μ) (Function.update x i v) := fun j =>
        ((hg j).lmarginal _).comp (measurable_update x)
      have split : ∀ v, ∏ j, ((∫⋯∫⁻_s, g j ∂μ) (Function.update x i v)) ^ p
          = (∏ j ∈ (D i)ᶜ, ((∫⋯∫⁻_s, g j ∂μ) x) ^ p)
            * ∏ j ∈ D i, ((∫⋯∫⁻_s, g j ∂μ) (Function.update x i v)) ^ p := by
        intro v
        rw [← prod_compl_mul_prod (D i)]
        congr 1
        refine prod_congr rfl (fun j hj => ?_)
        rw [lmarginal_ignores μ (hD i j (mem_compl.1 hj)) s hi x v]
      simp only [split]
      rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ (fun j _ => (hG j).pow_const p)),
        ← prod_compl_mul_prod (D i)]
      refine mul_le_mul' (le_of_eq ?_) ?_
      · refine prod_congr rfl (fun j hj => ?_)
        rw [lmarginal_insert _ (hg j) hi]
        simp only [lmarginal_ignores μ (hD i j (mem_compl.1 hj)) s hi x, lintegral_const, measure_univ,
          mul_one]
      · have := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ i) (D i) (g := fun _ => 1)
          (f := fun j v => (∫⋯∫⁻_s, g j ∂μ) (Function.update x i v))
          aemeasurable_const (fun j _ => (hG j).aemeasurable) (1 - (D i).card * p) (p := fun _ => p)
          (by simp) (by linarith [hc i]) (fun _ _ => hp)
        simp only [ENNReal.one_rpow, one_mul, lintegral_const, measure_univ] at this
        refine this.trans (le_of_eq (prod_congr rfl (fun j _ => ?_)))
        rw [lmarginal_insert _ (hg j) hi]
  have h := key univ (fun _ => 0)
  simpa only [lmarginal_univ] using h

lemma below_ignores (A : Finset ι) (i : ι) (hi : i ∉ A) : Ignores (below μ A) i := by
  intro x v
  have : ∑ k ∈ A, Function.update x i v k = ∑ k ∈ A, x k :=
    sum_congr rfl (fun k hk => Function.update_of_ne (fun h : k = i => hi (h ▸ hk)) _ _)
  simp only [below, this]

/-- Every string is a strict local maximum with probability at most `((a-1)m+1)^(-N/m)`, if every
contribution depends on at most `m` genes; `a` is the number of alleles. -/
theorem prob_localMax_le (hm : 0 < m) (B : ι → Finset L) (hB : ∀ i, (B i).card ≤ m) (x : L → α) :
    (Measure.pi fun k : Idx α B => μ k.1) {w | IsLocalMax B w x}
      ≤ ((((Fintype.card α - 1) * m : ℕ) : ℝ≥0∞) + 1)⁻¹ ^ ((Fintype.card L : ℝ) / m) := by
  rw [prob_localMax μ B x]
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set r := Fintype.card α - 1
  have e : ∀ c, ∏ j, below μ (univ.filter fun i => j ∈ B i) c ^ r
      = ∏ j, (below μ (univ.filter fun i => j ∈ B i) c ^ (r * m)) ^ (m:ℝ)⁻¹ := by
    intro c
    refine prod_congr rfl (fun j _ => ?_)
    rw [pow_mul, ← ENNReal.rpow_natCast (_ ^ r), ← ENNReal.rpow_mul, mul_inv_cancel₀ hmR.ne',
      ENNReal.rpow_one]
  simp only [e]
  refine (finner μ (fun j c => below μ (univ.filter fun i => j ∈ B i) c ^ (r * m))
    (fun j => (meas_below μ _).pow_const _) B (fun i j hj x v => ?_) (m:ℝ)⁻¹ (by positivity)
    (fun i => ?_)).trans ?_
  · have h := below_ignores μ (univ.filter fun i => j ∈ B i) i (by simpa using hj) x v
    simp only [h]
  · rw [← div_eq_mul_inv, div_le_one hmR]; exact_mod_cast hB i
  · refine (prod_le_prod (fun j _ => ENNReal.rpow_le_rpow (int_below_le μ _) (by positivity))).trans
      (le_of_eq ?_)
    rw [prod_const, card_univ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; field_simp

lemma expected_eq_sum (B : ι → Finset L) :
    expectedMax α B μ
      = ∑ x : L → α, (Measure.pi fun k : Idx α B => μ k.1) {w | IsLocalMax B w x} := by
  classical
  have : ∀ w : Idx α B → ℝ, (numMax B w : ℝ≥0∞)
      = ∑ x, Set.indicator {w | IsLocalMax B w x} (fun _ => (1:ℝ≥0∞)) w := by
    intro w
    rw [numMax, card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : IsLocalMax B w x <;> simp [h]
  unfold expectedMax
  simp only [this]
  rw [lintegral_finsetSum _ (fun x _ => measurable_const.indicator (meas_localMax B x))]
  exact sum_congr rfl (fun x _ => lintegral_indicator_one (meas_localMax B x))

theorem expected_le (hm : 0 < m) (B : ι → Finset L) (hB : ∀ i, (B i).card ≤ m) :
    expectedMax α B μ ≤ (Fintype.card α : ℝ≥0∞) ^ Fintype.card L
      * ((((Fintype.card α - 1) * m : ℕ) : ℝ≥0∞) + 1)⁻¹ ^ ((Fintype.card L : ℝ) / m) := by
  rw [expected_eq_sum]
  refine (sum_le_sum (fun x _ => prob_localMax_le μ hm B hB x)).trans (le_of_eq ?_)
  simp

/-! ### Sharpness: disjoint blocks attain the bound -/

lemma null_sum (A : Finset ι) (i : ι) (hi : i ∈ A) [∀ i, NullSingletonClass (μ i)] (t : ℝ) :
    ν {y | ∑ k ∈ A, y k = t} = 0 := by
  have hE : MeasurableSet {y : ι → ℝ | ∑ k ∈ A, y k = t} :=
    measurableSet_eq_fun (meas_sum A) measurable_const
  have hf : Measurable (Set.indicator {y : ι → ℝ | ∑ k ∈ A, y k = t} (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator hE
  rw [← lintegral_indicator_one hE]
  change ∫⁻ y, Set.indicator {y : ι → ℝ | ∑ k ∈ A, y k = t} (fun _ => (1:ℝ≥0∞)) y ∂ν = 0
  rw [lintegral_eq_lmarginal_univ (fun _ => 0), lmarginal_erase' _ hf (mem_univ i)]
  have : (fun x : ι → ℝ => ∫⁻ v, Set.indicator {y : ι → ℝ | ∑ k ∈ A, y k = t} (fun _ => (1:ℝ≥0∞))
      (Function.update x i v) ∂(μ i)) = fun _ => 0 := by
    funext x
    have hs : ∀ v, ∑ k ∈ A, Function.update x i v k = v + ∑ k ∈ A \ {i}, x k := fun v => by
      rw [sum_update_of_mem hi]
    have : ∀ v, Set.indicator {y : ι → ℝ | ∑ k ∈ A, y k = t} (fun _ => (1:ℝ≥0∞)) (Function.update x i v)
        = Set.indicator {t - ∑ k ∈ A \ {i}, x k} (fun _ => (1:ℝ≥0∞)) v := by
      intro v
      simp only [Set.indicator, Set.mem_ofPred_eq, hs, Set.mem_singleton_iff, eq_sub_iff_add_eq]
    simp only [this]
    rw [lintegral_indicator_const (measurableSet_singleton _)]
    simp
  rw [this]
  simp [lmarginal]

lemma null_tie (A : Finset ι) (hA : A.Nonempty) [∀ i, NullSingletonClass (μ i)] (k l : Fin (m+1)) (h : k ≠ l) :
    (Measure.pi fun _ : Fin (m+1) => ν) {z | ∑ i ∈ A, z k i = ∑ i ∈ A, z l i} = 0 := by
  obtain ⟨i₀, hi₀⟩ := hA
  have he : Function.Injective ![k, l] := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  have hm : Measurable (fun (z : Fin (m+1) → ι → ℝ) (j : Fin 2) => z (![k,l] j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  set E : Set (Fin 2 → ι → ℝ) := {z | ∑ i ∈ A, z 0 i = ∑ i ∈ A, z 1 i} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun
    ((meas_sum A).comp (measurable_pi_apply 0)) ((meas_sum A).comp (measurable_pi_apply 1))
  have : {z : Fin (m+1) → ι → ℝ | ∑ i ∈ A, z k i = ∑ i ∈ A, z l i}
      = (fun z (j : Fin 2) => z (![k,l] j)) ⁻¹' E := by
    ext z; simp [hE]
  rw [this, ← Measure.map_apply hm hEm, pi_restrict (fun _ => ν) _ he]
  have mp := measurePreserving_piFinTwo (fun _ : Fin 2 => ν)
  set T : Set ((ι → ℝ) × (ι → ℝ)) := {q | ∑ i ∈ A, q.1 i = ∑ i ∈ A, q.2 i} with hT
  have hTm : MeasurableSet T := measurableSet_eq_fun
    ((meas_sum A).comp measurable_fst) ((meas_sum A).comp measurable_snd)
  have pre : E = (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ι → ℝ)) ⁻¹' T := rfl
  rw [pre, mp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply_symm hTm]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall (fun r => ?_))
  show ν ((fun x => (x, r)) ⁻¹' T) = 0
  exact null_sum μ A i₀ hi₀ (∑ i ∈ A, r i)

lemma int_below_eq (A : Finset ι) (hA : A.Nonempty) [∀ i, NullSingletonClass (μ i)] :
    ∫⁻ c, below μ A c ^ m ∂ν = ((m:ℝ≥0∞)+1)⁻¹ := by
  refine le_antisymm (int_below_le μ A) ?_
  rw [← win_zero]
  set P := Measure.pi fun _ : Fin (m+1) => ν with hP
  have cover : (Set.univ : Set (Fin (m+1) → ι → ℝ))
      ⊆ (⋃ k, Win A k) ∪ ⋃ k, ⋃ l, ⋃ (_ : k ≠ l), {z | ∑ i ∈ A, z k i = ∑ i ∈ A, z l i} := by
    intro z _
    obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun k => ∑ i ∈ A, z k i)
      univ_nonempty
    by_cases h : ∀ l, l ≠ k → ∑ i ∈ A, z l i < ∑ i ∈ A, z k i
    · exact Or.inl (Set.mem_iUnion.2 ⟨k, h⟩)
    · push Not at h
      obtain ⟨l, hl, hle⟩ := h
      refine Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨hl.symm, ?_⟩⟩⟩)
      exact le_antisymm hle (hk l (mem_univ _))
  have null : P (⋃ k, ⋃ l, ⋃ (_ : k ≠ l), {z : Fin (m+1) → ι → ℝ | ∑ i ∈ A, z k i = ∑ i ∈ A, z l i}) = 0 :=
    measure_iUnion_null (fun k => measure_iUnion_null (fun l => measure_iUnion_null (fun h =>
      null_tie μ A hA k l h)))
  have h1 : 1 ≤ ∑ k, P (Win A k) := by
    calc (1:ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (⋃ k, Win A k) + _ := (measure_mono cover).trans (measure_union_le _ _)
      _ = P (⋃ k, Win A k) := by rw [null, add_zero]
      _ ≤ ∑ k, P (Win A k) := measure_iUnion_fintype_le _ _
  rw [sum_congr rfl (fun k _ => win_symm μ A k), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm] at h1
  have h2 : ((m+1 : ℕ) : ℝ≥0∞) = (m:ℝ≥0∞)+1 := by push_cast; rfl
  rw [h2] at h1
  have h3 := mul_le_mul_right h1 (((m:ℝ≥0∞)+1)⁻¹)
  rwa [mul_one, mul_left_comm, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one] at h3

/-- functions of disjoint groups of coordinates: the integral of the product is the product of the integrals -/
lemma lintegral_prod_blocks {β : Type*} [Fintype β] [DecidableEq β] (b : ι → β) (g : β → (ι → ℝ) → ℝ≥0∞)
    (hg : ∀ a, Measurable (g a)) (hD : ∀ i a, a ≠ b i → Ignores (g a) i) :
    ∫⁻ c, ∏ a, g a c ∂ν = ∏ a, ∫⁻ c, g a c ∂ν := by
  have hF : Measurable (fun c => ∏ a, g a c) := Finset.measurable_fun_prod _ (fun a _ => hg a)
  have key : ∀ s : Finset ι, ∀ x, (∫⋯∫⁻_s, (fun c => ∏ a, g a c) ∂μ) x
      = ∏ a, (∫⋯∫⁻_s, g a ∂μ) x := by
    intro s
    induction s using Finset.induction with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hF hi]
      simp only [ih]
      have split : ∀ v, ∏ a, (∫⋯∫⁻_s, g a ∂μ) (Function.update x i v)
          = (∏ a ∈ {b i}ᶜ, (∫⋯∫⁻_s, g a ∂μ) x)
            * (∫⋯∫⁻_s, g (b i) ∂μ) (Function.update x i v) := by
        intro v
        rw [← prod_compl_mul_prod {b i}, prod_singleton]
        congr 1
        refine prod_congr rfl (fun a ha => ?_)
        rw [lmarginal_ignores μ (hD i a (by simpa using ha)) s hi x v]
      have hG : Measurable fun v => (∫⋯∫⁻_s, g (b i) ∂μ) (Function.update x i v) :=
        ((hg _).lmarginal _).comp (measurable_update x)
      simp only [split]
      rw [lintegral_const_mul _ hG,
        ← prod_compl_mul_prod {b i}, prod_singleton]
      congr 1
      · refine prod_congr rfl (fun a ha => ?_)
        rw [lmarginal_insert _ (hg a) hi]
        simp only [lmarginal_ignores μ (hD i a (by simpa using ha)) s hi x, lintegral_const, measure_univ,
          mul_one]
      · rw [lmarginal_insert _ (hg _) hi]
  have h := key univ (fun _ => 0)
  simpa only [lmarginal_univ] using h

/-- Block neighbourhoods: genes are divided into blocks of `m`, each contribution depends on its own block.
For atomless laws the bound of `expected_le` is attained. -/
theorem expected_blocks {β : Type*} [Fintype β] [DecidableEq β] [∀ i, NullSingletonClass (μ i)]
    (hm : 0 < m) (b : ι → β) (hb : ∀ a, (univ.filter fun i => b i = a).card = m) :
    expectedMax α (fun i => univ.filter fun j => b j = b i) μ
      = (Fintype.card α : ℝ≥0∞) ^ Fintype.card ι
        * ((((Fintype.card α - 1) * m : ℕ) : ℝ≥0∞) + 1)⁻¹ ^ ((Fintype.card ι : ℝ) / m) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcard : Fintype.card ι = Fintype.card β * m := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := b) (t := univ) (fun _ _ => by simp)]
    simp [hb]
  set r := Fintype.card α - 1
  have hP : ∀ x : ι → α, (Measure.pi fun k : Idx α (fun i => univ.filter fun j => b j = b i) => μ k.1)
      {w | IsLocalMax (fun i => univ.filter fun j => b j = b i) w x}
        = (((r * m : ℕ) : ℝ≥0∞) + 1)⁻¹ ^ ((Fintype.card ι : ℝ) / m) := by
    intro x
    rw [prob_localMax μ _ x]
    have e : ∀ c, ∏ j, below μ (univ.filter fun i => j ∈ univ.filter fun j => b j = b i) c ^ r
        = ∏ a, below μ (univ.filter fun i => b i = a) c ^ (r * m) := by
      intro c
      rw [← prod_fiberwise univ b]
      refine prod_congr rfl (fun a _ => ?_)
      rw [pow_mul]
      conv_rhs => rw [← hb a, ← prod_const]
      refine prod_congr rfl (fun j hj => ?_)
      have hj' : b j = a := (mem_filter.1 hj).2
      congr 2
      ext i; simp [hj', eq_comm]
    change ∫⁻ c, ∏ j, below μ (univ.filter fun i => j ∈ univ.filter fun j => b j = b i) c ^ r ∂ν = _
    simp only [e]
    rw [lintegral_prod_blocks μ b (fun a c => below μ (univ.filter fun i => b i = a) c ^ (r * m))
      (fun a => (meas_below μ _).pow_const _) (fun i a ha y v => by
        have h := below_ignores μ (univ.filter fun i => b i = a) i (by simpa using ha.symm) y v
        simp only [h])]
    rw [prod_congr rfl (fun a _ => int_below_eq μ (univ.filter fun i => b i = a)
      (card_pos.1 (by rw [hb a]; exact hm))), prod_const, card_univ, ← ENNReal.rpow_natCast]
    congr 1
    rw [hcard]; push_cast; field_simp
  rw [expected_eq_sum]
  simp [hP]

/-- Among all structures with at most `m` genes per contribution, disjoint blocks of size `m` have the
largest expected number of strict local maxima, for all atomless laws; and no other laws do better.
The hypothesis `hb` needs `m` to divide the number of genes. -/
theorem blocks_are_maximal {β : Type*} [Fintype β] [DecidableEq β] [∀ i, NullSingletonClass (μ i)]
    (hm : 0 < m) (b : ι → β) (hb : ∀ a, (univ.filter fun i => b i = a).card = m)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (μ' : κ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ' i)]
    (B : κ → Finset ι) (hB : ∀ i, (B i).card ≤ m) :
    expectedMax α B μ' ≤ expectedMax α (fun i => univ.filter fun j => b j = b i) μ := by
  rw [expected_blocks μ hm b hb]
  exact expected_le μ' hm B hB

/-- Two alleles, in the usual notation `m = K+1`: at most `2^N (K+2)^(-N/(K+1))`. -/
theorem expected_le_two (K : ℕ) (B : ι → Finset L) (hB : ∀ i, (B i).card ≤ K+1) :
    expectedMax Bool B μ
      ≤ 2 ^ Fintype.card L * ((K:ℝ≥0∞)+2)⁻¹ ^ ((Fintype.card L : ℝ) / (K+1 : ℕ)) := by
  have h := expected_le (α := Bool) μ (Nat.succ_pos K) B hB
  have h1 : (((Fintype.card Bool - 1) * (K+1) : ℕ) : ℝ≥0∞) + 1 = (K:ℝ≥0∞) + 2 := by
    simp only [Fintype.card_bool]; push_cast; ring
  rw [Nat.succ_eq_add_one, h1] at h
  simpa using h

/-- Growth rate per gene for two alleles: at most `2 (K+2)^(-1/(K+1))`. -/
theorem growth_rate_le [Nonempty L] (K : ℕ) (B : ι → Finset L) (hB : ∀ i, (B i).card ≤ K+1) :
    expectedMax Bool B μ ^ ((Fintype.card L : ℝ)⁻¹) ≤ 2 * ((K:ℝ≥0∞)+2)⁻¹ ^ (((K:ℝ)+1)⁻¹) := by
  have hN : (0:ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  refine (ENNReal.rpow_le_rpow (expected_le_two μ K B hB) (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hN.ne', ENNReal.rpow_one]
  have h2 : (Fintype.card L : ℝ) / ((K+1 : ℕ) : ℝ) * (Fintype.card L : ℝ)⁻¹ = ((K:ℝ)+1)⁻¹ := by
    push_cast; field_simp
  rw [h2]

/-- The coarser bound `a^N / ((a-1)N+1)`, which does not mention how many genes a contribution sees. -/
theorem expected_le_any [Nonempty L] (B : ι → Finset L) :
    expectedMax α B μ ≤ (Fintype.card α : ℝ≥0∞) ^ Fintype.card L
      / ((((Fintype.card α - 1) * Fintype.card L : ℕ) : ℝ≥0∞) + 1) := by
  have hN : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := expected_le (α := α) μ (m := Fintype.card L) Fintype.card_pos B (fun i => card_le_univ _)
  rwa [div_self hN, ENNReal.rpow_one, ← div_eq_mul_inv] at h

end NK

end AppliedTheorems.NKLandscape
