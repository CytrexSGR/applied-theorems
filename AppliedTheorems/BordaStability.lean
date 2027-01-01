import Mathlib

/-!
# Borda count is not the most stable voting rule for very many candidates

## Source
S. Heilman, "Noise Stability of Ranked Choice Voting", arXiv:2209.11183v1, Conjecture 4.3 ("Borda Count is
Stablest"). `n` voters rank `K` candidates uniformly at random. Each ballot is kept with probability `ρ` and
otherwise redrawn. The conjecture: for every `K` and `ρ`, among the rules that give every candidate the same
chance, give each single voter little influence and never elect a Condorcet loser, none returns the same
winner in both elections more often than Borda count does, up to an error that vanishes with the influences.

## The input that is not ours
Z. Lu, "Symmetry Breaking and Phase Transitions in Gaussian Noise Stability", arXiv:2612.31389v1 (a preprint of
December 2026), Theorem 1.1, refutes the related "Plurality is Stablest" conjecture. His rule reserves one
candidate `c`, who wins exactly when the best score of the others is low. Translated to ranked ballots, that
rule can elect a Condorcet loser, so it does not refute Conjecture 4.3 by itself. Lu's Theorem 1.1 and
Lemma 2.1 enter `borda_beaten` as the hypotheses `hgain` and `hlog`; they are not proved here.

## What is proved here
* `repair_not_isLoser`: a Borda winner is never a Condorcet loser. So if a chosen Condorcet loser is replaced
  by the Borda winner, the rule never elects one, on any profile of ballots.
* `exists_repaired`: the threshold of the reserved candidate can be moved so that `c` keeps its winning
  probability after the repair, and the repair costs at most `4 (P(C) + P(D))` in agreement probability. Here
  `C` is the event that `c` is a Condorcet loser, and `D` the event that the best of the others is one. This
  holds provided that `P(D) < P(c wins) < 1 - P(C)`.
* `loserProb_le`, `belowProb_le`, `eventually_cost_le`: with `k + 1` candidates, this cost is at most
  `16 k ^ (-2 + ε)` for large `k`, for every `0 < ε < 1`.
* `borda_beaten`: for `0 < ρ < 1`, Lu's gain is of order `k ^ (-2 / (1 + ρ))` up to smaller factors and beats
  this cost. So for all large `k` the repaired rule agrees with itself more often than Borda count.

## What is not proved here
* Conjecture 4.3 is not stated in Lean, and no single theorem leads to its negation. `borda_beaten` compares
  sequences of numbers. Its hypothesis `hR` follows from `exists_repaired` once `P(C) ≤ loserProb k`,
  `P(D) ≤ belowProb k` and `P(D) < 1/(k+1) < 1 - P(C)` are known for large `k`; these steps are on paper only.

The passage between ballots and normal variables is not formalised either. In words:
* As `n → ∞` the pairwise margins tend to normal variables (central limit theorem). The `k` margins of `c` have
  pairwise correlation `1/3`, so `P(C)` is `loserProb k`. The Borda scores tend to `s i = g i - mean g` with
  independent standard normal `g i`. On `D` the best of the others has a negative score, so all of them have,
  and `P(D) ≤ belowProb k`. On `D` only `c` has a positive score and is the Borda winner, and on `C` the score of
  `c` is negative and it is not.
* With `K = k + 1`, the variables `s j + s c / (√K - 1)` for `j ≠ c` are independent standard normal. Lu's rule
  is applied to them, and it ranks the candidates other than `c` as the Borda scores do.
* The other `k` candidates win equally often by symmetry, so the repaired rule is balanced.
* For finitely many voters the rule is applied to the normalised margins, ties are broken at random before the
  repair, and two neighbouring thresholds are mixed for exact balance. The influences tend to 0 as `n → ∞`.
  The agreement probabilities of these rules tend to those of the limit rules.

The result concerns very many candidates only. Nothing is claimed for small `K`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace AppliedTheorems.BordaStability

section Ballots
variable {n K : ℕ}

/-- The Borda score of candidate `j`: the sum of its positions, a higher position being better. -/
def borda (x : Fin n → Equiv.Perm (Fin K)) (j : Fin K) : ℤ := ∑ v, ((x v j : ℕ) : ℤ)

/-- `j` is a Condorcet loser: against every other candidate, more than half of the voters prefer the other one. -/
def IsLoser (x : Fin n → Equiv.Perm (Fin K)) (j : Fin K) : Prop :=
  ∀ l, l ≠ j → n < 2 * #{v | x v j < x v l}

/-- A Condorcet loser has a Borda score below the average. -/
theorem borda_lt_of_isLoser (hK : 2 ≤ K) {x : Fin n → Equiv.Perm (Fin K)} {j : Fin K} (h : IsLoser x j) :
    2 * borda x j < n * (K - 1) := by
  have count : ∑ l, #{v | x v j < x v l} = ∑ v, (K - 1 - (x v j : ℕ)) := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, ← Fin.card_Ioi (x v j)]
    refine card_bij (fun l _ => x v l) (by simp) (fun a _ b _ hab => (x v).injective hab) fun b hb => ?_
    exact ⟨(x v).symm b, by simpa using hb, by simp⟩
  have erase : ∑ l ∈ univ.erase j, #{v | x v j < x v l} = ∑ l, #{v | x v j < x v l} := by
    rw [← add_sum_erase univ _ (mem_univ j)]; simp
  have ne : (univ.erase j).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
  have lt : ∑ _l ∈ univ.erase j, n < ∑ l ∈ univ.erase j, 2 * #{v | x v j < x v l} :=
    sum_lt_sum_of_nonempty ne fun l hl => h l (ne_of_mem_erase hl)
  rw [← mul_sum, erase, count, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
    smul_eq_mul] at lt
  have cast : ((∑ v, (K - 1 - (x v j : ℕ)) : ℕ) : ℤ) = n * (K - 1) - borda x j := by
    have : ∀ v, ((K - 1 - (x v j : ℕ) : ℕ) : ℤ) = (K - 1 : ℤ) - ((x v j : ℕ) : ℤ) := fun v => by
      have := (x v j).isLt; omega
    push_cast [borda]
    simp_rw [this, sum_sub_distrib]
    simp
    ring
  have lt' : (((K - 1) * n : ℕ) : ℤ) < ((2 * ∑ v, (K - 1 - (x v j : ℕ)) : ℕ) : ℤ) := by exact_mod_cast lt
  rw [Nat.cast_mul, Nat.cast_mul, cast, Nat.cast_sub (by omega)] at lt'
  push_cast at lt'
  linarith

/-- The Borda scores add up to `n K (K - 1) / 2`. -/
theorem sum_borda (x : Fin n → Equiv.Perm (Fin K)) : 2 * ∑ j, borda x j = n * (K * (K - 1)) := by
  have h : ∀ v, 2 * ∑ j, ((x v j : ℕ) : ℤ) = K * (K - 1) := fun v => by
    rw [Equiv.sum_comp (x v) fun i : Fin K => ((i : ℕ) : ℤ), Fin.sum_univ_eq_sum_range fun i => (i : ℤ)]
    have := Finset.sum_range_id_mul_two K
    rcases K with _ | K
    · simp
    · have h2 : ((∑ i ∈ range (K + 1), i) * 2 : ℕ) = (K + 1) * K := by simpa using this
      have h3 : ((∑ i ∈ range (K + 1), (i : ℤ)) * 2) = (K + 1) * K := by
        have := congrArg (Nat.cast (R := ℤ)) h2; push_cast at this; exact this
      push_cast; linarith
  simp_rw [borda]
  rw [sum_comm, mul_sum]
  simp [h]

/-- A candidate with the highest Borda score is never a Condorcet loser. -/
theorem not_isLoser_of_max (hK : 2 ≤ K) {x : Fin n → Equiv.Perm (Fin K)} {w : Fin K}
    (hw : ∀ j, borda x j ≤ borda x w) : ¬ IsLoser x w := by
  intro h
  have h1 := borda_lt_of_isLoser hK h
  have h2 : ∑ j, borda x j ≤ ∑ _j : Fin K, borda x w := sum_le_sum fun j _ => hw j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := sum_borda x
  have hK' : (0 : ℤ) < K := by exact_mod_cast (by omega : 0 < K)
  nlinarith

open Classical in
/-- The repair: a chosen candidate who is a Condorcet loser is replaced by the Borda winner `w`. -/
noncomputable def repair (x : Fin n → Equiv.Perm (Fin K)) (w a : Fin K) : Fin K := if IsLoser x a then w else a

/-- The repaired choice is never a Condorcet loser, on any profile of ballots. -/
theorem repair_not_isLoser (hK : 2 ≤ K) {x : Fin n → Equiv.Perm (Fin K)} {w : Fin K}
    (hw : ∀ j, borda x j ≤ borda x w) (a : Fin K) : ¬ IsLoser x (repair x w a) := by
  unfold repair
  split_ifs with h
  · exact not_isLoser_of_max hK hw
  · exact h
end Ballots

section Repair
variable {Ω κ : Type*} [MeasurableSpace Ω]

/-- Two rules that rarely differ have nearly the same agreement probability. `X` and `Y` are the two
elections; both have law `μ`. -/
theorem agreement_sub_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X Y : Ω' → Ω} (hX : MeasurePreserving X P μ) (hY : MeasurePreserving Y P μ)
    {f g : Ω → κ} (hfg : MeasurableSet {ω | f ω ≠ g ω}) :
    |P.real {ω | f (X ω) = f (Y ω)} - P.real {ω | g (X ω) = g (Y ω)}| ≤ 2 * μ.real {ω | f ω ≠ g ω} := by
  have eX : P.real (X ⁻¹' {ω | f ω ≠ g ω}) = μ.real {ω | f ω ≠ g ω} := hX.measureReal_preimage hfg.nullMeasurableSet
  have eY : P.real (Y ⁻¹' {ω | f ω ≠ g ω}) = μ.real {ω | f ω ≠ g ω} := hY.measureReal_preimage hfg.nullMeasurableSet
  have key : ∀ f' g' : Ω → κ, {ω | f' ω ≠ g' ω} = {ω | f ω ≠ g ω} →
      P.real {ω | f' (X ω) = f' (Y ω)} ≤ P.real {ω | g' (X ω) = g' (Y ω)} + 2 * μ.real {ω | f ω ≠ g ω} := by
    intro f' g' e
    have sub : {ω | f' (X ω) = f' (Y ω)} ⊆ {ω | g' (X ω) = g' (Y ω)} ∪
        (X ⁻¹' {ω | f ω ≠ g ω} ∪ Y ⁻¹' {ω | f ω ≠ g ω}) := by
      rw [← e]
      intro ω h
      by_cases h1 : f' (X ω) = g' (X ω)
      · by_cases h2 : f' (Y ω) = g' (Y ω)
        · left; simp only [Set.mem_ofPred_eq] at h ⊢; rw [← h1, ← h2, h]
        · right; right; exact h2
      · right; left; exact h1
    calc _ ≤ _ := measureReal_mono sub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ P.real {ω | g' (X ω) = g' (Y ω)} + (P.real (X ⁻¹' {ω | f ω ≠ g ω}) + P.real (Y ⁻¹' {ω | f ω ≠ g ω})) := by
        gcongr; exact measureReal_union_le _ _
      _ = _ := by rw [eX, eY]; ring
  have a := key f g rfl
  have b := key g f (by ext; simp [ne_comm])
  rw [abs_le]; constructor <;> linarith

open Classical in
/-- The rule with one reserved candidate `c`: if the best score `M` is at most `q`, elect `c`, otherwise
the holder `W` of the best score. -/
noncomputable def reserved (c : κ) (W : Ω → κ) (M : Ω → ℝ) (q : ℝ) (ω : Ω) : κ := if M ω ≤ q then c else W ω

open Classical in
/-- The repaired rule with threshold `t`. `C` is the event that `c` is a Condorcet loser, `D` the event that
`W` is one, and `B` the Borda winner. -/
noncomputable def repaired (c : κ) (W B : Ω → κ) (M : Ω → ℝ) (C D : Set Ω) (t : ℝ) (ω : Ω) : κ :=
  if M ω ≤ t then (if ω ∈ C then B ω else c) else (if ω ∈ D then B ω else W ω)

/-- The threshold can be moved so that `c` keeps its winning probability, and then the repaired rule
differs from the original one with probability at most `2 (μ C + μ D)`. -/
theorem exists_threshold {μ : Measure Ω} [IsProbabilityMeasure μ] {c : κ} {W B : Ω → κ} {M : Ω → ℝ}
    {C D : Set Ω} (hM : Measurable M) (hMa : ∀ t, μ {ω | M ω = t} = 0) (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hW : ∀ ω, W ω ≠ c) (hBC : ∀ ω ∈ C, B ω ≠ c) (hBD : ∀ ω ∈ D, B ω = c)
    {q : ℝ} (h1 : μ.real D < μ.real {ω | M ω ≤ q}) (h2 : μ.real {ω | M ω ≤ q} < 1 - μ.real C) :
    ∃ t, μ.real {ω | repaired c W B M C D t ω = c} = μ.real {ω | reserved c W M q ω = c} ∧
      μ.real {ω | repaired c W B M C D t ω ≠ reserved c W M q ω} ≤ 2 * (μ.real C + μ.real D) := by
  have hCD : Disjoint C D := Set.disjoint_left.mpr fun ω hc hd => hBC ω hc (hBD ω hd)
  have eA : {ω | reserved c W M q ω = c} = {ω | M ω ≤ q} := by
    ext ω; simp only [reserved, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h, hW]
  have eR : ∀ t, {ω | repaired c W B M C D t ω = c} = ({ω | M ω ≤ t} \ C) ∪ (D \ {ω | M ω ≤ t}) := by
    intro t; ext ω
    have hx : ω ∈ C → ω ∉ D := fun a b => Set.disjoint_left.mp hCD a b
    have := hW ω
    have := hBC ω
    have := hBD ω
    simp only [repaired, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    by_cases h : M ω ≤ t <;> by_cases hc : ω ∈ C <;> by_cases hd : ω ∈ D <;>
      simp only [h, hc, hd, ite_true, ite_false] <;> tauto
  have mS : ∀ t, MeasurableSet {ω | M ω ≤ t} := fun t => hM measurableSet_Iic
  have cont : ∀ S : Set Ω, MeasurableSet S → Continuous fun t => μ.real ({ω | M ω ≤ t} ∩ S) := by
    intro S hS
    have hν : ∀ t, μ.real ({ω | M ω ≤ t} ∩ S) = ((μ.restrict S).map M).real (Set.Iic t) := fun t => by
      rw [map_measureReal_apply hM measurableSet_Iic, measureReal_restrict_apply (hM measurableSet_Iic)]; rfl
    have : NullSingletonClass ((μ.restrict S).map M) := ⟨fun t => by
      rw [Measure.map_apply hM (measurableSet_singleton t)]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hMa t).le) bot_le⟩
    have hint : ∀ t, ((μ.restrict S).map M).real (Set.Iic t) = ∫ _x in Set.Iic t, (1 : ℝ) ∂((μ.restrict S).map M) := by
      intro t; simp
    simp_rw [hν, hint]
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (IntegrableOn.continuousOn_Iic_primitive_Iic (a₀ := t + 1) (integrable_const _).integrableOn).continuousAt
      (Iic_mem_nhds (by linarith))
  have lim : ∀ S : Set Ω, MeasurableSet S → Tendsto (fun t => μ.real ({ω | M ω ≤ t} ∩ S)) atTop (𝓝 (μ.real S)) ∧
      Tendsto (fun t => μ.real ({ω | M ω ≤ t} ∩ S)) atBot (𝓝 0) := by
    intro S hS
    have hν : ∀ t, μ.real ({ω | M ω ≤ t} ∩ S) = ((μ.restrict S).map M).real (Set.Iic t) := fun t => by
      rw [map_measureReal_apply hM measurableSet_Iic, measureReal_restrict_apply (hM measurableSet_Iic)]; rfl
    have tot : ((μ.restrict S).map M).real Set.univ = μ.real S := by
      rw [map_measureReal_apply hM MeasurableSet.univ]; simp
    simp_rw [hν]
    constructor
    · rw [← tot]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop _)
    · have h := tendsto_measure_iInter_atBot (μ := (μ.restrict S).map M) (s := fun t : ℝ => Set.Iic t)
        (fun _ => measurableSet_Iic.nullMeasurableSet) monotone_Iic ⟨0, measure_ne_top _ _⟩
      have e : ⋂ t : ℝ, Set.Iic t = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨x - 1, by linarith⟩
      rw [e, measure_empty] at h
      have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      rw [ENNReal.toReal_zero] at h'
      exact h'
  -- the winning probability of `c` as a function of the threshold
  have FR : ∀ t, μ.real {ω | repaired c W B M C D t ω = c} =
      μ.real ({ω | M ω ≤ t} ∩ Cᶜ) + (μ.real D - μ.real ({ω | M ω ≤ t} ∩ D)) := fun t => by
    have m2 : MeasurableSet (D \ {ω | M ω ≤ t}) := MeasurableSet.diff hD (mS t)
    rw [eR, measureReal_union (Set.disjoint_left.mpr fun ω a b => b.2 a.1) m2, Set.sdiff_eq]
    congr 1
    have := measureReal_inter_add_sdiff (μ := μ) (s := D) (mS t)
    rw [Set.inter_comm] at this
    linarith
  have hc' : MeasurableSet Cᶜ := MeasurableSet.compl hC
  have hCc : μ.real Cᶜ = 1 - μ.real C := probReal_compl_eq_one_sub hC
  have Fcont : Continuous fun t => μ.real {ω | repaired c W B M C D t ω = c} := by
    simp_rw [FR]; exact (cont _ hc').add (continuous_const.sub (cont _ hD))
  have Ftop : Tendsto (fun t => μ.real {ω | repaired c W B M C D t ω = c}) atTop (𝓝 (1 - μ.real C)) := by
    simp_rw [FR, ← hCc]
    have := (lim _ hc').1.add ((tendsto_const_nhds (x := μ.real D)).sub (lim _ hD).1)
    rwa [sub_self, add_zero] at this
  have Fbot : Tendsto (fun t => μ.real {ω | repaired c W B M C D t ω = c}) atBot (𝓝 (μ.real D)) := by
    simp_rw [FR]
    have := (lim _ hc').2.add ((tendsto_const_nhds (x := μ.real D)).sub (lim _ hD).2)
    rwa [sub_zero, zero_add] at this
  obtain ⟨t₁, ht₁⟩ := (Fbot.eventually (gt_mem_nhds h1)).exists
  obtain ⟨t₂, ht₂⟩ := (Ftop.eventually (lt_mem_nhds h2)).exists
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge Fcont ⟨t₁, ht₁.le⟩ ⟨t₂, ht₂.le⟩
  have ht' : μ.real {ω | repaired c W B M C D t ω = c} = μ.real {ω | M ω ≤ q} := ht
  refine ⟨t, by rw [eA]; exact ht', ?_⟩
  -- the rules differ only on `C`, on `D` and between the two thresholds
  have sub : {ω | repaired c W B M C D t ω ≠ reserved c W M q ω} ⊆
      (C ∪ D) ∪ (({ω | M ω ≤ t} \ {ω | M ω ≤ q}) ∪ ({ω | M ω ≤ q} \ {ω | M ω ≤ t})) := by
    intro ω h
    simp only [repaired, reserved, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff] at h ⊢
    by_cases a : M ω ≤ t <;> by_cases b : M ω ≤ q <;> by_cases hc : ω ∈ C <;> by_cases hd : ω ∈ D <;>
      simp [a, b, hc, hd] at h ⊢
  have between : μ.real (({ω | M ω ≤ t} \ {ω | M ω ≤ q}) ∪ ({ω | M ω ≤ q} \ {ω | M ω ≤ t})) ≤ μ.real C + μ.real D := by
    have e1 := FR t
    have e2 := measureReal_inter_add_sdiff (μ := μ) (s := {ω | M ω ≤ t}) hC
    rw [Set.sdiff_eq] at e2
    have b1 : μ.real ({ω | M ω ≤ t} ∩ C) ≤ μ.real C := measureReal_mono Set.inter_subset_right
    have b2 : μ.real ({ω | M ω ≤ t} ∩ D) ≤ μ.real D := measureReal_mono Set.inter_subset_right
    have b3 : 0 ≤ μ.real ({ω | M ω ≤ t} ∩ C) := measureReal_nonneg
    have b4 : 0 ≤ μ.real ({ω | M ω ≤ t} ∩ D) := measureReal_nonneg
    rcases le_total t q with h | h
    · have s1 : {ω | M ω ≤ t} ⊆ {ω | M ω ≤ q} := fun ω hω => le_trans hω h
      rw [Set.sdiff_eq_empty.mpr s1, Set.empty_union, measureReal_sdiff s1 (mS t)]
      linarith
    · have s1 : {ω | M ω ≤ q} ⊆ {ω | M ω ≤ t} := fun ω hω => le_trans hω h
      rw [Set.sdiff_eq_empty.mpr s1, Set.union_empty, measureReal_sdiff s1 (mS q)]
      linarith
  have u1 := (measureReal_mono sub (μ := μ)).trans (measureReal_union_le _ _)
  have u2 := measureReal_union_le (μ := μ) C D
  linarith
/-- The repaired rule keeps the winning probability of `c` and loses at most `4 (μ C + μ D)` in agreement. -/
theorem exists_repaired {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω' → Ω} (hX : MeasurePreserving X P μ)
    (hY : MeasurePreserving Y P μ) {c : κ} {W B : Ω → κ} {M : Ω → ℝ} {C D : Set Ω} (hWm : Measurable W)
    (hBm : Measurable B) (hM : Measurable M) (hMa : ∀ t, μ {ω | M ω = t} = 0) (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hW : ∀ ω, W ω ≠ c) (hBC : ∀ ω ∈ C, B ω ≠ c) (hBD : ∀ ω ∈ D, B ω = c)
    {q : ℝ} (h1 : μ.real D < μ.real {ω | M ω ≤ q}) (h2 : μ.real {ω | M ω ≤ q} < 1 - μ.real C) :
    ∃ t, μ.real {ω | repaired c W B M C D t ω = c} = μ.real {ω | reserved c W M q ω = c} ∧
      |P.real {ω | repaired c W B M C D t (X ω) = repaired c W B M C D t (Y ω)} -
        P.real {ω | reserved c W M q (X ω) = reserved c W M q (Y ω)}| ≤ 4 * (μ.real C + μ.real D) := by
  obtain ⟨t, a, b⟩ := exists_threshold hM hMa hC hD hW hBC hBD h1 h2
  have mR : Measurable (repaired c W B M C D t) := by
    unfold repaired
    exact Measurable.ite (hM measurableSet_Iic) (Measurable.ite hC hBm measurable_const) (Measurable.ite hD hBm hWm)
  have mA : Measurable (reserved c W M q) := by
    unfold reserved
    exact Measurable.ite (hM measurableSet_Iic) measurable_const hWm
  have m : MeasurableSet {ω | repaired c W B M C D t ω ≠ reserved c W M q ω} :=
    (measurableSet_eq_fun mR mA).compl
  exact ⟨t, a, (agreement_sub_le hX hY m).trans (by linarith)⟩
end Repair

section Gauss
/-- The standard normal law. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

theorem gauss_tail_le {a : ℝ} (ha : 0 ≤ a) : γ.real (Set.Ici a) ≤ Real.exp (-a ^ 2 / 2) := by
  have h : HasSubgaussianMGF id 1 γ := ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
    fun t => by rw [mgf_id_gaussianReal]; simp⟩
  have := h.measure_ge_le ha
  simpa [Set.Ici] using this

theorem le_gauss_tail {a : ℝ} (ha : 0 ≤ a) :
    (√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) ≤ γ.real (Set.Ioi a) := by
  have h1 : γ.real (Set.Ioc a (a + 1)) ≤ γ.real (Set.Ioi a) := measureReal_mono Set.Ioc_subset_Ioi_self
  refine le_trans ?_ h1
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have h2 : ∫ _x in Set.Ioc a (a + 1), (√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) := by simp
  rw [← h2]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fun x hx => ?_
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  gcongr
  · linarith [hx.1]
  · exact hx.2

/-- `Φ(a) ^ k ≤ exp (- k (1 - Φ(a)))` with the lower tail bound put in. -/
theorem cdf_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    γ.real (Set.Iic a) ^ k ≤ Real.exp (-(k * ((√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2)))) := by
  have h : γ.real (Set.Iic a) = 1 - γ.real (Set.Ioi a) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
  have h1 : γ.real (Set.Iic a) ≤ Real.exp (-((√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2))) := by
    rw [h]; linarith [le_gauss_tail ha, Real.add_one_le_exp (-((√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2)))]
  calc _ ≤ _ := pow_le_pow_left₀ measureReal_nonneg h1 k
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- The probability that the reserved candidate is a Condorcet loser in the limit of many voters: its `k` duels
have margins `(x j - w / √2)` up to a common factor, with `w` and all `x j` independent standard normal. -/
noncomputable def loserProb (k : ℕ) : ℝ :=
  (γ.prod (Measure.pi fun _ : Fin k => γ)).real {p | ∀ j, p.2 j ≤ p.1 / √2}

theorem loserProb_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    loserProb k ≤ Real.exp (-a ^ 2) + γ.real (Set.Iic a) ^ k := by
  have sub : {p : ℝ × (Fin k → ℝ) | ∀ j, p.2 j ≤ p.1 / √2} ⊆
      (Set.Ici (√2 * a) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.univ.pi fun _ => Set.Iic a) := by
    intro p hp
    by_cases h : √2 * a ≤ p.1
    · left; exact ⟨h, trivial⟩
    · right
      refine ⟨trivial, fun j _ => (hp j).trans ?_⟩
      rw [div_le_iff₀ (by positivity)]; linarith
  have h1 := (measureReal_mono sub (μ := γ.prod (Measure.pi fun _ : Fin k => γ))).trans (measureReal_union_le _ _)
  rw [measureReal_prod_prod, measureReal_prod_prod] at h1
  have h2 : (Measure.pi fun _ : Fin k => γ).real (Set.univ.pi fun _ => Set.Iic a) = γ.real (Set.Iic a) ^ k := by
    rw [measureReal_def, Measure.pi_pi]; simp [measureReal_def, ENNReal.toReal_pow]
  have h3 := gauss_tail_le (a := √2 * a) (by positivity)
  have h4 : -(√2 * a) ^ 2 / 2 = -a ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h4] at h3
  rw [h2] at h1
  simp only [probReal_univ, mul_one, one_mul] at h1
  unfold loserProb
  linarith

/-- The probability that all candidates except the last have a score below the average. -/
noncomputable def belowProb (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (k + 1) => γ).real {g | ∀ i : Fin k, g i.castSucc < (∑ j, g j) / (k + 1)}

theorem belowProb_le (k : ℕ) : belowProb k ≤ γ.real (Set.Iic 1) ^ k + Real.exp (-((k : ℝ) + 1) / 2) := by
  have sub : {g : Fin (k + 1) → ℝ | ∀ i : Fin k, g i.castSucc < (∑ j, g j) / (k + 1)} ⊆
      (Set.univ.pi fun i : Fin (k + 1) => if i = Fin.last k then Set.univ else Set.Iic 1) ∪
        {g | (k + 1 : ℝ) ≤ ∑ j, g j} := by
    intro g hg
    by_cases h : (k + 1 : ℝ) ≤ ∑ j, g j
    · right; exact h
    · left
      intro i _
      by_cases hi : i = Fin.last k
      · simp [hi]
      · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        have := hg i'
        have h5 : (∑ j, g j) / (k + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        simpa [Fin.castSucc_ne_last] using this.le.trans h5
  have h1 := (measureReal_mono sub (μ := Measure.pi fun _ : Fin (k + 1) => γ)).trans (measureReal_union_le _ _)
  have h2 : (Measure.pi fun _ : Fin (k + 1) => γ).real
      (Set.univ.pi fun i : Fin (k + 1) => if i = Fin.last k then Set.univ else Set.Iic 1) =
      γ.real (Set.Iic 1) ^ k := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_castSucc]
    simp [measureReal_def, ENNReal.toReal_pow, Fin.castSucc_ne_last]
  have h3 : (Measure.pi fun _ : Fin (k + 1) => γ).real {g | (k + 1 : ℝ) ≤ ∑ j, g j} ≤
      Real.exp (-((k : ℝ) + 1) / 2) := by
    have ind : iIndepFun (fun (i : Fin (k + 1)) (g : Fin (k + 1) → ℝ) => g i) (Measure.pi fun _ => γ) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    have sg : ∀ i ∈ (univ : Finset (Fin (k + 1))),
        HasSubgaussianMGF (fun g : Fin (k + 1) → ℝ => g i) 1 (Measure.pi fun _ => γ) := by
      intro i _
      have mp := measurePreserving_eval (fun _ : Fin (k + 1) => γ) i
      refine HasSubgaussianMGF.of_map (X := id) mp.measurable.aemeasurable ?_
      have e : Measure.map (fun g : Fin (k + 1) → ℝ => g i) (Measure.pi fun _ => γ) = γ := mp.map_eq
      rw [e]
      exact ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
        fun t => by rw [mgf_id_gaussianReal]; simp⟩
    have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind sg (ε := k + 1) (by positivity)
    refine this.trans (le_of_eq ?_)
    congr 1
    simp
    field_simp
    ring
  rw [h2] at h1
  unfold belowProb
  linarith
end Gauss

/-- Exponentials beat any power: the lower tail bound makes `Φ(a) ^ k` smaller than `k⁻²` for
`a = √((2 - ε) log k)`. -/
theorem eventually_cdf_small {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(k * (c * Real.exp (-(√((2 - ε) * Real.log k) + 1) ^ 2 / 2)))) ≤
      (k : ℝ) ^ (-(2 : ℝ)) := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun L : ℝ => Real.exp (ε / 4 * L) / L) atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop (show 0 < ε / 4 by positivity))
    have := h.const_mul_atTop (show 0 < ε / 4 by positivity)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp; field_simp
  have h2 := hlog.eventually (h1.eventually_ge_atTop (2 * Real.exp (1 / 2) / c))
  filter_upwards [h2, hlog.eventually_ge_atTop (32 / ε ^ 2), eventually_ge_atTop 1] with k h2 h3 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L := Real.log k with hL
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) h3
  have sq : √((2 - ε) * L) ≤ ε / 4 * L := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith [mul_pos hε L0]
  have s2 : √((2 - ε) * L) ^ 2 = (2 - ε) * L := Real.sq_sqrt (by nlinarith)
  rw [Real.rpow_def_of_pos hk0, ← hL]
  apply Real.exp_le_exp.mpr
  have h4 : Real.exp (ε / 4 * L - 1 / 2) ≤ k * Real.exp (-(√((2 - ε) * L) + 1) ^ 2 / 2) := by
    conv_rhs => rw [← Real.exp_log hk0, ← hL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [div_le_div_iff₀ hc L0] at h2
  have h5 : Real.exp (ε / 4 * L) = Real.exp (1 / 2) * Real.exp (ε / 4 * L - 1 / 2) := by rw [← Real.exp_add]; ring_nf
  rw [h5] at h2
  have h6 : 2 * L ≤ c * Real.exp (ε / 4 * L - 1 / 2) := by
    have := Real.exp_pos (1 / 2)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]

/-- A gain of relative size `δ / k` beats every cost of size `k ^ (-2 + ε)`, because `s k = k ^ (-δ + o(1))` and `δ < 1`. -/
theorem gain_beats_cost {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {s A R : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hgain : Tendsto (fun k : ℕ => k * (A k - s (k + 1)) / s k) atTop (𝓝 δ))
    (hlog : Tendsto (fun k : ℕ => Real.log (s k) / Real.log k) atTop (𝓝 (-δ)))
    (hcost : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ k : ℕ in atTop, |R k - A k| ≤ 16 * (k : ℝ) ^ (-(2 - ε))) :
    ∀ᶠ k : ℕ in atTop, s (k + 1) < R k := by
  set η := (1 - δ) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hlogk : Tendsto (fun k : ℕ => Real.log k) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pw : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 * η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgain.eventually (lt_mem_nhds (show δ / 2 < δ by linarith)),
    hlog.eventually (lt_mem_nhds (show -δ - η < -δ by linarith)), hcost η hη0 (by rw [hη]; linarith),
    pw.eventually_gt_atTop (32 / δ), hlogk.eventually_gt_atTop 0, eventually_ge_atTop 1] with k g l c p L hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have sl : (k : ℝ) ^ (-δ - η) < s k := by
    rw [lt_div_iff₀ L] at l
    rw [Real.rpow_def_of_pos hk0, ← Real.lt_log_iff_exp_lt (hs k)]
    linarith
  rw [lt_div_iff₀ (hs k)] at g
  have g' : δ / 2 * (k : ℝ) ^ (-δ - η) < k * (A k - s (k + 1)) :=
    (mul_lt_mul_of_pos_left sl (by positivity)).trans g
  have e : (k : ℝ) ^ (-δ - η) = k * ((k : ℝ) ^ (2 * η) * (k : ℝ) ^ (-(2 - η))) := by
    nth_rewrite 2 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]; congr 1; rw [hη]; ring
  rw [e] at g'
  have g'' : δ / 2 * ((k : ℝ) ^ (2 * η) * (k : ℝ) ^ (-(2 - η))) < A k - s (k + 1) := by
    refine lt_of_mul_lt_mul_left (a := (k : ℝ)) ?_ hk0.le; linarith
  have q : 0 < (k : ℝ) ^ (-(2 - η)) := Real.rpow_pos_of_pos hk0 _
  rw [div_lt_iff₀ h0] at p
  have := (abs_le.mp c).1
  nlinarith [mul_lt_mul_of_pos_right p q]

theorem eventually_cost_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∀ᶠ k : ℕ in atTop, loserProb k + belowProb k ≤ 4 * (k : ℝ) ^ (-(2 - ε)) := by
  have c0 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have geo : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ᶠ k : ℕ in atTop, r ^ k ≤ (k : ℝ) ^ (-(2 : ℝ)) := by
    intro r r0 r1
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 2 r0 r1
    filter_upwards [h.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with k hk h1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
    rw [Real.rpow_neg hk0.le, Real.rpow_two, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have phi1 : γ.real (Set.Iic 1) < 1 := by
    have h := le_gauss_tail (a := 1) zero_le_one
    have e : γ.real (Set.Iic 1) = 1 - γ.real (Set.Ioi 1) := by
      rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
    have : 0 < (√(2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) + 1) ^ 2 / 2) := by positivity
    linarith
  filter_upwards [eventually_cdf_small c0 h0 h1, geo _ measureReal_nonneg phi1,
    geo (Real.exp (-1 / 2)) (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num),
    eventually_ge_atTop 1] with k a b c hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have L0 : 0 ≤ Real.log k := Real.log_nonneg hk1
  have mono : (k : ℝ) ^ (-(2 : ℝ)) ≤ (k : ℝ) ^ (-(2 - ε)) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have l := loserProb_le (Real.sqrt_nonneg ((2 - ε) * Real.log k)) k
  have l' := cdf_pow_le (Real.sqrt_nonneg ((2 - ε) * Real.log k)) k
  have e : Real.exp (-√((2 - ε) * Real.log k) ^ 2) = (k : ℝ) ^ (-(2 - ε)) := by
    rw [Real.sq_sqrt (by nlinarith), Real.rpow_def_of_pos hk0]; congr 1; ring
  rw [e] at l
  have d : Real.exp (-((k : ℝ) + 1) / 2) ≤ Real.exp (-1 / 2) ^ k := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; linarith
  have := belowProb_le k
  linarith

/-- **The final comparison.** `s k` is the limit
agreement probability of Borda count with `k` candidates, `A k` that of Lu's rule with `k + 1` candidates and
`R k` that of its repaired version. `hgain` and `hlog` are Lu's Theorem 1.1 and Lemma 2.1 (not proved here);
`hR` is assumed; `exists_repaired` gives it once `C` and `D` are identified with the events behind `loserProb`
and `belowProb` (on paper). -/
theorem borda_beaten {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {s A R : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hgain : Tendsto (fun k : ℕ => k * (A k - s (k + 1)) / s k) atTop (𝓝 ((1 - ρ) / (1 + ρ))))
    (hlog : Tendsto (fun k : ℕ => Real.log (s k) / Real.log k) atTop (𝓝 (-((1 - ρ) / (1 + ρ)))))
    (hR : ∀ᶠ k : ℕ in atTop, |R k - A k| ≤ 4 * (loserProb k + belowProb k)) :
    ∀ᶠ k : ℕ in atTop, s (k + 1) < R k := by
  refine gain_beats_cost (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    hs hgain hlog fun ε e0 e1 => ?_
  filter_upwards [hR, eventually_cost_le e0 e1] with k a b
  linarith

end AppliedTheorems.BordaStability
