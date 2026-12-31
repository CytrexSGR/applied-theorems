import Mathlib

/-!
# Nested supplier networks serve the least demand under random supplier failure

There are `n` buyers and `m` suppliers. Buyer `i` can use the suppliers in `N i`. The *nested*
network with the same numbers of options lets buyer `i` use the first `(N i).card` suppliers.

## What is proved

Definitions: `IsMatching`, `matchingNumber` (maximum matching with a given set of surviving
suppliers), `Feasible`, `served` (maximum flow with demands `q`, per-link caps `u` in `[0, ∞]`
and supplier capacities `c`), and `nested`.

* `sum_matchingNumber_le` : for every `k`, the sum over all `k`-element supplier sets of the
  maximum matching size is at least the same sum for the nested network.
* `card_le_matchingNumber_le` : the same for the number of `k`-element supplier sets whose maximum
  matching has size at least `t`, for every `t`.
* `exchangeable_matchingNumber_le` : surviving sets drawn with a weight depending only on their
  size (every exchangeable failure law), every nondecreasing payoff of the matching size.
* `independent_matchingNumber_le` : suppliers surviving independently with probabilities
  `p j`, nondecreasing in `j` (in particular all equal), every nondecreasing payoff.
* `weighted_matchingNumber_le` : the common source of the four statements above.
* `integral_served_le` : general capacities. For a finite measure on capacity vectors that is
  concentrated on nonnegative vectors and satisfies `RarelyStronger` (for `a < b`, every event
  on which `a` is stronger than `b` is at most as likely as the same event with the two capacities
  exchanged), and every `φ` that is nondecreasing and
  concave on `[0, ∞)`, the integral of `φ (served …)` is smallest for the nested network.
  `integrable_payoff_served` shows that these integrals are genuine, `integral_served_shift_le`
  is the single step (replace a later supplier by an earlier one).
* `rarelyStronger_of_swap_invariant` : every exchangeable law satisfies that hypothesis.
* `served_nested_le_of_monotone` : deterministic capacities `c 0 ≤ c 1 ≤ …`.
* `measure_le_served_le` : if moreover all capacities are `0` or `1` and demands and link caps are
  integers (link caps may be infinite), the order is first-order stochastic dominance.
* `served_isGreatest` (the supremum in `served` is attained), `matchingNumber_eq_served`
  (unit demands, caps and capacities give the matching number).

## What is not proved here

* That `RarelyStronger` holds for independent capacities increasing in likelihood-ratio order.
  (For independent `0/1` survival the finite statement `independent_matchingNumber_le` is proved.)
* That first-order dominance fails for capacities `≥ 2`, and that the order can reverse without
  the hypothesis on the law.
* No claim of priority is made.

## Proof idea

`served` equals a minimum cut (`served_eq_minCut`; a maximiser that is slack wherever some
maximiser is slack gives the cut). Replace supplier `b` by `a < b` in every option set containing
`b` but not `a`. Finitely many such shifts give the nested network. For one shift, fix a capacity
vector `c` with `c b ≤ c a`, let `P, Q` be the values at `c` and at `c` with coordinates `a, b`
exchanged, and `P', Q'` the values after the shift. Then `Q' ≤ min P Q` (`shift_le`) and
`P' + Q' ≤ P + Q` (`shift_add_le`, an uncrossing of the two optimal cuts). Concavity and
monotonicity of `φ` turn
this into `φ P' + φ Q' ≤ φ P + φ Q`, and the hypothesis on the law integrates it.

## Sources

The shifting technique is due to Erdős–Ko–Rado and Frankl (P. Frankl, "The shifting technique in
extremal set theory", 1987); that shifting does not increase the matching number is Frankl's
lemma. The max-flow min-cut theorem is due to Ford and Fulkerson; Hall's theorem (from Mathlib)
links matchings and cuts.
-/

namespace AppliedTheorems.NestedSuppliers

open Finset MeasureTheory
open scoped ENNReal

variable {n m : ℕ}

/-! ## Definitions -/

/-- The nested network with degrees `d`: buyer `i` may use the suppliers `j` with `j < d i`. -/
def nested (d : Fin n → ℕ) : Fin n → Finset (Fin m) :=
  fun i => univ.filter fun j => (j : ℕ) < d i

/-- `M` is a matching of buyers to surviving suppliers (those in `A`): every pair is a link of the
network, no buyer occurs twice and no supplier occurs twice. -/
def IsMatching (N : Fin n → Finset (Fin m)) (A : Finset (Fin m))
    (M : Finset (Fin n × Fin m)) : Prop :=
  (∀ e ∈ M, e.2 ∈ N e.1 ∧ e.2 ∈ A) ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
    Set.InjOn Prod.snd (M : Set (Fin n × Fin m))

open Classical in
/-- The size of a maximum matching when exactly the suppliers in `A` survive. -/
noncomputable def matchingNumber (N : Fin n → Finset (Fin m)) (A : Finset (Fin m)) : ℕ :=
  (univ.filter (IsMatching N A)).sup Finset.card

/-- A feasible allocation: `x i j` units go from supplier `j` to buyer `i`, only along links,
at most `u i` per link, at most `q i` to buyer `i` and at most `c j` from supplier `j`. -/
def Feasible (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞) (c : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, j ∉ N i → x i j = 0) ∧ (∀ i j, ENNReal.ofReal (x i j) ≤ u i) ∧
    (∀ i, ∑ j, x i j ≤ q i) ∧ (∀ j, ∑ i, x i j ≤ c j)

/-- The served demand: the largest total of a feasible allocation. -/
noncomputable def served (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞)
    (c : Fin m → ℝ) : ℝ :=
  sSup ((fun x : Fin n → Fin m → ℝ => ∑ i, ∑ j, x i j) '' {x | Feasible N q u c x})

/-- The nested network has the same degrees as `N`. -/
theorem card_nested (N : Fin n → Finset (Fin m)) (i : Fin n) :
    (nested (fun i => (N i).card) i : Finset (Fin m)).card = (N i).card := by
  have h : (N i).card ≤ m := by simpa using card_le_univ (N i)
  simp only [nested]
  rw [Fin.card_filter_val_lt]
  exact min_eq_right h

/-! ## Cuts -/

/-- Value of the cut that keeps the buyers in `S` on the supplier side. -/
def cut (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c : Fin m → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ univ \ S, q i + ∑ j, min (c j) (∑ i ∈ S.filter (fun i => j ∈ N i), v i)

/-- The minimum cut. -/
def minCut (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c : Fin m → ℝ) : ℝ :=
  univ.inf' univ_nonempty (cut N q v c)

/-- The effective link cap: a link never carries more than the demand of its buyer. -/
noncomputable def linkCap (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞) (i : Fin n) : ℝ :=
  (min (u i) (ENNReal.ofReal (q i))).toReal

/-- Feasibility with real link caps. -/
structure Flow (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  supp : ∀ i j, j ∉ N i → x i j = 0
  link : ∀ i j, x i j ≤ v i
  row : ∀ i, ∑ j, x i j ≤ q i
  col : ∀ j, ∑ i, x i j ≤ c j

lemma feasible_iff_flow {N : Fin n → Finset (Fin m)} {q : Fin n → ℝ} {u : Fin n → ℝ≥0∞}
    {c : Fin m → ℝ} {x : Fin n → Fin m → ℝ} :
    Feasible N q u c x ↔ Flow N q (linkCap q u) c x := by
  constructor
  · rintro ⟨h0, hs, hu, hr, hc⟩
    refine ⟨h0, hs, fun i j => ?_, hr, hc⟩
    have hq : x i j ≤ q i :=
      (single_le_sum (fun j _ => h0 i j) (mem_univ j)).trans (hr i)
    have h := le_min (hu i j) (ENNReal.ofReal_le_ofReal hq)
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) h
    rwa [ENNReal.toReal_ofReal (h0 i j)] at this
  · intro h
    refine ⟨h.nonneg, h.supp, fun i j => ?_, h.row, h.col⟩
    exact (ENNReal.ofReal_le_ofReal (h.link i j)).trans
      (ENNReal.ofReal_toReal_le.trans (min_le_left _ _))

lemma flow_le_cut {N : Fin n → Finset (Fin m)} {q v : Fin n → ℝ} {c : Fin m → ℝ}
    {x : Fin n → Fin m → ℝ} (h : Flow N q v c x) (S : Finset (Fin n)) :
    ∑ i, ∑ j, x i j ≤ cut N q v c S := by
  rw [← sum_sdiff (subset_univ S)]
  refine add_le_add (sum_le_sum fun i _ => h.row i) ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => le_min ?_ ?_
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => h.nonneg i j).trans
      (h.col j)
  · rw [← sum_filter_of_ne (p := fun i => j ∈ N i)
      (fun i _ hi => by_contra fun hj => hi (h.supp i j hj))]
    exact sum_le_sum fun i _ => h.link i j

/-- A change of `e` units on the single link `(i, j)`. -/
def bump (i : Fin n) (j : Fin m) (e : ℝ) : Fin n → Fin m → ℝ :=
  fun a b => if a = i ∧ b = j then e else 0

lemma bump_row (i : Fin n) (j : Fin m) (e : ℝ) (a : Fin n) :
    ∑ b, bump i j e a b = if a = i then e else 0 := by
  by_cases h : a = i <;> simp [bump, h]

lemma bump_col (i : Fin n) (j : Fin m) (e : ℝ) (b : Fin m) :
    ∑ a, bump i j e a b = if b = j then e else 0 := by
  by_cases h : b = j <;> simp [bump, h]

/-- Max-flow min-cut: some feasible allocation has the value of some cut. -/
lemma exists_flow_ge_cut (N : Fin n → Finset (Fin m)) {q v : Fin n → ℝ} {c : Fin m → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hv : ∀ i, 0 ≤ v i) (hc : ∀ j, 0 ≤ c j) :
    ∃ x S, Flow N q v c x ∧ cut N q v c S ≤ ∑ i, ∑ j, x i j := by
  classical
  set val : (Fin n → Fin m → ℝ) → ℝ := fun x => ∑ i, ∑ j, x i j with hval
  have hcont : Continuous val := by
    simp only [hval]; fun_prop
  have hclosed : IsClosed {x | Flow N q v c x} := by
    have : {x | Flow N q v c x} = (⋂ i, ⋂ j, {x | 0 ≤ x i j}) ∩
        (⋂ i, ⋂ j, {x | j ∉ N i → x i j = 0}) ∩ (⋂ i, ⋂ j, {x | x i j ≤ v i}) ∩
        (⋂ i, {x | ∑ j, x i j ≤ q i}) ∩ (⋂ j, {x | ∑ i, x i j ≤ c j}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨⟨⟨h.nonneg, h.supp⟩, h.link⟩, h.row⟩, h.col⟩,
        fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    rw [this]
    refine ((((?_ : IsClosed _).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (by fun_prop)
    · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      by_cases h : j ∈ N i
      · simp [h]
      · simp only [h, not_false_eq_true, forall_const]
        exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hcompact : IsCompact {x | Flow N q v c x} := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun i : Fin n => isCompact_univ_pi fun _ : Fin m =>
        isCompact_Icc (a := (0 : ℝ)) (b := v i)) hclosed fun x hx => ?_
    simp only [Set.mem_univ_pi, Set.mem_Icc]
    exact fun i j => ⟨hx.nonneg i j, hx.link i j⟩
  have hzero : Flow N q v c 0 :=
    ⟨by simp, by simp, fun i _ => hv i, by simpa using hq, by simpa using hc⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzero⟩ hcont.continuousOn
  replace hmax : ∀ x, Flow N q v c x → val x ≤ val x₀ := fun x hx => hmax hx
  -- a maximiser whose row `i` is slack whenever some maximiser has row `i` slack
  have hwit : ∀ i, ∃ y, Flow N q v c y ∧ val y = val x₀ ∧
      ((∃ z, Flow N q v c z ∧ val z = val x₀ ∧ ∑ j, z i j < q i) → ∑ j, y i j < q i) := by
    intro i
    by_cases h : ∃ z, Flow N q v c z ∧ val z = val x₀ ∧ ∑ j, z i j < q i
    · obtain ⟨z, h1, h2, h3⟩ := h
      exact ⟨z, h1, h2, fun _ => h3⟩
    · exact ⟨x₀, hx₀, rfl, fun h' => absurd h' h⟩
  choose y hyF hyv hys using hwit
  set z : Fin (n + 1) → Fin n → Fin m → ℝ := Fin.cons x₀ y with hz
  have hzF : ∀ k, Flow N q v c (z k) := fun k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [hz] using hx₀
    · simpa [hz] using hyF i
  have hzv : ∀ k, val (z k) = val x₀ := fun k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hz]
    · simpa [hz] using hyv i
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have havg : ∀ (f : Fin (n + 1) → ℝ) (b : ℝ), (∀ k, f k ≤ b) → (∑ k, f k) / (n + 1) ≤ b := by
    intro f b h
    rw [div_le_iff₀ hN]
    simpa [mul_comm] using sum_le_sum (s := univ) fun k _ => h k
  set x : Fin n → Fin m → ℝ := fun i j => (∑ k, z k i j) / (n + 1) with hx
  have hrow : ∀ i, ∑ j, x i j = (∑ k, ∑ j, z k i j) / (n + 1) := by
    intro i
    simp only [hx, ← sum_div]
    rw [sum_comm]
  have hxF : Flow N q v c x := by
    refine ⟨fun i j => div_nonneg (sum_nonneg fun k _ => (hzF k).nonneg i j) hN.le,
      fun i j h => ?_, fun i j => havg _ _ fun k => (hzF k).link i j, fun i => ?_, fun j => ?_⟩
    · simp [hx, fun k => (hzF k).supp i j h]
    · rw [hrow]; exact havg _ _ fun k => (hzF k).row i
    · have : ∑ i, x i j = (∑ k, ∑ i, z k i j) / (n + 1) := by
        simp only [hx, ← sum_div]
        rw [sum_comm]
      rw [this]; exact havg _ _ fun k => (hzF k).col j
  have hxv : val x = val x₀ := by
    have : val x = (∑ k, val (z k)) / (n + 1) := by
      simp only [hval, hrow, ← sum_div]
      rw [sum_comm]
    rw [this]
    simp only [hzv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp
  have hgen : ∀ i, (∃ w, Flow N q v c w ∧ val w = val x₀ ∧ ∑ j, w i j < q i) →
      ∑ j, x i j < q i := by
    intro i h
    rw [hrow, div_lt_iff₀ hN]
    have : ∑ k, ∑ j, z k i j < ∑ _k : Fin (n + 1), q i := by
      refine sum_lt_sum (fun k _ => (hzF k).row i) ⟨i.succ, mem_univ _, ?_⟩
      simpa [hz] using hys i h
    simpa [mul_comm] using this
  set S : Finset (Fin n) := univ.filter fun i => ∑ j, x i j < q i with hS
  have hmemS : ∀ i, i ∈ S ↔ ∑ j, x i j < q i := fun i => by simp [hS]
  -- the residual closure of the unsaturated buyers
  have hclos : ∀ i ∈ S, ∀ j ∈ N i, x i j < v i →
      ∑ a, x a j = c j ∧ ∀ i', 0 < x i' j → i' ∈ S := by
    intro i hi j hj hlt
    rw [hmemS] at hi
    constructor
    · refine le_antisymm (hxF.col j) (not_lt.1 fun hcol => ?_)
      set e := min (v i - x i j) (min (q i - ∑ b, x i b) (c j - ∑ a, x a j)) with he
      have he0 : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have he1 : e ≤ v i - x i j := min_le_left _ _
      have he2 : e ≤ q i - ∑ b, x i b := (min_le_right _ _).trans (min_le_left _ _)
      have he3 : e ≤ c j - ∑ a, x a j := (min_le_right _ _).trans (min_le_right _ _)
      have hF : Flow N q v c (fun a b => x a b + bump i j e a b) := by
        refine ⟨fun a b => ?_, fun a b hab => ?_, fun a b => ?_, fun a => ?_, fun b => ?_⟩
        · have := hxF.nonneg a b
          simp only [bump]; split_ifs <;> linarith
        · have : ¬(a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hab hj
          simp [bump, this, hxF.supp a b hab]
        · simp only [bump]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; linarith
          · simpa using hxF.link a b
        · rw [sum_add_distrib, bump_row]; split_ifs with h
          · subst h; linarith
          · simpa using hxF.row a
        · rw [sum_add_distrib, bump_col]; split_ifs with h
          · subst h; linarith
          · simpa using hxF.col b
      have h1 := hmax _ hF
      have h2 : val (fun a b => x a b + bump i j e a b) = val x + e := by
        simp [hval, sum_add_distrib, bump_row]
      linarith
    · intro i' hi'
      rw [hmemS]
      by_cases hne : i' = i
      · subst hne; exact hi
      set e := min (v i - x i j) (min (q i - ∑ b, x i b) (x i' j)) with he
      have he0 : 0 < e := lt_min (by linarith) (lt_min (by linarith) hi')
      have he1 : e ≤ v i - x i j := min_le_left _ _
      have he2 : e ≤ q i - ∑ b, x i b := (min_le_right _ _).trans (min_le_left _ _)
      have he3 : e ≤ x i' j := (min_le_right _ _).trans (min_le_right _ _)
      set w := fun a b => x a b + bump i j e a b - bump i' j e a b with hw
      have hwrow : ∀ a, ∑ b, w a b =
          ∑ b, x a b + (if a = i then e else 0) - (if a = i' then e else 0) := by
        intro a
        simp only [hw, sum_sub_distrib, sum_add_distrib, bump_row]
      have hwcol : ∀ b, ∑ a, w a b = ∑ a, x a b := by
        intro b
        simp only [hw, sum_sub_distrib, sum_add_distrib, bump_col]
        ring
      have hF : Flow N q v c w := by
        refine ⟨fun a b => ?_, fun a b hab => ?_, fun a b => ?_, fun a => ?_, fun b => ?_⟩
        · have h0 := hxF.nonneg a b
          simp only [hw, bump]
          split_ifs with h h' h'
          · linarith
          · linarith
          · obtain ⟨rfl, rfl⟩ := h'; linarith
          · linarith
        · have h1 : ¬(a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hab hj
          have h2 : ¬(a = i' ∧ b = j) := by
            rintro ⟨rfl, rfl⟩
            exact absurd (hxF.supp _ _ hab) hi'.ne'
          simp [hw, bump, h1, h2, hxF.supp a b hab]
        · have h0 := hxF.link a b
          simp only [hw, bump]
          split_ifs with h h' h'
          · linarith
          · obtain ⟨rfl, rfl⟩ := h; linarith
          · linarith
          · linarith
        · have h0 := hxF.row a
          rw [hwrow]
          split_ifs with h h' h'
          · exact absurd (h'.symm.trans h) hne
          · subst h; linarith
          · linarith
          · linarith
        · rw [hwcol]; exact hxF.col b
      have hwv : val w = val x := by
        simp [hval, hwrow, sum_sub_distrib, sum_add_distrib]
      refine (hmemS i').1 ((hmemS i').2 (hgen i' ⟨w, hF, hwv.trans hxv, ?_⟩))
      have := hxF.row i'
      rw [hwrow, ite_eq_right hne, ite_eq_left rfl]
      linarith
  refine ⟨x, S, hxF, ?_⟩
  rw [← sum_sdiff (subset_univ S)]
  refine add_le_add (sum_le_sum fun i hi => ?_) ?_
  · have : ¬ ∑ j, x i j < q i := fun h => (mem_sdiff.1 hi).2 ((hmemS i).2 h)
    exact not_lt.1 this
  rw [sum_comm (s := S)]
  refine sum_le_sum fun j _ => ?_
  by_cases h : ∃ i ∈ S, j ∈ N i ∧ x i j < v i
  · obtain ⟨i, hi, hj, hlt⟩ := h
    obtain ⟨h1, h2⟩ := hclos i hi j hj hlt
    have : ∑ a ∈ S, x a j = ∑ a, x a j :=
      sum_subset (subset_univ S) fun a _ ha =>
        le_antisymm (not_lt.1 fun hpos => ha (h2 a hpos)) (hxF.nonneg a j)
    rw [this, h1]
    exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => j ∈ N i) S)
        fun i _ _ => hxF.nonneg i j)
    rw [mem_filter] at hi
    exact not_lt.1 fun hlt => h ⟨i, hi.1, hi.2, hlt⟩

lemma linkCap_nonneg (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞) (i : Fin n) : 0 ≤ linkCap q u i :=
  ENNReal.toReal_nonneg

/-- The supremum defining `served` is attained, and its value is the minimum cut. -/
lemma isGreatest_minCut (N : Fin n → Finset (Fin m)) {q : Fin n → ℝ} (u : Fin n → ℝ≥0∞)
    {c : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ j, 0 ≤ c j) :
    IsGreatest ((fun x : Fin n → Fin m → ℝ => ∑ i, ∑ j, x i j) '' {x | Feasible N q u c x})
      (minCut N q (linkCap q u) c) := by
  obtain ⟨x, S, hx, hS⟩ := exists_flow_ge_cut N hq (linkCap_nonneg q u) hc
  have hle : ∀ y, Flow N q (linkCap q u) c y → ∑ i, ∑ j, y i j ≤ minCut N q (linkCap q u) c :=
    fun y hy => le_inf' _ _ fun T _ => flow_le_cut hy T
  refine ⟨⟨x, feasible_iff_flow.2 hx, ?_⟩, ?_⟩
  · exact le_antisymm (hle x hx) ((inf'_le _ (mem_univ S)).trans hS)
  · rintro _ ⟨y, hy, rfl⟩
    exact hle y (feasible_iff_flow.1 hy)

theorem served_eq_minCut (N : Fin n → Finset (Fin m)) {q : Fin n → ℝ} (u : Fin n → ℝ≥0∞)
    {c : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ j, 0 ≤ c j) :
    served N q u c = minCut N q (linkCap q u) c :=
  (isGreatest_minCut N u hq hc).csSup_eq

/-- `served` is a maximum, not only a supremum. -/
theorem served_isGreatest (N : Fin n → Finset (Fin m)) {q : Fin n → ℝ} (u : Fin n → ℝ≥0∞)
    {c : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ j, 0 ≤ c j) :
    IsGreatest ((fun x : Fin n → Fin m → ℝ => ∑ i, ∑ j, x i j) '' {x | Feasible N q u c x})
      (served N q u c) := by
  rw [served_eq_minCut N u hq hc]
  exact isGreatest_minCut N u hq hc

/-! ## Shifting -/

/-- Replace supplier `b` by `a` in every option set that contains `b` but not `a`. -/
def shift (N : Fin n → Finset (Fin m)) (a b : Fin m) : Fin n → Finset (Fin m) :=
  fun i => if b ∈ N i ∧ a ∉ N i then insert a ((N i).erase b) else N i

lemma mem_shift_left (N : Fin n → Finset (Fin m)) (a b : Fin m) (i : Fin n) :
    a ∈ shift N a b i ↔ a ∈ N i ∨ b ∈ N i := by
  unfold shift; split_ifs with h'
  · simp [h'.1]
  · tauto

lemma mem_shift_right (N : Fin n → Finset (Fin m)) {a b : Fin m} (h : a ≠ b) (i : Fin n) :
    b ∈ shift N a b i ↔ a ∈ N i ∧ b ∈ N i := by
  unfold shift; split_ifs with h'
  · simp [h'.2, h.symm]
  · tauto

lemma mem_shift_other (N : Fin n → Finset (Fin m)) {a b j : Fin m} (ha : j ≠ a) (hb : j ≠ b)
    (i : Fin n) : j ∈ shift N a b i ↔ j ∈ N i := by
  unfold shift; split_ifs with h'
  · simp [ha, hb]
  · rfl

/-- Enough to treat one shift: repeated shifting ends in the nested network. -/
lemma shift_induction {α : Type*} [Preorder α] (F : (Fin n → Finset (Fin m)) → α)
    (h : ∀ N a b, a < b → F (shift N a b) ≤ F N) (N : Fin n → Finset (Fin m)) :
    F (nested fun i => (N i).card) ≤ F N := by
  induction hw : ∑ i, ∑ j ∈ N i, (j : ℕ) using Nat.strong_induction_on generalizing N with
  | _ w ih =>
    by_cases hstable : ∀ a b, a < b → shift N a b = N
    · have : (nested fun i => (N i).card) = N := by
        funext i
        have hdown : ∀ a b, a < b → b ∈ N i → a ∈ N i := by
          intro a b hab hb
          rw [← hstable a b hab, mem_shift_left N a b]
          exact Or.inr hb
        refine (eq_of_subset_of_card_le (fun j hj => ?_) (card_nested N i).le).symm
        have hsub : Iic j ⊆ N i := fun a ha => by
          rcases (mem_Iic.1 ha).lt_or_eq with h' | h'
          · exact hdown a j h' hj
          · exact h' ▸ hj
        have := card_le_card hsub
        rw [Fin.card_Iic] at this
        simp only [nested, mem_filter, mem_univ, true_and]
        omega
      rw [this]
    · push Not at hstable
      obtain ⟨a, b, hab, hne⟩ := hstable
      have hcard : ∀ i, (shift N a b i).card = (N i).card := by
        intro i
        unfold shift; split_ifs with h'
        · rw [card_insert_of_notMem (fun h => h'.2 (mem_of_mem_erase h)),
            card_erase_add_one h'.1]
        · rfl
      have hsum : ∀ i, ∑ j ∈ shift N a b i, (j : ℕ) ≤ ∑ j ∈ N i, (j : ℕ) ∧
          (shift N a b i ≠ N i → ∑ j ∈ shift N a b i, (j : ℕ) < ∑ j ∈ N i, (j : ℕ)) := by
        intro i
        unfold shift; split_ifs with h'
        · have hlt : ∑ j ∈ insert a ((N i).erase b), (j : ℕ) < ∑ j ∈ N i, (j : ℕ) := by
            rw [sum_insert (fun h => h'.2 (mem_of_mem_erase h)),
              ← add_sum_erase _ _ h'.1]
            exact Nat.add_lt_add_right (Fin.lt_def.1 hab) _
          exact ⟨hlt.le, fun _ => hlt⟩
        · exact ⟨le_rfl, fun h => absurd rfl h⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      have hlt : ∑ i, ∑ j ∈ shift N a b i, (j : ℕ) < w :=
        hw ▸ sum_lt_sum (fun i _ => (hsum i).1) ⟨i, mem_univ _, (hsum i).2 hi⟩
      have := ih _ hlt (shift N a b) rfl
      simp only [hcard] at this
      exact this.trans (h N a b hab)

/-! ## The two inequalities for one shift -/

/-- Coordinates `a` and `b` of a capacity vector exchanged. -/
def swapCap (a b : Fin m) (c : Fin m → ℝ) : Fin m → ℝ := fun j => c (Equiv.swap a b j)

lemma swapCap_swapCap (a b : Fin m) (c : Fin m → ℝ) : swapCap a b (swapCap a b c) = c := by
  funext j; simp [swapCap]

lemma swapCap_left (a b : Fin m) (c : Fin m → ℝ) : swapCap a b c a = c b := by simp [swapCap]

lemma swapCap_right (a b : Fin m) (c : Fin m → ℝ) : swapCap a b c b = c a := by simp [swapCap]

lemma swapCap_other {a b j : Fin m} (ha : j ≠ a) (hb : j ≠ b) (c : Fin m → ℝ) :
    swapCap a b c j = c j := by simp [swapCap, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma swapCap_of_eq {a b : Fin m} {c : Fin m → ℝ} (h : c a = c b) : swapCap a b c = c := by
  funext j
  by_cases ha : j = a
  · subst ha; rw [swapCap_left, h]
  by_cases hb : j = b
  · subst hb; rw [swapCap_right, h]
  exact swapCap_other ha hb c

/-- Total link cap of the buyers in `S` with property `p`. -/
def mass (v : Fin n → ℝ) (p : Fin n → Prop) [DecidablePred p] (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S.filter p, v i

/-- The part of a cut that does not involve suppliers `a` and `b`. -/
def rest (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c : Fin m → ℝ) (a b : Fin m)
    (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ univ \ S, q i + ∑ j ∈ (univ.erase a).erase b, min (c j) (mass v (fun i => j ∈ N i) S)

lemma cut_eq_rest (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c : Fin m → ℝ) {a b : Fin m}
    (h : a ≠ b) (S : Finset (Fin n)) :
    cut N q v c S = rest N q v c a b S + min (c a) (mass v (fun i => a ∈ N i) S)
      + min (c b) (mass v (fun i => b ∈ N i) S) := by
  have hb : b ∈ univ.erase a := mem_erase.2 ⟨h.symm, mem_univ _⟩
  unfold cut rest mass
  rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase _ _ hb]
  ring

lemma cut_shift (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) (c c' : Fin m → ℝ) {a b : Fin m}
    (h : a ≠ b) (hc : ∀ j, j ≠ a → j ≠ b → c' j = c j) (S : Finset (Fin n)) :
    cut (shift N a b) q v c' S = rest N q v c a b S
      + min (c' a) (mass v (fun i => a ∈ N i ∨ b ∈ N i) S)
      + min (c' b) (mass v (fun i => a ∈ N i ∧ b ∈ N i) S) := by
  have hrest : rest (shift N a b) q v c' a b S = rest N q v c a b S := by
    unfold rest
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    obtain ⟨hjb, hj⟩ := mem_erase.1 hj
    obtain ⟨hja, -⟩ := mem_erase.1 hj
    unfold mass
    rw [hc j hja hjb, filter_congr fun i _ => mem_shift_other N hja hjb i]
  rw [cut_eq_rest (shift N a b) q v c' h, hrest]
  unfold mass
  rw [filter_congr fun i _ => mem_shift_left N a b i,
    filter_congr fun i _ => mem_shift_right N h i]

/-- Arithmetic behind `Q' ≤ P` and `Q' ≤ Q`. -/
lemma arith_le {s t x y U I : ℝ} (hts : t ≤ s) (h : U + I = x + y) (hx : I ≤ x) (hy : I ≤ y) :
    min t U + min s I ≤ min t x + min s y := by
  have hIy : min s I ≤ min s y := min_le_min le_rfl hy
  rcases le_or_gt t x with h1 | h1
  · rw [min_eq_left h1]
    exact add_le_add (min_le_left _ _) hIy
  rw [min_eq_right h1.le]
  rcases le_or_gt y s with h2 | h2
  · rw [min_eq_right h2]
    linarith [min_le_right t U, min_le_right s I]
  rw [min_eq_left h2.le]
  linarith [min_le_left t U, min_le_right s I]

lemma arith_case {s t x0 y0 J D A B C : ℝ} (hx : x0 ≤ t) (hy : y0 ≤ t) (hts : t ≤ s)
    (hD : 0 ≤ D) (hA : x0 + D ≤ A) (hB : y0 + D ≤ B) (hJ : J ≤ C + D) (hC : y0 ≤ C) :
    min s J + x0 + y0 ≤ min s A + min t B + min s C := by
  have h1 : x0 + min (s - x0) D ≤ min s A :=
    le_min (by linarith [min_le_left (s - x0) D]) (by linarith [min_le_right (s - x0) D])
  have h2 : y0 + min (t - y0) D ≤ min t B :=
    le_min (by linarith [min_le_left (t - y0) D]) (by linarith [min_le_right (t - y0) D])
  have h3 : min s J ≤ min s C + min (s - x0) D + min (t - y0) D := by
    have p1 : 0 ≤ min (s - x0) D := le_min (by linarith) hD
    have p2 : 0 ≤ min (t - y0) D := le_min (by linarith) hD
    rcases le_or_gt s C with hsC | hsC
    · rw [min_eq_left hsC]; linarith [min_le_left s J]
    rw [min_eq_right hsC.le]
    rcases le_total D (s - x0) with d1 | d1
    · rw [min_eq_right d1]; linarith [min_le_right s J]
    rcases le_total D (t - y0) with d2 | d2
    · rw [min_eq_right d2]; linarith [min_le_right s J]
    rw [min_eq_left d1, min_eq_left d2]
    linarith [min_le_left s J]
  linarith

/-- Arithmetic behind `P' + Q' ≤ P + Q`: one of the two ways of distributing the union and the
intersection of the two optimal cuts works. -/
lemma arith_add {s t x1 y1 x2 y2 x0 y0 xJ yJ I1 I2 I0 IJ U0 UJ : ℝ} (hts : t ≤ s)
    (hx01 : x0 ≤ x1) (hx02 : x0 ≤ x2) (hy01 : y0 ≤ y1) (hy02 : y0 ≤ y2)
    (hxJ : xJ + x0 = x1 + x2) (hyJ : yJ + y0 = y1 + y2)
    (hI0x : I0 ≤ x0) (hI0y : I0 ≤ y0)
    (hU0 : U0 + I0 = x0 + y0) (hUJ : UJ + IJ = xJ + yJ) (hI : IJ + I0 = I1 + I2)
    (h01 : I0 ≤ I1) (h02 : I0 ≤ I2)
    (hd1x : I1 - I0 ≤ x1 - x0) (hd1y : I1 - I0 ≤ y1 - y0)
    (hd2x : I2 - I0 ≤ x2 - x0) (hd2y : I2 - I0 ≤ y2 - y0) :
    min s UJ + min t IJ + (min t U0 + min s I0) ≤
        min s x1 + min t y1 + (min t x2 + min s y2) ∨
      min s U0 + min t I0 + (min t UJ + min s IJ) ≤
        min s x1 + min t y1 + (min t x2 + min s y2) := by
  have a1 := min_le_left s UJ
  have a2 := min_le_right s UJ
  have a3 := min_le_left t IJ
  have a4 := min_le_right t IJ
  have a5 := min_le_right s I0
  have b1 := min_le_left s U0
  have b2 := min_le_right s U0
  have b3 := min_le_right t I0
  have b4 := min_le_left t UJ
  have b5 := min_le_right t UJ
  have b6 := min_le_left s IJ
  have b7 := min_le_right s IJ
  have e1 := min_le_left t U0
  have e2 := min_le_right t U0
  rcases le_or_gt U0 t with h1 | h1
  · right
    have hx0 : x0 ≤ t := by linarith
    have hy0 : y0 ≤ t := by linarith
    have hUs : min s U0 = U0 := min_eq_right (by linarith)
    have hIt : min t I0 = I0 := min_eq_right (by linarith)
    rcases le_or_gt t x2 with h2 | h2
    · rw [min_eq_left h2]
      have := arith_case (s := s) (t := t) (x0 := x0) (y0 := y0) (J := IJ) (D := I1 - I0)
        (A := x1) (B := y1) (C := y2) hx0 hy0 hts (by linarith) (by linarith) (by linarith)
        (by linarith) hy02
      linarith
    rw [min_eq_right h2.le]
    rcases le_or_gt t y1 with h3 | h3
    · rw [min_eq_left h3]
      have := arith_case (s := s) (t := t) (x0 := y0) (y0 := x0) (J := IJ) (D := I2 - I0)
        (A := y2) (B := x2) (C := x1) hy0 hx0 hts (by linarith) (by linarith) (by linarith)
        (by linarith) hx01
      rw [min_eq_right h2.le] at this
      linarith
    rw [min_eq_right h3.le]
    rcases le_or_gt s x1 with h4 | h4 <;> rcases le_or_gt s y2 with h5 | h5
    · rw [min_eq_left h4, min_eq_left h5]; linarith
    · rw [min_eq_left h4, min_eq_right h5.le]; linarith
    · rw [min_eq_right h4.le, min_eq_left h5]; linarith
    · rw [min_eq_right h4.le, min_eq_right h5.le]; linarith
  · have hUt : min t U0 = t := min_eq_left h1.le
    have hUJt : min t UJ = t := min_eq_left (by linarith)
    rcases le_or_gt t x2 with h2 | h2 <;> rcases le_or_gt t y1 with h3 | h3
    · rw [min_eq_left h2, min_eq_left h3]
      rcases le_or_gt s x1 with h4 | h4
      · left
        have : min s I0 ≤ min s y2 := min_le_min le_rfl (by linarith)
        rw [min_eq_left h4]; linarith
      rcases le_or_gt s y2 with h5 | h5
      · left
        have : min s I0 ≤ min s x1 := min_le_min le_rfl (by linarith)
        rw [min_eq_left h5]; linarith
      right
      rw [min_eq_right h4.le, min_eq_right h5.le]
      linarith [min_le_left t I0]
    · rw [min_eq_left h2, min_eq_right h3.le]
      rcases le_or_gt y2 s with h5 | h5
      · rcases le_or_gt x1 s with h4 | h4
        · right; rw [min_eq_right h4, min_eq_right h5]; linarith
        · right; rw [min_eq_left h4.le, min_eq_right h5]; linarith
      left
      rw [min_eq_left h5.le]
      rcases le_or_gt t x1 with h4 | h4
      · have : t ≤ min s x1 := le_min hts h4
        linarith
      rw [min_eq_right (show x1 ≤ s by linarith)]
      linarith
    · rw [min_eq_right h2.le, min_eq_left h3]
      rcases le_or_gt x1 s with h4 | h4
      · rcases le_or_gt y2 s with h5 | h5
        · right; rw [min_eq_right h4, min_eq_right h5]; linarith
        · right; rw [min_eq_right h4, min_eq_left h5.le]; linarith
      left
      rw [min_eq_left h4.le]
      rcases le_or_gt t y2 with h5 | h5
      · have : t ≤ min s y2 := le_min hts h5
        linarith
      rw [min_eq_right (show y2 ≤ s by linarith)]
      linarith
    · left
      rw [min_eq_right h2.le, min_eq_right h3.le]
      rcases le_or_gt x1 s with h4 | h4 <;> rcases le_or_gt y2 s with h5 | h5
      · rw [min_eq_right h4, min_eq_right h5]; linarith
      · rw [min_eq_right h4, min_eq_left h5.le]; linarith
      · rw [min_eq_left h4.le, min_eq_right h5]; linarith
      · rw [min_eq_left h4.le, min_eq_left h5.le]; linarith

section mass

variable (v : Fin n → ℝ) (p r : Fin n → Prop) [DecidablePred p] [DecidablePred r]

lemma mass_union_inter (S T : Finset (Fin n)) :
    mass v p (S ∪ T) + mass v p (S ∩ T) = mass v p S + mass v p T := by
  unfold mass
  rw [filter_union, filter_inter_distrib, sum_union_inter]

lemma mass_or_and (S : Finset (Fin n)) :
    mass v (fun i => p i ∨ r i) S + mass v (fun i => p i ∧ r i) S
      = mass v p S + mass v r S := by
  unfold mass
  rw [filter_or, filter_and, sum_union_inter]

variable {v p r}

lemma mass_mono (hv : ∀ i, 0 ≤ v i) {S T : Finset (Fin n)} (h : S ⊆ T) :
    mass v p S ≤ mass v p T :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun i _ _ => hv i

lemma mass_imp (hv : ∀ i, 0 ≤ v i) (h : ∀ i, p i → r i) (S : Finset (Fin n)) :
    mass v p S ≤ mass v r S :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun i _ => h i) fun i _ _ => hv i

/-- The part of `mass v p` outside `r` is monotone in the set of buyers. -/
lemma mass_diff_mono (hv : ∀ i, 0 ≤ v i) {S T : Finset (Fin n)} (h : S ⊆ T) :
    mass v (fun i => p i ∧ r i) T - mass v (fun i => p i ∧ r i) S ≤ mass v p T - mass v p S := by
  have key : ∀ U : Finset (Fin n),
      mass v p U = mass v (fun i => p i ∧ r i) U + mass v (fun i => p i ∧ ¬ r i) U := by
    intro U
    unfold mass
    rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]
  have := mass_mono (p := fun i => p i ∧ ¬ r i) hv h
  linarith [key S, key T]

end mass

variable {v : Fin n → ℝ}

/-- `Q' ≤ P` and `Q' ≤ Q`. -/
lemma shift_le (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    {c : Fin m → ℝ} {a b : Fin m} (hab : a ≠ b) (hc : c b ≤ c a) :
    minCut (shift N a b) q v (swapCap a b c) ≤ minCut N q v c ∧
      minCut (shift N a b) q v (swapCap a b c) ≤ minCut N q v (swapCap a b c) := by
  have key : ∀ S,
      cut (shift N a b) q v (swapCap a b c) S ≤ cut N q v c S ∧
        cut (shift N a b) q v (swapCap a b c) S ≤ cut N q v (swapCap a b c) S := by
    intro S
    have hr : rest N q v (swapCap a b c) a b S = rest N q v c a b S := by
      unfold rest
      congr 1
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hjb, hj⟩ := mem_erase.1 hj
      obtain ⟨hja, -⟩ := mem_erase.1 hj
      rw [swapCap_other hja hjb]
    rw [cut_shift N q v c _ hab (fun j ha hb => swapCap_other ha hb c), cut_eq_rest N q v c hab,
      cut_eq_rest N q v _ hab, hr, swapCap_left, swapCap_right]
    have hsum := mass_or_and v (fun i => a ∈ N i) (fun i => b ∈ N i) S
    have hx : mass v (fun i => a ∈ N i ∧ b ∈ N i) S ≤ mass v (fun i => a ∈ N i) S :=
      mass_imp hv (fun _ h => h.1) S
    have hy : mass v (fun i => a ∈ N i ∧ b ∈ N i) S ≤ mass v (fun i => b ∈ N i) S :=
      mass_imp hv (fun _ h => h.2) S
    have h1 := arith_le hc (hsum.trans (add_comm _ _)) hy hx
    have h2 := arith_le hc hsum hx hy
    constructor <;> linarith
  exact ⟨le_inf' _ _ fun S _ => (inf'_le _ (mem_univ S)).trans (key S).1,
    le_inf' _ _ fun S _ => (inf'_le _ (mem_univ S)).trans (key S).2⟩

/-- `P' + Q' ≤ P + Q`. -/
lemma shift_add_le (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    {c : Fin m → ℝ} {a b : Fin m} (hab : a ≠ b) (hc : c b ≤ c a) :
    minCut (shift N a b) q v c + minCut (shift N a b) q v (swapCap a b c)
      ≤ minCut N q v c + minCut N q v (swapCap a b c) := by
  obtain ⟨S, -, hS⟩ := exists_mem_eq_inf' univ_nonempty (cut N q v c)
  obtain ⟨T, -, hT⟩ := exists_mem_eq_inf' univ_nonempty (cut N q v (swapCap a b c))
  change minCut N q v c = _ at hS
  change minCut N q v (swapCap a b c) = _ at hT
  rw [hS, hT]
  have hrest : ∀ U, rest N q v (swapCap a b c) a b U = rest N q v c a b U := by
    intro U
    unfold rest
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjb, hj⟩ := mem_erase.1 hj
    obtain ⟨hja, -⟩ := mem_erase.1 hj
    rw [swapCap_other hja hjb]
  have hsub : rest N q v c a b (S ∪ T) + rest N q v c a b (S ∩ T)
      ≤ rest N q v c a b S + rest N q v c a b T := by
    unfold rest
    have hm : ∑ i ∈ univ \ (S ∪ T), q i + ∑ i ∈ univ \ (S ∩ T), q i
        = ∑ i ∈ univ \ S, q i + ∑ i ∈ univ \ T, q i := by
      rw [sdiff_union_distrib, sdiff_inter_distrib_right, add_comm, sum_union_inter]
    have hj : ∑ j ∈ (univ.erase a).erase b, min (c j) (mass v (fun i => j ∈ N i) (S ∪ T))
          + ∑ j ∈ (univ.erase a).erase b, min (c j) (mass v (fun i => j ∈ N i) (S ∩ T))
        ≤ ∑ j ∈ (univ.erase a).erase b, min (c j) (mass v (fun i => j ∈ N i) S)
          + ∑ j ∈ (univ.erase a).erase b, min (c j) (mass v (fun i => j ∈ N i) T) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have h1 := mass_union_inter v (fun i => j ∈ N i) S T
      have h2 : mass v (fun i => j ∈ N i) (S ∩ T) ≤ mass v (fun i => j ∈ N i) S :=
        mass_mono hv inter_subset_left
      have h3 : mass v (fun i => j ∈ N i) (S ∩ T) ≤ mass v (fun i => j ∈ N i) T :=
        mass_mono hv inter_subset_right
      generalize mass v (fun i => j ∈ N i) (S ∪ T) = J at h1 ⊢
      generalize mass v (fun i => j ∈ N i) (S ∩ T) = K at h1 h2 h3 ⊢
      generalize mass v (fun i => j ∈ N i) S = X at h1 h2 ⊢
      generalize mass v (fun i => j ∈ N i) T = Y at h1 h3 ⊢
      simp only [min_def]
      split_ifs <;> linarith
    linarith
  have P' : ∀ U, minCut (shift N a b) q v c ≤ rest N q v c a b U
      + min (c a) (mass v (fun i => a ∈ N i ∨ b ∈ N i) U)
      + min (c b) (mass v (fun i => a ∈ N i ∧ b ∈ N i) U) := fun U =>
    (inf'_le _ (mem_univ U)).trans_eq (cut_shift N q v c c hab (fun _ _ _ => rfl) U)
  have Q' : ∀ U, minCut (shift N a b) q v (swapCap a b c) ≤ rest N q v c a b U
      + min (c b) (mass v (fun i => a ∈ N i ∨ b ∈ N i) U)
      + min (c a) (mass v (fun i => a ∈ N i ∧ b ∈ N i) U) := fun U => by
    refine (inf'_le _ (mem_univ U)).trans_eq ?_
    rw [cut_shift N q v c _ hab (fun j ha hb => swapCap_other ha hb c), swapCap_left,
      swapCap_right]
  rw [cut_eq_rest N q v c hab, cut_eq_rest N q v _ hab, hrest, swapCap_left, swapCap_right]
  have hx : ∀ U, mass v (fun i => a ∈ N i ∧ b ∈ N i) U ≤ mass v (fun i => a ∈ N i) U :=
    fun U => mass_imp hv (fun _ h => h.1) U
  have hy : ∀ U, mass v (fun i => a ∈ N i ∧ b ∈ N i) U ≤ mass v (fun i => b ∈ N i) U :=
    fun U => mass_imp hv (fun _ h => h.2) U
  have l : S ∩ T ⊆ S := inter_subset_left
  have r : S ∩ T ⊆ T := inter_subset_right
  have dx : ∀ U, S ∩ T ⊆ U → mass v (fun i => a ∈ N i ∧ b ∈ N i) U
        - mass v (fun i => a ∈ N i ∧ b ∈ N i) (S ∩ T)
      ≤ mass v (fun i => a ∈ N i) U - mass v (fun i => a ∈ N i) (S ∩ T) :=
    fun U h => mass_diff_mono hv h
  have dy : ∀ U, S ∩ T ⊆ U → mass v (fun i => a ∈ N i ∧ b ∈ N i) U
        - mass v (fun i => a ∈ N i ∧ b ∈ N i) (S ∩ T)
      ≤ mass v (fun i => b ∈ N i) U - mass v (fun i => b ∈ N i) (S ∩ T) := by
    intro U h
    have := mass_diff_mono (p := fun i => b ∈ N i) (r := fun i => a ∈ N i) hv h
    have e : ∀ W, mass v (fun i => b ∈ N i ∧ a ∈ N i) W
        = mass v (fun i => a ∈ N i ∧ b ∈ N i) W := by
      intro W
      unfold mass
      rw [filter_congr fun i _ => and_comm]
    rwa [e, e] at this
  have key := arith_add (s := c a) (t := c b)
    (x1 := mass v (fun i => a ∈ N i) S) (y1 := mass v (fun i => b ∈ N i) S)
    (x2 := mass v (fun i => a ∈ N i) T) (y2 := mass v (fun i => b ∈ N i) T)
    (x0 := mass v (fun i => a ∈ N i) (S ∩ T)) (y0 := mass v (fun i => b ∈ N i) (S ∩ T))
    (xJ := mass v (fun i => a ∈ N i) (S ∪ T)) (yJ := mass v (fun i => b ∈ N i) (S ∪ T))
    (I1 := mass v (fun i => a ∈ N i ∧ b ∈ N i) S) (I2 := mass v (fun i => a ∈ N i ∧ b ∈ N i) T)
    (I0 := mass v (fun i => a ∈ N i ∧ b ∈ N i) (S ∩ T))
    (IJ := mass v (fun i => a ∈ N i ∧ b ∈ N i) (S ∪ T))
    (U0 := mass v (fun i => a ∈ N i ∨ b ∈ N i) (S ∩ T))
    (UJ := mass v (fun i => a ∈ N i ∨ b ∈ N i) (S ∪ T))
    hc (mass_mono hv l) (mass_mono hv r) (mass_mono hv l) (mass_mono hv r)
    (mass_union_inter _ _ _ _) (mass_union_inter _ _ _ _) (hx _) (hy _)
    (mass_or_and _ _ _ _) (mass_or_and _ _ _ _) (mass_union_inter _ _ _ _)
    (mass_mono hv l) (mass_mono hv r) (dx S l) (dy S l) (dx T r) (dy T r)
  rcases key with h | h
  · linarith [P' (S ∪ T), Q' (S ∩ T)]
  · linarith [P' (S ∩ T), Q' (S ∪ T)]

/-! ## Unit capacities -/

lemma cut_le_cut_add (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) {c c' : Fin m → ℝ}
    (h : ∀ j, c' j ≤ c j) (S : Finset (Fin n)) :
    cut N q v c' S ≤ cut N q v c S ∧ cut N q v c S ≤ cut N q v c' S + ∑ j, (c j - c' j) := by
  unfold cut
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => min_le_min (h j) le_rfl)
  · rw [add_assoc, ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    have := h j
    simp only [min_def]
    split_ifs <;> linarith

lemma minCut_le_minCut_add (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) {c c' : Fin m → ℝ}
    (h : ∀ j, c' j ≤ c j) :
    minCut N q v c' ≤ minCut N q v c ∧ minCut N q v c ≤ minCut N q v c' + ∑ j, (c j - c' j) := by
  constructor
  · exact le_inf' _ _ fun S _ => (inf'_le _ (mem_univ S)).trans (cut_le_cut_add N q v h S).1
  · obtain ⟨S, -, hS⟩ := exists_mem_eq_inf' univ_nonempty (cut N q v c')
    change minCut N q v c' = _ at hS
    rw [hS]
    exact (inf'_le _ (mem_univ S)).trans (cut_le_cut_add N q v h S).2

lemma minCut_natCast (N : Fin n → Finset (Fin m)) (q v : Fin n → ℕ) (c : Fin m → ℕ) :
    ∃ k : ℕ, minCut N (fun i => (q i : ℝ)) (fun i => (v i : ℝ)) (fun j => (c j : ℝ)) = k := by
  obtain ⟨S, -, hS⟩ := exists_mem_eq_inf' univ_nonempty
    (cut N (fun i => (q i : ℝ)) (fun i => (v i : ℝ)) (fun j => (c j : ℝ)))
  refine ⟨∑ i ∈ univ \ S, q i + ∑ j, min (c j) (∑ i ∈ S.filter (fun i => j ∈ N i), v i), ?_⟩
  unfold minCut
  rw [hS]
  simp [cut]

/-- With capacities `0` or `1` and integer data, also `P' ≤ max P Q`. -/
lemma shift_le_max (N : Fin n → Finset (Fin m)) {q v : Fin n → ℝ}
    (hq : ∀ i, ∃ k : ℕ, q i = k) (hv : ∀ i, ∃ k : ℕ, v i = k)
    {c : Fin m → ℝ} (h01 : ∀ j, c j = 0 ∨ c j = 1) {a b : Fin m} (hab : a ≠ b) (hc : c b ≤ c a) :
    minCut (shift N a b) q v c ≤ max (minCut N q v c) (minCut N q v (swapCap a b c)) := by
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    obtain ⟨k, hk⟩ := hv i; rw [hk]; positivity
  have hle := shift_le N q hv0 hab hc
  have hadd := shift_add_le N q hv0 hab hc
  rcases hc.lt_or_eq with hlt | heq
  swap
  · rw [swapCap_of_eq heq.symm] at hle ⊢
    rw [max_self]
    rw [swapCap_of_eq heq.symm] at hadd
    linarith [hle.1]
  have hca : c a = 1 := by
    rcases h01 a with h | h
    · rcases h01 b with h' | h' <;> linarith
    · exact h
  have hcb : c b = 0 := by
    rcases h01 b with h | h
    · exact h
    · linarith
  set c0 := Function.update c a 0 with hc0
  have h0a : c0 a = 0 := by simp [hc0]
  have h0b : c0 b = 0 := by simp [hc0, hab.symm, hcb]
  have h0j : ∀ j, j ≠ a → c0 j = c j := fun j hj => by simp [hc0, hj]
  have hone : ∀ (d : Fin m → ℝ) (k : Fin m), d k = 1 → c0 k = 0 → (∀ j, j ≠ k → d j = c0 j) →
      (∀ j, c0 j ≤ d j) ∧ ∑ j, (d j - c0 j) = 1 := by
    intro d k hk h0 ho
    constructor
    · intro j
      by_cases hj : j = k
      · subst hj; rw [hk, h0]; exact zero_le_one
      · rw [ho j hj]
    · rw [sum_eq_single k (fun j _ hj => by rw [ho j hj, sub_self]) (by simp), hk, h0, sub_zero]
  have hcone := hone c a hca h0a fun j hj => (h0j j hj).symm
  have hsone := hone (swapCap a b c) b (by rw [swapCap_right, hca]) h0b fun j hj => by
    by_cases hja : j = a
    · subst hja; rw [swapCap_left, hcb, h0a]
    · rw [swapCap_other hja hj, h0j j hja]
  -- at `c0` the shift changes nothing
  have hzero : minCut (shift N a b) q v c0 = minCut N q v c0 := by
    unfold minCut
    refine inf'_congr _ rfl fun S _ => ?_
    have hm : ∀ (p : Fin n → Prop) [DecidablePred p], min 0 (mass v p S) = 0 := fun p _ =>
      min_eq_left (sum_nonneg fun i _ => hv0 i)
    rw [cut_shift N q v c0 c0 hab (fun _ _ _ => rfl), cut_eq_rest N q v c0 hab, h0a, h0b,
      hm, hm, hm, hm]
  have hP := minCut_le_minCut_add N q v hcone.1
  have hQ := minCut_le_minCut_add N q v hsone.1
  have hP' := minCut_le_minCut_add (shift N a b) q v hcone.1
  have hQ' := minCut_le_minCut_add (shift N a b) q v hsone.1
  rw [hcone.2] at hP hP'
  rw [hsone.2] at hQ hQ'
  rw [hzero] at hP' hQ'
  -- integrality
  choose qn hqn using hq
  choose vn hvn using hv
  have hq' : q = fun i => (qn i : ℝ) := funext hqn
  have hv' : v = fun i => (vn i : ℝ) := funext hvn
  have hint : ∀ (M : Fin n → Finset (Fin m)) (d : Fin m → ℝ), (∀ j, d j = 0 ∨ d j = 1) →
      ∃ k : ℕ, minCut M q v d = k := by
    intro M d hd
    have : d = fun j => (((if d j = 1 then 1 else 0 : ℕ)) : ℝ) := by
      funext j
      rcases hd j with h | h <;> simp [h]
    rw [this, hq', hv']
    exact minCut_natCast M qn vn _
  obtain ⟨P, eP⟩ := hint N c h01
  obtain ⟨Q, eQ⟩ := hint N (swapCap a b c) (fun j => h01 _)
  obtain ⟨P', eP'⟩ := hint (shift N a b) c h01
  obtain ⟨r, er⟩ := hint N c0 (fun j => by
    by_cases hj : j = a
    · subst hj; exact Or.inl h0a
    · rw [h0j j hj]; exact h01 j)
  have h1 : P' ≤ r + 1 := by
    have : (P' : ℝ) ≤ (r : ℝ) + 1 := by rw [← eP', ← er]; exact hP'.2
    exact_mod_cast this
  have h2 : r ≤ P := by
    have : (r : ℝ) ≤ P := by rw [← eP, ← er]; exact hP.1
    exact_mod_cast this
  have h3 : r ≤ Q := by
    have : (r : ℝ) ≤ Q := by rw [← eQ, ← er]; exact hQ.1
    exact_mod_cast this
  have h5 : P' + r ≤ P + Q := by
    have h4 : (r : ℝ) ≤ minCut (shift N a b) q v (swapCap a b c) := by rw [← er]; exact hQ'.1
    have : (P' : ℝ) + r ≤ (P : ℝ) + Q := by rw [← eP, ← eP', ← eQ]; linarith
    exact_mod_cast this
  have h6 : P' ≤ max P Q := by omega
  rw [eP, eP', eQ]
  exact_mod_cast h6

/-! ## Matchings -/

/-- The indicator of the surviving suppliers, as a capacity vector. -/
def survive (A : Finset (Fin m)) : Fin m → ℝ := fun j => if j ∈ A then 1 else 0

lemma survive_zero_one (A : Finset (Fin m)) (j : Fin m) : survive A j = 0 ∨ survive A j = 1 := by
  unfold survive; split_ifs <;> simp

/-- The matching number is the minimum cut with unit data (König, from Hall's theorem). -/
lemma matchingNumber_eq_minCut (N : Fin n → Finset (Fin m)) (A : Finset (Fin m)) :
    (matchingNumber N A : ℝ) = minCut N (fun _ => 1) (fun _ => 1) (survive A) := by
  classical
  set Γ : Finset (Fin n) → Finset (Fin m) := fun S => A.filter fun j => ∃ i ∈ S, j ∈ N i with hΓ
  have hcut : ∀ S, cut N (fun _ => 1) (fun _ => 1) (survive A) S
      = (((univ \ S).card + (Γ S).card : ℕ) : ℝ) := by
    intro S
    have h : ∀ j, min (survive A j) (∑ _i ∈ S.filter (fun i => j ∈ N i), (1 : ℝ))
        = if j ∈ Γ S then 1 else 0 := by
      intro j
      rw [sum_const, nsmul_eq_mul, mul_one]
      by_cases hS : ∃ i ∈ S, j ∈ N i
      · have h1 : (1 : ℝ) ≤ (S.filter fun i => j ∈ N i).card := by
          obtain ⟨i, hi, hj⟩ := hS
          exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨hi, hj⟩⟩
        by_cases hA : j ∈ A
        · have : j ∈ Γ S := mem_filter.2 ⟨hA, hS⟩
          rw [ite_eq_left this, survive, ite_eq_left hA, min_eq_left h1]
        · have : j ∉ Γ S := fun h => hA (mem_filter.1 h).1
          rw [ite_eq_right this, survive, ite_eq_right hA, min_eq_left (by positivity)]
      · have h1 : S.filter (fun i => j ∈ N i) = ∅ :=
          filter_eq_empty_iff.2 fun i hi hj => hS ⟨i, hi, hj⟩
        have : j ∉ Γ S := fun h => hS (mem_filter.1 h).2
        rw [ite_eq_right this, h1, card_empty, Nat.cast_zero]
        exact min_eq_right (by unfold survive; split_ifs <;> norm_num)
    unfold cut
    rw [sum_congr rfl fun j _ => h j, sum_boole, filter_univ_mem]
    simp
  obtain ⟨S₀, -, hmin⟩ := exists_min_image (univ : Finset (Finset (Fin n)))
    (fun S => (univ \ S).card + (Γ S).card) univ_nonempty
  set k := (univ \ S₀).card + (Γ S₀).card with hk
  have hmc : minCut N (fun _ => 1) (fun _ => 1) (survive A) = k := by
    refine le_antisymm ?_ (le_inf' _ _ fun S _ => ?_)
    · exact (inf'_le _ (mem_univ S₀)).trans_eq (hcut S₀)
    · rw [hcut]; exact_mod_cast hmin S (mem_univ _)
  rw [hmc, Nat.cast_inj]
  refine le_antisymm (Finset.sup_le fun M hM => ?_) ?_
  · -- a matching is at most any cut
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hM).2
    have hsplit := card_filter_add_card_filter_not (s := M) (fun e => e.1 ∈ S₀)
    have ha : (M.filter fun e => e.1 ∈ S₀).card ≤ (Γ S₀).card := by
      refine card_le_card_of_injOn Prod.snd (fun e he => ?_) (h3.mono (filter_subset _ _))
      have he' := mem_filter.1 he
      exact mem_filter.2 ⟨(h1 e he'.1).2, e.1, he'.2, (h1 e he'.1).1⟩
    have hb : (M.filter fun e => e.1 ∉ S₀).card ≤ (univ \ S₀).card := by
      refine card_le_card_of_injOn Prod.fst (fun e he => ?_) (h2.mono (filter_subset _ _))
      have he' := mem_filter.1 he
      exact mem_sdiff.2 ⟨mem_univ _, he'.2⟩
    omega
  · -- Hall's theorem with `n - k` dummy suppliers
    have hkn : k ≤ n := by
      have := hmin ∅ (mem_univ _)
      simpa [hΓ] using this
    set t : Fin n → Finset (Fin m ⊕ Fin (n - k)) := fun i => (Γ {i}).disjSum univ with ht
    have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp
      have hsub : (Γ S).disjSum (univ : Finset (Fin (n - k))) ⊆ S.biUnion t := by
        intro y hy
        rcases mem_disjSum.1 hy with ⟨j, hj, rfl⟩ | ⟨d, -, rfl⟩
        · obtain ⟨hA, i, hi, hji⟩ := mem_filter.1 hj
          exact mem_biUnion.2 ⟨i, hi, inl_mem_disjSum.2
            (mem_filter.2 ⟨hA, i, mem_singleton_self _, hji⟩)⟩
        · exact mem_biUnion.2 ⟨i₀, hi₀, inr_mem_disjSum.2 (mem_univ _)⟩
      have h1 := card_le_card hsub
      rw [card_disjSum, card_univ, Fintype.card_fin] at h1
      have h2 := hmin S (mem_univ _)
      have h3 := card_sdiff_add_card_eq_card (subset_univ S)
      rw [card_univ, Fintype.card_fin] at h3
      omega
    obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
    set M : Finset (Fin n × Fin m) := univ.filter fun e => f e.1 = Sum.inl e.2 with hM
    have hmemM : ∀ e, e ∈ M ↔ f e.1 = Sum.inl e.2 := fun e => by simp [hM]
    have hmatch : IsMatching N A M := by
      refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun e he e' he' h => ?_⟩
      · have := hft e.1
        rw [(hmemM e).1 he, ht] at this
        obtain ⟨hA, i, hi, hj⟩ := mem_filter.1 (inl_mem_disjSum.1 this)
        rw [mem_singleton] at hi
        exact ⟨hi ▸ hj, hA⟩
      · have h1 := (hmemM e).1 he
        have h2 := (hmemM e').1 he'
        refine Prod.ext h (Sum.inl_injective (β := Fin (n - k)) ?_)
        rw [← h1, ← h2, h]
      · have h1 := (hmemM e).1 he
        have h2 := (hmemM e').1 he'
        exact Prod.ext (hf (by rw [h1, h2, h])) h
    refine le_trans ?_ (le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ M, hmatch⟩))
    -- at most `n - k` buyers go to dummies
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => (f i).isLeft = true)
    have hr : (univ.filter fun i => ¬ (f i).isLeft = true).card ≤ n - k := by
      have h1 : (univ.filter fun i => ¬ (f i).isLeft = true).card
          ≤ ((∅ : Finset (Fin m)).disjSum (univ : Finset (Fin (n - k)))).card := by
        refine card_le_card_of_injOn f (fun i hi => ?_) hf.injOn
        have := (mem_filter.1 hi).2
        cases h : f i with
        | inl j => simp [h] at this
        | inr d => exact inr_mem_disjSum.2 (mem_univ _)
      simpa using h1
    have hl : (univ.filter fun i => (f i).isLeft = true).card ≤ M.card := by
      have h1 : (univ.filter fun i => (f i).isLeft = true) ⊆ M.image Prod.fst := by
        intro i hi
        obtain ⟨j, hj⟩ := Sum.isLeft_iff.1 (mem_filter.1 hi).2
        exact mem_image.2 ⟨(i, j), (hmemM _).2 hj, rfl⟩
      exact (card_le_card h1).trans card_image_le
    rw [card_univ, Fintype.card_fin] at hsplit
    omega

/-- With unit demands, unit link caps and survival indicators as capacities, the served demand is
the maximum matching size. -/
theorem matchingNumber_eq_served (N : Fin n → Finset (Fin m)) (A : Finset (Fin m)) :
    (matchingNumber N A : ℝ) = served N (fun _ => 1) (fun _ => 1) (survive A) := by
  rw [served_eq_minCut N _ (fun _ => zero_le_one) (fun j => by
    unfold survive; split_ifs <;> norm_num)]
  have : linkCap (fun _ : Fin n => (1 : ℝ)) (fun _ => 1) = fun _ => 1 := by
    funext i; simp [linkCap]
  rw [this, matchingNumber_eq_minCut]

/-! ## Random surviving sets -/

/-- The hypothesis on weights of surviving sets: for `a < b`, a set containing `a` but not `b`
is at most as likely as the set with `a` exchanged for `b`. -/
def RarelyStrongerWeights (w : Finset (Fin m) → ℝ) : Prop :=
  ∀ a b : Fin m, a < b → ∀ A : Finset (Fin m), a ∈ A → b ∉ A →
    w A ≤ w (A.map (Equiv.swap a b).toEmbedding)

lemma sum_weights_nonneg {w : Finset (Fin m) → ℝ} (hw : ∀ A, 0 ≤ w A)
    (hord : RarelyStrongerWeights w) {a b : Fin m} (hab : a < b) (d : Finset (Fin m) → ℝ)
    (h1 : ∀ A : Finset (Fin m), (b ∈ A → a ∈ A) → 0 ≤ d (A.map (Equiv.swap a b).toEmbedding))
    (h2 : ∀ A : Finset (Fin m), 0 ≤ d A + d (A.map (Equiv.swap a b).toEmbedding)) :
    0 ≤ ∑ A, w A * d A := by
  set τ : Finset (Fin m) → Finset (Fin m) := fun A => A.map (Equiv.swap a b).toEmbedding with hτ
  have hmem : ∀ A j, j ∈ τ A ↔ Equiv.swap a b j ∈ A := fun A j => by
    simp only [hτ, mem_map_equiv, Equiv.symm_swap]
  have hττ : ∀ A, τ (τ A) = A := fun A => by
    ext j; rw [hmem, hmem, Equiv.swap_apply_self]
  have hsum : ∑ A, w (τ A) * d (τ A) = ∑ A, w A * d A :=
    Equiv.sum_comp (Equiv.finsetCongr (Equiv.swap a b)) fun A => w A * d A
  have key : ∀ A, a ∈ A → b ∉ A → 0 ≤ w A * d A + w (τ A) * d (τ A) := by
    intro A ha hb
    have h3 : w A ≤ w (τ A) := hord a b hab A ha hb
    have h4 : 0 ≤ d (τ A) := h1 A fun _ => ha
    nlinarith [mul_nonneg (hw A) (h2 A), mul_nonneg (sub_nonneg.2 h3) h4]
  have hterm : ∀ A, 0 ≤ w A * d A + w (τ A) * d (τ A) := by
    intro A
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    rotate_left
    · exact key A ha hb
    · have := key (τ A) (by rw [hmem, Equiv.swap_apply_left]; exact hb)
        (by rw [hmem, Equiv.swap_apply_right]; exact ha)
      rw [hττ] at this
      linarith
    all_goals
      have hfix : τ A = A := by
        ext j
        rw [hmem]
        by_cases hja : j = a
        · subst hja; rw [Equiv.swap_apply_left]; simp [ha, hb]
        by_cases hjb : j = b
        · subst hjb; rw [Equiv.swap_apply_right]; simp [ha, hb]
        rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      have h : 0 ≤ d (τ A) := h1 A (by simp [ha, hb])
      rw [hfix] at h ⊢
      have := mul_nonneg (hw A) h
      linarith
  have := sum_nonneg fun A (_ : A ∈ univ) => hterm A
  rw [sum_add_distrib, hsum] at this
  linarith

/-- Surviving sets with weights satisfying `RarelyStrongerWeights`: every nondecreasing payoff of
the matching size has the smallest weighted sum for the nested network. -/
theorem weighted_matchingNumber_le (N : Fin n → Finset (Fin m)) (w : Finset (Fin m) → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hord : RarelyStrongerWeights w) (h : ℕ → ℝ) (hh : Monotone h) :
    ∑ A, w A * h (matchingNumber (nested fun i => (N i).card) A)
      ≤ ∑ A, w A * h (matchingNumber N A) := by
  refine shift_induction (fun M => ∑ A, w A * h (matchingNumber M A)) (fun M a b hab => ?_) N
  rw [← sub_nonneg, ← sum_sub_distrib]
  simp only [← mul_sub]
  have hs : ∀ A, survive (A.map (Equiv.swap a b).toEmbedding) = swapCap a b (survive A) := by
    intro A
    funext j
    simp only [survive, swapCap, mem_map_equiv, Equiv.symm_swap]
  have h1v : ∀ _i : Fin n, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  refine sum_weights_nonneg hw hord hab
    (fun A => h (matchingNumber M A) - h (matchingNumber (shift M a b) A)) ?_ ?_
  · intro A hA
    have hc : survive A b ≤ survive A a := by
      unfold survive
      split_ifs with h1 h2
      · rfl
      · exact absurd (hA h1) h2
      · exact zero_le_one
      · rfl
    refine sub_nonneg.2 (hh ?_)
    have := (shift_le M (fun _ => 1) h1v hab.ne hc).2
    rw [← hs, ← matchingNumber_eq_minCut, ← matchingNumber_eq_minCut] at this
    exact_mod_cast this
  · have main : ∀ A, survive A b ≤ survive A a →
        h (matchingNumber (shift M a b) A)
          + h (matchingNumber (shift M a b) (A.map (Equiv.swap a b).toEmbedding))
        ≤ h (matchingNumber M A) + h (matchingNumber M (A.map (Equiv.swap a b).toEmbedding)) := by
      intro A hc
      have h3 := shift_le M (fun _ => 1) h1v hab.ne hc
      have h4 := shift_le_max M (q := fun _ => 1) (v := fun _ => 1)
        (fun _ => ⟨1, by simp⟩) (fun _ => ⟨1, by simp⟩) (survive_zero_one A) hab.ne hc
      simp only [← hs, ← matchingNumber_eq_minCut] at h3 h4
      have hQP := hh (Nat.cast_le.1 h3.1)
      have hQQ := hh (Nat.cast_le.1 h3.2)
      rw [← Nat.cast_max, Nat.cast_le] at h4
      have hP := hh h4
      rcases le_total (matchingNumber M A)
        (matchingNumber M (A.map (Equiv.swap a b).toEmbedding)) with hle | hle
      · rw [max_eq_right hle] at hP
        linarith
      · rw [max_eq_left hle] at hP
        linarith
    intro A
    have goal : h (matchingNumber (shift M a b) A)
          + h (matchingNumber (shift M a b) (A.map (Equiv.swap a b).toEmbedding))
        ≤ h (matchingNumber M A) + h (matchingNumber M (A.map (Equiv.swap a b).toEmbedding)) := by
      rcases le_total (survive A b) (survive A a) with hc | hc
      · exact main A hc
      · have hc' : survive (A.map (Equiv.swap a b).toEmbedding) b
            ≤ survive (A.map (Equiv.swap a b).toEmbedding) a := by
          rw [hs, swapCap_left, swapCap_right]; exact hc
        have := main _ hc'
        have hinv : (A.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding = A := by
          ext j
          simp [mem_map_equiv]
        rw [hinv] at this
        linarith
    linarith

/-- Every exchangeable failure law: the weight of a surviving set depends only on its size. -/
theorem exchangeable_matchingNumber_le (N : Fin n → Finset (Fin m)) (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ℕ → ℝ) (hh : Monotone h) :
    ∑ A : Finset (Fin m), w A.card * h (matchingNumber (nested fun i => (N i).card) A)
      ≤ ∑ A : Finset (Fin m), w A.card * h (matchingNumber N A) :=
  weighted_matchingNumber_le N (fun A => w A.card) (fun _ => hw _)
    (fun _ _ _ _ _ _ => by simp only [card_map]; exact le_rfl) h hh

/-- Suppliers survive independently, supplier `j` with probability `p j`, nondecreasing in `j`
(for instance all equal). -/
theorem independent_matchingNumber_le (N : Fin n → Finset (Fin m)) (p : Fin m → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hp : Monotone p) (h : ℕ → ℝ) (hh : Monotone h) :
    ∑ A : Finset (Fin m), (∏ j, if j ∈ A then p j else 1 - p j)
        * h (matchingNumber (nested fun i => (N i).card) A)
      ≤ ∑ A : Finset (Fin m), (∏ j, if j ∈ A then p j else 1 - p j) * h (matchingNumber N A) := by
  have hf : ∀ (A : Finset (Fin m)) j, 0 ≤ if j ∈ A then p j else 1 - p j := fun A j => by
    split_ifs
    · exact hp0 j
    · exact sub_nonneg.2 (hp1 j)
  refine weighted_matchingNumber_le N (fun A => ∏ j, if j ∈ A then p j else 1 - p j)
    (fun A => prod_nonneg fun j _ => hf A j) (fun a b hab A ha hb => ?_) h hh
  have hsub : ({a, b} : Finset (Fin m)) ⊆ univ := subset_univ _
  simp only [← prod_sdiff hsub, prod_pair hab.ne]
  have hrest : ∏ j ∈ univ \ {a, b},
        (if j ∈ A.map (Equiv.swap a b).toEmbedding then p j else 1 - p j)
      = ∏ j ∈ univ \ {a, b}, if j ∈ A then p j else 1 - p j := by
    refine prod_congr rfl fun j hj => ?_
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hj
    simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.2.2]
  have ha' : a ∉ A.map (Equiv.swap a b).toEmbedding := by
    simpa [mem_map_equiv] using hb
  have hb' : b ∈ A.map (Equiv.swap a b).toEmbedding := by
    simpa [mem_map_equiv] using ha
  rw [hrest, ite_eq_left ha, ite_eq_right hb, ite_eq_right ha', ite_eq_left hb']
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hf A j)
  have := hp hab.le
  nlinarith

lemma sum_powersetCard_eq (k : ℕ) (f : Finset (Fin m) → ℝ) :
    ∑ A ∈ powersetCard k univ, f A
      = ∑ A : Finset (Fin m), (if A.card = k then 1 else 0) * f A := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, powersetCard_eq_filter, powerset_univ]

/-- **Core statement.** Over all `k`-element sets of surviving suppliers, the total size of the
maximum matchings is smallest for the nested network. -/
theorem sum_matchingNumber_le (N : Fin n → Finset (Fin m)) (k : ℕ) :
    ∑ A ∈ powersetCard k (univ : Finset (Fin m)),
        matchingNumber (nested fun i => (N i).card) A
      ≤ ∑ A ∈ powersetCard k (univ : Finset (Fin m)), matchingNumber N A := by
  have := exchangeable_matchingNumber_le N (fun l => if l = k then 1 else 0)
    (fun l => by split_ifs <;> norm_num) (fun l => (l : ℝ)) Nat.mono_cast
  rw [← sum_powersetCard_eq k fun A => (matchingNumber (nested fun i => (N i).card) A : ℝ),
    ← sum_powersetCard_eq k fun A => (matchingNumber N A : ℝ)] at this
  exact_mod_cast this

/-- Stronger form: also the number of `k`-element surviving sets that allow a matching of size at
least `t` is smallest for the nested network. -/
theorem card_le_matchingNumber_le (N : Fin n → Finset (Fin m)) (k t : ℕ) :
    ((powersetCard k (univ : Finset (Fin m))).filter
        fun A => t ≤ matchingNumber (nested fun i => (N i).card) A).card
      ≤ ((powersetCard k (univ : Finset (Fin m))).filter
        fun A => t ≤ matchingNumber N A).card := by
  have := exchangeable_matchingNumber_le N (fun l => if l = k then 1 else 0)
    (fun l => by split_ifs <;> norm_num) (fun l => if t ≤ l then 1 else 0) (fun l l' h => by
      dsimp only
      split_ifs with h1 h2
      · rfl
      · exact absurd (h1.trans h) h2
      · exact zero_le_one
      · rfl)
  rw [← sum_powersetCard_eq k
      fun A => if t ≤ matchingNumber (nested fun i => (N i).card) A then (1 : ℝ) else 0,
    ← sum_powersetCard_eq k fun A => if t ≤ matchingNumber N A then (1 : ℝ) else 0,
    sum_boole, sum_boole] at this
  exact_mod_cast this

/-! ## Random capacities -/

/-- The hypothesis on the law of the capacities: for `a < b`, every event on which
supplier `a` is stronger than supplier `b` is at most as likely as the same event with the two
capacities exchanged. -/
def RarelyStronger (μ : Measure (Fin m → ℝ)) : Prop :=
  ∀ a b : Fin m, a < b → ∀ E : Set (Fin m → ℝ), MeasurableSet E → E ⊆ {c | c b < c a} →
    μ E ≤ μ ((fun c j => c (Equiv.swap a b j)) '' E)

lemma measurable_swapCap (a b : Fin m) : Measurable (swapCap a b) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (Equiv.swap a b j)

/-- The exchange of two capacities as a measurable equivalence. -/
def swapEquiv (a b : Fin m) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.ofInvolutive (swapCap a b) (swapCap_swapCap a b) (measurable_swapCap a b)

lemma image_swapCap (a b : Fin m) (E : Set (Fin m → ℝ)) :
    swapCap a b '' E = swapCap a b ⁻¹' E :=
  congrFun (Set.image_eq_preimage_of_inverse (swapCap_swapCap a b) (swapCap_swapCap a b)) E

/-- Every exchangeable law satisfies the hypothesis. -/
theorem rarelyStronger_of_swap_invariant (μ : Measure (Fin m → ℝ))
    (h : ∀ a b : Fin m, μ.map (fun c j => c (Equiv.swap a b j)) = μ) : RarelyStronger μ := by
  intro a b _ E _ _
  have h' : μ.map (swapEquiv a b) = μ := h a b
  change μ E ≤ μ (swapCap a b '' E)
  rw [image_swapCap]
  change μ E ≤ μ (swapEquiv a b ⁻¹' E)
  rw [← (swapEquiv a b).map_apply, h']

/-- Integrating the pointwise inequalities against a law satisfying the hypothesis. -/
lemma integral_nonneg_of_rarelyStronger (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hμ : RarelyStronger μ) {a b : Fin m} (hab : a < b) (good : (Fin m → ℝ) → Prop)
    (hgood : ∀ᵐ c ∂μ, good c) (hswap : ∀ c, good c → good (swapCap a b c))
    (hmeas : MeasurableSet {c | good c}) (d : (Fin m → ℝ) → ℝ) (hd : Integrable d μ)
    (hds : Integrable (fun c => d (swapCap a b c)) μ)
    (h1 : ∀ c, good c → c b ≤ c a → 0 ≤ d (swapCap a b c))
    (h2 : ∀ c, good c → c b ≤ c a → 0 ≤ d c + d (swapCap a b c)) :
    0 ≤ ∫ c, d c ∂μ := by
  set A : Set (Fin m → ℝ) := {c | c b < c a} with hA
  set B : Set (Fin m → ℝ) := {c | c a < c b} with hB
  have hAm : MeasurableSet A := measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)
  have hBm : MeasurableSet B := measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  set e := swapEquiv a b with he
  have hBA : e ⁻¹' A = B := by
    ext c
    change swapCap a b c b < swapCap a b c a ↔ c a < c b
    rw [swapCap_left, swapCap_right]
  have hsub : B ⊆ Aᶜ := fun c (hc : c a < c b) (h : c b < c a) => absurd (hc.trans h) (lt_irrefl _)
  have hsplit : ∫ c, d c ∂μ
      = ∫ c in A, d c ∂μ + (∫ c in B, d c ∂μ + ∫ c in Bᶜ ∩ Aᶜ, d c ∂μ) := by
    rw [← integral_add_compl hAm hd, ← integral_add_compl hBm (hd.restrict (s := Aᶜ)),
      Measure.restrict_restrict_of_subset hsub, Measure.restrict_restrict hBm.compl]
  have htie : 0 ≤ ∫ c in Bᶜ ∩ Aᶜ, d c ∂μ := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' (hBm.compl.inter hAm.compl)]
    filter_upwards [hgood] with c hc hmem
    have heq : c a = c b := le_antisymm (not_lt.1 hmem.2) (not_lt.1 hmem.1)
    have := h1 c hc heq.ge
    rwa [swapCap_of_eq heq] at this
  have htrans : ∫ c in B, d c ∂μ = ∫ c in A, d (swapCap a b c) ∂(μ.map e) := by
    rw [setIntegral_map_equiv e, hBA]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    change d c = d (swapCap a b (swapCap a b c))
    rw [swapCap_swapCap]
  have hle : μ.restrict A ≤ (μ.map e).restrict A := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, e.map_apply]
    refine (hμ a b hab (s ∩ A) (hs.inter hAm) Set.inter_subset_right).trans_eq ?_
    exact congrArg μ (image_swapCap a b _)
  have hmono : ∫ c in A, d (swapCap a b c) ∂μ ≤ ∫ c in A, d (swapCap a b c) ∂(μ.map e) := by
    refine integral_mono_measure hle ?_ ?_
    · have hg : ∀ᵐ c ∂(μ.map e), good c := by
        rw [ae_map_iff e.measurable.aemeasurable hmeas]
        filter_upwards [hgood] with c hc using hswap c hc
      rw [Filter.EventuallyLE, ae_restrict_iff' hAm]
      filter_upwards [hg] with c hc hcA using h1 c hc (le_of_lt hcA)
    · refine Integrable.restrict ?_
      rw [integrable_map_equiv]
      refine hd.congr (ae_of_all _ fun c => ?_)
      change d c = d (swapCap a b (swapCap a b c))
      rw [swapCap_swapCap]
  have hfirst : 0 ≤ ∫ c in A, d c ∂μ + ∫ c in A, d (swapCap a b c) ∂μ := by
    rw [← integral_add hd.restrict hds.restrict]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' hAm]
    filter_upwards [hgood] with c hc hcA using h2 c hc (le_of_lt hcA)
  rw [hsplit, htrans]
  linarith

lemma measurable_minCut (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ) :
    Measurable (minCut N q v) := by
  refine Continuous.measurable ?_
  unfold minCut cut
  exact Continuous.finset_inf'_apply _ fun S _ => by fun_prop

lemma minCut_le_total (N : Fin n → Finset (Fin m)) (q v : Fin n → ℝ)
    (c : Fin m → ℝ) : minCut N q v c ≤ ∑ i, q i := by
  refine (inf'_le _ (mem_univ ∅)).trans ?_
  have : ∑ j : Fin m, min (c j) (∑ i ∈ (∅ : Finset (Fin n)).filter (fun i => j ∈ N i), v i) ≤ 0 :=
    sum_nonpos fun j _ => by simp
  simp only [cut, sdiff_empty]
  linarith

/-- Concavity and monotonicity turn the two inequalities into one for the payoff. -/
lemma concave_payoff {φ : ℝ → ℝ} (hm : MonotoneOn φ (Set.Ici 0))
    (hc : ConcaveOn ℝ (Set.Ici 0) φ) {P Q P' Q' : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP' : 0 ≤ P')
    (hQ' : 0 ≤ Q') (h1 : Q' ≤ P) (h2 : Q' ≤ Q) (h3 : P' + Q' ≤ P + Q) :
    φ P' + φ Q' ≤ φ P + φ Q := by
  rcases le_or_gt P' P with h | h
  · exact add_le_add (hm hP' hP h) (hm hQ' hQ h2)
  obtain ⟨D, hD, rfl⟩ : ∃ D, 0 < D ∧ P' = P + D := ⟨P' - P, by linarith, by ring⟩
  have hmid : φ (Q' + D) ≤ φ Q := hm (Set.mem_Ici.2 (by linarith)) hQ (by linarith)
  have hL : 0 < P + D - Q' := by linarith
  set l := D / (P + D - Q') with hl
  have hl0 : 0 ≤ l := div_nonneg hD.le hL.le
  have hl1 : 0 ≤ 1 - l := by
    rw [sub_nonneg, hl, div_le_one hL]; linarith
  have hlD : l * (P + D - Q') = D := div_mul_cancel₀ _ hL.ne'
  have c1 := hc.2 (Set.mem_Ici.2 hQ') (Set.mem_Ici.2 hP') hl1 hl0 (by ring)
  have c2 := hc.2 (Set.mem_Ici.2 hQ') (Set.mem_Ici.2 hP') hl0 hl1 (by ring)
  have e1 : (1 - l) • Q' + l • (P + D) = Q' + D := by
    simp only [smul_eq_mul]; linear_combination hlD
  have e2 : l • Q' + (1 - l) • (P + D) = P := by
    simp only [smul_eq_mul]; linear_combination -hlD
  rw [e1] at c1
  rw [e2] at c2
  simp only [smul_eq_mul] at c1 c2
  linarith

lemma minCut_nonneg (N : Fin n → Finset (Fin m)) {q v : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hv : ∀ i, 0 ≤ v i) {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) : 0 ≤ minCut N q v c :=
  le_inf' _ _ fun _ _ => add_nonneg (sum_nonneg fun i _ => hq i)
    (sum_nonneg fun j _ => le_min (hc j) (sum_nonneg fun i _ => hv i))

/-- A measurable bounded version of the payoff of the served demand. -/
lemma integrable_payoff_minCut (M : Fin n → Finset (Fin m)) {q v : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hm : MonotoneOn φ (Set.Ici 0)) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : Measurable f) : Integrable (fun c => φ (max (minCut M q v (f c)) 0)) μ := by
  have hmono : Monotone fun x => φ (max x 0) := fun x y h =>
    hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max h le_rfl)
  have h0 : (0 : ℝ) ≤ ∑ i, q i := sum_nonneg fun i _ => hq i
  refine Integrable.of_mem_Icc (φ 0) (φ (∑ i, q i))
    (hmono.measurable.comp ((measurable_minCut M q v).comp hf)).aemeasurable
    (ae_of_all _ fun c => ⟨?_, ?_⟩)
  · exact hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_max_right _ _)) (le_max_right _ _)
  · exact hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 h0)
      (max_le (minCut_le_total M q v (f c)) h0)

lemma payoff_served_ae_eq (M : Fin n → Finset (Fin m)) {q : Fin n → ℝ} (u : Fin n → ℝ≥0∞)
    (hq : ∀ i, 0 ≤ q i) (μ : Measure (Fin m → ℝ)) (hpos : ∀ᵐ c ∂μ, ∀ j, 0 ≤ c j)
    (φ : ℝ → ℝ) :
    (fun c => φ (served M q u c)) =ᵐ[μ]
      fun c => φ (max (minCut M q (linkCap q u) c) 0) := by
  filter_upwards [hpos] with c hc
  rw [served_eq_minCut M u hq hc, max_eq_left (minCut_nonneg M hq (linkCap_nonneg q u) hc)]

/-- The payoff of the served demand is integrable, so the integrals below are genuine ones. -/
theorem integrable_payoff_served (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ)
    (u : Fin n → ℝ≥0∞) (hq : ∀ i, 0 ≤ q i) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ c ∂μ, ∀ j, 0 ≤ c j) (φ : ℝ → ℝ) (hm : MonotoneOn φ (Set.Ici 0)) :
    Integrable (fun c => φ (served N q u c)) μ :=
  (integrable_payoff_minCut N hq μ hm measurable_id).congr
    (payoff_served_ae_eq N u hq μ hpos φ).symm

/-- One shift: replacing supplier `b` by the earlier supplier `a` never increases the expected
payoff. -/
theorem integral_served_shift_le (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ)
    (u : Fin n → ℝ≥0∞) (hq : ∀ i, 0 ≤ q i) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ c ∂μ, ∀ j, 0 ≤ c j) (hμ : RarelyStronger μ)
    (φ : ℝ → ℝ) (hm : MonotoneOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    {a b : Fin m} (hab : a < b) :
    ∫ c, φ (served (shift N a b) q u c) ∂μ ≤ ∫ c, φ (served N q u c) ∂μ := by
  rw [integral_congr_ae (payoff_served_ae_eq _ u hq μ hpos φ),
    integral_congr_ae (payoff_served_ae_eq _ u hq μ hpos φ)]
  set v := linkCap q u with hv
  have hv0 : ∀ i, 0 ≤ v i := linkCap_nonneg q u
  set G : (Fin n → Finset (Fin m)) → (Fin m → ℝ) → ℝ :=
    fun M c => φ (max (minCut M q v c) 0) with hG
  have hint : ∀ M, Integrable (G M) μ := fun M =>
    integrable_payoff_minCut M hq μ hm measurable_id
  have hints : ∀ M, Integrable (fun c => G M (swapCap a b c)) μ := fun M =>
    integrable_payoff_minCut M hq μ hm (measurable_swapCap a b)
  have hGeq : ∀ M c, (∀ j, 0 ≤ c j) → G M c = φ (minCut M q v c) := fun M c hc => by
    simp only [hG, max_eq_left (minCut_nonneg M hq hv0 hc)]
  change ∫ c, G (shift N a b) c ∂μ ≤ ∫ c, G N c ∂μ
  rw [← sub_nonneg, ← integral_sub (hint _) (hint _)]
  have hm' : MeasurableSet {c : Fin m → ℝ | ∀ j, 0 ≤ c j} := by
    have : {c : Fin m → ℝ | ∀ j, 0 ≤ c j} = ⋂ j, {c : Fin m → ℝ | 0 ≤ c j} := by
      ext c; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const (measurable_pi_apply j)
  refine integral_nonneg_of_rarelyStronger μ hμ hab (fun c => ∀ j, 0 ≤ c j) hpos
    (fun c hc j => hc _) hm' _ ((hint N).sub (hint _)) ((hints N).sub (hints _)) ?_ ?_
  · intro c hc hcab
    have hs : ∀ j, 0 ≤ swapCap a b c j := fun j => hc _
    rw [hGeq _ _ hs, hGeq _ _ hs, sub_nonneg]
    exact hm (Set.mem_Ici.2 (minCut_nonneg _ hq hv0 hs))
      (Set.mem_Ici.2 (minCut_nonneg _ hq hv0 hs)) (shift_le N q hv0 hab.ne hcab).2
  · intro c hc hcab
    have hs : ∀ j, 0 ≤ swapCap a b c j := fun j => hc _
    rw [hGeq _ _ hs, hGeq _ _ hs, hGeq _ _ hc, hGeq _ _ hc]
    have h := shift_le N q hv0 hab.ne hcab
    have := concave_payoff hm hconc (minCut_nonneg N hq hv0 hc) (minCut_nonneg N hq hv0 hs)
      (minCut_nonneg (shift N a b) hq hv0 hc) (minCut_nonneg (shift N a b) hq hv0 hs)
      h.1 h.2 (shift_add_le N q hv0 hab.ne hcab)
    linarith

/-- **General statement.** Random capacities satisfying `RarelyStronger`, any demands and link
caps, any nondecreasing concave payoff: the nested network is worst. -/
theorem integral_served_le (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞)
    (hq : ∀ i, 0 ≤ q i) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ c ∂μ, ∀ j, 0 ≤ c j) (hμ : RarelyStronger μ)
    (φ : ℝ → ℝ) (hm : MonotoneOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ) :
    ∫ c, φ (served (nested fun i => (N i).card) q u c) ∂μ
      ≤ ∫ c, φ (served N q u c) ∂μ :=
  shift_induction (fun M => ∫ c, φ (served M q u c) ∂μ)
    (fun M _ _ hab => integral_served_shift_le M q u hq μ hpos hμ φ hm hconc hab) N

/-- Deterministic capacities, weaker suppliers first: the nested network serves the least. -/
theorem served_nested_le_of_monotone (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ)
    (u : Fin n → ℝ≥0∞) (hq : ∀ i, 0 ≤ q i) (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hmono : Monotone c) :
    served (nested fun i => (N i).card) q u c ≤ served N q u c := by
  have hord : RarelyStronger (Measure.dirac c) := by
    intro a b hab E hE hsub
    have : c ∉ E := fun h => absurd (hsub h) (not_lt.2 (hmono hab.le))
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem this]
    exact zero_le
  have hpos : ∀ᵐ d ∂(Measure.dirac c), ∀ j, 0 ≤ d j := by
    rw [ae_dirac_eq]; exact hc
  have := integral_served_le N q u hq (Measure.dirac c) hpos hord id monotoneOn_id
    (concaveOn_id (convex_Ici 0))
  simpa using this

/-- **First-order stochastic dominance** for capacities `0` or `1`, integer demands and integer or
infinite link caps. -/
theorem measure_le_served_le (N : Fin n → Finset (Fin m)) (q : Fin n → ℝ) (u : Fin n → ℝ≥0∞)
    (hq : ∀ i, ∃ k : ℕ, q i = k) (hu : ∀ i, u i = ⊤ ∨ ∃ k : ℕ, u i = k)
    (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (h01 : ∀ᵐ c ∂μ, ∀ j, c j = 0 ∨ c j = 1) (hμ : RarelyStronger μ) (t : ℝ) :
    μ {c | t ≤ served (nested fun i => (N i).card) q u c} ≤ μ {c | t ≤ served N q u c} := by
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    obtain ⟨k, hk⟩ := hq i; rw [hk]; positivity
  set v := linkCap q u with hv
  have hv0 : ∀ i, 0 ≤ v i := linkCap_nonneg q u
  have hvn : ∀ i, ∃ k : ℕ, v i = k := by
    intro i
    obtain ⟨a, ha⟩ := hq i
    have hqa : ENNReal.ofReal (q i) = a := by rw [ha, ENNReal.ofReal_natCast]
    rcases hu i with h | ⟨k, hk⟩
    · exact ⟨a, by simp [hv, linkCap, h, hqa]⟩
    · refine ⟨min k a, ?_⟩
      have : min (k : ℝ≥0∞) (a : ℝ≥0∞) = ((min k a : ℕ) : ℝ≥0∞) := (Nat.mono_cast.map_min).symm
      rw [hv, linkCap, hk, hqa, this, ENNReal.toReal_natCast]
  set E : (Fin n → Finset (Fin m)) → Set (Fin m → ℝ) := fun M => {c | t ≤ minCut M q v c} with hE
  have hEm : ∀ M, MeasurableSet (E M) := fun M =>
    measurableSet_le measurable_const (measurable_minCut M q v)
  have hae : ∀ M, μ {c | t ≤ served M q u c} = μ (E M) := by
    intro M
    refine measure_congr ?_
    filter_upwards [h01] with c hc
    have hc0 : ∀ j, 0 ≤ c j := fun j => by rcases hc j with h | h <;> simp [h]
    change (t ≤ served M q u c) = (t ≤ minCut M q v c)
    rw [served_eq_minCut M u hq0 hc0]
  rw [hae, hae, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real (E _) ≤ μ.real (E _)
  rw [← integral_indicator_one (hEm _), ← integral_indicator_one (hEm _)]
  refine shift_induction (fun M => ∫ c, (E M).indicator 1 c ∂μ) (fun M a b hab => ?_) N
  have hint : ∀ M, Integrable ((E M).indicator (1 : (Fin m → ℝ) → ℝ)) μ := fun M =>
    (integrable_const (1 : ℝ)).indicator (hEm M)
  have hints : ∀ M, Integrable
      (fun c => (E M).indicator (1 : (Fin m → ℝ) → ℝ) (swapCap a b c)) μ := fun M =>
    (integrable_const (1 : ℝ)).indicator (measurable_swapCap a b (hEm M))
  rw [← sub_nonneg, ← integral_sub (hint _) (hint _)]
  have hm' : MeasurableSet {c : Fin m → ℝ | ∀ j, c j = 0 ∨ c j = 1} := by
    have : {c : Fin m → ℝ | ∀ j, c j = 0 ∨ c j = 1}
        = ⋂ j, ({c : Fin m → ℝ | c j = 0} ∪ {c : Fin m → ℝ | c j = 1}) := by
      ext c; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
  have hind : ∀ (M : Fin n → Finset (Fin m)) (c : Fin m → ℝ),
      (E M).indicator (1 : (Fin m → ℝ) → ℝ) c = if t ≤ minCut M q v c then 1 else 0 := by
    intro M c
    simp [hE, Set.indicator_apply]
  have hstep : Monotone fun x : ℝ => if t ≤ x then (1 : ℝ) else 0 := by
    intro x y h
    dsimp only
    split_ifs with h1 h2
    · rfl
    · exact absurd (h1.trans h) h2
    · exact zero_le_one
    · rfl
  refine integral_nonneg_of_rarelyStronger μ hμ hab (fun c => ∀ j, c j = 0 ∨ c j = 1) h01
    (fun c hc j => hc _) hm' _ ((hint M).sub (hint _)) ((hints M).sub (hints _)) ?_ ?_
  · intro c _ hcab
    rw [hind, hind, sub_nonneg]
    exact hstep (shift_le M q hv0 hab.ne hcab).2
  · intro c hc hcab
    rw [hind, hind, hind, hind]
    have h := shift_le M q hv0 hab.ne hcab
    have hmax := shift_le_max M hq hvn hc hab.ne hcab
    have hQP := hstep h.1
    have hQQ := hstep h.2
    have hP := hstep hmax
    dsimp only at hQP hQQ hP
    rcases le_total (minCut M q v c) (minCut M q v (swapCap a b c)) with hle | hle
    · rw [max_eq_right hle] at hP
      linarith
    · rw [max_eq_left hle] at hP
      linarith

end AppliedTheorems.NestedSuppliers
