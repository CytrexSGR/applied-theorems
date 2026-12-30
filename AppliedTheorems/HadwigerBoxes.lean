import Mathlib

/-!
Hadwiger's theorem for boxes: the intrinsic volumes are a basis of the space of continuous valuations on
boxes that are invariant under translations and coordinate permutations. The theorem for general convex
bodies is NOT proved here.
-/

namespace AppliedTheorems.HadwigerBoxes

section Main


open Finset MeasureTheory

variable {n : ℕ}

/-- A continuous valuation on boxes `Icc a b ⊆ ℝⁿ`, invariant under the rigid motions that
map boxes to boxes (translations and coordinate permutations). -/
structure BoxValuation (n : ℕ) where
  φ : Set (Fin n → ℝ) → ℝ
  val : ∀ a b c d : Fin n → ℝ, a ≤ b → c ≤ d →
    (∃ e f, e ≤ f ∧ Set.Icc a b ∪ Set.Icc c d = Set.Icc e f) →
    (Set.Icc a b ∩ Set.Icc c d).Nonempty →
    φ (Set.Icc a b ∪ Set.Icc c d) + φ (Set.Icc a b ∩ Set.Icc c d)
      = φ (Set.Icc a b) + φ (Set.Icc c d)
  trans : ∀ a b v : Fin n → ℝ, a ≤ b → φ (Set.Icc (a + v) (b + v)) = φ (Set.Icc a b)
  perm : ∀ (σ : Equiv.Perm (Fin n)) (a b : Fin n → ℝ), a ≤ b →
    φ (Set.Icc (a ∘ σ) (b ∘ σ)) = φ (Set.Icc a b)
  cont : ContinuousOn (fun x => φ (Set.Icc 0 x)) (Set.Ici 0)

/-- Side length of the projection of `K` to coordinate `i`. -/
noncomputable def width (K : Set (Fin n → ℝ)) (i : Fin n) : ℝ :=
  sSup ((fun x => x i) '' K) - sInf ((fun x => x i) '' K)

/-- The `k`-th intrinsic volume of a box: elementary symmetric polynomial of the side lengths. -/
noncomputable def V (k : ℕ) (K : Set (Fin n → ℝ)) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, width K i

lemma width_Icc {a b : Fin n → ℝ} (h : a ≤ b) (i : Fin n) : width (Set.Icc a b) i = b i - a i := by
  have : (fun x : Fin n → ℝ => x i) '' Set.Icc a b = Set.Icc (a i) (b i) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.1 i, hx.2 i⟩
    · intro t ht
      refine ⟨Function.update a i t, ⟨?_, ?_⟩, by simp⟩
      · intro j; rcases eq_or_ne j i with rfl | hj
        · simpa using ht.1
        · simp [hj]
      · intro j; rcases eq_or_ne j i with rfl | hj
        · simpa using ht.2
        · simpa [hj] using h j
  unfold width
  rw [this, csSup_Icc (h i), csInf_Icc (h i)]

lemma V_Icc (k : ℕ) {a b : Fin n → ℝ} (h : a ≤ b) :
    V k (Set.Icc a b) = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, (b i - a i) := by
  unfold V; simp_rw [width_Icc h]

/-- If the union of two overlapping boxes is a box, they are nested or differ in only one
coordinate. -/
lemma union_box {a b c d e f : Fin n → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hu : Set.Icc a b ∪ Set.Icc c d = Set.Icc e f) :
    Set.Icc c d ⊆ Set.Icc a b ∨ Set.Icc a b ⊆ Set.Icc c d ∨
      ∃ i₀, ∀ i, i ≠ i₀ → a i = c i ∧ b i = d i := by
  by_cases h1 : ∀ i, a i ≤ c i ∧ d i ≤ b i
  · exact Or.inl (Set.Icc_subset_Icc (fun i => (h1 i).1) (fun i => (h1 i).2))
  by_cases h2 : ∀ i, c i ≤ a i ∧ b i ≤ d i
  · exact Or.inr (Or.inl (Set.Icc_subset_Icc (fun i => (h2 i).1) (fun i => (h2 i).2)))
  refine Or.inr (Or.inr ?_)
  have key : ∀ i j, ¬(a i ≤ c i ∧ d i ≤ b i) → ¬(c j ≤ a j ∧ b j ≤ d j) → i = j := by
    intro i j hi hj
    by_contra hij
    have ha : a ∈ Set.Icc e f := hu ▸ Or.inl ⟨le_refl _, hab⟩
    have hb : b ∈ Set.Icc e f := hu ▸ Or.inl ⟨hab, le_refl _⟩
    have hc : c ∈ Set.Icc e f := hu ▸ Or.inr ⟨le_refl _, hcd⟩
    have hd : d ∈ Set.Icc e f := hu ▸ Or.inr ⟨hcd, le_refl _⟩
    obtain ⟨s, hs, hsout⟩ : ∃ s, (s = c i ∨ s = d i) ∧ (s < a i ∨ b i < s) := by
      rcases not_and_or.1 hi with h | h
      · exact ⟨c i, Or.inl rfl, Or.inl (not_le.1 h)⟩
      · exact ⟨d i, Or.inr rfl, Or.inr (not_le.1 h)⟩
    obtain ⟨t, ht, htout⟩ : ∃ t, (t = a j ∨ t = b j) ∧ (t < c j ∨ d j < t) := by
      rcases not_and_or.1 hj with h | h
      · exact ⟨a j, Or.inl rfl, Or.inl (not_le.1 h)⟩
      · exact ⟨b j, Or.inr rfl, Or.inr (not_le.1 h)⟩
    set p : Fin n → ℝ := Function.update (Function.update a i s) j t with hp
    have hpj : p j = t := by simp [hp]
    have hpi : p i = s := by simp [hp, hij]
    have hpk : ∀ k, k ≠ i → k ≠ j → p k = a k := fun k h1 h2 => by simp [hp, h1, h2]
    have hpm : p ∈ Set.Icc e f := by
      constructor <;> intro k <;> rcases eq_or_ne k j with rfl | hkj
      · rw [hpj]; rcases ht with rfl | rfl
        exacts [ha.1 k, hb.1 k]
      · rcases eq_or_ne k i with rfl | hki
        · rw [hpi]; rcases hs with rfl | rfl
          exacts [hc.1 k, hd.1 k]
        · rw [hpk k hki hkj]; exact ha.1 k
      · rw [hpj]; rcases ht with rfl | rfl
        exacts [ha.2 k, hb.2 k]
      · rcases eq_or_ne k i with rfl | hki
        · rw [hpi]; rcases hs with rfl | rfl
          exacts [hc.2 k, hd.2 k]
        · rw [hpk k hki hkj]; exact ha.2 k
    rw [← hu] at hpm
    rcases hpm with h | h
    · have h1 := h.1 i; have h2 := h.2 i; rw [hpi] at h1 h2
      rcases hsout with h | h <;> linarith
    · have h1 := h.1 j; have h2 := h.2 j; rw [hpj] at h1 h2
      rcases htout with h | h <;> linarith
  obtain ⟨i, hi⟩ := not_forall.1 h1
  obtain ⟨j, hj⟩ := not_forall.1 h2
  refine ⟨i, fun k hk => ?_⟩
  have A : a k ≤ c k ∧ d k ≤ b k := by
    by_contra h
    exact hk ((key k j h hj).trans (key i j hi hj).symm)
  have B : c k ≤ a k ∧ b k ≤ d k := by
    by_contra h
    exact hk (key i k hi h).symm
  exact ⟨le_antisymm A.1 B.1, le_antisymm B.2 A.2⟩

lemma V_val (k : ℕ) (a b c d : Fin n → ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hu : ∃ e f, e ≤ f ∧ Set.Icc a b ∪ Set.Icc c d = Set.Icc e f)
    (hne : (Set.Icc a b ∩ Set.Icc c d).Nonempty) :
    V k (Set.Icc a b ∪ Set.Icc c d) + V k (Set.Icc a b ∩ Set.Icc c d)
      = V k (Set.Icc a b) + V k (Set.Icc c d) := by
  obtain ⟨e, f, hef, hu⟩ := hu
  rcases union_box hab hcd hu with h | h | ⟨i₀, h⟩
  · rw [Set.union_eq_self_of_subset_right h, Set.inter_eq_self_of_subset_right h]
  · rw [Set.union_eq_self_of_subset_left h, Set.inter_eq_self_of_subset_left h, add_comm]
  have hI : Set.Icc a b ∩ Set.Icc c d = Set.Icc (a ⊔ c) (b ⊓ d) := Set.Icc_inter_Icc
  have hIle : a ⊔ c ≤ b ⊓ d := by
    obtain ⟨x, hx⟩ := hne
    rw [hI] at hx
    exact hx.1.trans hx.2
  have hU : Set.Icc a b ∪ Set.Icc c d = Set.Icc (a ⊓ c) (b ⊔ d) := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (Set.Icc_subset_Icc inf_le_left le_sup_left)
        (Set.Icc_subset_Icc inf_le_right le_sup_right)
    · rw [hu]
      have ha : a ∈ Set.Icc e f := hu ▸ Or.inl ⟨le_refl _, hab⟩
      have hb : b ∈ Set.Icc e f := hu ▸ Or.inl ⟨hab, le_refl _⟩
      have hc : c ∈ Set.Icc e f := hu ▸ Or.inr ⟨le_refl _, hcd⟩
      have hd : d ∈ Set.Icc e f := hu ▸ Or.inr ⟨hcd, le_refl _⟩
      exact Set.Icc_subset_Icc (le_inf ha.1 hc.1) (sup_le hb.2 hd.2)
  have hUle : a ⊓ c ≤ b ⊔ d := inf_le_left.trans (hab.trans le_sup_left)
  rw [hU, hI, V_Icc k hUle, V_Icc k hIle, V_Icc k hab, V_Icc k hcd, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have other : ∀ i, i ≠ i₀ → (b ⊔ d) i - (a ⊓ c) i = b i - a i ∧
      (b ⊓ d) i - (a ⊔ c) i = b i - a i ∧ d i - c i = b i - a i := by
    intro i hi
    obtain ⟨h1, h2⟩ := h i hi
    simp [h1, h2]
  by_cases hS : i₀ ∈ S
  · have split : ∀ g : Fin n → ℝ, (∀ i, i ≠ i₀ → g i = b i - a i) →
        ∏ i ∈ S, g i = g i₀ * ∏ i ∈ S.erase i₀, (b i - a i) := by
      intro g hg
      rw [← mul_prod_erase S g hS]
      congr 1
      exact prod_congr rfl fun i hi => hg i (mem_erase.1 hi).1
    rw [split _ (fun i hi => (other i hi).1), split _ (fun i hi => (other i hi).2.1),
      split (fun i => b i - a i) (fun i _ => rfl), split _ (fun i hi => (other i hi).2.2),
      ← add_mul, ← add_mul]
    congr 1
    simp only [Pi.sup_apply, Pi.inf_apply]
    linear_combination max_add_min (b i₀) (d i₀) - max_add_min (a i₀) (c i₀)
  · have ne : ∀ i ∈ S, i ≠ i₀ := fun i hi e => hS (e ▸ hi)
    rw [prod_congr rfl fun i hi => (other i (ne i hi)).1,
      prod_congr rfl fun i hi => (other i (ne i hi)).2.1,
      prod_congr rfl fun i hi => (other i (ne i hi)).2.2]

/-- Each intrinsic volume is an invariant continuous valuation. -/
noncomputable def Vval (n k : ℕ) : BoxValuation n where
  φ := V k
  val := V_val k
  trans a b v h := by
    rw [V_Icc k h, V_Icc k (by gcongr)]
    simp
  perm σ a b h := by
    rw [V_Icc k h, V_Icc k (show a ∘ σ ≤ b ∘ σ from fun i => h (σ i))]
    refine sum_bij' (fun S _ => S.map σ.toEmbedding) (fun S _ => S.map σ.symm.toEmbedding)
      (fun S hS => by simpa [mem_powersetCard] using (mem_powersetCard.1 hS).2)
      (fun S hS => by simpa [mem_powersetCard] using (mem_powersetCard.1 hS).2)
      (fun S _ => by ext; simp) (fun S _ => by ext; simp) (fun S _ => ?_)
    rw [prod_map]
    rfl
  cont := by
    refine ContinuousOn.congr (f := fun x : Fin n → ℝ =>
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, x i) (by fun_prop) fun x hx => ?_
    rw [V_Icc k hx]
    simp

lemma additive_linear (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Ici 0))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t) (s : ℝ) (hs : 0 ≤ s) :
    g s = s * g 1 := by
  have g0 : g 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    rw [add_zero] at this; linarith
  set G : ℝ → ℝ := fun x => g (max x 0) - g (max (-x) 0) with hG
  have Gsplit : ∀ x p q : ℝ, 0 ≤ p → 0 ≤ q → x = p - q → G x = g p - g q := by
    intro x p q hp hq h
    have a := le_max_right x 0
    have b := le_max_right (-x) 0
    have e : max x 0 + q = p + max (-x) 0 := by
      have : max x 0 - max (-x) 0 = x := by
        rcases le_total 0 x with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linarith
    have := congrArg g e
    rw [hadd _ _ a hq, hadd _ _ hp b] at this
    simp only [hG]; linarith
  have Gadd : ∀ x y, G (x + y) = G x + G y := by
    intro x y
    have h : x + y = (max x 0 + max y 0) - (max (-x) 0 + max (-y) 0) := by
      have : ∀ z : ℝ, max z 0 - max (-z) 0 = z := by
        intro z
        rcases le_total 0 z with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linear_combination -(this x) - (this y)
    rw [Gsplit (x + y) _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _)) h,
      hadd _ _ (le_max_right _ _) (le_max_right _ _),
      hadd _ _ (le_max_right _ _) (le_max_right _ _)]
    simp only [hG]; ring
  have Gc : Continuous G := by
    have h1 : Continuous fun x : ℝ => g (max x 0) :=
      hc.comp_continuous (by fun_prop) fun x => le_max_right x 0
    have h2 : Continuous fun x : ℝ => g (max (-x) 0) :=
      hc.comp_continuous (by fun_prop) fun x => le_max_right (-x) 0
    exact h1.sub h2
  have Gs : ∀ x, 0 ≤ x → G x = g x := by
    intro x hx
    rw [Gsplit x x 0 hx le_rfl (by ring), g0, sub_zero]
  have := map_real_smul (AddMonoidHom.mk' G Gadd) Gc s 1
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one] at this
  rw [← Gs s hs, ← Gs 1 zero_le_one]
  exact this

namespace BoxValuation

variable (μ : BoxValuation n)

def f (x : Fin n → ℝ) : ℝ := μ.φ (Set.Icc 0 x)

lemma update_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Function.update x i s := by
  intro j
  rcases eq_or_ne j i with rfl | h
  · simpa using hs
  · simpa [h] using hx j

/-- The valuation property makes `f` affine in every side length. -/
lemma affine {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    μ.f (Function.update x i s)
      = μ.f (Function.update x i 0)
        + s * (μ.f (Function.update x i 1) - μ.f (Function.update x i 0)) := by
  set g : ℝ → ℝ := fun s => μ.f (Function.update x i s) - μ.f (Function.update x i 0) with hg
  have gc : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine μ.cont.comp ?_ fun s hs => update_nonneg hx i hs
    exact ((continuous_const (y := x)).update i continuous_id).continuousOn
  have gadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t := by
    intro s t hs ht
    set K1 := Function.update x i s with hK1
    set L0 := Function.update (0 : Fin n → ℝ) i s with hL0
    set L1 := Function.update x i (s + t) with hL1
    have h01 : (0 : Fin n → ℝ) ≤ K1 := update_nonneg hx i hs
    have h02 : L0 ≤ L1 := by
      intro j
      rcases eq_or_ne j i with rfl | h
      · simp [hL0, hL1]; linarith
      · simpa [hL0, hL1, h] using hx j
    have h03 : (0 : Fin n → ℝ) ≤ L1 := update_nonneg hx i (add_nonneg hs ht)
    have h04 : L0 ≤ K1 := by
      intro j
      rcases eq_or_ne j i with rfl | h
      · simp [hL0, hK1]
      · simpa [hL0, hK1, h] using hx j
    have h05 : (0 : Fin n → ℝ) ≤ L0 := update_nonneg le_rfl i hs
    have hU : Set.Icc 0 K1 ∪ Set.Icc L0 L1 = Set.Icc 0 L1 := by
      apply Set.Subset.antisymm
      · refine Set.union_subset (Set.Icc_subset_Icc le_rfl ?_) (Set.Icc_subset_Icc h05 le_rfl)
        intro j
        rcases eq_or_ne j i with rfl | h
        · simp [hK1, hL1, ht]
        · simp [hK1, hL1, h]
      · intro y hy
        rcases le_total (y i) s with h | h
        · refine Or.inl ⟨hy.1, fun j => ?_⟩
          rcases eq_or_ne j i with rfl | hj
          · simpa [hK1] using h
          · simpa [hK1, hL1, hj] using hy.2 j
        · refine Or.inr ⟨fun j => ?_, hy.2⟩
          rcases eq_or_ne j i with rfl | hj
          · simpa [hL0] using h
          · simpa [hL0, hj] using hy.1 j
    have hI : Set.Icc 0 K1 ∩ Set.Icc L0 L1 = Set.Icc L0 K1 := by
      rw [Set.Icc_inter_Icc, sup_eq_right.2 h05]
      congr 1
      refine inf_eq_left.2 fun j => ?_
      rcases eq_or_ne j i with rfl | h
      · simp [hK1, hL1, ht]
      · simp [hK1, hL1, h]
    have v := μ.val 0 K1 L0 L1 h01 h02 ⟨0, L1, h03, hU⟩ ⟨K1, by rw [hI]; exact ⟨h04, le_rfl⟩⟩
    rw [hU, hI] at v
    have t1 : μ.φ (Set.Icc L0 K1) = μ.f (Function.update x i 0) := by
      have := μ.trans 0 (Function.update x i 0) L0 (update_nonneg hx i le_rfl)
      have e1 : (0 : Fin n → ℝ) + L0 = L0 := zero_add _
      have e2 : Function.update x i 0 + L0 = K1 := by
        funext j
        rcases eq_or_ne j i with rfl | h
        · simp [hL0, hK1]
        · simp [hL0, hK1, h]
      rw [e1, e2] at this
      exact this
    have t2 : μ.φ (Set.Icc L0 L1) = μ.f (Function.update x i t) := by
      have := μ.trans 0 (Function.update x i t) L0 (update_nonneg hx i ht)
      have e1 : (0 : Fin n → ℝ) + L0 = L0 := zero_add _
      have e2 : Function.update x i t + L0 = L1 := by
        funext j
        rcases eq_or_ne j i with rfl | h
        · simp [hL0, hL1, add_comm]
        · simp [hL0, hL1, h]
      rw [e1, e2] at this
      exact this
    rw [t1, t2] at v
    simp only [hg]
    change μ.f L1 + _ = μ.f K1 + _ at v
    rw [← hK1, ← hL1]
    linarith
  have := additive_linear g gc gadd s hs
  simp only [hg] at this
  linarith

/-- `x` with the coordinates in `T` replaced by the indicator of `R`. -/
def z (x : Fin n → ℝ) (T R : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ T then (if i ∈ R then 1 else 0) else x i

lemma expand (T : Finset (Fin n)) (x : Fin n → ℝ) (hx : 0 ≤ x) :
    μ.f x = ∑ S ∈ T.powerset, (∏ i ∈ S, x i) *
      ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card - R.card) * μ.f (z x T R) := by
  induction T using Finset.induction generalizing x with
  | empty =>
    have : z x ∅ ∅ = x := by funext i; simp [z]
    simp [this]
  | insert i T hi ih =>
    have a := μ.affine hx i (hx i)
    rw [Function.update_eq_self] at a
    rw [a, ih _ (update_nonneg hx i le_rfl), ih _ (update_nonneg hx i zero_le_one),
      sum_powerset_insert hi]
    have prodS : ∀ (s : ℝ), ∀ S ∈ T.powerset,
        ∏ j ∈ S, Function.update x i s j = ∏ j ∈ S, x j := by
      intro s S hS
      refine prod_congr rfl fun j hj => Function.update_of_ne ?_ _ _
      rintro rfl; exact hi (mem_powerset.1 hS hj)
    have z0 : ∀ R, R ⊆ T → z (Function.update x i 0) T R = z x (insert i T) R := by
      intro R hR
      funext j
      rcases eq_or_ne j i with rfl | h
      · have : j ∉ R := fun h => hi (hR h)
        simp [z, hi, this]
      · simp [z, h]
    have z1 : ∀ R, R ⊆ T → z (Function.update x i 1) T R = z x (insert i T) (insert i R) := by
      intro R hR
      funext j
      rcases eq_or_ne j i with rfl | h
      · simp [z, hi]
      · simp [z, h]
    have A : ∀ s : ℝ, ∀ W : Finset (Fin n) → Finset (Fin n),
        (∀ R, R ⊆ T → z (Function.update x i s) T R = z x (insert i T) (W R)) →
        (∑ S ∈ T.powerset, (∏ j ∈ S, Function.update x i s j) *
          ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card - R.card) * μ.f (z (Function.update x i s) T R))
        = ∑ S ∈ T.powerset, (∏ j ∈ S, x j) *
          ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card - R.card) * μ.f (z x (insert i T) (W R)) := by
      intro s W hW
      refine sum_congr rfl fun S hS => ?_
      rw [prodS s S hS]
      congr 1
      refine sum_congr rfl fun R hR => ?_
      rw [hW R ((mem_powerset.1 hR).trans (mem_powerset.1 hS))]
    rw [A 0 id z0, A 1 (insert i) z1, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
    rw [prod_insert hiS, sum_powerset_insert hiS, card_insert_of_notMem hiS]
    have B : ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card + 1 - R.card) * μ.f (z x (insert i T) R)
        = -∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card - R.card) * μ.f (z x (insert i T) R) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun R hR => ?_
      have := card_le_card (mem_powerset.1 hR)
      rw [Nat.sub_add_comm this, pow_succ]; ring
    have C' : ∑ R ∈ S.powerset,
          (-1 : ℝ) ^ (S.card + 1 - (insert i R).card) * μ.f (z x (insert i T) (insert i R))
        = ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S.card - R.card) * μ.f (z x (insert i T) (insert i R)) := by
      refine sum_congr rfl fun R hR => ?_
      rw [card_insert_of_notMem (fun h => hiS (mem_powerset.1 hR h)), Nat.add_sub_add_right]
    rw [B, C']
    simp only [id]
    ring

/-- Indicator vector of a set of coordinates. -/
def ind (R : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ R then 1 else 0

lemma ind_symm (R R' : Finset (Fin n)) (h : R.card = R'.card) : μ.f (ind R) = μ.f (ind R') := by
  have e1 : Fintype.card {i // i ∈ R'} = Fintype.card {i // i ∈ R} := by simp [h]
  let e := Fintype.equivOfCardEq e1
  set σ : Equiv.Perm (Fin n) := e.extendSubtype with hσ
  have key : ∀ i, σ i ∈ R ↔ i ∈ R' := by
    intro i
    constructor
    · intro hi
      by_contra h'
      exact e.extendSubtype_not_mem i h' hi
    · intro hi; exact e.extendSubtype_mem i hi
  have : ind R ∘ σ = ind R' := by
    funext i
    simp only [ind, Function.comp, key]
  have h0 : (0 : Fin n → ℝ) ≤ ind R := fun i => by
    simp only [ind, Pi.zero_apply]; split_ifs <;> norm_num
  have p := μ.perm σ 0 (ind R) h0
  unfold f
  rw [← p, this]
  rfl

/-- Hadwiger for boxes, spanning part. -/
theorem spanning : ∃ c : ℕ → ℝ, ∀ a b : Fin n → ℝ, a ≤ b →
    μ.φ (Set.Icc a b) = ∑ k ∈ range (n + 1), c k * V k (Set.Icc a b) := by
  have pick : ∀ k, k ≤ n → ∃ R : Finset (Fin n), R.card = k := by
    intro k hk
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa)
    exact ⟨R, hR⟩
  set h : ℕ → ℝ := fun k => if hk : k ≤ n then μ.f (ind (pick k hk).choose) else 0 with hh
  have hR : ∀ R : Finset (Fin n), μ.f (ind R) = h R.card := by
    intro R
    have hk : R.card ≤ n := by simpa using card_le_univ R
    simp only [hh, dif_pos hk]
    exact μ.ind_symm _ _ (pick R.card hk).choose_spec.symm
  refine ⟨fun k => ∑ R ∈ (range k).powerset, (-1 : ℝ) ^ (k - R.card) * h R.card, fun a b hab => ?_⟩
  have hx : 0 ≤ b - a := sub_nonneg.2 hab
  have t : μ.φ (Set.Icc a b) = μ.f (b - a) := by
    have := μ.trans 0 (b - a) a hx
    rw [zero_add, sub_add_cancel] at this
    exact this
  rw [t, μ.expand univ _ hx, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [V_Icc k hab, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSc := (mem_powersetCard.1 hS).2
  have z' : ∀ R, z (b - a) univ R = ind R := by
    intro R; funext i; simp [z, ind]
  simp_rw [z', hR]
  rw [mul_comm]
  congr 1
  rw [sum_powerset_apply_card (fun m => (-1 : ℝ) ^ (S.card - m) * h m),
    sum_powerset_apply_card (fun m => (-1 : ℝ) ^ (k - m) * h m), card_range, hSc]

end BoxValuation

/-- Hadwiger's theorem for boxes: every invariant continuous valuation has exactly one coefficient
vector with respect to the intrinsic volumes `V 0, …, V n`. -/
theorem hadwiger_boxes (μ : BoxValuation n) :
    ∃! c : Fin (n + 1) → ℝ, ∀ a b : Fin n → ℝ, a ≤ b →
      μ.φ (Set.Icc a b) = ∑ k : Fin (n + 1), c k * (Vval n k).φ (Set.Icc a b) := by
  obtain ⟨c, hc⟩ := μ.spanning
  refine ⟨fun k => c k, fun a b h => ?_, fun c' hc' => ?_⟩
  · rw [hc a b h, ← Fin.sum_univ_eq_sum_range (fun k => c k * V k (Set.Icc a b))]
    rfl
  set d : Fin (n + 1) → ℝ := fun k => c' k - c k with hd
  have hz : ∀ t : ℝ, 0 ≤ t → ∑ k : Fin (n + 1), d k * (n.choose k * t ^ (k : ℕ)) = 0 := by
    intro t ht
    have hle : (0 : Fin n → ℝ) ≤ fun _ => t := fun _ => ht
    have hV : ∀ k : ℕ, V k (Set.Icc (0 : Fin n → ℝ) fun _ => t) = n.choose k * t ^ k := by
      intro k
      rw [V_Icc k hle]
      simp only [Pi.zero_apply, sub_zero, prod_const]
      rw [sum_congr rfl (g := fun _ => t ^ k) fun S hS => by rw [(mem_powersetCard.1 hS).2],
        sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 := hc' 0 _ hle
    have e2 := hc 0 _ hle
    rw [← Fin.sum_univ_eq_sum_range (fun k => c k * V k _)] at e2
    have : ∑ k : Fin (n + 1), c' k * V (k : ℕ) (Set.Icc (0 : Fin n → ℝ) fun _ => t)
        = ∑ k : Fin (n + 1), c k * V (k : ℕ) (Set.Icc (0 : Fin n → ℝ) fun _ => t) :=
      e1.symm.trans e2
    simp only [hV] at this
    simp only [hd, sub_mul, sum_sub_distrib, this, sub_self]
  set p : Polynomial ℝ := ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ) (d k * n.choose k) with hp
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ((Set.Ici_infinite (0:ℝ)).mono fun t ht => ?_)
    show p.eval t = 0
    rw [hp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact hz t ht
  funext k
  have := congrArg (fun q => Polynomial.coeff q (k : ℕ)) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
    sum_ite_eq', mem_univ, if_true, Polynomial.coeff_zero] at this
  have hch : (n.choose k : ℝ) ≠ 0 := by
    have := Nat.choose_pos (Nat.lt_succ_iff.1 k.isLt)
    positivity
  have := (mul_eq_zero.1 this).resolve_right hch
  exact sub_eq_zero.1 this

/-- The two endpoints of the basis: `V 0` is the Euler characteristic of a (nonempty, convex)
box, `V n` is its volume. -/
theorem endpoints (a b : Fin n → ℝ) (h : a ≤ b) :
    V 0 (Set.Icc a b) = 1 ∧ V n (Set.Icc a b) = (volume (Set.Icc a b)).toReal := by
  constructor
  · simp [V]
  · have : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      conv_lhs => arg 1; rw [show n = (univ : Finset (Fin n)).card by simp]
      exact powersetCard_self _
    rw [V_Icc n h, this, sum_singleton, Real.volume_Icc_pi_toReal h]

end Main

end AppliedTheorems.HadwigerBoxes
