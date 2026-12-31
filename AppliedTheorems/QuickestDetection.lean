import Mathlib

/-!
Shiryaev's quickest change detection, finite horizon, finite observation alphabet: thresholds on the
posterior that depend on the remaining time minimise P(false alarm) + c E[delay] among all non-randomised
stopping rules that see only the observations. The expected cost is defined by its backward recursion.
The infinite horizon with its constant threshold is not treated.
-/

namespace AppliedTheorems.QuickestDetection

open scoped BigOperators

section Stopping

variable {S Y : Type} [Fintype S] [Fintype Y]
variable (P : S → S → ℝ) (B : S → Y → ℝ) (g h : S → ℝ)

/-- Expected cost of the stopping rule `σ` (sees the observation history only), with `n` periods
left, history `H` and hidden regime `x`: `g` on stopping, `h` per period of waiting. -/
noncomputable def cost (σ : List Y → Bool) : ℕ → List Y → S → ℝ
  | 0, _, x => g x
  | n+1, H, x => if σ H then g x
      else h x + ∑ x', P x x' * ∑ y, B x' y * cost σ n (H ++ [y]) x'

/-- Unnormalised Bayes filter. -/
def filt (α : S → ℝ) (y : Y) : S → ℝ := fun x' => (∑ x, α x * P x x') * B x' y

/-- Dynamic programme on the belief. -/
noncomputable def val : ℕ → (S → ℝ) → ℝ
  | 0, α => ∑ x, α x * g x
  | n+1, α => min (∑ x, α x * g x) (∑ x, α x * h x + ∑ y, val n (filt P B α y))

def belief (α0 : S → ℝ) (H : List Y) : S → ℝ := H.foldl (filt P B) α0

lemma belief_snoc (α0 : S → ℝ) (H : List Y) (y : Y) :
    belief P B α0 (H ++ [y]) = filt P B (belief P B α0 H) y := by
  simp [belief, List.foldl_append]

lemma cont_eq (σ : List Y → Bool) (n : ℕ) (H : List Y) (α : S → ℝ) :
    ∑ x, α x * (h x + ∑ x', P x x' * ∑ y, B x' y * cost P B g h σ n (H ++ [y]) x')
      = ∑ x, α x * h x + ∑ y, ∑ x', filt P B α y x' * cost P B g h σ n (H ++ [y]) x' := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [filt, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

lemma filt_nonneg (hP : ∀ x x', 0 ≤ P x x') (hB : ∀ x y, 0 ≤ B x y) (α : S → ℝ)
    (hα : ∀ x, 0 ≤ α x) (y : Y) (x' : S) : 0 ≤ filt P B α y x' :=
  mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hα x) (hP x x')) (hB x' y)

/-- No stopping rule that uses only the observed history beats the dynamic programme. -/
theorem value_lower_bound (hP : ∀ x x', 0 ≤ P x x') (hB : ∀ x y, 0 ≤ B x y)
    (σ : List Y → Bool) (n : ℕ) (H : List Y) (α : S → ℝ) (hα : ∀ x, 0 ≤ α x) :
    val P B g h n α ≤ ∑ x, α x * cost P B g h σ n H x := by
  induction n generalizing H α with
  | zero => simp [val, cost]
  | succ n ih =>
    simp only [val, cost]
    split_ifs
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      rw [cont_eq]
      gcongr with y
      exact ih _ _ (filt_nonneg P B hP hB α hα y)

/-- The rule "stop as soon as stopping is no worse than the value of going on". -/
noncomputable def optRule (α0 : S → ℝ) (N : ℕ) (H : List Y) : Bool :=
  decide (∑ x, belief P B α0 H x * g x ≤ ∑ x, belief P B α0 H x * h x +
    ∑ y, val P B g h (N - H.length - 1) (filt P B (belief P B α0 H) y))

/-- That rule (a function of the filtered belief and the remaining time) attains the value. -/
theorem value_attained (α0 : S → ℝ) (N n : ℕ) (H : List Y) (hn : n + H.length = N) :
    ∑ x, belief P B α0 H x * cost P B g h (optRule P B g h α0 N) n H x
      = val P B g h n (belief P B α0 H) := by
  induction n generalizing H with
  | zero => simp [val, cost]
  | succ n ih =>
    have e : N - H.length - 1 = n := by omega
    simp only [val, cost]
    by_cases hs : optRule P B g h α0 N H = true
    · simp only [hs, if_true]
      unfold optRule at hs
      rw [decide_eq_true_eq, e] at hs
      rw [min_eq_left hs]
    · simp only [hs, if_false, Bool.false_eq_true]
      unfold optRule at hs
      rw [decide_eq_true_eq, e] at hs
      rw [min_eq_right (not_le.1 hs).le, cont_eq]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← belief_snoc]
      exact ih _ (by simp; omega)

/-- Optimal stopping theorem for the hidden-regime problem. -/
theorem optimal_stopping (hP : ∀ x x', 0 ≤ P x x') (hB : ∀ x y, 0 ≤ B x y)
    (α0 : S → ℝ) (hα : ∀ x, 0 ≤ α0 x) (N : ℕ) (σ : List Y → Bool) :
    ∑ x, α0 x * cost P B g h (optRule P B g h α0 N) N [] x
      ≤ ∑ x, α0 x * cost P B g h σ N [] x := by
  have := value_attained P B g h α0 N N [] (by simp)
  simp only [belief, List.foldl_nil] at this ⊢
  rw [this]
  exact value_lower_bound P B g h hP hB σ N [] α0 hα

/-! ### The threshold form for change-point detection -/

/-- Regimes: `false` before the change, `true` after it (absorbing). -/
def Pcp (ρ : ℝ) : Bool → Bool → ℝ
  | false, false => 1 - ρ
  | false, true => ρ
  | true, false => 0
  | true, true => 1

/-- False alarm: stopping while the change has not happened costs 1. -/
def gcp : Bool → ℝ := fun x => if x then 0 else 1

/-- Delay: every period waited after the change costs `c`. -/
def hcp (c : ℝ) : Bool → ℝ := fun x => if x then c else 0

/-- Posterior probability that the change has happened. -/
noncomputable def post (ρ : ℝ) (B : Bool → Y → ℝ) (π0 : ℝ) (H : List Y) : ℝ :=
  belief (Pcp ρ) B (fun x => if x then π0 else 1 - π0) H true /
    (belief (Pcp ρ) B (fun x => if x then π0 else 1 - π0) H false +
      belief (Pcp ρ) B (fun x => if x then π0 else 1 - π0) H true)

lemma val_smul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (α : S → ℝ) :
    val P B g h n (fun x => t * α x) = t * val P B g h n α := by
  induction n generalizing α with
  | zero => simp only [val, mul_assoc, Finset.mul_sum]
  | succ n ih =>
    have e : ∀ y, filt P B (fun x => t * α x) y = fun x' => t * filt P B α y x' := by
      intro y; funext x'
      simp only [filt, mul_assoc, ← Finset.mul_sum]
    simp only [val, e, ih, mul_assoc, ← Finset.mul_sum]
    rw [mul_min_of_nonneg _ _ ht, mul_add]

lemma val_cont (n : ℕ) : Continuous (val P B g h n) := by
  induction n with
  | zero => simp only [val]; fun_prop
  | succ n ih =>
    simp only [val]
    refine Continuous.min (by fun_prop) (Continuous.add (by fun_prop) ?_)
    refine continuous_finsetSum _ fun y _ => ih.comp ?_
    unfold filt; fun_prop

lemma val_concave (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (α β : S → ℝ) :
    a * val P B g h n α + b * val P B g h n β
      ≤ val P B g h n (fun x => a * α x + b * β x) := by
  have lin : ∀ (f α β : S → ℝ), ∑ x, (a * α x + b * β x) * f x
      = a * ∑ x, α x * f x + b * ∑ x, β x * f x := by
    intro f α β
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  induction n generalizing α β with
  | zero => simp only [val, lin, le_refl]
  | succ n ih =>
    have e : ∀ y, filt P B (fun x => a * α x + b * β x) y
        = fun x' => a * filt P B α y x' + b * filt P B β y x' := by
      intro y; funext x'
      simp only [filt, lin]; ring
    simp only [val, lin]
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans ?_
      have : a * ∑ y, val P B g h n (filt P B α y) + b * ∑ y, val P B g h n (filt P B β y)
          ≤ ∑ y, val P B g h n (filt P B (fun x => a * α x + b * β x) y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [e]; exact ih _ _
      linarith

/-- After a sure change the value is 0. -/
lemma val_changed (ρ c : ℝ) (hc : 0 ≤ c) (B : Bool → Y → ℝ) (hB : ∀ x y, 0 ≤ B x y) (n : ℕ)
    (b : ℝ) (hb : 0 ≤ b) :
    val (Pcp ρ) B gcp (hcp c) n (fun x => if x then b else 0) = 0 := by
  induction n generalizing b with
  | zero => simp [val, gcp]
  | succ n ih =>
    have e : ∀ y, filt (Pcp ρ) B (fun x => if x then b else 0) y
        = fun x => if x then b * B true y else 0 := by
      intro y; funext x'
      cases x' <;> simp [filt, Pcp, Fintype.sum_bool]
    have z : ∑ y, val (Pcp ρ) B gcp (hcp c) n (filt (Pcp ρ) B (fun x => if x then b else 0) y)
        = 0 := Finset.sum_eq_zero fun y _ => by rw [e]; exact ih _ (mul_nonneg hb (hB _ _))
    simp only [val, z, add_zero]
    simp [gcp, hcp, Fintype.sum_bool, mul_nonneg hb hc]

/-- The stopping set is an up-set in the posterior: there is a threshold `θ n`. -/
lemma threshold (ρ c : ℝ) (hc : 0 ≤ c) (B : Bool → Y → ℝ) (hB : ∀ x y, 0 ≤ B x y) (n : ℕ) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ π ∈ Set.Icc (0:ℝ) 1,
      (∑ x, (if x then π else 1 - π) * gcp x
        ≤ ∑ x, (if x then π else 1 - π) * hcp c x +
          ∑ y, val (Pcp ρ) B gcp (hcp c) n (filt (Pcp ρ) B (fun x => if x then π else 1 - π) y))
      ↔ θ ≤ π := by
  set vec : ℝ → Bool → ℝ := fun π x => if x then π else 1 - π with hvec
  set W : (Bool → ℝ) → ℝ := val (Pcp ρ) B gcp (hcp c) n with hW
  set D : ℝ → ℝ := fun π => c * π + ∑ y, W (filt (Pcp ρ) B (vec π) y) - (1 - π) with hD
  have iff : ∀ π, (∑ x, vec π x * gcp x ≤ ∑ x, vec π x * hcp c x +
      ∑ y, W (filt (Pcp ρ) B (vec π) y)) ↔ 0 ≤ D π := by
    intro π
    have a : ∑ x, vec π x * gcp x = 1 - π := by simp [hvec, gcp, Fintype.sum_bool]
    have b : ∑ x, vec π x * hcp c x = c * π := by
      simp [hvec, hcp, Fintype.sum_bool, mul_comm]
    rw [a, b]; simp only [hD]; constructor <;> intro h <;> linarith
  have Dcont : Continuous D := by
    have v : Continuous vec := by
      refine continuous_pi fun x => ?_
      cases x <;> simp [hvec] <;> fun_prop
    have fy : ∀ y, Continuous fun π => W (filt (Pcp ρ) B (vec π) y) := by
      intro y
      refine (val_cont _ _ _ _ n).comp ?_
      have : Continuous fun α : Bool → ℝ => filt (Pcp ρ) B α y := by unfold filt; fun_prop
      exact this.comp v
    simp only [hD]
    exact ((continuous_const.mul continuous_id).add
      (continuous_finsetSum _ fun y _ => fy y)).sub (continuous_const.sub continuous_id)
  have D1 : 0 ≤ D 1 := by
    have z : ∀ y, W (filt (Pcp ρ) B (vec 1) y) = 0 := by
      intro y
      have : filt (Pcp ρ) B (vec 1) y = fun x => if x then B true y else 0 := by
        funext x'; cases x' <;> simp [hvec, filt, Pcp, Fintype.sum_bool]
      rw [this]; exact val_changed ρ c hc B hB n _ (hB _ _)
    simp [hD, z, hc]
  have Dconc : ∀ π1 π2 a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * D π1 + b * D π2 ≤ D (a * π1 + b * π2) := by
    intro π1 π2 a b ha hb hab
    have key : a * ∑ y, W (filt (Pcp ρ) B (vec π1) y) + b * ∑ y, W (filt (Pcp ρ) B (vec π2) y)
        ≤ ∑ y, W (filt (Pcp ρ) B (vec (a * π1 + b * π2)) y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have e : filt (Pcp ρ) B (vec (a * π1 + b * π2)) y
          = fun x => a * filt (Pcp ρ) B (vec π1) y x + b * filt (Pcp ρ) B (vec π2) y x := by
        have b' : b = 1 - a := by linarith
        funext x'
        cases x' <;> simp [hvec, filt, Fintype.sum_bool, b'] <;> ring
      rw [e]; exact val_concave _ _ _ _ n a b ha hb _ _
    have b' : b = 1 - a := by linarith
    simp only [hD]
    subst b'
    nlinarith [key]
  set K : Set ℝ := {π | π ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ D π} with hK
  have Kne : K.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, D1⟩
  have Kbdd : BddBelow K := ⟨0, fun π hπ => hπ.1.1⟩
  have Kcl : IsClosed K := isClosed_Icc.inter (isClosed_le continuous_const Dcont)
  have θK : sInf K ∈ K := Kcl.csInf_mem Kne Kbdd
  refine ⟨sInf K, θK.1, fun π hπ => ?_⟩
  refine (iff π).trans ⟨fun hd => csInf_le Kbdd ⟨hπ, hd⟩, fun hle => ?_⟩
  set θ := sInf K with hθ
  rcases hle.lt_or_eq with hlt | heq
  swap
  · rw [← heq]; exact θK.2
  have h1θ : 0 < 1 - θ := by linarith [hπ.2]
  set a := (1 - π) / (1 - θ) with ha
  have a0 : 0 ≤ a := div_nonneg (by linarith [hπ.2]) h1θ.le
  have a1 : a ≤ 1 := (div_le_one h1θ).2 (by linarith)
  have comb : a * θ + (1 - a) * 1 = π := by
    have : a * (1 - θ) = 1 - π := div_mul_cancel₀ _ h1θ.ne'
    linear_combination -this
  have := Dconc θ 1 a (1 - a) a0 (by linarith) (by ring)
  rw [comb] at this
  exact le_trans (add_nonneg (mul_nonneg a0 θK.2) (mul_nonneg (by linarith) D1)) this

/-- Shiryaev quickest detection, finite horizon `N`: there are thresholds `θ k` (`k` = periods
left after the next one) such that "stop when the posterior first reaches the threshold" minimises
P(false alarm) + c * E[delay] among all stopping rules based on the observations. -/
theorem threshold_rule (ρ c : ℝ) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (B : Bool → Y → ℝ) (hB : ∀ x y, 0 ≤ B x y) :
    ∃ θ : ℕ → ℝ, (∀ k, θ k ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ π0 ∈ Set.Icc (0:ℝ) 1, ∀ (N : ℕ) (σ : List Y → Bool),
        ∑ x : Bool, (if x then π0 else 1 - π0) * cost (Pcp ρ) B gcp (hcp c)
            (fun H => decide (θ (N - H.length - 1) ≤ post ρ B π0 H)) N [] x
        ≤ ∑ x : Bool, (if x then π0 else 1 - π0) * cost (Pcp ρ) B gcp (hcp c) σ N [] x := by
  choose θ hθ hiff using threshold ρ c hc B hB
  refine ⟨θ, hθ, fun π0 hπ0 N σ => ?_⟩
  set α0 : Bool → ℝ := fun x => if x then π0 else 1 - π0 with hα0
  set τ : List Y → Bool := fun H => decide (θ (N - H.length - 1) ≤ post ρ B π0 H) with hτ
  have Pn : ∀ x x', 0 ≤ Pcp ρ x x' := by
    intro x x'
    cases x <;> cases x' <;> simp [Pcp, hρ.1, hρ.2]
  have αn : ∀ x, 0 ≤ α0 x := by
    intro x; cases x <;> simp [hα0, hπ0.1, hπ0.2]
  have bn : ∀ (H : List Y) x, 0 ≤ belief (Pcp ρ) B α0 H x := by
    intro H
    induction H using List.reverseRecOn with
    | nil => exact αn
    | append_singleton H y ih =>
      intro x
      rw [belief_snoc]
      exact filt_nonneg _ _ Pn hB _ ih _ _
  have attain : ∀ (n : ℕ) (H : List Y), n + H.length = N →
      ∑ x, belief (Pcp ρ) B α0 H x * cost (Pcp ρ) B gcp (hcp c) τ n H x
        = val (Pcp ρ) B gcp (hcp c) n (belief (Pcp ρ) B α0 H) := by
    intro n
    induction n with
    | zero => intro H _; simp [val, cost]
    | succ n ih =>
      intro H hn
      have e : N - H.length - 1 = n := by omega
      set β := belief (Pcp ρ) B α0 H with hβ
      set t := β false + β true with ht
      have t0 : 0 ≤ t := add_nonneg (bn H false) (bn H true)
      rcases t0.lt_or_eq with tpos | tz
      swap
      · have z : β = fun x => (0:ℝ) * β x := by
          funext x
          have h1 : β false = 0 := by
            have := bn H true; have := bn H false; rw [← hβ] at *; linarith
          have h2 : β true = 0 := by
            have := bn H true; have := bn H false; rw [← hβ] at *; linarith
          cases x <;> simp [h1, h2]
        have z0 : ∀ x, β x = 0 := fun x => by rw [z]; simp
        rw [z, val_smul _ _ _ _ 0 le_rfl]
        simp
      set π := β true / t with hπ
      have πI : π ∈ Set.Icc (0:ℝ) 1 := by
        refine ⟨div_nonneg (bn H true) t0, (div_le_one tpos).2 ?_⟩
        have := bn H false
        rw [← hβ] at this
        linarith
      have scale : β = fun x => t * (if x then π else 1 - π) := by
        funext x
        cases x
        · simp only [Bool.false_eq_true, if_false, hπ]
          field_simp
          rw [ht]; ring
        · simp only [if_true, hπ]
          field_simp
      have dec : τ H = true ↔ (∑ x, β x * gcp x ≤ ∑ x, β x * hcp c x +
          ∑ y, val (Pcp ρ) B gcp (hcp c) n (filt (Pcp ρ) B β y)) := by
        have pe : post ρ B π0 H = π := rfl
        have fe : ∀ y, filt (Pcp ρ) B (fun x => t * (if x then π else 1 - π)) y
            = fun x' => t * filt (Pcp ρ) B (fun x => if x then π else 1 - π) y x' := by
          intro y; funext x'
          simp only [filt, mul_assoc, ← Finset.mul_sum]
        simp only [hτ, decide_eq_true_eq, e, pe]
        rw [← hiff n π πI, scale]
        simp only [fe, val_smul _ _ _ _ t t0, mul_assoc, ← Finset.mul_sum, ← mul_add]
        exact (mul_le_mul_iff_right₀ tpos).symm
      simp only [val, cost]
      by_cases hs : τ H = true
      · simp only [hs, if_true]
        rw [min_eq_left (dec.1 hs)]
      · simp only [hs, if_false, Bool.false_eq_true]
        rw [min_eq_right (not_le.1 (mt dec.2 hs)).le, cont_eq]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hβ, ← belief_snoc]
        exact ih _ (by simp; omega)
  have a := attain N [] (by simp)
  simp only [belief, List.foldl_nil] at a
  rw [a]
  exact value_lower_bound _ _ _ _ Pn hB σ N [] α0 αn

end Stopping

end AppliedTheorems.QuickestDetection
