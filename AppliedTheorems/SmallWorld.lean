import Mathlib

/-!
Kleinberg's small-world grid (n × n, one long-range link per node, greedy routing): polylogarithmic
expected time for exponent 2, at least a power of n for every other exponent `q ≥ 0`.
Kleinberg's lower bound holds for every decentralised algorithm; here it is proved for greedy routing only,
and for `q > 2` with the weaker exponent `(q-2)/(2q)`.
-/

noncomputable section

namespace AppliedTheorems.SmallWorld

section Main
open Finset Filter Real

section Kleinberg
variable {n : ℕ}

/-- nodes of the `n × n` grid -/
abbrev Gd (n : ℕ) := Fin n × Fin n
/-- lattice (Manhattan) distance -/
def dst (u v : Gd n) : ℕ := Nat.dist u.1 v.1 + Nat.dist u.2 v.2

lemma dst_self (u : Gd n) : dst u u = 0 := by simp [dst, Nat.dist_self]
lemma dst_eq_zero {u v : Gd n} : dst u v = 0 ↔ u = v := by
  unfold dst Nat.dist; rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; omega
lemma dst_comm (u v : Gd n) : dst u v = dst v u := by simp [dst, Nat.dist_comm]
lemma dst_tri (u v w : Gd n) : dst u w ≤ dst u v + dst v w := by
  unfold dst Nat.dist; omega

def up (a b : Fin n) : Fin n :=
  if h : a.1 < b.1 then ⟨a.1+1, by omega⟩ else ⟨a.1-1, by omega⟩
/-- the lattice neighbour of `u` one step closer to `t` -/
def stp (u t : Gd n) : Gd n := if u.1 = t.1 then (u.1, up u.2 t.2) else (up u.1 t.1, u.2)

lemma up_dist {a b : Fin n} (h : a ≠ b) : Nat.dist (up a b).1 b.1 + 1 = Nat.dist a.1 b.1 := by
  have : a.1 ≠ b.1 := fun e => h (Fin.ext e)
  unfold up Nat.dist
  split_ifs <;> simp only <;> omega

lemma stp_dst {u t : Gd n} (h : u ≠ t) : dst (stp u t) t + 1 = dst u t := by
  unfold stp dst
  split_ifs with h1
  · have h2 : u.2 ≠ t.2 := fun e => h (Prod.ext h1 e)
    have := up_dist h2
    simp only; omega
  · have := up_dist h1
    simp only; omega

/-- greedy rule: take the long-range contact `v` if it beats the lattice neighbour -/
def nxt (u t v : Gd n) : Gd n := if dst v t < dst (stp u t) t then v else stp u t

lemma nxt_lt {u t : Gd n} (h : u ≠ t) (v) : dst (nxt u t v) t < dst u t := by
  have := stp_dst h
  unfold nxt; split_ifs <;> omega

/-- unnormalised long-range weight `d(u,v)^(-q)` -/
def wt (q : ℝ) (u v : Gd n) : ℝ := if u = v then 0 else (dst u v : ℝ) ^ (-q)
def Zs (q : ℝ) (u : Gd n) : ℝ := ∑ v, wt q u v
def lp (q : ℝ) (u v : Gd n) : ℝ := wt q u v / Zs q u

/-- expected number of greedy steps from `u` to `t` (long link drawn on first visit) -/
def ET (q : ℝ) (t u : Gd n) : ℝ :=
  if h : u = t then 0 else 1 + ∑ v, lp q u v * ET q t (nxt u t v)
termination_by dst u t
decreasing_by exact nxt_lt h v

/-- number of greedy steps in the network with long links `ω` -/
def Tω (ω : Gd n → Gd n) (t u : Gd n) : ℕ :=
  if h : u = t then 0 else 1 + Tω ω t (nxt u t (ω u))
termination_by dst u t
decreasing_by exact nxt_lt h _

lemma wt_nonneg (q : ℝ) (u v : Gd n) : 0 ≤ wt q u v := by
  unfold wt; split_ifs
  exacts [le_rfl, Real.rpow_nonneg (Nat.cast_nonneg _) _]

lemma exists_nb (hn : 2 ≤ n) (u : Gd n) : ∃ v, dst u v = 1 := by
  by_cases h : u.1.1 + 1 < n
  · exact ⟨(⟨u.1.1+1, h⟩, u.2), by simp [dst, Nat.dist]⟩
  · have := u.1.2
    refine ⟨(⟨u.1.1-1, by omega⟩, u.2), ?_⟩
    simp [dst, Nat.dist]; omega

lemma Z_ge_one (hn : 2 ≤ n) (q : ℝ) (u : Gd n) : 1 ≤ Zs q u := by
  obtain ⟨v, hv⟩ := exists_nb hn u
  have : wt q u v = 1 := by
    unfold wt
    rw [if_neg, hv, Nat.cast_one, Real.one_rpow]
    intro e; rw [e, dst_self] at hv; omega
  exact this ▸ single_le_sum (f := fun v => wt q u v) (fun _ _ => wt_nonneg _ _ _) (mem_univ v)

lemma Z_pos (hn : 2 ≤ n) (q : ℝ) (u : Gd n) : 0 < Zs q u := lt_of_lt_of_le one_pos (Z_ge_one hn q u)
lemma lp_nonneg (q : ℝ) (u v : Gd n) : 0 ≤ lp q u v :=
  div_nonneg (wt_nonneg _ _ _) (sum_nonneg fun _ _ => wt_nonneg _ _ _)
lemma lp_sum (hn : 2 ≤ n) (q : ℝ) (u : Gd n) : ∑ v, lp q u v = 1 := by
  unfold lp; rw [← sum_div]; exact div_self (Z_pos hn q u).ne'

lemma ET_nonneg (q : ℝ) (t u : Gd n) : 0 ≤ ET q t u := by
  induction hd : dst u t using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    rw [ET]
    split_ifs with h
    · exact le_rfl
    · exact add_nonneg zero_le_one (sum_nonneg fun v _ =>
        mul_nonneg (lp_nonneg _ _ _) (ih _ (hd ▸ nxt_lt h v) _ rfl))

/-! ### the recursion is the expectation over random networks -/
lemma Tω_congr (t : Gd n) (ω ω' : Gd n → Gd n) (u : Gd n)
    (h : ∀ x, dst x t ≤ dst u t → ω x = ω' x) : Tω ω t u = Tω ω' t u := by
  induction hd : dst u t using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    rw [Tω.eq_def ω t u, Tω.eq_def ω' t u]
    split_ifs with hu
    · rfl
    · rw [← h u le_rfl]
      have l := nxt_lt hu (ω u)
      rw [ih _ (hd ▸ l) _ (fun x hx => h x (hx.trans l.le)) rfl]

lemma indep (p : Gd n → Gd n → ℝ) (hp : ∀ u, ∑ v, p u v = 1) (u v : Gd n)
    (F : (Gd n → Gd n) → ℝ) (hF : ∀ ω w, F (Function.update ω u w) = F ω) :
    ∑ ω : Gd n → Gd n, (if ω u = v then (∏ x, p x (ω x)) * F ω else 0)
      = p u v * ∑ ω : Gd n → Gd n, (∏ x, p x (ω x)) * F ω := by
  let e : (Gd n → Gd n) × Gd n → (Gd n → Gd n) × Gd n := fun z => (Function.update z.1 u z.2, z.1 u)
  have inv : Function.Involutive e := by
    intro z
    simp only [e, Function.update_idem, Function.update_eq_self, Function.update_self]
  have key : ∀ ω w, (∏ x, p x (Function.update ω u w x)) * p u (ω u)
      = (∏ x, p x (ω x)) * p u w := by
    intro ω w
    rw [← mul_prod_erase univ (fun x => p x (Function.update ω u w x)) (mem_univ u),
      ← mul_prod_erase univ (fun x => p x (ω x)) (mem_univ u)]
    have : ∏ x ∈ univ.erase u, p x (Function.update ω u w x) = ∏ x ∈ univ.erase u, p x (ω x) :=
      prod_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
    rw [this, Function.update_self]; ring
  set G : (Gd n → Gd n) × Gd n → ℝ :=
    fun z => if z.1 u = v then (∏ x, p x (z.1 x)) * F z.1 * p u z.2 else 0 with hG
  have l : ∑ z, G z = ∑ ω : Gd n → Gd n, (if ω u = v then (∏ x, p x (ω x)) * F ω else 0) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hG]
    split_ifs
    · rw [← mul_sum, hp, mul_one]
    · exact sum_const_zero
  have r : ∑ z, G (e z) = p u v * ∑ ω : Gd n → Gd n, (∏ x, p x (ω x)) * F ω := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hG, e, Function.update_self]
    rw [sum_eq_single v]
    · rw [if_pos rfl, hF, mul_right_comm, key]; ring
    · intro b _ hb; rw [if_neg hb]
    · simp
  rw [← l, ← r]
  exact (Equiv.sum_comp (inv.toPerm e) G).symm

theorem recursion_is_expectation (hn : 2 ≤ n) (q : ℝ) (t u : Gd n) :
    ∑ ω : Gd n → Gd n, (∏ x, lp q x (ω x)) * (Tω ω t u : ℝ) = ET q t u := by
  have tot : ∑ ω : Gd n → Gd n, (∏ x, lp q x (ω x)) = 1 := by
    rw [← Fintype.prod_sum (fun x v => lp q x v)]
    exact prod_eq_one fun x _ => lp_sum hn q x
  induction hd : dst u t using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    rw [ET]
    split_ifs with h
    · refine sum_eq_zero fun ω _ => ?_
      rw [Tω, dif_pos h]; simp
    · have a : ∀ ω : Gd n → Gd n, (∏ x, lp q x (ω x)) * (Tω ω t u : ℝ)
          = (∏ x, lp q x (ω x)) + ∑ v, (if ω u = v then
              (∏ x, lp q x (ω x)) * (Tω ω t (nxt u t v) : ℝ) else 0) := by
        intro ω
        rw [Tω, dif_neg h, sum_ite_eq univ (ω u), if_pos (mem_univ _)]
        push_cast; ring
      simp only [a, sum_add_distrib, tot]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have l := nxt_lt h v
      rw [indep (lp q) (lp_sum hn q) u v (fun ω => (Tω ω t (nxt u t v) : ℝ)), ih _ (hd ▸ l) _ rfl]
      intro ω w
      congr 1
      refine Tω_congr t _ _ _ fun x hx => Function.update_of_ne (fun e => ?_) _ _
      rw [e] at hx; omega

/-! ### counting -/
lemma shell_card (u : Gd n) (r : ℕ) : (univ.filter fun v => dst u v = r).card ≤ 4 * (r+1) := by
  have : (univ.filter fun v => dst u v = r).card
      ≤ ((range (r+1)) ×ˢ (univ : Finset (Bool × Bool))).card := by
    refine card_le_card_of_injOn (fun v => (Nat.dist u.1 v.1,
      (decide (u.1.1 ≤ v.1.1), decide (u.2.1 ≤ v.2.1)))) (fun v hv => ?_) (fun a ha b hb h => ?_)
    · rw [mem_coe, mem_filter] at hv
      have := hv.2
      unfold dst at this
      rw [mem_coe, mem_product, mem_range]
      exact ⟨by dsimp only; omega, mem_univ _⟩
    · rw [mem_coe, mem_filter] at ha hb
      have ha' := ha.2
      have hb' := hb.2
      unfold dst at ha' hb'
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨h1, h2, h3⟩ := h
      have key : ∀ x y z : ℕ, Nat.dist x y = Nat.dist x z → (x ≤ y ↔ x ≤ z) → y = z := by
        intro x y z p q
        unfold Nat.dist at p
        by_cases c : x ≤ y
        · have := q.1 c; omega
        · have : ¬ x ≤ z := fun d => c (q.2 d)
          omega
      exact Prod.ext (Fin.ext (key _ _ _ h1 h2)) (Fin.ext (key _ _ _ (by omega) h3))
  simpa [mul_comm] using this

lemma dst_lt (u v : Gd n) : dst u v < 2 * n := by
  have := u.1.2; have := u.2.2; have := v.1.2; have := v.2.2
  unfold dst Nat.dist; omega

lemma ball_le (t : Gd n) (m : ℕ) : (univ.filter fun v => dst v t ≤ m).card ≤ (2*m+1)^2 := by
  have : (univ.filter fun v => dst v t ≤ m).card
      ≤ ((Icc (t.1.1 - m) (t.1.1 + m)) ×ˢ (Icc (t.2.1 - m) (t.2.1 + m))).card := by
    refine card_le_card_of_injOn (fun v => (v.1.1, v.2.1)) (fun v hv => ?_) (fun a _ b _ h => ?_)
    · rw [mem_coe, mem_filter] at hv
      have := hv.2
      unfold dst Nat.dist at this
      rw [mem_coe, mem_product, mem_Icc, mem_Icc]
      dsimp only
      omega
    · simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  refine this.trans ?_
  rw [card_product, Nat.card_Icc, Nat.card_Icc, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma ball_ge (t : Gd n) (h : ℕ) (hh : 2 * h < n) :
    (h+1)^2 ≤ (univ.filter fun v => dst v t ≤ 2*h).card := by
  have side : ∀ a : Fin n, ∃ f : Fin (h+1) → Fin n, Function.Injective f ∧
      ∀ i, Nat.dist (f i).1 a.1 ≤ h := by
    intro a
    have := a.2
    by_cases c : a.1 + h < n
    · refine ⟨fun i => ⟨a.1 + i.1, by omega⟩, fun i j e => ?_, fun i => ?_⟩
      · simp [Fin.ext_iff] at e ⊢; omega
      · simp only [Nat.dist]; omega
    · refine ⟨fun i => ⟨a.1 - i.1, by omega⟩, fun i j e => ?_, fun i => ?_⟩
      · simp [Fin.ext_iff] at e ⊢; omega
      · simp only [Nat.dist]; omega
  obtain ⟨f, fi, fd⟩ := side t.1
  obtain ⟨g, gi, gd⟩ := side t.2
  have : (univ : Finset (Fin (h+1) × Fin (h+1))).card ≤ (univ.filter fun v => dst v t ≤ 2*h).card := by
    refine card_le_card_of_injOn (fun p => (f p.1, g p.2)) (fun p _ => ?_) (fun a _ b _ e => ?_)
    · have := fd p.1; have := gd p.2
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      unfold dst
      dsimp only
      omega
    · simp only [Prod.mk.injEq] at e; exact Prod.ext (fi e.1) (gi e.2)
  simpa [pow_two] using this

/-! ### upper bound at q = 2 -/
lemma Z_two_le (hn : 2 ≤ n) (u : Gd n) : Zs 2 u ≤ 8 * (1 + log (2*n)) := by
  unfold Zs
  rw [← sum_fiberwise_of_maps_to (g := fun v => dst u v) (t := range (2*n))
    (fun v _ => mem_range.2 (dst_lt u v))]
  have : ∀ r ∈ range (2*n), ∑ v ∈ univ.filter (fun v => dst u v = r), wt 2 u v
      ≤ 8 * (r:ℝ)⁻¹ := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [sum_eq_zero]; · simp
      intro v hv
      have : u = v := dst_eq_zero.1 (mem_filter.1 hv).2
      simp [wt, this]
    have : ∀ v ∈ univ.filter (fun v => dst u v = r), wt 2 u v = ((r:ℝ)^2)⁻¹ := by
      intro v hv
      have e := (mem_filter.1 hv).2
      unfold wt
      rw [if_neg (fun h => by rw [h, dst_self] at e; omega), e, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_two]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have c : ((univ.filter fun v => dst u v = r).card : ℝ) ≤ 8 * r := by
      exact_mod_cast (shell_card u r).trans (by omega)
    have hr' : (0:ℝ) < r := Nat.cast_pos.2 hr
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    field_simp
  refine (sum_le_sum this).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : ∑ r ∈ range (2*n), (r:ℝ)⁻¹ ≤ (harmonic (2*n) : ℝ) := by
    have : (harmonic (2*n) : ℝ) = ∑ r ∈ range (2*n+1), (r:ℝ)⁻¹ := by
      rw [sum_range_succ']
      simp [harmonic]
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  refine h1.trans ((harmonic_le_one_add_log _).trans_eq ?_)
  push_cast; rfl

lemma ET_two_le (hn : 2 ≤ n) (t u : Gd n) :
    ET 2 t u ≤ 512 * (1 + log (2*n)) * (if dst u t = 0 then 0 else (Nat.log 2 (dst u t) : ℝ) + 1) := by
  set K : ℝ := 512 * (1 + log (2*n)) with hK
  have hl : 0 ≤ log (2*n) := log_nonneg (by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                                            linarith)
  have K0 : 0 ≤ K := by positivity
  set f : ℕ → ℝ := fun d => K * (if d = 0 then 0 else (Nat.log 2 d : ℝ) + 1) with hf
  show ET 2 t u ≤ f (dst u t)
  have mono : Monotone f := by
    intro a b h
    refine mul_le_mul_of_nonneg_left ?_ K0
    split_ifs with ha hb hb
    · exact le_rfl
    · positivity
    · omega
    · exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h) 1
  induction hd : dst u t using Nat.strong_induction_on generalizing u with
  | _ D ih =>
    rw [ET]
    split_ifs with h
    · rw [← hd, h, dst_self]; simp [hf]
    have D0 : D ≠ 0 := by rw [← hd, Ne, dst_eq_zero]; exact h
    have half : f (D/2) + K ≤ f D := by
      have : (if D/2 = 0 then 0 else (Nat.log 2 (D/2) : ℝ) + 1) ≤ (Nat.log 2 D : ℝ) := by
        split_ifs with c
        · positivity
        have : 2 ≤ D := by omega
        have e := Nat.log_of_one_lt_of_le (b := 2) one_lt_two this
        exact_mod_cast e.ge
      simp only [hf, if_neg D0]
      nlinarith
    set B := univ.filter fun v : Gd n => dst v t ≤ D/2 with hB
    have step : ∀ v, ET 2 t (nxt u t v) ≤ f D - (if v ∈ B then K else 0) := by
      intro v
      have l := nxt_lt h v
      refine (ih _ (hd ▸ l) _ rfl).trans ?_
      split_ifs with hv
      · have s := stp_dst h
        have : dst (nxt u t v) t ≤ D/2 := by
          have hv' := (mem_filter.1 hv).2
          unfold nxt; split_ifs <;> omega
        have := mono this
        linarith
      · rw [sub_zero]; exact mono (hd ▸ l).le
    have prob : 1 ≤ K * ∑ v ∈ B, lp 2 u v := by
      have Dlt : D < 2*n := hd ▸ dst_lt u t
      have size : (D:ℝ)^2 / 16 ≤ B.card := by
        have c1 := ball_ge t (D/4) (by omega)
        have c2 : (univ.filter fun v : Gd n => dst v t ≤ 2*(D/4)) ⊆ B := by
          intro v hv
          simp only [hB, mem_filter, mem_univ, true_and] at hv ⊢; omega
        have c3 := c1.trans (card_le_card c2)
        have c4 : D ≤ 4 * (D/4+1) := by omega
        have : D^2 ≤ 16 * B.card := by
          have := Nat.pow_le_pow_left c4 2
          rw [mul_pow] at this
          exact this.trans (Nat.mul_le_mul_left _ c3)
        have : (D:ℝ)^2 ≤ 16 * B.card := by exact_mod_cast this
        linarith
      have Dpos : (0:ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero D0)
      have each : ∀ v ∈ B, (4 * (D:ℝ)^2)⁻¹ / Zs 2 u ≤ lp 2 u v := by
        intro v hv
        have hv' := (mem_filter.1 hv).2
        have ne : u ≠ v := by intro e; rw [← e, hd] at hv'; omega
        have d2 : dst u v ≤ 2*D := by
          have := dst_tri u t v; rw [dst_comm t v, hd] at this; omega
        have d0 : (0:ℝ) < dst u v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (dst_eq_zero.not.2 ne))
        unfold lp wt
        rw [if_neg ne, Real.rpow_neg d0.le, Real.rpow_two]
        refine div_le_div_of_nonneg_right (inv_anti₀ (by positivity) ?_) (Z_pos hn _ _).le
        have : (dst u v : ℝ) ≤ 2 * D := by exact_mod_cast d2
        nlinarith
      have s := sum_le_sum each
      rw [sum_const, nsmul_eq_mul] at s
      have Zp := Z_pos hn 2 u
      have Zl := Z_two_le hn u
      have : 1/64 / Zs 2 u ≤ ∑ v ∈ B, lp 2 u v := by
        refine le_trans ?_ s
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ Zp.le
        have := mul_le_mul_of_nonneg_right size (show 0 ≤ (4 * (D:ℝ)^2)⁻¹ by positivity)
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this K0)
      rw [← mul_div_assoc, le_div_iff₀ Zp]
      rw [hK]; linarith
    have := sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (step v) (lp_nonneg 2 u v)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, lp_sum hn, one_mul, mul_ite, mul_zero] at this
    rw [sum_ite_mem, univ_inter, ← sum_mul, mul_comm _ K] at this
    linarith

/-! ### lower bounds -/
/-- if a potential `h ≤ H` drops by at most one per step except on a rare set, greedy is slow -/
lemma ET_ge (hn : 2 ≤ n) (q : ℝ) (t : Gd n) (h : ℕ → ℕ) (H : ℕ) (ρ : ℝ) (h0 : h 0 = 0)
    (hH : ∀ d, h d ≤ H) (ρ0 : 0 ≤ ρ) (ρH : ρ * H ≤ 1) (bad : Gd n → Finset (Gd n))
    (hbad : ∀ u, ∑ v ∈ bad u, lp q u v ≤ ρ)
    (good : ∀ u v, u ≠ t → v ∉ bad u → h (dst u t) ≤ h (dst (nxt u t v) t) + 1) (u : Gd n) :
    h (dst u t) * (1 - ρ * H) ≤ ET q t u := by
  induction hd : dst u t using Nat.strong_induction_on generalizing u with
  | _ D ih =>
    rw [ET]
    split_ifs with hu
    · rw [← hd, hu, dst_self, h0]; simp
    set c := 1 - ρ * H with hc
    have c0 : 0 ≤ c := by linarith
    have c1 : c ≤ 1 := by have := mul_nonneg ρ0 (Nat.cast_nonneg (α := ℝ) H); linarith
    rcases Nat.eq_zero_or_pos (h D) with e | e
    · rw [e]; simp only [Nat.cast_zero, zero_mul]
      exact add_nonneg zero_le_one (sum_nonneg fun v _ => mul_nonneg (lp_nonneg _ _ _) (ET_nonneg _ _ _))
    set a : ℝ := ((h D : ℝ) - 1) * c with ha
    have a0 : 0 ≤ a := by
      have : (1:ℝ) ≤ h D := by exact_mod_cast e
      exact mul_nonneg (by linarith) c0
    have step : ∀ v, a - (if v ∈ bad u then a else 0) ≤ ET q t (nxt u t v) := by
      intro v
      split_ifs with hv
      · rw [sub_self]; exact ET_nonneg _ _ _
      rw [sub_zero]
      have l := nxt_lt hu v
      refine le_trans ?_ (ih _ (hd ▸ l) _ rfl)
      have g := good u v hu hv
      rw [hd] at g
      have : (h D : ℝ) ≤ h (dst (nxt u t v) t) + 1 := by exact_mod_cast g
      exact mul_le_mul_of_nonneg_right (by linarith) c0
    have s := sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (step v) (lp_nonneg q u v)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, lp_sum hn, one_mul, mul_ite, mul_zero] at s
    rw [sum_ite_mem, univ_inter, ← sum_mul] at s
    have p := mul_le_mul_of_nonneg_right (hbad u) a0
    have hle : (h D : ℝ) ≤ H := by exact_mod_cast hH D
    have k : ρ * a ≤ 1 - c := by
      have : a ≤ H := by
        have : a ≤ ((h D : ℝ) - 1) * 1 := by
          refine mul_le_mul_of_nonneg_left c1 ?_
          have : (1:ℝ) ≤ h D := by exact_mod_cast e
          linarith
        linarith
      have := mul_le_mul_of_nonneg_left this ρ0
      linarith
    have : (h D : ℝ) * c = a + c := by rw [ha]; ring
    linarith

/-- average delivery time over uniformly random source and target -/
def avgT (q : ℝ) (n : ℕ) : ℝ := (∑ s : Gd n, ∑ t : Gd n, ET q t s) / (n:ℝ)^4

lemma avg_ge (q : ℝ) (m : ℕ) (b : ℝ) (b0 : 0 ≤ b) (hn : 0 < n) (hm : 2 * (2*m+1)^2 ≤ n^2)
    (h : ∀ s t : Gd n, m < dst s t → b ≤ ET q t s) : b/2 ≤ avgT q n := by
  have row : ∀ t : Gd n, (n:ℝ)^2 / 2 * b ≤ ∑ s, ET q t s := by
    intro t
    set F := univ.filter fun s : Gd n => ¬ dst s t ≤ m with hF
    have c : n^2 ≤ 2 * F.card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Gd n))) (fun s => dst s t ≤ m)
      have b' := ball_le t m
      have u' : (univ : Finset (Gd n)).card = n^2 := by simp [pow_two]
      rw [show (univ.filter fun a : Gd n => ¬ dst a t ≤ m) = F from rfl, u'] at this
      generalize n^2 = N at this hm ⊢
      generalize (2*m+1)^2 = M at b' hm
      omega
    have c' : (n:ℝ)^2 / 2 ≤ F.card := by
      have : (n:ℝ)^2 ≤ 2 * F.card := by exact_mod_cast c
      linarith
    calc (n:ℝ)^2 / 2 * b ≤ F.card * b := mul_le_mul_of_nonneg_right c' b0
      _ = ∑ s ∈ F, b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ F, ET q t s := sum_le_sum fun s hs => h s t (by
          have := (mem_filter.1 hs).2; omega)
      _ ≤ ∑ s, ET q t s :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ET_nonneg _ _ _)
  have s := sum_le_sum (s := (univ : Finset (Gd n))) fun t _ => row t
  rw [sum_const, nsmul_eq_mul, sum_comm] at s
  have card : ((univ : Finset (Gd n)).card : ℝ) = (n:ℝ)^2 := by simp [pow_two]
  rw [card] at s
  have np : (0:ℝ) < n := Nat.cast_pos.2 hn
  unfold avgT
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) s
  ring

/-- links too uniform (`0 ≤ q < 2`): they rarely hit the neighbourhood of the target -/
lemma lower_small (q : ℝ) (q0 : 0 ≤ q) (q2 : q < 2) :
    ∀ᶠ n : ℕ in atTop, (1/48) * (n:ℝ)^((2-q)/3) ≤ avgT q n := by
  set e := (2-q)/3 with he
  have e0 : 0 < e := by rw [he]; linarith
  have e1 : e ≤ 2/3 := by rw [he]; linarith
  have big : ∀ᶠ n : ℕ in atTop, (12:ℝ) ≤ (n:ℝ)^e :=
    ((tendsto_rpow_atTop e0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 12
  filter_upwards [big, eventually_ge_atTop 100] with n hx hn
  have hn2 : 2 ≤ n := by omega
  have nr : (100:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  set x := (n:ℝ)^e with hxdef
  set R := ⌊x/6⌋₊ with hR
  have Rle : (R:ℝ) ≤ x/6 := Nat.floor_le (by positivity)
  have Rge : x/12 ≤ (R:ℝ) := by
    have := Nat.lt_floor_add_one (x/6)
    rw [← hR] at this; linarith
  have R1 : (1:ℝ) ≤ R := le_trans (by linarith) Rge
  set ρ : ℝ := 72 * (R:ℝ)^2 * (n:ℝ)^(q-2) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have x3 : x^3 * (n:ℝ)^(q-2) = 1 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul np.le, ← Real.rpow_add np]
    have : e * ((3:ℕ):ℝ) + (q-2) = 0 := by rw [he]; push_cast; ring
    rw [this, Real.rpow_zero]
  have ρR : ρ * R ≤ 1/2 := by
    have h3 : (R:ℝ)^3 ≤ (x/6)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) Rle 3
    have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg np.le (q-2))
    have e2 : (x/6)^3 * (n:ℝ)^(q-2) = 1/216 := by
      rw [div_pow, div_mul_eq_mul_div, x3]; norm_num
    have e3 : ρ * R = 72 * ((R:ℝ)^3 * (n:ℝ)^(q-2)) := by rw [hρ]; ring
    rw [e3]; linarith
  have key : ∀ s t : Gd n, R < dst s t → (R:ℝ)/2 ≤ ET q t s := by
    intro s t hst
    have hbad : ∀ u : Gd n, ∑ v ∈ univ.filter (fun v => dst v t ≤ R), lp q u v ≤ ρ := by
      intro u
      have Zl : (n:ℝ)^(2-q) / 8 ≤ Zs q u := by
        have each : ∀ v ∈ (univ : Finset (Gd n)).erase u, ((2*n:ℝ))^(-q) ≤ wt q u v := by
          intro v hv
          have ne : u ≠ v := (ne_of_mem_erase hv).symm
          unfold wt; rw [if_neg ne]
          refine Real.rpow_le_rpow_of_nonpos
            (Nat.cast_pos.2 (Nat.pos_of_ne_zero (dst_eq_zero.not.2 ne))) ?_ (by linarith)
          exact_mod_cast (dst_lt u v).le
        have s1 := (sum_le_sum each).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun v _ _ => wt_nonneg q u v))
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ u)] at s1
        refine le_trans ?_ s1
        have c : (n:ℝ)^2/2 ≤ (((univ : Finset (Gd n)).card - 1 : ℕ) : ℝ) := by
          have : (univ : Finset (Gd n)).card = n*n := by simp
          rw [this, Nat.cast_sub (by nlinarith)]
          push_cast; nlinarith
        have t4 : (1:ℝ)/4 ≤ (2:ℝ)^(-q) := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (show (-2:ℝ) ≤ -q by linarith)
          refine le_trans (le_of_eq ?_) this
          rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
        have split : (n:ℝ)^(2-q) = (n:ℝ)^2 * (n:ℝ)^(-q) := by
          rw [sub_eq_add_neg, Real.rpow_add np, Real.rpow_two]
        rw [Real.mul_rpow zero_le_two np.le, split]
        have := mul_le_mul c t4 (by norm_num) (Nat.cast_nonneg _)
        have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg np.le (-q))
        nlinarith
      have Zp := Z_pos hn2 q u
      have w1 : ∀ v ∈ univ.filter (fun v => dst v t ≤ R), lp q u v ≤ 1 / Zs q u := by
        intro v _
        refine div_le_div_of_nonneg_right ?_ Zp.le
        unfold wt; split_ifs with h
        · exact zero_le_one
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
        exact_mod_cast Nat.pos_of_ne_zero (dst_eq_zero.not.2 h)
      refine (sum_le_sum w1).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ Zp]
      have c : ((univ.filter fun v : Gd n => dst v t ≤ R).card : ℝ) ≤ 9 * (R:ℝ)^2 := by
        have := ball_le t R
        have : ((univ.filter fun v : Gd n => dst v t ≤ R).card : ℝ) ≤ (2*R+1)^2 := by
          exact_mod_cast this
        nlinarith
      refine c.trans ?_
      have m := mul_le_mul_of_nonneg_left Zl ρ0
      refine le_trans (le_of_eq ?_) m
      have : (n:ℝ)^(q-2) * (n:ℝ)^(2-q) = 1 := by
        rw [← Real.rpow_add np]; simp
      rw [hρ]
      linear_combination (-9 * (R:ℝ)^2) * this
    have := ET_ge hn2 q t (fun d => min d R) R ρ (by simp) (fun d => min_le_right _ _) ρ0
      (by linarith) (fun _ => univ.filter (fun v => dst v t ≤ R)) hbad (fun u v hu hv => by
        have s := stp_dst hu
        have hv' : ¬ dst v t ≤ R := fun c => hv (mem_filter.2 ⟨mem_univ _, c⟩)
        unfold nxt; split_ifs <;> omega) s
    rw [min_eq_right hst.le] at this
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - ρ * R by linarith) (Nat.cast_nonneg (α := ℝ) R)
    linarith
  have small : 2 * (2*R+1)^2 ≤ n^2 := by
    have xn : x ≤ n := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (n:ℝ)) (by linarith) (show e ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have : 6 * R ≤ n := by
      have : (6:ℝ) * R ≤ n := by linarith
      exact_mod_cast this
    have R1' : 1 ≤ R := by exact_mod_cast R1
    have : 2 * (2*R+1) ≤ n := by omega
    have := Nat.pow_le_pow_left this 2
    rw [mul_pow] at this
    omega
  have := avg_ge q R ((R:ℝ)/2) (by positivity) (by omega) small key
  linarith

/-- links too short (`q > 2`): long jumps are too rare -/
lemma lower_big (q : ℝ) (q2 : 2 < q) :
    ∀ᶠ n : ℕ in atTop, (1/256) * (n:ℝ)^((q-2)/(2*q)) ≤ avgT q n := by
  set α := (q+2)/(2*q) with hα
  set e := (q-2)/(2*q) with he
  have qp : 0 < q := by linarith
  have e0 : 0 < e := by rw [he]; exact div_pos (by linarith) (by linarith)
  have αe : α + e = 1 := by rw [hα, he]; field_simp; ring
  have α0 : 0 < α := by rw [hα]; exact div_pos (by linarith) (by linarith)
  have b1 : ∀ᶠ n : ℕ in atTop, (64:ℝ) ≤ (n:ℝ)^e :=
    ((tendsto_rpow_atTop e0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 64
  have b2 : ∀ᶠ n : ℕ in atTop, (64:ℝ) ≤ (n:ℝ)^((q-2)/2) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 64
  filter_upwards [b1, b2, eventually_ge_atTop 100] with n hx hy hn
  have hn2 : 2 ≤ n := by omega
  have nr : (100:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have n1 : (1:ℝ) ≤ n := by linarith
  set a := (n:ℝ)^α with ha
  set x := (n:ℝ)^e with hxd
  have ax : a * x = n := by rw [ha, hxd, ← Real.rpow_add np, αe, Real.rpow_one]
  have a1 : 1 ≤ a := Real.one_le_rpow n1 α0.le
  set L := ⌈a⌉₊ with hL
  have La : a ≤ (L:ℝ) := Nat.le_ceil a
  have L2 : (L:ℝ) ≤ 2 * a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a by positivity)
    rw [← hL] at this; linarith
  have Lp : 0 < L := Nat.ceil_pos.2 (by positivity)
  have Lr : (0:ℝ) < L := Nat.cast_pos.2 Lp
  set m := n/8 with hm
  set H := m / L with hH
  have HL : H * L ≤ m := Nat.div_mul_le_self _ _
  have mn : (m:ℝ) ≤ n/8 := by
    have : 8 * m ≤ n := by omega
    have : (8:ℝ) * m ≤ n := by exact_mod_cast this
    linarith
  have mn' : (n:ℝ)/16 ≤ m := by
    have : n ≤ 16 * m := by omega
    have : (n:ℝ) ≤ 16 * m := by exact_mod_cast this
    linarith
  have Hge : x/64 ≤ (H:ℝ) := by
    have lt : m < (H+1) * L := by
      rw [hH]; exact (Nat.div_lt_iff_lt_mul Lp).1 (Nat.lt_succ_self _)
    have lt' : (m:ℝ) < ((H:ℝ)+1) * L := by exact_mod_cast lt
    have : (n:ℝ)/16 < ((H:ℝ)+1) * (2*a) :=
      lt_of_le_of_lt mn' (lt_of_lt_of_le lt' (mul_le_mul_of_nonneg_left L2 (by positivity)))
    rw [← ax] at this
    have : x/32 < (H:ℝ)+1 := by
      have ap : 0 < a := by positivity
      nlinarith
    linarith
  set ρ : ℝ := 16 * n * (L:ℝ)^(1-q) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have ρH : ρ * H ≤ 1/2 := by
    have h1 : (H:ℝ) * L ≤ n/8 := le_trans (by exact_mod_cast HL) mn
    have h2 : ρ * H = 16 * n * ((H:ℝ) * L) * (L:ℝ)^(-q) := by
      rw [hρ, sub_eq_add_neg, Real.rpow_add Lr, Real.rpow_one]; ring
    have h3 : (L:ℝ)^(-q) ≤ a^(-q) := Real.rpow_le_rpow_of_nonpos (by positivity) La (by linarith)
    have h4 : (n:ℝ)^2 * a^(-q) * (n:ℝ)^((q-2)/2) = 1 := by
      rw [ha, ← Real.rpow_mul np.le, ← Real.rpow_two, ← Real.rpow_add np, ← Real.rpow_add np]
      have : (2:ℝ) + α * -q + (q-2)/2 = 0 := by rw [hα]; field_simp; ring
      rw [this, Real.rpow_zero]
    have h5 : (n:ℝ)^2 * a^(-q) ≤ 1/64 := by
      have nn : 0 ≤ (n:ℝ)^2 * a^(-q) := by positivity
      have := mul_le_mul_of_nonneg_left hy nn
      linarith
    rw [h2]
    have : 16 * n * ((H:ℝ) * L) * (L:ℝ)^(-q) ≤ 16 * n * (n/8) * a^(-q) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
        (Real.rpow_nonneg Lr.le _) (by positivity)
    refine this.trans ?_
    have : 16 * (n:ℝ) * (n/8) * a^(-q) = 2 * ((n:ℝ)^2 * a^(-q)) := by ring
    rw [this]; linarith
  have key : ∀ s t : Gd n, m < dst s t → (H:ℝ)/2 ≤ ET q t s := by
    intro s t hst
    have hbad : ∀ u : Gd n, ∑ v ∈ univ.filter (fun v => L < dst u v), lp q u v ≤ ρ := by
      intro u
      have w1 : ∀ v ∈ univ.filter (fun v => L < dst u v), lp q u v ≤ (L:ℝ)^(-q) := by
        intro v hv
        have l := (mem_filter.1 hv).2
        have ne : u ≠ v := by intro c; rw [c, dst_self] at l; omega
        have : lp q u v ≤ wt q u v := div_le_self (wt_nonneg _ _ _) (Z_ge_one hn2 q u)
        refine this.trans ?_
        unfold wt; rw [if_neg ne]
        exact Real.rpow_le_rpow_of_nonpos Lr (by exact_mod_cast l.le) (by linarith)
      -- shells beyond L
      have shell : ∀ v ∈ univ.filter (fun v => L < dst u v), lp q u v ≤ (dst u v : ℝ)^(-q) := by
        intro v hv
        have l := (mem_filter.1 hv).2
        have ne : u ≠ v := by intro c; rw [c, dst_self] at l; omega
        have : lp q u v ≤ wt q u v := div_le_self (wt_nonneg _ _ _) (Z_ge_one hn2 q u)
        unfold wt at this; rwa [if_neg ne] at this
      refine (sum_le_sum shell).trans ?_
      rw [← sum_fiberwise_of_maps_to (g := fun v => dst u v) (t := range (2*n))
        (fun v _ => mem_range.2 (dst_lt u v))]
      have each : ∀ r ∈ range (2*n),
          ∑ v ∈ (univ.filter (fun v => L < dst u v)).filter (fun v => dst u v = r),
            (dst u v : ℝ)^(-q) ≤ 8 * (L:ℝ)^(1-q) := by
        intro r _
        by_cases hr : L < r
        swap
        · rw [sum_eq_zero]; · positivity
          intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          omega
        have rp : (0:ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hr)
        have c1 : ∀ v ∈ (univ.filter (fun v => L < dst u v)).filter (fun v => dst u v = r),
            (dst u v : ℝ)^(-q) = (r:ℝ)^(-q) := fun v hv => by rw [(mem_filter.1 hv).2]
        rw [sum_congr rfl c1, sum_const, nsmul_eq_mul]
        have c2 : (((univ.filter (fun v => L < dst u v)).filter (fun v => dst u v = r)).card : ℝ)
            ≤ 8 * r := by
          have : ((univ.filter (fun v => L < dst u v)).filter (fun v => dst u v = r)).card
              ≤ 4 * (r+1) :=
            (card_le_card (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩)).trans
              (shell_card u r)
          exact_mod_cast this.trans (by omega)
        refine (mul_le_mul_of_nonneg_right c2 (Real.rpow_nonneg rp.le _)).trans ?_
        have : 8 * (r:ℝ) * (r:ℝ)^(-q) = 8 * (r:ℝ)^(1-q) := by
          rw [sub_eq_add_neg, Real.rpow_add rp, Real.rpow_one]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos Lr (by exact_mod_cast hr.le) (by linarith)
      refine (sum_le_sum each).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul, hρ]; push_cast; ring
    have := ET_ge hn2 q t (fun d => min (d/L) H) H ρ (by simp) (fun d => min_le_right _ _) ρ0
      (by linarith) (fun u => univ.filter (fun v => L < dst u v)) hbad (fun u v hu hv => by
        have s := stp_dst hu
        have hv' : dst u v ≤ L := not_lt.1 fun c => hv (mem_filter.2 ⟨mem_univ _, c⟩)
        have tri := dst_tri u v t
        have : dst u t ≤ dst (nxt u t v) t + L := by
          unfold nxt; split_ifs <;> omega
        have dv : dst u t / L ≤ dst (nxt u t v) t / L + 1 := by
          rw [← Nat.add_div_right _ Lp]; exact Nat.div_le_div_right this
        show min (dst u t / L) H ≤ min (dst (nxt u t v) t / L) H + 1
        omega) s
    have big : H ≤ dst s t / L := by rw [hH]; exact Nat.div_le_div_right hst.le
    rw [min_eq_right big] at this
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - ρ * H by linarith) (Nat.cast_nonneg (α := ℝ) H)
    linarith
  have small : 2 * (2*m+1)^2 ≤ n^2 := by
    have : 2 * (2*m+1) ≤ n := by omega
    have := Nat.pow_le_pow_left this 2
    rw [mul_pow] at this
    omega
  have := avg_ge q m ((H:ℝ)/2) (by positivity) (by omega) small key
  linarith

/-- Exponent 2: polylogarithmic expected delivery time. -/
theorem q2_polylog :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (∀ s t : Gd n, ET 2 t s ≤ C * (log n)^2) ∧ avgT 2 n ≤ C * (log n)^2 := by
  set l2 := log 2 with hl2
  have l2p : 0 < l2 := log_pos one_lt_two
  set k := 1/l2 with hk
  have kp : 0 < k := by positivity
  refine ⟨512 * (k+2) * ((2/l2) + k), fun n hn => ?_⟩
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have ln : l2 ≤ log n := log_le_log zero_lt_two nr
  have one : 1 ≤ k * log n := by
    rw [hk, one_div_mul_eq_div, le_div_iff₀ l2p]; linarith
  have l2n : log (2*n) = l2 + log n := by rw [log_mul two_ne_zero np.ne']
  have all : ∀ s t : Gd n, ET 2 t s ≤ 512 * (k+2) * ((2/l2) + k) * (log n)^2 := by
    intro s t
    refine (ET_two_le hn t s).trans ?_
    have A : 1 + log (2*n) ≤ (k+2) * log n := by rw [l2n]; nlinarith
    have B : (if dst s t = 0 then 0 else (Nat.log 2 (dst s t) : ℝ) + 1) ≤ (2/l2 + k) * log n := by
      split_ifs with h
      · have : 0 ≤ log n := by linarith
        positivity
      have h1 : (Nat.log 2 (dst s t) : ℝ) ≤ log (2*n) / l2 := by
        have p := Nat.pow_log_le_self 2 h
        have q' : (2:ℝ)^(Nat.log 2 (dst s t)) ≤ 2*n := by
          exact_mod_cast p.trans (dst_lt s t).le
        have := log_le_log (by positivity) q'
        rw [log_pow] at this
        rwa [le_div_iff₀ l2p]
      have h2 : log (2*n) / l2 ≤ (2/l2) * log n := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by rw [l2n]; linarith) l2p.le
      nlinarith
    have B0 : 0 ≤ (if dst s t = 0 then 0 else (Nat.log 2 (dst s t) : ℝ) + 1) := by
      split_ifs <;> positivity
    have A0 : 0 ≤ (k+2) * log n := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul A B B0 A0
    nlinarith
  refine ⟨all, ?_⟩
  unfold avgT
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun s _ => sum_le_sum fun t _ => all s t).trans_eq ?_
  simp [sum_const]; ring

theorem other_q_polynomial (q : ℝ) (q0 : 0 ≤ q) (q2 : q ≠ 2) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^e ≤ avgT q n := by
  rcases lt_or_gt_of_ne q2 with h | h
  · exact ⟨1/48, (2-q)/3, by norm_num, by linarith, lower_small q q0 h⟩
  · exact ⟨1/256, (q-2)/(2*q), by norm_num, div_pos (by linarith) (by linarith), lower_big q h⟩

/-- hence `q = 2` strictly beats every other exponent `q ≥ 0` on all grids larger than a size that
depends on `q` -/
theorem q2_optimal (q : ℝ) (q0 : 0 ≤ q) (q2 : q ≠ 2) :
    ∀ᶠ n : ℕ in atTop, avgT 2 n < avgT q n := by
  obtain ⟨C, hC⟩ := q2_polylog
  obtain ⟨c, e, c0, e0, h⟩ := other_q_polynomial q q0 q2
  have lim : Tendsto (fun x : ℝ => C * (log x)^2 / x^e) atTop (nhds 0) := by
    have := ((isLittleO_log_rpow_atTop (show 0 < e/2 by linarith)).tendsto_div_nhds_zero).pow 2
    have := this.const_mul C
    rw [zero_pow two_ne_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_pow, ← Real.rpow_natCast (x^(e/2)), ← Real.rpow_mul hx.le, mul_div_assoc]
    congr 3; push_cast; ring
  have small := (lim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds c0)
  filter_upwards [h, small, eventually_ge_atTop 2] with n h1 h2 hn
  have np : (0:ℝ) < (n:ℝ)^e := Real.rpow_pos_of_pos (by positivity) e
  simp only [Function.comp] at h2
  rw [div_lt_iff₀ np] at h2
  exact lt_of_le_of_lt (hC n hn).2 (lt_of_lt_of_le h2 h1)

end Kleinberg

end Main

end AppliedTheorems.SmallWorld
