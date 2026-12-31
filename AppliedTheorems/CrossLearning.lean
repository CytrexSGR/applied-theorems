import Mathlib

/-!
Cross's learning rule with ONE learner and stationary rewards taking finitely many values in
`[0,1]`: started at `y 0`, the process
after `n` steps of size `α` is close in mean square to `y (nα)`, uniformly for `nα ≤ T`, as `α → 0`, where
`y` is a given solution of the replicator equation. The two-player theorem of Börgers and Sarin is not
proved here.
-/

namespace AppliedTheorems.CrossLearning

open scoped BigOperators
open MeasureTheory

section Cross
variable {n m : ℕ}
/- Action j is drawn with probability x j; then reward value `val k ∈ [0,1]` with prob p j k. -/
variable (p : Fin n → Fin m → ℝ) (val : Fin m → ℝ)

def fit (j : Fin n) : ℝ := ∑ k, p j k * val k
def upd (α : ℝ) (j : Fin n) (r : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i + α * r * ((if i = j then 1 else 0) - x i)
def F (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * (fit p val i - ∑ j, x j * fit p val j)
/-- Expectation of g(state after N Cross-learning steps) started in x. -/
def Ex (α : ℝ) (g : (Fin n → ℝ) → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, x => g x
  | N+1, x => ∑ j, x j * ∑ k, p j k * Ex α g N (upd α j (val k) x)

structure Data : Prop where
  p0 : ∀ j k, 0 ≤ p j k
  p1 : ∀ j, ∑ k, p j k = 1
  v0 : ∀ k, 0 ≤ val k
  v1 : ∀ k, val k ≤ 1

def Simplex (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

theorem drift (hd : Data p val) (α : ℝ) (x : Fin n → ℝ) (hx : ∑ i, x i = 1) (i : Fin n) :
    ∑ j, x j * ∑ k, p j k * (upd α j (val k) x i - x i) = α * F p val x i := by
  have h : ∀ j, ∑ k, p j k * (upd α j (val k) x i - x i)
      = α * fit p val j * ((if i = j then 1 else 0) - x i) := by
    intro j
    simp only [fit, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by unfold upd; ring)
  simp only [h]
  have e : ∀ j, x j * (α * fit p val j * ((if i = j then 1 else 0) - x i))
      = (if i = j then α * (x j * fit p val j) else 0) - α * x i * (x j * fit p val j) := by
    intro j; split <;> ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]
  unfold F; ring

/-- Expected one-step change divided by the step size is exactly the replicator field. -/
theorem cross_drift (hd : Data p val) (α : ℝ) (hα : α ≠ 0) (x : Fin n → ℝ)
    (hx : Simplex x) (i : Fin n) :
    (∑ j, x j * ∑ k, p j k * (upd α j (val k) x i - x i)) / α
      = x i * (fit p val i - ∑ j, x j * fit p val j) := by
  rw [drift p val hd α x hx.2, mul_div_cancel_left₀ _ hα]; rfl

theorem upd_simplex (α r : ℝ) (h0 : 0 ≤ α * r) (h1 : α * r ≤ 1) (j : Fin n)
    (x : Fin n → ℝ) (hx : Simplex x) : Simplex (upd α j r x) := by
  constructor
  · intro i
    have : upd α j r x i = (1 - α*r) * x i + α * r * (if i = j then 1 else 0) := by
      unfold upd; ring
    rw [this]
    refine add_nonneg (mul_nonneg (by linarith) (hx.1 i)) (mul_nonneg h0 ?_)
    split <;> norm_num
  · simp only [upd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hx.2]
    ring

theorem x_le_one (x : Fin n → ℝ) (hx : Simplex x) (i : Fin n) : x i ≤ 1 := by
  rw [← hx.2]; exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

theorem fit_bd (hd : Data p val) (j : Fin n) : 0 ≤ fit p val j ∧ fit p val j ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hd.p0 j k) (hd.v0 k)), ?_⟩
  rw [← hd.p1 j]
  exact Finset.sum_le_sum (fun k _ => mul_le_of_le_one_right (hd.p0 j k) (hd.v1 k))

theorem mean_bd (hd : Data p val) (x : Fin n → ℝ) (hx : Simplex x) :
    0 ≤ ∑ j, x j * fit p val j ∧ ∑ j, x j * fit p val j ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hx.1 j) (fit_bd p val hd j).1), ?_⟩
  rw [← hx.2]
  exact Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 j) (fit_bd p val hd j).2)

theorem F_bd (hd : Data p val) (x : Fin n → ℝ) (hx : Simplex x) (i : Fin n) : |F p val x i| ≤ 1 := by
  have a := fit_bd p val hd i
  have b := mean_bd p val hd x hx
  unfold F
  rw [abs_mul, abs_of_nonneg (hx.1 i)]
  have : |fit p val i - ∑ j, x j * fit p val j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  exact mul_le_one₀ (x_le_one x hx i) (abs_nonneg _) this

/-- squared distance -/
def D2 (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i)^2

theorem F_lip (hd : Data p val) (x y : Fin n → ℝ) (hx : Simplex x) (hy : Simplex y) :
    ∑ i, (F p val x i - F p val y i)^2 ≤ (2 + 2 * (n:ℝ)^2) * D2 x y := by
  set mx := ∑ j, x j * fit p val j with hmx
  set my := ∑ j, y j * fit p val j with hmy
  have hm : (mx - my)^2 ≤ n * D2 x y := by
    have e : mx - my = ∑ j, (x j - y j) * fit p val j := by
      rw [hmx, hmy, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, D2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (Nat.cast_nonneg _)
    have a := fit_bd p val hd j
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a.1 a.2)
  have each : ∀ i, (F p val x i - F p val y i)^2 ≤ 2 * (x i - y i)^2 + 2 * (mx - my)^2 := by
    intro i
    have e : F p val x i - F p val y i
        = (x i - y i) * (fit p val i - mx) + y i * (my - mx) := by
      unfold F; rw [← hmx, ← hmy]; ring
    have a := fit_bd p val hd i
    have b := mean_bd p val hd x hx
    have q1 : (fit p val i - mx)^2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have q2 : (y i)^2 ≤ 1 := pow_le_one₀ (hy.1 i) (x_le_one y hy i)
    have u : ((x i - y i) * (fit p val i - mx))^2 ≤ (x i - y i)^2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) q1
    have v : (y i * (my - mx))^2 ≤ (mx - my)^2 := by
      rw [mul_pow, show (my - mx)^2 = (mx-my)^2 by ring]
      exact mul_le_of_le_one_left (sq_nonneg _) q2
    rw [e]
    nlinarith [sq_nonneg ((x i - y i) * (fit p val i - mx) - y i * (my - mx)), u, v]
  refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (n:ℝ) * (2 * (mx-my)^2) ≤ n * (2 * (n * D2 x y)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  unfold D2 at this ⊢
  nlinarith

theorem euler_error (hd : Data p val) (y : ℝ → Fin n → ℝ)
    (hy : ∀ t, Simplex (y t)) (hode : ∀ t i, HasDerivAt (fun s => y s i) (F p val (y t) i) t) :
    ∀ t α : ℝ, 0 ≤ α → ∀ i, |y (t+α) i - y t i - α * F p val (y t) i| ≤ 4 * α^2 := by
  intro t α hα i
  have ylip : ∀ s, t ≤ s → ∀ j, |y s j - y t j| ≤ s - t := by
    intro s hs j
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := Set.univ)
      (f := fun s => y s j) (f' := fun s => F p val (y s) j)
      (fun u _ => (hode u j).hasDerivWithinAt)
      (fun u _ => by simpa using F_bd p val hd (y u) (hy u) j) convex_univ
      (Set.mem_univ t) (Set.mem_univ s)
    simpa [abs_of_nonneg (sub_nonneg.2 hs)] using this
  have Flip : ∀ s, t ≤ s → |F p val (y s) i - F p val (y t) i| ≤ 4 * (s - t) := by
    intro s hs
    -- a bound independent of n: derivative of the mean
    have hm' : |(∑ j, y s j * fit p val j) - ∑ j, y t j * fit p val j| ≤ 2 * (s-t) := by
      have der : ∀ u, HasDerivAt (fun u => ∑ j, y u j * fit p val j)
          (∑ j, F p val (y u) j * fit p val j) u := fun u =>
        HasDerivAt.fun_sum (fun j _ => (hode u j).mul_const _)
      have bd : ∀ u, ‖∑ j, F p val (y u) j * fit p val j‖ ≤ 2 := by
        intro u
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have b := mean_bd p val hd (y u) (hy u)
        refine (Finset.sum_le_sum (g := fun j => y u j * fit p val j
          + y u j * (∑ k, y u k * fit p val k)) (fun j _ => ?_)).trans ?_
        · have a := fit_bd p val hd j
          have h0 := (hy u).1 j
          rw [abs_mul, abs_of_nonneg a.1]
          refine (mul_le_of_le_one_right (abs_nonneg _) a.2).trans ?_
          unfold F
          rw [abs_mul, abs_of_nonneg h0, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ h0
          rw [abs_le]; constructor <;> linarith [a.1, b.1]
        · rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hy u).2]; linarith [b.2]
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2) (s := Set.univ)
        (fun u _ => (der u).hasDerivWithinAt) (fun u _ => bd u) convex_univ
        (Set.mem_univ t) (Set.mem_univ s)
      simpa [abs_of_nonneg (sub_nonneg.2 hs)] using this
    have e : F p val (y s) i - F p val (y t) i
        = (y s i - y t i) * (fit p val i - ∑ j, y s j * fit p val j)
          + y t i * ((∑ j, y t j * fit p val j) - ∑ j, y s j * fit p val j) := by
      unfold F; ring
    have a := fit_bd p val hd i
    have b := mean_bd p val hd (y s) (hy s)
    have q : |fit p val i - ∑ j, y s j * fit p val j| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ((hy t).1 i), abs_sub_comm (∑ j, y t j * fit p val j)]
    have u := mul_le_mul (ylip s hs i) q (abs_nonneg _) (sub_nonneg.2 hs)
    have v := mul_le_mul (x_le_one (y t) (hy t) i) hm' (abs_nonneg _) zero_le_one
    linarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 * α)
    (s := Set.Icc t (t+α))
    (f := fun s => y s i - s * F p val (y t) i)
    (f' := fun s => F p val (y s) i - F p val (y t) i)
    (fun u _ => by
      have := (hode u i).sub ((hasDerivAt_id u).mul_const (F p val (y t) i))
      rw [one_mul] at this
      exact this.hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact (Flip u hu.1).trans (by linarith [hu.2]))
    (convex_Icc _ _) (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hα] at this
  have e : y (t+α) i - y t i - α * F p val (y t) i
      = y (t+α) i - (t+α) * F p val (y t) i - (y t i - t * F p val (y t) i) := by ring
  rw [e]; refine this.trans (le_of_eq (by ring))

set_option maxHeartbeats 2000000 in
/-- Convergence in the continuum limit: Cross learning with step α, started at y 0, stays in mean
square
close to any simplex solution y of the replicator ODE, uniformly for times N·α ≤ T, as α → 0. -/
theorem cross_converges (hd : Data p val) (y : ℝ → Fin n → ℝ)
    (hy : ∀ t, Simplex (y t)) (hode : ∀ t i, HasDerivAt (fun s => y s i) (F p val (y t) i) t)
    (T ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ α, 0 < α → α < δ → ∀ N : ℕ, (N:ℝ) * α ≤ T →
      Ex p val α (fun x => D2 x (y (N * α))) N (y 0) < ε := by
  set L : ℝ := 2 + 2 * (n:ℝ)^2 with hL
  have hL0 : 0 ≤ L := by positivity
  have euler := euler_error p val hd y hy hode
  -- recursion for the mean square error
  set C : ℝ := 41 * (n:ℝ) with hC
  set M : ℝ := 3 + 2 * L with hM
  have hM0 : 0 ≤ M := by positivity
  have hC0 : 0 ≤ C := by positivity
  have main : ∀ α, 0 < α → α ≤ 1 → ∀ N : ℕ, ∀ (t : ℝ) (x : Fin n → ℝ), Simplex x →
      Ex p val α (fun z => D2 z (y (t + N * α))) N x
        ≤ (1 + α * M)^N * D2 x (y t) + N * (C * α^2) * (1 + α * M)^N := by
    intro α hα hα1 N
    have hq : 1 ≤ 1 + α * M := le_add_of_nonneg_right (by positivity)
    induction N with
    | zero => intro t x _; simp [Ex]
    | succ N ih =>
      intro t x hx
      set q := 1 + α * M with hqd
      have step : ∀ j k, Ex p val α (fun z => D2 z (y (t + (N+1:ℕ) * α))) N (upd α j (val k) x)
          ≤ q^N * D2 (upd α j (val k) x) (y (t+α)) + N * (C * α^2) * q^N := by
        intro j k
        have e : t + ((N+1:ℕ):ℝ) * α = (t+α) + N * α := by push_cast; ring
        rw [e]
        refine ih (t+α) _ (upd_simplex α _ (mul_nonneg hα.le (hd.v0 k)) ?_ j x hx)
        exact mul_le_one₀ hα1 (hd.v0 k) (hd.v1 k)
      -- one step
      have one : ∑ j, x j * ∑ k, p j k * D2 (upd α j (val k) x) (y (t+α))
          ≤ q * D2 x (y t) + C * α^2 := by
        set z := y (t+α) with hz
        have coord : ∀ i, ∑ j, x j * ∑ k, p j k * (upd α j (val k) x i - z i)^2
            ≤ (x i - z i)^2 + 2 * (x i - z i) * (α * F p val x i) + α^2
              + 2 * (x i - z i) * 0 := by
          intro i
          have pt : ∀ j k, (upd α j (val k) x i - z i)^2
              ≤ (x i - z i)^2 + 2 * (x i - z i) * (upd α j (val k) x i - x i) + α^2 := by
            intro j k
            have b : |upd α j (val k) x i - x i| ≤ α := by
              have e : upd α j (val k) x i - x i
                  = α * (val k * ((if i = j then 1 else 0) - x i)) := by unfold upd; ring
              rw [e, abs_mul, abs_of_pos hα]
              refine mul_le_of_le_one_right hα.le ?_
              rw [abs_mul, abs_of_nonneg (hd.v0 k)]
              refine mul_le_one₀ (hd.v1 k) (abs_nonneg _) ?_
              have h0 := hx.1 i
              have h1 := x_le_one x hx i
              rw [abs_le]; split <;> constructor <;> linarith
            have b2 := sq_le_sq' (neg_le_of_abs_le b) (le_of_abs_le b)
            nlinarith
          have s : ∑ j, x j * ∑ k, p j k * ((x i - z i)^2
              + 2 * (x i - z i) * (upd α j (val k) x i - x i) + α^2)
              = (x i - z i)^2 + 2 * (x i - z i) * (α * F p val x i) + α^2 := by
            have inner : ∀ j, ∑ k, p j k * ((x i - z i)^2
                + 2 * (x i - z i) * (upd α j (val k) x i - x i) + α^2)
                = ((x i - z i)^2 + α^2)
                  + 2 * (x i - z i) * ∑ k, p j k * (upd α j (val k) x i - x i) := by
              intro j
              have : ∀ k, p j k * ((x i - z i)^2
                  + 2 * (x i - z i) * (upd α j (val k) x i - x i) + α^2)
                  = p j k * ((x i - z i)^2 + α^2)
                    + 2 * (x i - z i) * (p j k * (upd α j (val k) x i - x i)) :=
                fun k => by ring
              simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                hd.p1, one_mul]
            simp only [inner]
            have : ∀ j, x j * ((x i - z i)^2 + α^2
                + 2 * (x i - z i) * ∑ k, p j k * (upd α j (val k) x i - x i))
                = x j * ((x i - z i)^2 + α^2)
                  + 2 * (x i - z i) * (x j * ∑ k, p j k * (upd α j (val k) x i - x i)) :=
              fun j => by ring
            simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hx.2,
              one_mul]
            rw [drift p val hd α x hx.2]; ring
          rw [mul_zero, add_zero, ← s]
          exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (pt j k) (hd.p0 j k)))
            (hx.1 j))
        have swap : ∑ j, x j * ∑ k, p j k * D2 (upd α j (val k) x) z
            = ∑ i, ∑ j, x j * ∑ k, p j k * (upd α j (val k) x i - z i)^2 := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [D2, Finset.mul_sum]
        rw [swap]
        have bound : ∀ i, (x i - z i)^2 + 2 * (x i - z i) * (α * F p val x i) + α^2
            + 2 * (x i - z i) * 0
            ≤ (1 + 3 * α) * (x i - y t i)^2 + 2 * α * (F p val x i - F p val (y t) i)^2
              + 41 * α^2 := by
          intro i
          have r := euler t α hα.le i
          rw [← hz] at r
          set ρ := z i - y t i - α * F p val (y t) i with hρ
          set a := x i - y t i with ha
          set d := F p val x i - F p val (y t) i with hdd
          have ez : x i - z i = a - α * F p val (y t) i - ρ := by rw [ha, hρ]; ring
          have eF : F p val x i = F p val (y t) i + d := by rw [hdd]; ring
          have f1 := F_bd p val hd x hx i
          have f2 := F_bd p val hd (y t) (hy t) i
          have q1 : (F p val x i)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 f1
          have q2 : (F p val (y t) i)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 f2
          -- (x - z + αFx)² = (a + αd - ρ)²
          have key : (x i - z i)^2 + 2 * (x i - z i) * (α * F p val x i)
              ≤ (a + α * d - ρ)^2 := by
            have : a + α * d - ρ = (x i - z i) + α * F p val x i := by rw [ez, eF]; ring
            rw [this]; nlinarith only [sq_nonneg (α * F p val x i)]
          have ρ2 : ρ^2 ≤ 16 * α^4 := by
            have := sq_le_sq' (neg_le_of_abs_le r) (le_of_abs_le r)
            exact this.trans (le_of_eq (by ring))
          have d2 : α^2 * d^2 ≤ α * d^2 := by
            have : α^2 ≤ α := by nlinarith only [hα, hα1]
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          have young : (a + α * d - ρ)^2 ≤ (1+α) * (a + α*d)^2 + (1 + α⁻¹) * ρ^2 := by
            have h0 : 0 ≤ α⁻¹ * (α * (a + α*d) + ρ)^2 :=
              mul_nonneg (inv_nonneg.2 hα.le) (sq_nonneg _)
            have e : α⁻¹ * (α * (a + α*d) + ρ)^2
                = α * (a+α*d)^2 + 2 * (a+α*d) * ρ + α⁻¹ * ρ^2 := by field_simp; ring
            have e2 : (a + α * d - ρ)^2 = (a+α*d)^2 - 2 * (a+α*d) * ρ + ρ^2 := by ring
            have e3 : (1+α) * (a + α*d)^2 + (1 + α⁻¹) * ρ^2
                = (a+α*d)^2 + α * (a+α*d)^2 + ρ^2 + α⁻¹ * ρ^2 := by ring
            have h1 : 0 ≤ α * (a+α*d)^2 + 2 * (a+α*d) * ρ + α⁻¹ * ρ^2 := e ▸ h0
            have h2 : 0 ≤ α * (a+α*d)^2 + α⁻¹ * ρ^2 - 2 * (-((a+α*d) * ρ)) := by linarith only [h1]
            have h0' : 0 ≤ α⁻¹ * (α * (a + α*d) + ρ)^2 := h0
            have f : α⁻¹ * (α * (a + α*d) - ρ)^2
                = α * (a+α*d)^2 - 2 * (a+α*d) * ρ + α⁻¹ * ρ^2 := by field_simp; ring
            have g : 0 ≤ α⁻¹ * (α * (a + α*d) - ρ)^2 :=
              mul_nonneg (inv_nonneg.2 hα.le) (sq_nonneg _)
            have g' : 0 ≤ α⁻¹ * (α * (a + α*d) + ρ)^2 := h0
            linarith only [e, g', e2, e3]
          have ρ3 : (1 + α⁻¹) * ρ^2 ≤ 32 * α^2 := by
            have h1 : (1 + α⁻¹) * ρ^2 ≤ (1 + α⁻¹) * (16 * α^4) :=
              mul_le_mul_of_nonneg_left ρ2 (by positivity)
            have h2 : (1 + α⁻¹) * (16 * α^4) = 16 * α^4 + 16 * α^3 := by field_simp
            have h3 : α^4 ≤ α^2 := pow_le_pow_of_le_one hα.le hα1 (by norm_num)
            have h4 : α^3 ≤ α^2 := pow_le_pow_of_le_one hα.le hα1 (by norm_num)
            linarith
          have dlim : |d| ≤ 2 := by
            rw [hdd]; exact (abs_sub _ _).trans (by linarith)
          have alim : |a| ≤ 1 := by
            rw [ha, abs_le]
            constructor <;> linarith [hx.1 i, x_le_one x hx i, (hy t).1 i,
              x_le_one (y t) (hy t) i]
          have d4 : α^2 * d^2 ≤ α^2 * 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have := sq_le_sq' (neg_le_of_abs_le dlim) (le_of_abs_le dlim)
            linarith
          have s1 : (a + α*d)^2 ≤ (1+α) * a^2 + α * d^2 + 4 * α^2 := by
            have := mul_nonneg hα.le (sq_nonneg (a - d))
            nlinarith only [this, d4]
          have s2 : (1+α) * (a+α*d)^2 ≤ (1+α) * ((1+α) * a^2 + α * d^2 + 4 * α^2) :=
            mul_le_mul_of_nonneg_left s1 (by linarith)
          have h5 : α^2 * a^2 ≤ α * a^2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          have h6 : α^2 * d^2 ≤ α * d^2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          have h7 : α^3 ≤ α^2 := pow_le_pow_of_le_one hα.le hα1 (by norm_num)
          have ex : (1+α) * ((1+α) * a^2 + α * d^2 + 4 * α^2)
              = a^2 + 2*(α*a^2) + α^2*a^2 + α*d^2 + α^2*d^2 + 4*α^2 + 4*α^3 := by ring
          linarith only [key, young, ρ3, s2, ex, h5, h6, h7]
        refine (Finset.sum_le_sum (fun i _ => (coord i).trans (bound i))).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have fl := F_lip p val hd x (y t) hx (hy t)
        rw [← hL] at fl
        have := mul_le_mul_of_nonneg_left fl (by positivity : (0:ℝ) ≤ 2 * α)
        unfold D2 at this ⊢
        rw [hqd, hM, hC]; linarith only [this]
      -- assemble
      show ∑ j, x j * ∑ k, p j k *
          Ex p val α (fun z => D2 z (y (t + (N+1:ℕ) * α))) N (upd α j (val k) x) ≤ _
      have hq0 : 0 ≤ q := le_trans zero_le_one hq
      have h1 : ∑ j, x j * ∑ k, p j k *
            Ex p val α (fun z => D2 z (y (t + (N+1:ℕ) * α))) N (upd α j (val k) x)
          ≤ ∑ j, x j * ∑ k, p j k *
            (q^N * D2 (upd α j (val k) x) (y (t+α)) + N * (C * α^2) * q^N) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (step j k) (hd.p0 j k)))
          (hx.1 j))
      have avg : ∀ (w d : Fin m → ℝ) (c R : ℝ), ∑ k, w k = 1 →
          ∑ k, w k * (c * d k + R) = c * (∑ k, w k * d k) + R := by
        intro w d c R hw
        have e : ∀ k, w k * (c * d k + R) = c * (w k * d k) + w k * R := fun k => by ring
        simp only [e, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
      have avg' : ∀ (d : Fin n → ℝ) (c R : ℝ),
          ∑ j, x j * (c * d j + R) = c * (∑ j, x j * d j) + R := by
        intro d c R
        have e : ∀ j, x j * (c * d j + R) = c * (x j * d j) + x j * R := fun j => by ring
        simp only [e, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.sum_mul, hx.2, one_mul]
      have h2 : ∑ j, x j * ∑ k, p j k *
            (q^N * D2 (upd α j (val k) x) (y (t+α)) + N * (C * α^2) * q^N)
          = q^N * (∑ j, x j * ∑ k, p j k * D2 (upd α j (val k) x) (y (t+α)))
            + N * (C * α^2) * q^N := by
        rw [← avg']
        exact Finset.sum_congr rfl (fun j _ => by rw [avg _ _ _ _ (hd.p1 j)])
      refine h1.trans (h2.le.trans ?_)
      have h3 := mul_le_mul_of_nonneg_left one (pow_nonneg hq0 N)
      have h4 : q^N ≤ q^(N+1) := pow_le_pow_right₀ hq (Nat.le_succ N)
      have h5 : ((N:ℝ)+1) * (C * α^2) * q^N ≤ ((N:ℝ)+1) * (C * α^2) * q^(N+1) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      push_cast
      rw [pow_succ q N] at h5 ⊢
      linarith only [h3, h5]
  set B : ℝ := |T| * C * Real.exp (|T| * M) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min 1 (ε / (B+1)), lt_min one_pos (by positivity), fun α hα hδ N hN => ?_⟩
  have h1 := main α hα (hδ.le.trans (min_le_left _ _)) N 0 (y 0) (hy 0)
  have d0 : D2 (y 0) (y 0) = 0 := by simp [D2]
  rw [d0, mul_zero, zero_add] at h1
  simp only [zero_add] at h1
  refine lt_of_le_of_lt h1 ?_
  have hNT : (N:ℝ) * α ≤ |T| := hN.trans (le_abs_self _)
  have pw : (1 + α * M)^N ≤ Real.exp (|T| * M) := by
    have a : 1 + α * M ≤ Real.exp (α * M) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) a N).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNT hM0
  have hb : (N:ℝ) * (C * α^2) * (1 + α * M)^N ≤ B * α := by
    have e : (N:ℝ) * (C * α^2) = ((N:ℝ) * α) * C * α := by ring
    rw [e, hB]
    have := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNT hC0) hα.le) pw
      (by positivity) (by positivity)
    refine this.trans (le_of_eq (by ring))
  refine lt_of_le_of_lt hb ?_
  have h2 : α < ε / (B+1) := hδ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith

end Cross

end AppliedTheorems.CrossLearning
