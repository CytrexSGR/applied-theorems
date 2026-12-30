import Mathlib

/-!
Hofbauer's correspondence between the replicator equation with `n+1` strategies and the Lotka-Volterra
equation with `n` species: trajectories correspond up to a positive change of speed.
Stated as identities between derivatives; the change of time itself is not constructed.
-/

namespace AppliedTheorems.ReplicatorLotkaVolterra

open scoped BigOperators
open MeasureTheory

section LV
variable {n : ℕ}

/-- Replicator field with n+1 strategies and payoff matrix A. -/
def rep (A : Fin (n+1) → Fin (n+1) → ℝ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  x i * ((∑ j, A i j * x j) - ∑ k, x k * ∑ j, A k j * x j)

/-- Lotka-Volterra field with n species. -/
def lv (r : Fin n → ℝ) (B : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i * (r i + ∑ j, B i j * y j)

/-- Every replicator trajectory, seen in the ratios y_i = x_i / x_last, is a Lotka-Volterra
trajectory run at the positive speed x_last. -/
theorem replicator_to_lv (A : Fin (n+1) → Fin (n+1) → ℝ)
    (x : ℝ → Fin (n+1) → ℝ) (t : ℝ) (hpos : 0 < x t (Fin.last n))
    (hx : ∀ i, HasDerivAt (fun s => x s i) (rep A (x t) i) t) (i : Fin n) :
    HasDerivAt (fun s => x s i.castSucc / x s (Fin.last n))
      (x t (Fin.last n) *
        lv (fun i => A i.castSucc (Fin.last n) - A (Fin.last n) (Fin.last n))
          (fun i j => A i.castSucc j.castSucc - A (Fin.last n) j.castSucc)
          (fun j => x t j.castSucc / x t (Fin.last n)) i) t := by
  have h := (hx i.castSucc).fun_div (hx (Fin.last n)) hpos.ne'
  refine h.congr_deriv ?_
  have hne := hpos.ne'
  set L := x t (Fin.last n) with hL
  have e : ∀ k : Fin (n+1), (∑ j, A k j * x t j)
      = (∑ j : Fin n, A k j.castSucc * x t j.castSucc) + A k (Fin.last n) * L :=
    fun k => Fin.sum_univ_castSucc _
  have s : (∑ j : Fin n, (A i.castSucc j.castSucc - A (Fin.last n) j.castSucc) *
        (x t j.castSucc / L))
      = ((∑ j : Fin n, A i.castSucc j.castSucc * x t j.castSucc)
          - ∑ j : Fin n, A (Fin.last n) j.castSucc * x t j.castSucc) / L := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [rep, lv, s, e i.castSucc, e (Fin.last n), ← hL]
  field_simp
  ring

/-- Conversely every positive Lotka-Volterra trajectory gives a replicator trajectory in the
simplex, run at positive speed 1+Σy. -/
theorem lv_to_replicator (r : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (y : ℝ → Fin n → ℝ) (t : ℝ) (hpos : ∀ i, 0 < y t i)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (lv r B (y t) i) t) :
    let A : Fin (n+1) → Fin (n+1) → ℝ :=
      Fin.snoc (fun i => Fin.snoc (B i) (r i)) 0
    let X : ℝ → Fin (n+1) → ℝ := fun s i =>
      (Fin.snoc (y s) 1 : Fin (n+1) → ℝ) i / (1 + ∑ j, y s j)
    (∀ i, 0 < X t i) ∧ ∑ i, X t i = 1 ∧
      ∀ i, HasDerivAt (fun s => X s i) ((1 + ∑ j, y t j) * rep A (X t) i) t := by
  intro A X
  have hD : 0 < 1 + ∑ j, y t j := by
    have : 0 ≤ ∑ j, y t j := Finset.sum_nonneg (fun j _ => (hpos j).le)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine div_pos ?_ hD
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using hpos j
  · simp only [X, ← Finset.sum_div, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm, div_self hD.ne']
  · intro i
    have hsum : HasDerivAt (fun s => 1 + ∑ j, y s j) (∑ j, lv r B (y t) j) t :=
      (HasDerivAt.fun_sum (fun j _ => hy j)).const_add 1
    set D := 1 + ∑ j, y t j with hDdef
    set G : Fin n → ℝ := fun i => r i + ∑ j, B i j * y t j with hG
    have fit : ∀ i : Fin n, (∑ j, A i.castSucc j * X t j) = G i / D := by
      intro i
      simp only [A, X, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hG, ← hDdef]
      rw [add_comm, add_div, Finset.sum_div]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun j _ => by ring)
    have fitl : (∑ j, A (Fin.last n) j * X t j) = 0 := by simp [A]
    have mean : (∑ k, X t k * ∑ j, A k j * X t j) = (∑ j, lv r B (y t) j) / D^2 := by
      rw [Fin.sum_univ_castSucc, fitl, mul_zero, add_zero, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [fit]
      simp only [X, Fin.snoc_castSucc, lv, hG, ← hDdef]
      field_simp
    induction i using Fin.lastCases with
    | last =>
      have h := (hasDerivAt_const t (1:ℝ)).fun_div hsum hD.ne'
      have e : (fun s => X s (Fin.last n)) = fun s => 1 / (1 + ∑ j, y s j) := by
        funext s; simp [X]
      rw [e]
      refine h.congr_deriv ?_
      simp only [rep]
      rw [fitl, mean]
      simp only [X, Fin.snoc_last, ← hDdef]
      field_simp
      ring
    | cast i =>
      have h := (hy i).fun_div hsum hD.ne'
      have e : (fun s => X s i.castSucc) = fun s => y s i / (1 + ∑ j, y s j) := by
        funext s; simp [X]
      rw [e]
      refine h.congr_deriv ?_
      simp only [rep]
      rw [fit, mean]
      simp only [X, Fin.snoc_castSucc, ← hDdef]
      have : lv r B (y t) i = y t i * G i := rfl
      rw [this]
      field_simp

end LV

end AppliedTheorems.ReplicatorLotkaVolterra
