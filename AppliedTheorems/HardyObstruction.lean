import Mathlib

/-!
The Hardy state is entangled and its measurement model is non-local, yet the Čech obstruction of
Abramsky, Mansfield and Barbosa vanishes for every possible section. Vanishing is DEFINED here by the
equivalent condition from their paper (a compatible integer family); the equivalence is not proved.
-/

namespace AppliedTheorems.HardyObstruction

open Matrix

/-- The state `(|00> + |01> + |10>)/√3`, unnormalised amplitudes. -/
def psi : Fin 2 → Fin 2 → ℤ := !![1, 1; 1, 0]
/-- (unnormalised) outcome vectors: setting 0 = X basis, setting 1 = computational basis -/
def vec (x a : Fin 2) : Fin 2 → ℤ :=
  if x = 0 then (if a = 0 then ![1, -1] else ![1, 1]) else (if a = 0 then ![1, 0] else ![0, 1])
def amp (x y a b : Fin 2) : ℤ := ∑ i, ∑ j, vec x a i * vec y b j * psi i j
def Poss (x y a b : Fin 2) : Prop := amp x y a b ≠ 0
instance (x y a b) : Decidable (Poss x y a b) := by unfold Poss; infer_instance

/-- a compatible family of integer combinations of possible sections which is exactly `s0` in context
(x0,y0). By Abramsky, Mansfield and Barbosa this is equivalent to vanishing of the Čech obstruction γ(s0). -/
def ObstructionVanishes (x0 y0 a0 b0 : Fin 2) : Prop :=
  ∃ r : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ,
    (∀ x y a b, ¬ Poss x y a b → r x y a b = 0) ∧
    (∀ x a, ∑ b, r x 0 a b = ∑ b, r x 1 a b) ∧
    (∀ y b, ∑ a, r 0 y a b = ∑ a, r 1 y a b) ∧
    (∀ a b, r x0 y0 a b = if a = a0 ∧ b = b0 then 1 else 0)

def mk (l : List ℤ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ :=
  fun x y a b => l.getD (8 * x.val + 4 * y.val + 2 * a.val + b.val) 0

macro "fam" l:term : tactic =>
  `(tactic| (refine ⟨mk $l, ?_, ?_, ?_, ?_⟩ <;> decide))

theorem all_obstructions_vanish :
    ∀ x y a b, Poss x y a b → ObstructionVanishes x y a b := by
  intro x y a b h
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b
  · fam [1,0,0,0, 0,1,-1,1, 0,0,1,0, -2,2,1,0]
  · fam [0,1,0,0, 0,1,-1,1, 0,0,0,1, -2,2,1,0]
  · fam [0,0,1,0, 0,0,-1,2, 0,0,1,0, -2,2,1,0]
  · fam [0,0,0,1, 0,0,-1,2, 0,0,0,1, -2,2,1,0]
  · exact absurd h (by decide)
  · fam [-1,2,-1,1, 0,1,0,0, 0,1,-2,2, 0,1,0,0]
  · fam [-2,2,0,1, 0,0,1,0, 0,1,-2,2, 1,0,0,0]
  · fam [-2,2,0,1, 0,0,0,1, 0,1,-2,2, 0,1,0,0]
  · exact absurd h (by decide)
  · fam [-2,0,2,1, 0,-2,1,2, 0,1,0,0, 1,0,0,0]
  · fam [-1,-1,2,1, 0,-2,1,2, 0,0,1,0, 0,0,1,0]
  · fam [-2,0,2,1, 0,-2,1,2, 0,0,0,1, 0,0,1,0]
  · fam [-2,0,1,2, 0,-2,1,2, 0,1,-1,1, 1,0,0,0]
  · fam [-2,1,0,2, 0,-1,0,2, 0,1,-2,2, 0,1,0,0]
  · fam [-2,0,1,2, 0,-2,1,2, 0,0,-1,2, 0,0,1,0]
  · exact absurd h (by decide)

/-- the state is entangled: not a product vector over ℂ -/
theorem entangled : ¬ ∃ u v : Fin 2 → ℂ, ∀ i j, (psi i j : ℂ) = u i * v j := by
  rintro ⟨u, v, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp [psi] at h00 h01 h10 h11
  rcases h11 with h11 | h11 <;> simp [h11] at h10 h01

/-- yet the model is non-local: no nonnegative weighting of global assignments (a, a', b, b') reproduces a
table which vanishes exactly on the impossible outcomes -/
theorem nonlocal :
    ¬ ∃ w : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℝ, (∀ f g, 0 ≤ w f g) ∧
      (∀ x y a b, Poss x y a b ↔ (∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0) ≠ 0) := by
  rintro ⟨w, hw, h⟩
  have zero : ∀ f g x y, ¬ Poss x y (f x) (g y) → w f g = 0 := by
    intro f g x y hn
    have h0 : (∑ f', ∑ g', if f' x = f x ∧ g' y = g y then w f' g' else 0) = 0 := by
      by_contra hne; exact hn ((h _ _ _ _).2 hne)
    have nn : ∀ f' g', 0 ≤ (if f' x = f x ∧ g' y = g y then w f' g' else 0) := by
      intro f' g'; split <;> simp [hw]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun f' _ => Finset.sum_nonneg fun g' _ => nn f' g')] at h0
    have := h0 f (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => nn f g')] at this
    simpa using this g (Finset.mem_univ _)
  have p := (h 0 0 0 0).1 (by decide)
  apply p
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
  split
  case isFalse => rfl
  case isTrue hfg =>
    have key : ∀ f g : Fin 2 → Fin 2, f 0 = 0 → g 0 = 0 →
        ∃ x y, ¬ Poss x y (f x) (g y) := by decide
    obtain ⟨x, y, hn⟩ := key f g hfg.1 hfg.2
    exact zero f g x y hn

end AppliedTheorems.HardyObstruction
