import Mathlib

/-!
Two yes/no questions as projections with the Lüders rule: commuting questions have a joint classical
distribution, a pair is incompatible iff some state shows an order effect, and the QQ equality holds for
every state.
-/

namespace AppliedTheorems.QuestionOrder

open Matrix
open scoped ComplexOrder

section Q
variable {n : Type} [Fintype n] [DecidableEq n]

def Proj (P : Matrix n n ℂ) : Prop := Pᴴ = P ∧ P * P = P
def ans (P : Matrix n n ℂ) (i : Bool) : Matrix n n ℂ := if i then P else 1 - P
/-- probability: first question P answered i, then Q answered j (Lüders rule) -/
noncomputable def seq (ρ P Q : Matrix n n ℂ) (i j : Bool) : ℂ :=
  (ans Q j * (ans P i * ρ * ans P i) * ans Q j).trace

lemma ans_proj {P : Matrix n n ℂ} (h : Proj P) (i : Bool) : Proj (ans P i) := by
  cases i
  · refine ⟨by simp [ans, h.1], ?_⟩
    simp [ans, sub_mul, mul_sub, h.2]
  · exact h

lemma ans_comm {P Q : Matrix n n ℂ} (h : Commute P Q) (i j : Bool) : Commute (ans P i) (ans Q j) := by
  have h1 : Commute (1 - P) Q := (Commute.one_left Q).sub_left h
  cases i <;> cases j <;> simp only [ans, Bool.false_eq_true, if_true, if_false]
  · exact (Commute.one_right _).sub_right h1
  · exact h1
  · exact (Commute.one_right _).sub_right h
  · exact h

lemma seq_eq {ρ P Q : Matrix n n ℂ} (hP : Proj P) (hQ : Proj Q) (h : Commute P Q) (i j : Bool) :
    seq ρ P Q i j = (ans P i * ans Q j * ρ).trace := by
  have a := (ans_proj hP i).2
  have b := (ans_proj hQ j).2
  have c := (ans_comm h i j).eq
  unfold seq
  generalize ans P i = A at *
  generalize ans Q j = B at *
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, b, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  have : A * B * A = A * B := by rw [mul_assoc, ← c, ← mul_assoc, a]
  rw [this]

lemma seq_nonneg {ρ P Q : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hP : Proj P) (hQ : Proj Q) (i j : Bool) :
    0 ≤ seq ρ P Q i j := by
  have h1 := hρ.mul_mul_conjTranspose_same (ans P i)
  rw [(ans_proj hP i).1] at h1
  have h2 := h1.mul_mul_conjTranspose_same (ans Q j)
  rw [(ans_proj hQ j).1] at h2
  exact h2.trace_nonneg

theorem commuting_is_classical {ρ P Q : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (hP : Proj P) (hQ : Proj Q) (h : Commute P Q) :
    ∃ p : Bool → Bool → ℂ, (∀ i j, 0 ≤ p i j) ∧ (∑ i, ∑ j, p i j = 1) ∧
      (∀ i j, seq ρ P Q i j = p i j) ∧ (∀ i j, seq ρ Q P j i = p i j) ∧
      (∀ i, ∑ j, p i j = (ans P i * ρ).trace) ∧ (∀ j, ∑ i, p i j = (ans Q j * ρ).trace) := by
  have m1 : ∀ i, ∑ j, (ans P i * ans Q j * ρ).trace = (ans P i * ρ).trace := by
    intro i
    rw [Fintype.sum_bool, ← trace_add, ← add_mul, ← mul_add]
    simp [ans]
  have m2 : ∀ j, ∑ i, (ans P i * ans Q j * ρ).trace = (ans Q j * ρ).trace := by
    intro j
    rw [Fintype.sum_bool, ← trace_add, ← add_mul, ← add_mul]
    simp [ans]
  refine ⟨fun i j => (ans P i * ans Q j * ρ).trace, ?_, ?_, fun i j => seq_eq hP hQ h i j, ?_, m1, m2⟩
  · intro i j
    simp only
    rw [← seq_eq hP hQ h]; exact seq_nonneg hρ hP hQ i j
  · simp_rw [m1]
    rw [Fintype.sum_bool, ← trace_add, ← add_mul]
    simp [ans, h1]
  · intro i j
    show seq ρ Q P j i = (ans P i * ans Q j * ρ).trace
    rw [seq_eq hQ hP h.symm, (ans_comm h i j).eq]


def OrderEffect (ρ P Q : Matrix n n ℂ) : Prop := ∃ i j, seq ρ P Q i j ≠ seq ρ Q P j i

/-- sound direction, no extra condition -/
theorem effect_implies_incompatible {ρ P Q : Matrix n n ℂ} (hP : Proj P) (hQ : Proj Q)
    (h : OrderEffect ρ P Q) : ¬ Commute P Q := by
  intro c
  obtain ⟨i, j, hij⟩ := h
  apply hij
  rw [seq_eq hP hQ c, seq_eq hQ hP c.symm, (ans_comm c i j).eq]

/-- every incompatible pair shows an order effect in some state -/
theorem incompatible_iff_some_state {P Q : Matrix n n ℂ} (hP : Proj P) (hQ : Proj Q) :
    ¬ Commute P Q ↔ ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ OrderEffect ρ P Q := by
  constructor
  swap
  · rintro ⟨ρ, _, _, h⟩
    exact effect_implies_incompatible hP hQ h
  intro nc
  by_contra hno
  apply nc
  have key : P * Q * P = Q * P * Q := by
    have hD : (P * Q * P - Q * P * Q)ᴴ = P * Q * P - Q * P * Q := by
      simp [conjTranspose_mul, hP.1, hQ.1, mul_assoc]
    rw [← sub_eq_zero]
    set D := P * Q * P - Q * P * Q with hDdef
    have q0 : ∀ v : n → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      set N := star v ⬝ᵥ v with hN
      have N0 : N ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
      set ρ : Matrix n n ℂ := N⁻¹ • vecMulVec v (star v) with hρ
      have psd : ρ.PosSemidef := by
        refine (posSemidef_vecMulVec_self_star v).smul ?_
        exact inv_nonneg_of_nonneg (dotProduct_star_self_nonneg v)
      have tr1 : ρ.trace = 1 := by
        rw [hρ, trace_smul, trace_vecMulVec, dotProduct_comm, ← hN, smul_eq_mul, inv_mul_cancel₀ N0]
      have eq : seq ρ P Q true true = seq ρ Q P true true := by
        by_contra ne
        exact hno ⟨ρ, psd, tr1, true, true, ne⟩
      have f : ∀ A B : Matrix n n ℂ, Proj A → Proj B → seq ρ A B true true = (A * B * A * ρ).trace := by
        intro A B _ hB
        simp only [seq, ans, if_true]
        rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, hB.2, trace_mul_comm, ← mul_assoc, ← mul_assoc]
      rw [f P Q hP hQ, f Q P hQ hP] at eq
      have : (D * ρ).trace = 0 := by rw [hDdef, sub_mul, trace_sub, eq, sub_self]
      rw [hρ, mul_smul_comm, trace_smul, mul_vecMulVec, trace_vecMulVec, smul_eq_mul,
        mul_eq_zero] at this
      rcases this with h | h
      · exact absurd (inv_eq_zero.1 h) N0
      · rwa [dotProduct_comm] at h
    have psd1 : D.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hD (fun v => (q0 v).ge)
    apply toLin'.injective
    refine LinearMap.ext fun v => ?_
    simpa [toLin'_apply] using psd1.dotProduct_mulVec_zero_iff.1 (q0 v)
  have e1 : P * Q * P * Q * P = P * Q * P := by
    have : P * Q * P * Q * P = P * (Q * P * Q) * P := by simp only [mul_assoc]
    rw [this, ← key]
    simp only [mul_assoc, hP.2]
    rw [← mul_assoc P P, hP.2]
  have z : (P * Q * P - P * Q) * (P * Q * P - P * Q)ᴴ = 0 := by
    have hs : (P * Q * P - P * Q)ᴴ = P * Q * P - Q * P := by
      simp [conjTranspose_mul, hP.1, hQ.1, mul_assoc]
    rw [hs]
    have a : P * Q * P * (P * Q * P) = P * Q * P := by
      calc P * Q * P * (P * Q * P) = P * Q * (P * P) * Q * P := by simp only [mul_assoc]
        _ = P * Q * P := by rw [hP.2, e1]
    have b : P * Q * P * (Q * P) = P * Q * P := by
      rw [← mul_assoc, e1]
    have c : P * Q * (P * Q * P) = P * Q * P := by
      simp only [← mul_assoc]; rw [e1]
    have d : P * Q * (Q * P) = P * Q * P := by
      rw [mul_assoc, ← mul_assoc Q, hQ.2, ← mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, a, b, c, d]
    simp
  have h0 := self_mul_conjTranspose_eq_zero.1 z
  have h1 : P * Q * P = P * Q := sub_eq_zero.1 h0
  have h2 : P * Q * P = Q * P := by
    have := congrArg conjTranspose h1
    simpa [conjTranspose_mul, hP.1, hQ.1, mul_assoc] using this
  exact h1.symm.trans h2

end Q

/-- The "QQ equality": it holds for every state and every pair of projections. -/
theorem quantum_QQ {n : Type} [Fintype n] [DecidableEq n] (ρ P Q : Matrix n n ℂ)
    (hP : Proj P) (hQ : Proj Q) :
    seq ρ P Q true false + seq ρ P Q false true = seq ρ Q P true false + seq ρ Q P false true := by
  have f : ∀ A B : Matrix n n ℂ, Proj A → Proj B → ∀ i j,
      seq ρ A B i j = (ans A i * ans B j * ans A i * ρ).trace := by
    intro A B _ hB i j
    unfold seq
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, (ans_proj hB j).2, trace_mul_comm,
      ← mul_assoc, ← mul_assoc]
  simp only [f P Q hP hQ, f Q P hQ hP, ← trace_add, ← add_mul]
  congr 2
  simp only [ans, Bool.false_eq_true, if_true, if_false, sub_mul, mul_sub, mul_one, one_mul,
    hP.2, hQ.2]
  abel

end AppliedTheorems.QuestionOrder
