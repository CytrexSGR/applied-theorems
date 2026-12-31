import Mathlib

/-!
# Question order effects: which pairs of tables have a projective quantum model?

Two yes/no questions `A` and `B` are asked in both orders. `p i j` is the probability of answering
`A = i` and then `B = j` when `A` is asked first; `q j i` is the probability of `B = j` and then
`A = i` when `B` is asked first. A projective model (Wang and Busemeyer) consists of two orthogonal
projections `P`, `Q` on `ℂⁿ` and a density matrix `ρ`, the same in both orders, with the Lüders
rule: `p i j = tr (Q_j P_i ρ P_i Q_j)` and `q j i = tr (P_i Q_j ρ Q_j P_i)`. The projections may
have any rank.

## What is proved

* `theorem_A`: for two probability tables, a model exists in some finite dimension if and only if
  the QQ equality `p(yy) + p(nn) = q(yy) + q(nn)` and four quadratic inequalities hold (`Criterion`).
  Necessity (`criterion_of_model`) is stated for every finite dimension, real or complex scalars,
  pure or mixed states.
* `theorem_A_dim_four`: whenever there is a model, there is one with real `4 × 4` matrices and a
  pure state.
* `theorem_B`, `dimension_four_is_sharp`: the tables `p = (5, 3, 5, 3) / 16`, `q` uniform, which
  satisfy all four inequalities strictly (`witness_strict`), have a model in dimension four and none
  in dimension at most three, not even with complex matrices and a mixed state.
* `cell_order_effect_le`, `cell_order_effect_sharp`: `|p(i,j) - q(j,i)| ≤ 2 / (3 √3)`, attained by
  a real qubit.
* `marginal_order_effect_le`, `marginal_order_effect_sharp`: asking a question second instead of
  first changes the probability of "yes" by at most `1 / 2`, attained by a real qubit.
* `cell_order_effects_add_le`: `|p(yy) - q(yy)| + |p(yn) - q(ny)| ≤ 1 / 2`.

## What is not proved

* The exact region of the pairs `(p(yy) - q(yy), p(yn) - q(ny))`, its convexity, its support
  function and the fact that qubits fill it are not formalised here; only the bounds above are.
* Models on infinite-dimensional Hilbert spaces are not covered.
* The model assumes the same initial state and the same projections in both orders, sharp
  (projective) measurements with the Lüders update, and exact population probabilities. Nothing is
  said about general measurements (POVMs, instruments) or about statistical testing.

## Proof idea

* Necessity. With `U = P_i Q_y` and `V = P_i Q_n` one has `U + V = P_i`. Cauchy–Schwarz for the form
  `tr (U ρ Vᴴ)` bounds the difference between the marginal of `A` asked first and asked second,
  which is a rewriting of inequalities (1), (2); exchanging the questions gives (3), (4). QQ follows
  from `PQP + (1-P)(1-Q)(1-P) = 1 - P - Q + PQ + QP`.
* Sufficiency. The inequalities say that four symmetric `2 × 2` matrices are positive semidefinite.
  They give two families of four unit vectors in `ℝ⁴` with prescribed inner products, one for each
  question. By QQ the two families share the Gram matrix of three vectors, so an isometry glues
  them. Each projection is the orthogonal projection onto the orthogonal complement of the two
  differences of the vectors it has to exchange.
* Dimension three. There is an answer to each question whose projection has rank at most one. For
  such projections `X`, `Y` one has `XYX = μ X` and `YXY = μ Y` with the same `μ` unless `XY = 0`,
  so the corresponding cells of the two tables agree when both first marginals equal `1 / 2`.
* Cell bound. For projections `X`, `Y` and `D = X - Y` one has `XYX - YXY = D - D³`, and
  `-1 ≤ D ≤ 1`.

## Sources

* J. Wang, J. R. Busemeyer, A quantum question order model supported by empirical tests of an a
  priori and precise prediction, Topics in Cognitive Science 5 (2013) 689 (the model and the QQ
  equality).
* Z. Wang, T. Solloway, R. M. Shiffrin, J. R. Busemeyer, Context effects produced by question orders
  reveal quantum nature of human judgments, PNAS 111 (2014) 9431.
* T. Boyer-Kassem, S. Duchêne, E. Guerci, Testing quantum-like models of judgment for question order
  effect, Mathematical Social Sciences 80 (2016) 33 (asks what constraints apply when the
  projections have higher rank).
* C. Budroni, T. Moroder, M. Kleinmann, O. Gühne, Bounding temporal quantum correlations,
  Physical Review Letters 111 (2013) 020403 (moment matrices for sequential measurements).
* A. Khrennikov's work on interference of probabilities (necessity: interference coefficients of
  absolute value at most one), and S. Wu, arXiv:2611.24604 (the bound `1 / 2` on order effects).
-/

namespace AppliedTheorems.OrderEffects

open Matrix
open scoped ComplexOrder RealInnerProductSpace

/-! ## Definitions -/

section Defs
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- An orthogonal projection: Hermitian and idempotent. -/
def IsProj (P : Matrix n n 𝕜) : Prop := Pᴴ = P ∧ P * P = P

/-- The projection belonging to an answer: `P` for "yes" (`true`), `1 - P` for "no" (`false`). -/
def ans (P : Matrix n n 𝕜) (i : Bool) : Matrix n n 𝕜 := if i then P else 1 - P

/-- Probability of the answer `i` to the question `P` followed by the answer `j` to the question `Q`
(Lüders rule): `tr (Q_j P_i ρ P_i Q_j)`. -/
def seqProb (ρ P Q : Matrix n n 𝕜) (i j : Bool) : 𝕜 :=
  (ans Q j * (ans P i * ρ * ans P i) * ans Q j).trace

/-- A projective model of the two tables: `p i j` is the probability of `A = i` then `B = j`
(`A` asked first), and `q j i` is the probability of `B = j` then `A = i` (`B` asked first).
`P` belongs to `A`, `Q` to `B`, and `ρ` is the common initial state (a density matrix). -/
structure IsModel (ρ P Q : Matrix n n 𝕜) (p q : Bool → Bool → ℝ) : Prop where
  projA : IsProj P
  projB : IsProj Q
  state_psd : ρ.PosSemidef
  state_trace : ρ.trace = 1
  ab : ∀ i j, seqProb ρ P Q i j = (p i j : 𝕜)
  ba : ∀ j i, seqProb ρ Q P j i = (q j i : 𝕜)

end Defs

/-- A probability table on two yes/no answers. -/
def IsTable (p : Bool → Bool → ℝ) : Prop := (∀ i j, 0 ≤ p i j) ∧ ∑ i, ∑ j, p i j = 1

/-- There is a complex projective model in some finite dimension. -/
def HasModel (p q : Bool → Bool → ℝ) : Prop :=
  ∃ (n : ℕ) (P Q ρ : Matrix (Fin n) (Fin n) ℂ), IsModel ρ P Q p q

/-- There is a model with real `4 × 4` matrices and a pure state `ρ = v vᵀ`. -/
def HasRealPureModel4 (p q : Bool → Bool → ℝ) : Prop :=
  ∃ (P Q : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ), IsModel (vecMulVec v v) P Q p q

/-- Probability of "yes" to the question that is asked first. -/
def firstYes (t : Bool → Bool → ℝ) : ℝ := t true true + t true false

/-- Probability of "yes" to the question that is asked second. -/
def secondYes (t : Bool → Bool → ℝ) : ℝ := t true true + t false true

/-- The QQ equality and the four quadratic inequalities. Here `firstYes p = P(A yes, A first)`,
`secondYes q = P(A yes, A second)`, `firstYes q = P(B yes, B first)` and
`secondYes p = P(B yes, B second)`. -/
structure Criterion (p q : Bool → Bool → ℝ) : Prop where
  qq : p true true + p false false = q true true + q false false
  ineq1 : (q true true - q false true) ^ 2 ≤ firstYes p * (2 * secondYes q - firstYes p)
  ineq2 : (q true false - q false false) ^ 2 ≤
    (1 - firstYes p) * (1 - 2 * secondYes q + firstYes p)
  ineq3 : (p true true - p false true) ^ 2 ≤ firstYes q * (2 * secondYes p - firstYes q)
  ineq4 : (p true false - p false false) ^ 2 ≤
    (1 - firstYes q) * (1 - 2 * secondYes p + firstYes q)

/-! ## Necessity -/

section Necessity
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
variable {ρ P Q : Matrix n n 𝕜} {p q : Bool → Bool → ℝ}

lemma isProj_ans (h : IsProj P) (i : Bool) : IsProj (ans P i) := by
  cases i
  · refine ⟨by simp [ans, h.1], ?_⟩
    simp [ans, sub_mul, mul_sub, h.2]
  · exact h

omit [Fintype n] in
lemma ans_add (P : Matrix n n 𝕜) : ans P true + ans P false = 1 := by simp [ans]

lemma seqProb_eq_conj (hP : IsProj P) (hQ : IsProj Q) (i j : Bool) :
    seqProb ρ P Q i j = ((ans Q j * ans P i) * ρ * (ans Q j * ans P i)ᴴ).trace := by
  rw [conjTranspose_mul, (isProj_ans hP i).1, (isProj_ans hQ j).1]
  simp only [seqProb, Matrix.mul_assoc]

lemma seqProb_eq_trace (hQ : IsProj Q) (i j : Bool) :
    seqProb ρ P Q i j = (ans P i * ans Q j * ans P i * ρ).trace := by
  unfold seqProb
  rw [trace_mul_comm, ← Matrix.mul_assoc, (isProj_ans hQ j).2, ← Matrix.mul_assoc,
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma sum_seqProb (hP : IsProj P) (hQ : IsProj Q) (i : Bool) :
    seqProb ρ P Q i true + seqProb ρ P Q i false = (ans P i * ρ).trace := by
  rw [seqProb_eq_trace hQ, seqProb_eq_trace hQ, ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul,
    ← Matrix.mul_add, ans_add, Matrix.mul_one, (isProj_ans hP i).2]

lemma seqProb_re_nonneg (hρ : ρ.PosSemidef) (hP : IsProj P) (hQ : IsProj Q) (i j : Bool) :
    0 ≤ RCLike.re (seqProb ρ P Q i j) := by
  rw [seqProb_eq_conj hP hQ]
  exact (RCLike.nonneg_iff.1 (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

/-- The tables of a model are probability tables. -/
lemma IsModel.isTable_ab (h : IsModel ρ P Q p q) : IsTable p := by
  constructor
  · intro i j
    have := seqProb_re_nonneg h.state_psd h.projA h.projB i j
    rwa [h.ab, RCLike.ofReal_re] at this
  · have e : ∑ i, ∑ j, seqProb ρ P Q i j = 1 := by
      simp only [Fintype.sum_bool, sum_seqProb h.projA h.projB]
      rw [← trace_add, ← Matrix.add_mul, ans_add, Matrix.one_mul, h.state_trace]
    simp only [h.ab] at e
    exact_mod_cast e

lemma IsModel.swap (h : IsModel ρ P Q p q) : IsModel ρ Q P q p :=
  ⟨h.projB, h.projA, h.state_psd, h.state_trace, h.ba, h.ab⟩

lemma IsModel.isTable_ba (h : IsModel ρ P Q p q) : IsTable q := h.swap.isTable_ab

omit [DecidableEq n] in
/-- Cauchy–Schwarz for the form `(U, V) ↦ tr (U ρ Vᴴ)`, stated for `U`, `V` and `U + V`. -/
lemma triangle_sq (hρ : ρ.PosSemidef) (U V : Matrix n n 𝕜) :
    (RCLike.re ((U + V) * ρ * (U + V)ᴴ).trace - RCLike.re (U * ρ * Uᴴ).trace
        - RCLike.re (V * ρ * Vᴴ).trace) ^ 2
      ≤ 4 * RCLike.re (U * ρ * Uᴴ).trace * RCLike.re (V * ρ * Vᴴ).trace := by
  set c := RCLike.re (U * ρ * Vᴴ).trace + RCLike.re (V * ρ * Uᴴ).trace with hc
  have expand : ∀ x : ℝ,
      RCLike.re ((U + (x : 𝕜) • V) * ρ * (U + (x : 𝕜) • V)ᴴ).trace
        = RCLike.re (V * ρ * Vᴴ).trace * (x * x) + c * x + RCLike.re (U * ρ * Uᴴ).trace := by
    intro x
    simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
      smul_eq_mul, map_add, RCLike.re_ofReal_mul, hc]
    ring
  have nonneg : ∀ x : ℝ, 0 ≤ RCLike.re (V * ρ * Vᴴ).trace * (x * x) + c * x
      + RCLike.re (U * ρ * Uᴴ).trace := by
    intro x
    rw [← expand]
    exact (RCLike.nonneg_iff.1 (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1
  have h1 := discrim_le_zero nonneg
  have h2 := expand 1
  simp only [RCLike.ofReal_one, one_smul, mul_one] at h2
  rw [h2]
  unfold discrim at h1
  nlinarith [h1]

/-- The marginal of `A` asked first and the marginal of `A` asked second differ by at most
`2 √(q(yes, i) q(no, i))`. -/
lemma IsModel.marginal_sq (h : IsModel ρ P Q p q) (i : Bool) :
    (p i true + p i false - q true i - q false i) ^ 2 ≤ 4 * q true i * q false i := by
  have key := triangle_sq h.state_psd (ans P i * ans Q true) (ans P i * ans Q false)
  rw [← Matrix.mul_add, ans_add, Matrix.mul_one, ← seqProb_eq_conj h.projB h.projA,
    ← seqProb_eq_conj h.projB h.projA] at key
  have m : (ans P i * ρ * (ans P i)ᴴ).trace = (p i true : 𝕜) + (p i false : 𝕜) := by
    rw [(isProj_ans h.projA i).1, trace_mul_comm, ← Matrix.mul_assoc, (isProj_ans h.projA i).2,
      ← sum_seqProb h.projA h.projB, h.ab, h.ab]
  rw [m, h.ba, h.ba] at key
  simpa only [map_add, RCLike.ofReal_re] using key

lemma IsModel.qq (h : IsModel ρ P Q p q) :
    p true true + p false false = q true true + q false false := by
  have e : seqProb ρ P Q true true + seqProb ρ P Q false false
      = seqProb ρ Q P true true + seqProb ρ Q P false false := by
    simp only [seqProb_eq_trace h.projB, seqProb_eq_trace h.projA, ← trace_add, ← Matrix.add_mul]
    congr 2
    simp only [ans, Bool.false_eq_true, ite_true, ite_false, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, h.projA.2, h.projB.2]
    abel
  rw [h.ab, h.ab, h.ba, h.ba] at e
  exact_mod_cast e

/-- **Necessity**, for every finite dimension, real or complex, pure or mixed state. -/
theorem criterion_of_model (h : IsModel ρ P Q p q) : Criterion p q := by
  have sp := h.isTable_ab.2
  have sq := h.isTable_ba.2
  simp only [Fintype.sum_bool] at sp sq
  have a1 := h.marginal_sq true
  have a2 := h.marginal_sq false
  have b1 := h.swap.marginal_sq true
  have b2 := h.swap.marginal_sq false
  have pf : p false true + p false false = 1 - (p true true + p true false) := by linarith
  have qf : q false true + q false false = 1 - (q true true + q true false) := by linarith
  have qf' : q true false + q false false = 1 - (q true true + q false true) := by linarith
  have pf' : p true false + p false false = 1 - (p true true + p false true) := by linarith
  refine ⟨h.qq, ?_, ?_, ?_, ?_⟩ <;> unfold firstYes secondYes
  · nlinarith [a1]
  · have e : p false true + p false false - q true false - q false false
        = (q true true + q false true) - (p true true + p true false) := by linarith
    rw [e] at a2
    have e' : q false false = 1 - (q true true + q false true) - q true false := by linarith
    rw [e'] at a2 ⊢
    nlinarith [a2]
  · nlinarith [b1]
  · have e : q false true + q false false - p true false - p false false
        = (p true true + p false true) - (q true true + q true false) := by linarith
    rw [e] at b2
    have e' : p false false = 1 - (p true true + p false true) - p true false := by linarith
    rw [e'] at b2 ⊢
    nlinarith [b2]

end Necessity

/-! ## Sufficiency -/

section Sufficiency

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- A positive semidefinite `2 × 2` matrix `[[α, γ], [γ, δ]]` as a Gram matrix. -/
lemma chol {α γ δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (h : γ ^ 2 ≤ α * δ) :
    ∃ c e : ℝ, Real.sqrt α * c = γ ∧ c * c + e * e = δ := by
  rcases hα.eq_or_lt with h0 | hpos
  · have : γ = 0 := by
      rw [← h0, zero_mul] at h
      exact sq_eq_zero_iff.1 (le_antisymm h (sq_nonneg _))
    exact ⟨0, Real.sqrt δ, by simp [this], by simp [Real.mul_self_sqrt hδ]⟩
  · have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hc : (γ / Real.sqrt α) * (γ / Real.sqrt α) = γ ^ 2 / α := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hα, sq]
    have hle : γ ^ 2 / α ≤ δ := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨γ / Real.sqrt α, Real.sqrt (δ - γ ^ 2 / α), mul_div_cancel₀ _ hs, ?_⟩
    rw [hc, Real.mul_self_sqrt (by linarith)]
    ring

lemma inner4 (a b c d a' b' c' d' : ℝ) :
    ⟪(!₂[a, b, c, d] : E4), !₂[a', b', c', d']⟫ = a * a' + b * b' + c * c' + d * d' := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

/-- Four vectors with a Gram matrix that is invariant under exchanging the first two and the last
two of them; such a matrix splits into two `2 × 2` blocks. -/
lemma frame {α₁ γ₁ δ₁ α₂ γ₂ δ₂ : ℝ} (hα₁ : 0 ≤ α₁) (hδ₁ : 0 ≤ δ₁) (h₁ : γ₁ ^ 2 ≤ α₁ * δ₁)
    (hα₂ : 0 ≤ α₂) (hδ₂ : 0 ≤ δ₂) (h₂ : γ₂ ^ 2 ≤ α₂ * δ₂) :
    ∃ w₀ w₁ w₂ w₃ : E4,
      ⟪w₀, w₀⟫ = α₁ + α₂ ∧ ⟪w₁, w₁⟫ = α₁ + α₂ ∧ ⟪w₂, w₂⟫ = δ₁ + δ₂ ∧ ⟪w₃, w₃⟫ = δ₁ + δ₂ ∧
      ⟪w₀, w₁⟫ = α₁ - α₂ ∧ ⟪w₀, w₂⟫ = γ₁ + γ₂ ∧ ⟪w₀, w₃⟫ = γ₁ - γ₂ ∧
      ⟪w₁, w₂⟫ = γ₁ - γ₂ ∧ ⟪w₁, w₃⟫ = γ₁ + γ₂ ∧ ⟪w₂, w₃⟫ = δ₁ - δ₂ := by
  obtain ⟨c₁, e₁, hc₁, hn₁⟩ := chol hα₁ hδ₁ h₁
  obtain ⟨c₂, e₂, hc₂, hn₂⟩ := chol hα₂ hδ₂ h₂
  have s₁ := Real.mul_self_sqrt hα₁
  have s₂ := Real.mul_self_sqrt hα₂
  refine ⟨!₂[Real.sqrt α₁, 0, Real.sqrt α₂, 0], !₂[Real.sqrt α₁, 0, -Real.sqrt α₂, 0],
    !₂[c₁, e₁, c₂, e₂], !₂[c₁, e₁, -c₂, -e₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [inner4]
  · linear_combination s₁ + s₂
  · linear_combination s₁ + s₂
  · linear_combination hn₁ + hn₂
  · linear_combination hn₁ + hn₂
  · linear_combination s₁ - s₂
  · linear_combination hc₁ + hc₂
  · linear_combination hc₁ - hc₂
  · linear_combination hc₁ - hc₂
  · linear_combination hc₁ + hc₂
  · linear_combination hn₁ - hn₂

/-- Two finite families with the same Gram matrix differ by a linear isometry. -/
lemma exists_isometry_of_gram {k : ℕ} (f g : Fin k → E4) (h : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫) :
    ∃ U : E4 →ₗᵢ[ℝ] E4, ∀ i, U (f i) = g i := by
  set F := Fintype.linearCombination ℝ f with hF
  set G := Fintype.linearCombination ℝ g with hG
  have norms : ∀ c, ‖G c‖ = ‖F c‖ := by
    intro c
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    simp only [hF, hG, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have ker : LinearMap.ker F ≤ LinearMap.ker G := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, norms, hc, norm_zero]
  let L : LinearMap.range F →ₗ[ℝ] E4 :=
    (LinearMap.ker F).liftQ G ker ∘ₗ F.quotKerEquivRange.symm.toLinearMap
  have LF : ∀ c, L ⟨F c, LinearMap.mem_range_self F c⟩ = G c := by
    intro c
    have : F.quotKerEquivRange.symm ⟨F c, LinearMap.mem_range_self F c⟩
        = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
      Submodule.liftQ_apply]
  let L' : LinearMap.range F →ₗᵢ[ℝ] E4 :=
    { toLinearMap := L
      norm_map' := by
        rintro ⟨x, c, rfl⟩
        rw [LF, norms]
        rfl }
  refine ⟨L'.extend, fun i => ?_⟩
  have e1 : F (Pi.single i 1) = f i := by
    rw [hF, Fintype.linearCombination_apply_single, one_smul]
  have e2 : G (Pi.single i 1) = g i := by
    rw [hG, Fintype.linearCombination_apply_single, one_smul]
  have := L'.extend_apply ⟨F (Pi.single i 1), LinearMap.mem_range_self F _⟩
  change L'.extend (F (Pi.single i 1)) = L _ at this
  rw [LF, e1, e2] at this
  exact this

/-- A projection which symmetrises `x, x'` and `y, y'`: it is the orthogonal projection onto the
orthogonal complement of the span of `x - x'` and `y - y'`. -/
lemma swap_proj (x x' y y' : E4)
    (hxx : ⟪x - x', x + x'⟫ = 0) (hxy : ⟪x - x', y + y'⟫ = 0)
    (hyx : ⟪y - y', x + x'⟫ = 0) (hyy : ⟪y - y', y + y'⟫ = 0) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsProj P ∧
      (∀ i, toEuclideanCLM (𝕜 := ℝ) (ans P i) x
        = (1 / 2 : ℝ) • (x + (if i then (1 : ℝ) else -1) • x')) ∧
      (∀ i, toEuclideanCLM (𝕜 := ℝ) (ans P i) y
        = (1 / 2 : ℝ) • (y + (if i then (1 : ℝ) else -1) • y')) := by
  set W : Submodule ℝ E4 := Submodule.span ℝ {x - x', y - y'} with hW
  set T : E4 →L[ℝ] E4 := Wᗮ.starProjection with hT
  set P : Matrix (Fin 4) (Fin 4) ℝ := (toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)).symm T with hP
  have hPT : toEuclideanCLM (𝕜 := ℝ) P = T := by rw [hP, StarAlgEquiv.apply_symm_apply]
  have mem : ∀ z : E4, ⟪x - x', z⟫ = 0 → ⟪y - y', z⟫ = 0 → z ∈ Wᗮ := by
    intro z h1 h2
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
    ring
  have half : ∀ z z' : E4, z - z' ∈ W → z + z' ∈ Wᗮ → T z = (1 / 2 : ℝ) • (z + z') := by
    intro z z' h1 h2
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.smul_mem _ _ h2) ?_
    have : z - (1 / 2 : ℝ) • (z + z') = (1 / 2 : ℝ) • (z - z') := by module
    rw [this]
    exact Submodule.le_orthogonal_orthogonal W (Submodule.smul_mem _ _ h1)
  have main : ∀ z z' : E4, T z = (1 / 2 : ℝ) • (z + z') → ∀ i,
      toEuclideanCLM (𝕜 := ℝ) (ans P i) z
        = (1 / 2 : ℝ) • (z + (if i then (1 : ℝ) else -1) • z') := by
    intro z z' h i
    cases i
    · simp only [ans, Bool.false_eq_true, ite_false, map_sub, map_one, hPT,
        _root_.sub_apply, one_apply_eq_self, h]
      module
    · simp only [ans, ite_true, hPT, h, one_smul]
  refine ⟨P, ⟨?_, ?_⟩, main x x' (half x x' ?_ (mem _ hxx hyx)),
    main y y' (half y y' ?_ (mem _ hxy hyy))⟩
  · apply EquivLike.injective (toEuclideanCLM (𝕜 := ℝ) (n := Fin 4))
    rw [← star_eq_conjTranspose]
    refine (map_star (toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)) P).trans ?_
    rw [hPT]
    exact (isSelfAdjoint_starProjection Wᗮ).star_eq
  · apply EquivLike.injective (toEuclideanCLM (𝕜 := ℝ) (n := Fin 4))
    refine (map_mul (toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)) P P).trans ?_
    rw [hPT]
    exact Wᗮ.isIdempotentElem_starProjection.eq
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- For a pure real state, a sequential probability is the squared length of a vector. -/
lemma seqProb_pure {P Q : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsProj P) (hQ : IsProj Q) (v : E4)
    (i j : Bool) :
    seqProb (vecMulVec v.ofLp v.ofLp) P Q i j
      = ⟪toEuclideanCLM (𝕜 := ℝ) (ans Q j) (toEuclideanCLM (𝕜 := ℝ) (ans P i) v),
          toEuclideanCLM (𝕜 := ℝ) (ans Q j) (toEuclideanCLM (𝕜 := ℝ) (ans P i) v)⟫ := by
  have key : ∀ U : Matrix (Fin 4) (Fin 4) ℝ,
      (U * vecMulVec v.ofLp v.ofLp * Uᴴ).trace
        = ⟪toEuclideanCLM (𝕜 := ℝ) U v, toEuclideanCLM (𝕜 := ℝ) U v⟫ := by
    intro U
    rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
      conjTranspose_eq_transpose_of_trivial, vecMul_transpose, star_trivial, ofLp_toEuclideanCLM]
  rw [seqProb_eq_conj hP hQ, key, map_mul]
  rfl

/-- The squared length of the vector obtained by two successive symmetrisations. -/
lemma normSq_two_steps (z₀ z₁ z₂ z₃ : E4) (σ τ : ℝ) (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (n₀ : ⟪z₀, z₀⟫ = 1) (n₁ : ⟪z₁, z₁⟫ = 1) (n₂ : ⟪z₂, z₂⟫ = 1) (n₃ : ⟪z₃, z₃⟫ = 1) :
    let w : E4 := (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (z₀ + τ • z₂) + σ • ((1 / 2 : ℝ) • (z₁ + τ • z₃)))
    ⟪w, w⟫ = (1 + σ * (⟪z₀, z₁⟫ + ⟪z₂, z₃⟫) / 2 + τ * (⟪z₀, z₂⟫ + ⟪z₁, z₃⟫) / 2
      + σ * τ * (⟪z₀, z₃⟫ + ⟪z₁, z₂⟫) / 2) / 4 := by
  intro w
  simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    n₀, n₁, n₂, n₃, real_inner_comm z₀ z₁, real_inner_comm z₀ z₂, real_inner_comm z₀ z₃,
    real_inner_comm z₁ z₂, real_inner_comm z₁ z₃, real_inner_comm z₂ z₃]
  linear_combination ((τ * τ + 2 * τ * ⟪z₁, z₃⟫ + 1) / 16) * hσ
    + ((2 + 2 * σ * ⟪z₂, z₃⟫) / 16) * hτ

/-- **Sufficiency**: the QQ equality and the four inequalities give a model with real `4 × 4`
matrices and a pure state. -/
theorem realPureModel_of_criterion {p q : Bool → Bool → ℝ} (hp : IsTable p) (hq : IsTable q)
    (h : Criterion p q) : HasRealPureModel4 p q := by
  obtain ⟨hqq, h1, h2, h3, h4⟩ := h
  obtain ⟨pn, ps⟩ := hp
  obtain ⟨qn, qs⟩ := hq
  simp only [Fintype.sum_bool] at ps qs
  unfold firstYes secondYes at h1 h2 h3 h4
  -- the diagonal entries of the four `2 × 2` matrices are nonnegative
  have diag : ∀ a d x w : ℝ, 0 ≤ a → a ≤ 1 → (a = 0 → 0 ≤ d) → (a = 1 → d ≤ 1) →
      x ^ 2 ≤ a * d → w ^ 2 ≤ (1 - a) * (1 - d) → 0 ≤ d ∧ d ≤ 1 := by
    intro a d x w a0 a1 z0 z1 hx hw
    constructor
    · rcases a0.eq_or_lt with e | e
      · exact z0 e.symm
      · exact nonneg_of_mul_nonneg_right ((sq_nonneg x).trans hx) e
    · rcases a1.eq_or_lt with e | e
      · exact z1 e
      · have := nonneg_of_mul_nonneg_right ((sq_nonneg w).trans hw) (sub_pos.2 e)
        linarith
  have := pn true true; have := pn true false; have := pn false true; have := pn false false
  have := qn true true; have := qn true false; have := qn false true; have := qn false false
  set a := p true true + p true false with ha
  set b := q true true + q true false with hb
  set d := 2 * (q true true + q false true) - a with hd
  set e := 2 * (p true true + p false true) - b with he
  set x := q true true - q false true with hx
  set w := q true false - q false false with hw
  set y := p true true - p false true with hy
  set w' := p true false - p false false with hw'
  have a0 : 0 ≤ a := by linarith
  have a1 : a ≤ 1 := by linarith
  have b0 : 0 ≤ b := by linarith
  have b1 : b ≤ 1 := by linarith
  have h2' : w ^ 2 ≤ (1 - a) * (1 - d) := by
    have : 1 - d = 1 - 2 * (q true true + q false true) + a := by rw [hd]; ring
    rw [this]; exact h2
  have h4' : w' ^ 2 ≤ (1 - b) * (1 - e) := by
    have : 1 - e = 1 - 2 * (p true true + p false true) + b := by rw [he]; ring
    rw [this]; exact h4
  obtain ⟨d0, d1⟩ := diag a d x w a0 a1 (fun z => by linarith) (fun z => by linarith) h1 h2'
  obtain ⟨e0, e1⟩ := diag b e y w' b0 b1 (fun z => by linarith) (fun z => by linarith) h3 h4'
  -- the two Gram frames
  obtain ⟨v0, v1, v2, v3, n0, n1, n2, n3, g01, g02, g03, g12, g13, g23⟩ :=
    frame (α₁ := a) (γ₁ := x) (δ₁ := d) (α₂ := 1 - a) (γ₂ := w) (δ₂ := 1 - d)
      a0 d0 h1 (by linarith) (by linarith) h2'
  obtain ⟨f0, f2, f1, f4, m0, m2, m1, m4, k02, k01, k04, k21, k24, k14⟩ :=
    frame (α₁ := b) (γ₁ := y) (δ₁ := e) (α₂ := 1 - b) (γ₂ := w') (δ₂ := 1 - e)
      b0 e0 h3 (by linarith) (by linarith) h4'
  -- in terms of the data
  have r1 : y + w' = 2 * a - 1 := by linarith
  have s1 : x + w = 2 * b - 1 := by linarith
  have t1 : x - w = y - w' := by linarith
  -- glue the two frames along the first three vectors
  have i00 : ⟪f0, f0⟫ = ⟪v0, v0⟫ := by linarith
  have i11 : ⟪f1, f1⟫ = ⟪v1, v1⟫ := by linarith
  have i22 : ⟪f2, f2⟫ = ⟪v2, v2⟫ := by linarith
  have i01 : ⟪f0, f1⟫ = ⟪v0, v1⟫ := by linarith
  have i02 : ⟪f0, f2⟫ = ⟪v0, v2⟫ := by linarith
  have i12 : ⟪f1, f2⟫ = ⟪v1, v2⟫ := by rw [real_inner_comm f2 f1]; linarith
  have i10 := (real_inner_comm f0 f1).trans (i01.trans (real_inner_comm v1 v0))
  have i20 := (real_inner_comm f0 f2).trans (i02.trans (real_inner_comm v2 v0))
  have i21 := (real_inner_comm f1 f2).trans (i12.trans (real_inner_comm v2 v1))
  obtain ⟨U, hU⟩ := exists_isometry_of_gram ![f0, f1, f2] ![v0, v1, v2] (by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [i00, i01, i02, i10, i11, i12, i20, i21, i22])
  have U0 : U f0 = v0 := by simpa using hU 0
  have U1 : U f1 = v1 := by simpa using hU 1
  have U2 : U f2 = v2 := by simpa using hU 2
  set v4 := U f4 with hv4
  have g04 : ⟪v0, v4⟫ = y - w' := by rw [← U0, hv4, U.inner_map_map, k04]
  have g14 : ⟪v1, v4⟫ = 2 * e - 1 := by rw [← U1, hv4, U.inner_map_map, k14]; ring
  have g24 : ⟪v2, v4⟫ = y + w' := by rw [← U2, hv4, U.inner_map_map, k24]
  have n4 : ⟪v4, v4⟫ = 1 := by rw [hv4, U.inner_map_map, m4]; ring
  have n0' : ⟪v0, v0⟫ = 1 := by rw [n0]; ring
  have n1' : ⟪v1, v1⟫ = 1 := by rw [n1]; ring
  have n2' : ⟪v2, v2⟫ = 1 := by rw [n2]; ring
  have n3' : ⟪v3, v3⟫ = 1 := by rw [n3]; ring
  have g01' : ⟪v0, v1⟫ = 2 * a - 1 := by rw [g01]; ring
  have g02' : ⟪v0, v2⟫ = 2 * b - 1 := by rw [g02, s1]
  have g23' : ⟪v2, v3⟫ = 2 * d - 1 := by rw [g23]; ring
  have c10 : ⟪v1, v0⟫ = 2 * a - 1 := by rw [real_inner_comm, g01']
  have c20 : ⟪v2, v0⟫ = 2 * b - 1 := by rw [real_inner_comm, g02']
  have c21 : ⟪v2, v1⟫ = x - w := by rw [real_inner_comm, g12]
  have c30 : ⟪v3, v0⟫ = x - w := by rw [real_inner_comm, g03]
  have c31 : ⟪v3, v1⟫ = 2 * b - 1 := by rw [real_inner_comm, g13, s1]
  have c32 : ⟪v3, v2⟫ = 2 * d - 1 := by rw [real_inner_comm, g23']
  have c40 : ⟪v4, v0⟫ = y - w' := by rw [real_inner_comm, g04]
  have c41 : ⟪v4, v1⟫ = 2 * e - 1 := by rw [real_inner_comm, g14]
  have c42 : ⟪v4, v2⟫ = 2 * a - 1 := by rw [real_inner_comm, g24, r1]
  have g03' : ⟪v0, v3⟫ = x - w := g03
  have g12' : ⟪v1, v2⟫ = x - w := g12
  have g13' : ⟪v1, v3⟫ = 2 * b - 1 := by rw [g13, s1]
  have g24' : ⟪v2, v4⟫ = 2 * a - 1 := by rw [g24, r1]
  -- the two projections
  obtain ⟨P, hP, P0, P2⟩ := swap_proj v0 v1 v2 v3
    (by simp only [inner_sub_left, inner_add_right, n0', n1', g01', c10]; ring)
    (by simp only [inner_sub_left, inner_add_right, g02', g03', g12', g13']; ring)
    (by simp only [inner_sub_left, inner_add_right, c20, c21, c30, c31]; ring)
    (by simp only [inner_sub_left, inner_add_right, n2', n3', g23', c32]; ring)
  obtain ⟨Q, hQ, Q0, Q1⟩ := swap_proj v0 v2 v1 v4
    (by simp only [inner_sub_left, inner_add_right, n0', n2', g02', c20]; ring)
    (by simp only [inner_sub_left, inner_add_right, g01', g04, c21, g24']; linarith)
    (by simp only [inner_sub_left, inner_add_right, c10, g12', c40, c42]; linarith)
    (by simp only [inner_sub_left, inner_add_right, n1', n4, g14, c41]; ring)
  have unit : v0.ofLp ⬝ᵥ v0.ofLp = 1 := by
    rw [← n0', EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  refine ⟨P, Q, v0.ofLp, hP, hQ, ?_, ?_, ?_, ?_⟩
  · simpa using posSemidef_vecMulVec_self_star v0.ofLp
  · rw [trace_vecMulVec, unit]
  · intro i j
    have sq : ∀ k : Bool, (if k then (1 : ℝ) else -1) * (if k then (1 : ℝ) else -1) = 1 := by
      intro k; cases k <;> norm_num
    rw [seqProb_pure hP hQ, RCLike.ofReal_real_eq_id, id_eq, P0]
    simp only [map_smul, map_add, Q0, Q1]
    rw [normSq_two_steps v0 v1 v2 v4 _ _ (sq i) (sq j) n0' n1' n2' n4, g01', g24', g02', g14,
      g04, g12']
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith
  · intro j i
    have sq : ∀ k : Bool, (if k then (1 : ℝ) else -1) * (if k then (1 : ℝ) else -1) = 1 := by
      intro k; cases k <;> norm_num
    rw [seqProb_pure hQ hP, RCLike.ofReal_real_eq_id, id_eq, Q0]
    simp only [map_smul, map_add, P0, P2]
    rw [normSq_two_steps v0 v2 v1 v3 _ _ (sq j) (sq i) n0' n2' n1' n3', g02', g13', g01', g23',
      g03', c21]
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith

end Sufficiency

/-! ## Theorem A -/

/-- A real model with a pure state is in particular a complex model. -/
lemma hasModel_of_real {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ}
    {p q : Bool → Bool → ℝ} (h : IsModel (vecMulVec v v) P Q p q) : HasModel p q := by
  set f : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ :=
    Complex.ofRealHom.mapMatrix with hf
  set w : Fin m → ℂ := fun k => (v k : ℂ) with hw
  have fstar : ∀ M, (f M)ᴴ = f Mᴴ := by
    intro M
    ext i j
    simp [hf]
  have fproj : ∀ M, IsProj M → IsProj (f M) := fun M hM =>
    ⟨by rw [fstar, hM.1], by rw [← map_mul, hM.2]⟩
  have ftrace : ∀ M, (f M).trace = ((M.trace : ℝ) : ℂ) := by
    intro M
    simp [hf, Matrix.trace]
  have fans : ∀ M i, ans (f M) i = f (ans M i) := by
    intro M i
    cases i <;> simp [ans]
  have fρ : vecMulVec w (star w) = f (vecMulVec v v) := by
    ext i j
    simp [hf, hw, vecMulVec_apply]
  have fprob : ∀ A B i j, seqProb (f (vecMulVec v v)) (f A) (f B) i j
      = ((seqProb (vecMulVec v v) A B i j : ℝ) : ℂ) := by
    intro A B i j
    simp only [seqProb, fans, ← map_mul, ftrace]
  refine ⟨m, f P, f Q, f (vecMulVec v v), fproj _ h.projA, fproj _ h.projB, ?_, ?_, ?_, ?_⟩
  · rw [← fρ]; exact posSemidef_vecMulVec_self_star w
  · rw [ftrace, h.state_trace, Complex.ofReal_one]
  · intro i j
    rw [fprob, h.ab]
    rfl
  · intro j i
    rw [fprob, h.ba]
    rfl

lemma hasModel_of_realPure {p q : Bool → Bool → ℝ} (h : HasRealPureModel4 p q) : HasModel p q := by
  obtain ⟨P, Q, v, h⟩ := h
  exact hasModel_of_real h

lemma criterion_of_hasModel {p q : Bool → Bool → ℝ} (h : HasModel p q) : Criterion p q := by
  obtain ⟨n, P, Q, ρ, h⟩ := h
  exact criterion_of_model h

/-- **Theorem A.** Two probability tables have a projective model in some finite dimension if and
only if they satisfy the QQ equality and the four quadratic inequalities. -/
theorem theorem_A {p q : Bool → Bool → ℝ} (hp : IsTable p) (hq : IsTable q) :
    HasModel p q ↔ Criterion p q :=
  ⟨criterion_of_hasModel, fun h => hasModel_of_realPure (realPureModel_of_criterion hp hq h)⟩

/-- **Theorem A, dimension four.** Real `4 × 4` matrices and a pure state suffice. -/
theorem theorem_A_dim_four {p q : Bool → Bool → ℝ} (hp : IsTable p) (hq : IsTable q) :
    HasModel p q ↔ HasRealPureModel4 p q :=
  ⟨fun h => realPureModel_of_criterion hp hq (criterion_of_hasModel h), hasModel_of_realPure⟩

/-! ## Sharp bounds on order effects -/

section Bounds
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ P Q : Matrix n n ℂ} {p q : Bool → Bool → ℝ}

/-- The expectation of `Wᴴ W` in the state `ρ`. -/
private noncomputable def expSq (ρ W : Matrix n n ℂ) : ℝ := (W * ρ * Wᴴ).trace.re

omit [DecidableEq n] in
private lemma expSq_nonneg (hρ : ρ.PosSemidef) (W : Matrix n n ℂ) : 0 ≤ expSq ρ W :=
  (Complex.nonneg_iff.1 (hρ.mul_mul_conjTranspose_same W).trace_nonneg).1

omit [DecidableEq n] in
private lemma expSq_eq (W : Matrix n n ℂ) : expSq ρ W = (Wᴴ * W * ρ).trace.re := by
  rw [expSq, trace_mul_comm, Matrix.mul_assoc]

/-- The number `1 / √3`. -/
private lemma inv_sqrt_three :
    (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 ∧ 1 ≤ 2 * (Real.sqrt 3)⁻¹ ∧
      2 * (Real.sqrt 3)⁻¹ ^ 3 = 2 / (3 * Real.sqrt 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, h3, one_div]
  refine ⟨hsq, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
  · rw [pow_succ, sq, hsq]
    field_simp

/-- For two projections `X`, `Y` one has `XYX - YXY = A - A³` with `A = X - Y` and `-1 ≤ A ≤ 1`,
hence `XYX - YXY ≤ 2 / (3 √3)` in every state. -/
private lemma cell_upper (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {X Y : Matrix n n ℂ}
    (hX : IsProj X) (hY : IsProj Y) :
    ((X * Y * X - Y * X * Y) * ρ).trace.re ≤ 2 / (3 * Real.sqrt 3) := by
  obtain ⟨hc, hc1, hκ⟩ := inv_sqrt_three
  set c : ℝ := (Real.sqrt 3)⁻¹ with hcdef
  set M : Matrix n n ℂ := X - Y - (c : ℂ) • 1 with hM
  have Mh : Mᴴ = M := by
    simp [hM, conjTranspose_sub, conjTranspose_smul, hX.1, hY.1]
  have Y' : IsProj (1 - Y) := isProj_ans hY false
  have XX : ∀ Z : Matrix n n ℂ, Z * X * X = Z * X := fun Z => by rw [Matrix.mul_assoc, hX.2]
  have YY : ∀ Z : Matrix n n ℂ, Z * Y * Y = Z * Y := fun Z => by rw [Matrix.mul_assoc, hY.2]
  have id : ((2 * c ^ 3 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (X * Y * X - Y * X * Y)
      = ((2 * c - 1 : ℝ) : ℂ) • (Mᴴ * M) + (X * M)ᴴ * (X * M)
        + ((1 - Y) * M)ᴴ * ((1 - Y) * M) := by
    have gram : ∀ Z : Matrix n n ℂ, IsProj Z → (Z * M)ᴴ * (Z * M) = M * Z * M := by
      intro Z hZ
      rw [conjTranspose_mul, Mh, hZ.1, Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZ.2,
        ← Matrix.mul_assoc]
    rw [gram X hX, gram _ Y', Mh, hM]
    have c2 : (c : ℂ) ^ 2 = 1 / 3 := by
      rw [pow_two, ← Complex.ofReal_mul, hc]; push_cast; ring
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.one_mul, smul_sub, smul_smul, XX, YY, hX.2, hY.2]
    push_cast
    match_scalars <;> first
      | ring1
      | linear_combination (3 : ℂ) * c2
      | linear_combination (-3 : ℂ) * c2
  have key := congrArg (fun Z => (Z * ρ).trace.re) id
  simp only [Matrix.sub_mul (((2 * c ^ 3 : ℝ) : ℂ) • (1 : Matrix n n ℂ)), Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_add, trace_smul, htr, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, ← expSq_eq] at key
  rw [← hκ]
  have h1 := expSq_nonneg hρ M
  have h2 := expSq_nonneg hρ (X * M)
  have h3 := expSq_nonneg hρ ((1 - Y) * M)
  have h4 : 0 ≤ (2 * c - 1) * expSq ρ M := mul_nonneg (by linarith) h1
  linarith

/-- **Sharp bound on a cell order effect**: `|p(i,j) - q(j,i)| ≤ 2 / (3 √3)` in every dimension. -/
theorem cell_order_effect_le (h : HasModel p q) (i j : Bool) :
    |p i j - q j i| ≤ 2 / (3 * Real.sqrt 3) := by
  obtain ⟨m, P, Q, ρ, h⟩ := h
  have X := isProj_ans h.projA i
  have Y := isProj_ans h.projB j
  have e1 : ((ans P i * ans Q j * ans P i) * ρ).trace = (p i j : ℂ) := by
    rw [← seqProb_eq_trace h.projB]; exact h.ab i j
  have e2 : ((ans Q j * ans P i * ans Q j) * ρ).trace = (q j i : ℂ) := by
    rw [← seqProb_eq_trace h.projA]; exact h.ba j i
  have u := cell_upper h.state_psd h.state_trace X Y
  have l := cell_upper h.state_psd h.state_trace Y X
  rw [Matrix.sub_mul, trace_sub, e1, e2, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_re] at u l
  rw [abs_le]
  constructor <;> linarith

/-- `X Y X + (1 - X) Y (1 - X) - Y ≤ 1 / 2` in every state. -/
private lemma marginal_upper (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {X Y : Matrix n n ℂ}
    (hX : IsProj X) (hY : IsProj Y) :
    ((X * Y * X + (1 - X) * Y * (1 - X) - Y) * ρ).trace.re ≤ 1 / 2 := by
  set R : Matrix n n ℂ := X - (1 - X) with hR
  have Rh : Rᴴ = R := by simp [hR, conjTranspose_sub, hX.1]
  have RR : R * R = 1 := by
    simp only [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hX.2]
    abel
  have Y' : IsProj (1 - Y) := isProj_ans hY false
  have id : (1 : Matrix n n ℂ) - (2 : ℂ) • (X * Y * X + (1 - X) * Y * (1 - X) - Y)
      = ((1 - Y) * R)ᴴ * ((1 - Y) * R) + Yᴴ * Y := by
    have sq : ((1 - Y) * R)ᴴ * ((1 - Y) * R) = R * (1 - Y) * R := by
      rw [conjTranspose_mul, Rh, Y'.1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Y), Y'.2,
        ← Matrix.mul_assoc]
    have e : R * (1 - Y) * R = 1 - R * Y * R := by
      rw [Matrix.mul_sub R, Matrix.mul_one, Matrix.sub_mul, RR]
    rw [sq, e, hY.1, hY.2, hR]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    module
  set M : Matrix n n ℂ := X * Y * X + (1 - X) * Y * (1 - X) - Y with hM
  have lhs : ((1 - (2 : ℂ) • M) * ρ).trace.re = 1 - 2 * (M * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, htr]
    simp
  have rhs : ((((1 - Y) * R)ᴴ * ((1 - Y) * R) + Yᴴ * Y) * ρ).trace.re
      = expSq ρ ((1 - Y) * R) + expSq ρ Y := by
    rw [Matrix.add_mul, trace_add, Complex.add_re, ← expSq_eq, ← expSq_eq]
  rw [id, rhs] at lhs
  have h1 := expSq_nonneg hρ ((1 - Y) * R)
  have h2 := expSq_nonneg hρ Y
  linarith

private lemma marginal_B (h : IsModel ρ P Q p q) (j : Bool) :
    |(p true j + p false j) - (q j true + q j false)| ≤ 1 / 2 := by
  have value : ∀ k : Bool, ((ans P true * ans Q k * ans P true
        + (1 - ans P true) * ans Q k * (1 - ans P true) - ans Q k) * ρ).trace.re
      = (p true k + p false k) - (q k true + q k false) := by
    intro k
    have nA : (1 : Matrix n n ℂ) - ans P true = ans P false := by simp [ans]
    have e1 : ∀ i, ((ans P i * ans Q k * ans P i) * ρ).trace = (p i k : ℂ) := fun i => by
      rw [← seqProb_eq_trace h.projB]; exact h.ab i k
    have e2 : (ans Q k * ρ).trace = (q k true : ℂ) + (q k false : ℂ) := by
      rw [← sum_seqProb h.projB h.projA, h.ba, h.ba]
      rfl
    rw [nA, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, e1, e1, e2]
    simp
  have X := isProj_ans h.projA true
  have u := marginal_upper h.state_psd h.state_trace X (isProj_ans h.projB j)
  have l := marginal_upper h.state_psd h.state_trace X (isProj_ans h.projB (!j))
  rw [value] at u l
  have sp := h.isTable_ab.2
  have sq := h.isTable_ba.2
  simp only [Fintype.sum_bool] at sp sq
  rw [abs_le]
  cases j <;> simp only [Bool.not_true, Bool.not_false] at l <;> constructor <;> linarith

/-- **Marginal order effects** are at most `1 / 2`, for both questions. -/
theorem marginal_order_effect_le (h : HasModel p q) :
    |secondYes p - firstYes q| ≤ 1 / 2 ∧ |secondYes q - firstYes p| ≤ 1 / 2 := by
  obtain ⟨m, P, Q, ρ, h⟩ := h
  exact ⟨marginal_B h true, marginal_B h.swap true⟩

/-- The two independent cell order effects satisfy `|α| + |β| ≤ 1 / 2`. -/
theorem cell_order_effects_add_le (h : HasModel p q) :
    |p true true - q true true| + |p true false - q false true| ≤ 1 / 2 := by
  have m := marginal_order_effect_le h
  have c := criterion_of_hasModel h
  obtain ⟨k, P, Q, ρ, h⟩ := h
  have sp := h.isTable_ab.2
  have sq := h.isTable_ba.2
  simp only [Fintype.sum_bool] at sp sq
  have qq := c.qq
  unfold firstYes secondYes at m
  obtain ⟨m1, m2⟩ := m
  rw [abs_le] at m1 m2
  rcases abs_cases (p true true - q true true) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (p true false - q false true) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> linarith [m1.1, m1.2, m2.1, m2.2]

end Bounds

/-! ### The bounds are attained by qubits -/

/-- The bound `2 / (3 √3)` is attained by a real model of dimension two with a pure state. -/
theorem cell_order_effect_sharp :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p q : Bool → Bool → ℝ),
      IsModel (vecMulVec v v) P Q p q ∧ p true true - q true true = 2 / (3 * Real.sqrt 3) := by
  set s : ℝ := (Real.sqrt 3)⁻¹ with hs
  set k : ℝ := Real.sqrt (2 / 3) with hk
  set h : ℝ := Real.sqrt (1 / 2) with hh
  have s2 : s * s = 1 / 3 := by
    rw [hs, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have k2 : k * k = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : h * h = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 + k) / 2, s / 2; s / 2, (1 - k) / 2] with hP
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![(1 + k) / 2, -s / 2; -s / 2, (1 - k) / 2] with hQ
  set v : Fin 2 → ℝ := ![h, h] with hv
  have pP : IsProj P := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hP]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hP, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | ring1
          | linear_combination (1 / 4 : ℝ) * k2 + (1 / 4 : ℝ) * s2
  have pQ : IsProj Q := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hQ]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | ring1
          | linear_combination (1 / 4 : ℝ) * k2 + (1 / 4 : ℝ) * s2
  have ρe : vecMulVec v v = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hv, vecMulVec_apply, h2]
  have tr : (vecMulVec v v).trace = 1 := by
    rw [ρe, trace_fin_two_of]; norm_num
  refine ⟨P, Q, v, seqProb (vecMulVec v v) P Q, seqProb (vecMulVec v v) Q P,
    ⟨pP, pQ, by simpa using posSemidef_vecMulVec_self_star v, tr, fun _ _ => rfl,
      fun _ _ => rfl⟩, ?_⟩
  have value : 2 / (3 * Real.sqrt 3) = k * k * s := by
    rw [k2, hs]
    field_simp
  rw [value, seqProb_eq_trace pQ, seqProb_eq_trace pP, ρe]
  simp only [ans, ite_true, hP, hQ, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination (-(s / 4) : ℝ) * k2 + (-(s / 4) : ℝ) * s2

/-- The bound `1 / 2` on a marginal order effect is attained by a real qubit. -/
theorem marginal_order_effect_sharp :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p q : Bool → Bool → ℝ),
      IsModel (vecMulVec v v) P Q p q ∧ secondYes p - firstYes q = 1 / 2 := by
  set h : ℝ := Real.sqrt (1 / 2) with hh
  have h2 : h * h = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0] with hP
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2] with hQ
  set v : Fin 2 → ℝ := ![h, -h] with hv
  have pP : IsProj P := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hP]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hP]
  have pQ : IsProj Q := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hQ]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hQ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have ρe : vecMulVec v v = !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hv, vecMulVec_apply, h2]
  have tr : (vecMulVec v v).trace = 1 := by
    rw [ρe, trace_fin_two_of]; norm_num
  refine ⟨P, Q, v, seqProb (vecMulVec v v) P Q, seqProb (vecMulVec v v) Q P,
    ⟨pP, pQ, by simpa using posSemidef_vecMulVec_self_star v, tr, fun _ _ => rfl,
      fun _ _ => rfl⟩, ?_⟩
  unfold secondYes firstYes
  simp only [seqProb_eq_trace pQ, seqProb_eq_trace pP, ρe]
  simp [ans, hP, hQ, Matrix.one_fin_two, Matrix.trace_fin_two]
  norm_num

/-! ## Theorem B: dimension four is best possible -/

/-- The table of the order "A, then B": `(yy, yn, ny, nn) = (5, 3, 5, 3) / 16`. -/
noncomputable def witnessAB : Bool → Bool → ℝ := fun _ j => if j then 5 / 16 else 3 / 16

/-- The table of the order "B, then A" is uniform. -/
noncomputable def witnessBA : Bool → Bool → ℝ := fun _ _ => 1 / 4

lemma witnessAB_isTable : IsTable witnessAB :=
  ⟨fun _ j => by cases j <;> norm_num [witnessAB], by norm_num [witnessAB, Fintype.sum_bool]⟩

lemma witnessBA_isTable : IsTable witnessBA :=
  ⟨fun _ _ => by norm_num [witnessBA], by norm_num [witnessBA, Fintype.sum_bool]⟩

/-- The witness lies strictly inside the region: QQ holds and all four inequalities are strict. -/
lemma witness_strict :
    let p := witnessAB
    let q := witnessBA
    p true true + p false false = q true true + q false false ∧
    (q true true - q false true) ^ 2 < firstYes p * (2 * secondYes q - firstYes p) ∧
    (q true false - q false false) ^ 2 <
      (1 - firstYes p) * (1 - 2 * secondYes q + firstYes p) ∧
    (p true true - p false true) ^ 2 < firstYes q * (2 * secondYes p - firstYes q) ∧
    (p true false - p false false) ^ 2 <
      (1 - firstYes q) * (1 - 2 * secondYes p + firstYes q) := by
  norm_num [witnessAB, witnessBA, firstYes, secondYes]

lemma witness_criterion : Criterion witnessAB witnessBA := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := witness_strict
  exact ⟨h0, h1.le, h2.le, h3.le, h4.le⟩

section DimThree
variable {n : ℕ}

/-- In dimension at most three, one of `P`, `1 - P` has rank at most one. -/
private lemma exists_small_rank (hn : n ≤ 3) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsProj P) :
    ∃ i : Bool, Module.finrank ℂ (LinearMap.range (ans P i).mulVecLin) ≤ 1 := by
  set f := P.mulVecLin with hf
  have ff : ∀ x, f (f x) = f x := by
    intro x
    simp [hf, mulVec_mulVec, hP.2]
  have g : ∀ x, (ans P false).mulVecLin x = x - f x := by
    intro x
    simp [ans, hf]
  have ker : LinearMap.range (ans P false).mulVecLin = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker, g, map_sub, ff, sub_self]
    · intro hx
      rw [LinearMap.mem_ker] at hx
      exact ⟨x, by rw [g, hx, sub_zero]⟩
  have rn := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, ← ker] at rn
  have : Module.finrank ℂ (LinearMap.range f) ≤ 1 ∨
      Module.finrank ℂ (LinearMap.range (ans P false).mulVecLin) ≤ 1 := by omega
  rcases this with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- If `P` has rank at most one, then `P M P` is a multiple of `P`. -/
private lemma rank_one_sandwich {P : Matrix (Fin n) (Fin n) ℂ}
    (hr : Module.finrank ℂ (LinearMap.range P.mulVecLin) ≤ 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : ℂ, P * M * P = μ • P := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hr
  have span : ∀ x, ∃ c : ℂ, P *ᵥ x = c • (v : Fin n → ℂ) := by
    intro x
    obtain ⟨c, hc⟩ := hv ⟨P *ᵥ x, ⟨x, rfl⟩⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨μ, hμ⟩ := span (M *ᵥ v)
  refine ⟨μ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  obtain ⟨c, hc⟩ := span x
  simp only [toLin'_apply, ← mulVec_mulVec, smul_mulVec]
  rw [hc, mulVec_smul, mulVec_smul, hμ, smul_comm]

/-- **Theorem B.** The witness tables have no projective model of dimension at most three, even
with complex matrices and a mixed state. -/
theorem theorem_B (hn : n ≤ 3) :
    ¬ ∃ P Q ρ : Matrix (Fin n) (Fin n) ℂ, IsModel ρ P Q witnessAB witnessBA := by
  rintro ⟨P, Q, ρ, h⟩
  obtain ⟨i, hi⟩ := exists_small_rank hn h.projA
  obtain ⟨j, hj⟩ := exists_small_rank hn h.projB
  have hX := isProj_ans h.projA i
  have hY := isProj_ans h.projB j
  obtain ⟨μ, hμ⟩ := rank_one_sandwich hi (ans Q j)
  obtain ⟨ν, hν⟩ := rank_one_sandwich hj (ans P i)
  -- the two sequential probabilities of this cell
  have e1 : (witnessAB i j : ℂ) = ((ans P i * ans Q j * ans P i) * ρ).trace := by
    rw [← seqProb_eq_trace h.projB]; exact (h.ab i j).symm
  have e2 : (witnessBA j i : ℂ) = ((ans Q j * ans P i * ans Q j) * ρ).trace := by
    rw [← seqProb_eq_trace h.projA]; exact (h.ba j i).symm
  have ne : (witnessAB i j : ℂ) ≠ (witnessBA j i : ℂ) := by
    rw [Ne, Complex.ofReal_inj]
    cases j <;> norm_num [witnessAB, witnessBA]
  apply ne
  rw [e1, e2]
  by_cases h0 : ans P i * ans Q j = 0
  · have h0' : ans Q j * ans P i * ans Q j = 0 := by
      rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
    rw [h0, h0', Matrix.zero_mul]
  · have same : μ = ν := by
      have a : (ans P i * ans Q j * ans P i) * ans Q j
          = ans P i * (ans Q j * ans P i * ans Q j) := by simp only [Matrix.mul_assoc]
      rw [hμ, hν, Matrix.smul_mul, Matrix.mul_smul] at a
      exact smul_left_injective ℂ h0 a
    have mA : (ans P i * ρ).trace = 1 / 2 := by
      rw [← sum_seqProb h.projA h.projB, h.ab, h.ab]
      norm_num [witnessAB]
    have mB : (ans Q j * ρ).trace = 1 / 2 := by
      rw [← sum_seqProb h.projB h.projA, h.ba, h.ba]
      norm_num [witnessBA]
    rw [hμ, hν, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, mA, mB, same]

end DimThree

/-- **Dimension four is sharp**: the witness tables have a real pure model of dimension four and no
model of dimension at most three. -/
theorem dimension_four_is_sharp :
    HasRealPureModel4 witnessAB witnessBA ∧
      ∀ n ≤ 3, ¬ ∃ P Q ρ : Matrix (Fin n) (Fin n) ℂ, IsModel ρ P Q witnessAB witnessBA :=
  ⟨realPureModel_of_criterion witnessAB_isTable witnessBA_isTable witness_criterion,
    fun _ hn => theorem_B hn⟩
