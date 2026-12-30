import Mathlib

/-!
A constructed counterexample: a real symmetric random matrix with i.i.d. entries from one particular,
extremely heavy-tailed symmetric law. For no deterministic positive scaling does its empirical spectral
distribution converge weakly in probability to the semicircle law, or to any other probability measure
without an atom at 0. This shows that some moment condition is needed; it says nothing against
universality under the usual conditions.
-/

namespace AppliedTheorems.HeavyTailWigner

section Main


open Matrix MeasureTheory Filter Topology Finset Real
open scoped ENNReal

/-! ### Counting eigenvalues of a symmetric matrix -/

section Count
variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsHermitian)
include hA

noncomputable def coeff (v : m → ℝ) (j : m) : ℝ := ⇑(hA.eigenvectorBasis j) ⬝ᵥ v

lemma parseval (v : m → ℝ) : ∑ j, coeff hA v j ^ 2 = ∑ i, v i ^ 2 := by
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 v)
  rw [EuclideanSpace.norm_sq_eq] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coeff, dotProduct_comm]

lemma coeff_mulVec (v : m → ℝ) (j : m) :
    coeff hA (A *ᵥ v) j = hA.eigenvalues j * coeff hA v j := by
  have ht : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  unfold coeff
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, hA.mulVec_eigenvectorBasis, smul_dotProduct,
    smul_eq_mul]

lemma exists_vec (I : Finset m) (B : Finset m) (h : B.card < I.card) :
    ∃ v : m → ℝ, (∀ i ∉ I, v i = 0) ∧ 0 < ∑ i, v i ^ 2 ∧ ∀ j ∈ B, coeff hA v j = 0 := by
  let ext : (I → ℝ) →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun w i => if h : i ∈ I then w ⟨i, h⟩ else 0
      map_add' := fun a b => by funext i; by_cases h : i ∈ I <;> simp [h]
      map_smul' := fun r a => by funext i; by_cases h : i ∈ I <;> simp [h] }
  let L : (I → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun w j => coeff hA (ext w) j
      map_add' := fun a b => by
        funext j; simp only [map_add, coeff, dotProduct_add, Pi.add_apply]
      map_smul' := fun r a => by
        funext j; simp only [map_smul, coeff, dotProduct_smul, Pi.smul_apply, RingHom.id_apply] }
  have hk : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simpa using h
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨ext w, fun i hi => by simp [ext, hi], ?_, fun j hj => ?_⟩
  · obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.1 hw0
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, ?_⟩
    have : ext w i = w ⟨i, hi⟩ := by simp [ext, hi]
    rw [this]
    exact pow_two_pos_of_ne_zero (by simpa using hne)
  · exact congrFun (LinearMap.mem_ker.1 hw) ⟨j, hj⟩

lemma count_le (I : Finset m) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ v : m → ℝ, (∀ i ∉ I, v i = 0) → ∑ i, (A *ᵥ v) i ^ 2 ≤ R ^ 2 * ∑ i, v i ^ 2) :
    I.card ≤ (univ.filter fun j => |hA.eigenvalues j| ≤ R).card := by
  by_contra hc
  obtain ⟨v, hv, hpos, hz⟩ := exists_vec hA I _ (not_le.1 hc)
  have h1 := h v hv
  rw [← parseval hA (A *ᵥ v), ← parseval hA v, mul_sum] at h1
  rw [← parseval hA v] at hpos
  obtain ⟨j0, -, hj0⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine absurd h1 (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩))
  · rw [coeff_mulVec, mul_pow]
    by_cases hj : |hA.eigenvalues j| ≤ R
    · rw [hz j (by simpa using hj)]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hA.eigenvalues j)]
      exact pow_le_pow_left₀ hR (not_le.1 hj).le 2
  · rw [coeff_mulVec, mul_pow]
    have hc0 : coeff hA v j0 ≠ 0 := fun e => hj0 (by rw [e]; ring)
    have hj : ¬ |hA.eigenvalues j0| ≤ R := fun hj => hc0 (hz j0 (by simpa using hj))
    refine mul_lt_mul_of_pos_right ?_ (pow_two_pos_of_ne_zero hc0)
    rw [← sq_abs (hA.eigenvalues j0)]
    exact pow_lt_pow_left₀ (not_le.1 hj) hR two_ne_zero

lemma count_ge (I : Finset m) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ v : m → ℝ, (∀ i ∉ I, v i = 0) → R ^ 2 * ∑ i, v i ^ 2 ≤ ∑ i, (A *ᵥ v) i ^ 2) :
    I.card ≤ (univ.filter fun j => R ≤ |hA.eigenvalues j|).card := by
  by_contra hc
  obtain ⟨v, hv, hpos, hz⟩ := exists_vec hA I _ (not_le.1 hc)
  have h1 := h v hv
  rw [← parseval hA (A *ᵥ v), ← parseval hA v, mul_sum] at h1
  rw [← parseval hA v] at hpos
  obtain ⟨j0, -, hj0⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine absurd h1 (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩))
  · rw [coeff_mulVec, mul_pow]
    by_cases hj : R ≤ |hA.eigenvalues j|
    · rw [hz j (by simpa using hj)]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hA.eigenvalues j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hj).le 2
  · rw [coeff_mulVec, mul_pow]
    have hc0 : coeff hA v j0 ≠ 0 := fun e => hj0 (by rw [e]; ring)
    have hj : ¬ R ≤ |hA.eigenvalues j0| := fun hj => hc0 (hz j0 (by simpa using hj))
    refine mul_lt_mul_of_pos_right ?_ (pow_two_pos_of_ne_zero hc0)
    rw [← sq_abs (hA.eigenvalues j0)]
    exact pow_lt_pow_left₀ (not_le.1 hj) (abs_nonneg _) two_ne_zero

end Count

/-! ### The heavy-tailed entry law -/

/-- The levels `4^(k(k+2))`. -/
def lvl (k : ℕ) : ℝ := 4 ^ (k * (k + 2))

noncomputable def wt (k : ℕ) : ℝ := (1 / 4) ^ (k + 1)

/-- Symmetric entry law: `0` with probability `2/3`, `±lvl k` with probability `4^-(k+1)/2`. -/
noncomputable def law : Measure ℝ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 + Measure.sum fun k =>
    ENNReal.ofReal (wt k) •
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (lvl k) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-lvl k))

lemma wt_nonneg (k : ℕ) : 0 ≤ wt k := by unfold wt; positivity

lemma wt_shift (k : ℕ) : HasSum (fun i => wt (i + k)) (wt k * (4 / 3)) := by
  have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).mul_left
    (wt k)
  have e : (1 - (1:ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
  rw [e] at h
  refine h.congr_fun fun i => ?_
  unfold wt
  rw [← pow_add]; congr 1; omega

lemma lvl_pos (k : ℕ) : 0 < lvl k := by unfold lvl; positivity

lemma lvl_lt {j k : ℕ} : lvl j < lvl k ↔ j < k := by
  have : StrictMono lvl := fun a b h => by
    unfold lvl
    exact pow_lt_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_lt_of_le h (by omega) (by omega))
  exact this.lt_iff_lt

instance : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  have h0 := wt_shift 0
  simp only [add_zero] at h0
  have e : wt 0 * (4 / 3) = 1 / 3 := by norm_num [wt]
  rw [e] at h0
  have s : ∑' k, ENNReal.ofReal (wt k) = ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg wt_nonneg h0.summable, h0.tsum_eq]
  unfold law
  rw [Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one,
    ENNReal.inv_two_add_inv_two]
  rw [s, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma law_big (k : ℕ) : wt k ≤ law.real {x | |x| = lvl k} := by
  have hm : MeasurableSet {x : ℝ | |x| = lvl k} :=
    measurableSet_eq_fun measurable_id.abs measurable_const
  have : ENNReal.ofReal (wt k) ≤ law {x | |x| = lvl k} := by
    unfold law
    rw [Measure.add_apply, Measure.sum_apply _ hm]
    refine le_trans ?_ le_add_self
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum k)
    have a : lvl k ∈ {x : ℝ | |x| = lvl k} := abs_of_pos (lvl_pos k)
    have b : -lvl k ∈ {x : ℝ | |x| = lvl k} := by simp [abs_of_pos (lvl_pos k)]
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem a,
      Measure.dirac_apply_of_mem b, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  have := ENNReal.toReal_mono (measure_ne_top _ _) this
  rwa [ENNReal.toReal_ofReal (wt_nonneg k)] at this

lemma law_small (k : ℕ) (hk : 1 ≤ k) : 1 - 2 * wt k ≤ law.real {x | |x| ≤ lvl (k - 1)} := by
  have hm : MeasurableSet {x : ℝ | |x| ≤ lvl (k - 1)} :=
    measurableSet_le measurable_id.abs measurable_const
  have tail : law {x | |x| ≤ lvl (k - 1)}ᶜ ≤ ENNReal.ofReal (2 * wt k) := by
    unfold law
    rw [Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ hm.compl]
    have z : (0:ℝ) ∉ {x : ℝ | |x| ≤ lvl (k - 1)}ᶜ := by simp [(lvl_pos _).le]
    rw [Measure.dirac_apply' _ hm.compl, Set.indicator_of_notMem z, smul_zero, zero_add]
    have term : ∀ j, (ENNReal.ofReal (wt j) •
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (lvl j) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-lvl j)))
          {x | |x| ≤ lvl (k - 1)}ᶜ = if k ≤ j then ENNReal.ofReal (wt j) else 0 := by
      intro j
      have iff : lvl j ≤ lvl (k - 1) ↔ ¬ k ≤ j := by
        rw [← not_lt, lvl_lt]; omega
      simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm.compl,
        smul_eq_mul]
      by_cases h : k ≤ j
      · have a : lvl j ∈ {x : ℝ | |x| ≤ lvl (k - 1)}ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, abs_of_pos (lvl_pos j), iff]
          simpa using h
        have b : -lvl j ∈ {x : ℝ | |x| ≤ lvl (k - 1)}ᶜ := by
          simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, abs_neg] using a
        rw [Set.indicator_of_mem a, Set.indicator_of_mem b, if_pos h]
        simp [ENNReal.inv_two_add_inv_two]
      · have a : lvl j ∉ {x : ℝ | |x| ≤ lvl (k - 1)}ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, abs_of_pos (lvl_pos j), iff, not_not]
          exact h
        have b : -lvl j ∉ {x : ℝ | |x| ≤ lvl (k - 1)}ᶜ := by
          simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, abs_neg] using a
        rw [Set.indicator_of_notMem a, Set.indicator_of_notMem b, if_neg h]
        simp
    simp_rw [term]
    have hs : HasSum (fun j => if k ≤ j then wt j else 0) (wt k * (4 / 3)) := by
      rw [← hasSum_nat_add_iff' k]
      have : ∑ i ∈ range k, (if k ≤ i then wt i else 0) = 0 :=
        sum_eq_zero fun i hi => if_neg (not_le.2 (mem_range.1 hi))
      rw [this, sub_zero]
      simpa using wt_shift k
    have nn : ∀ j, 0 ≤ if k ≤ j then wt j else 0 := fun j => by
      split_ifs
      exacts [wt_nonneg j, le_rfl]
    have e : ∑' j, (if k ≤ j then ENNReal.ofReal (wt j) else 0)
        = ENNReal.ofReal (wt k * (4 / 3)) := by
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg nn hs.summable]
      exact tsum_congr fun j => by split_ifs <;> simp
    rw [e]
    exact ENNReal.ofReal_le_ofReal (by linarith [wt_nonneg k])
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top tail
  rw [ENNReal.toReal_ofReal (by linarith [wt_nonneg k])] at h1
  have h2 := measureReal_compl (μ := law) hm
  rw [probReal_univ] at h2
  unfold Measure.real at h2 ⊢
  linarith

/-! ### The random matrix -/

/-- One independent entry per unordered pair `{i,j}`, all with law `law`. -/
noncomputable def P (n : ℕ) : Measure (Sym2 (Fin n) → ℝ) := Measure.pi fun _ => law

instance (n : ℕ) : IsProbabilityMeasure (P n) := by unfold P; infer_instance

def Wig {n : ℕ} (ω : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ω s(i, j)

lemma Wig_herm {n : ℕ} (ω : Sym2 (Fin n) → ℝ) : (Wig ω).IsHermitian := by
  ext i j
  simp [Wig, Sym2.eq_swap]

/-- `∫ f d(empirical spectral distribution of A / c)`. -/
noncomputable def esd {n : ℕ} (ω : Sym2 (Fin n) → ℝ) (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, f ((Wig_herm ω).eigenvalues i / c)) / n

/-- Weak convergence in probability of the empirical spectral distribution of `A_n / c n`. -/
def ConvInProb (μ : Measure ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) → ∀ ε > 0,
    Tendsto (fun n => (P n).real {ω | ε ≤ |esd ω (c n) f - ∫ x, f x ∂μ|}) atTop (𝓝 0)

lemma box {n : ℕ} (t : Finset (Sym2 (Fin n))) (s : Sym2 (Fin n) → Set ℝ) :
    (P n).real {ω | ∀ e ∈ t, ω e ∈ s e} = ∏ e ∈ t, law.real (s e) := by
  have : {ω : Sym2 (Fin n) → ℝ | ∀ e ∈ t, ω e ∈ s e}
      = Set.univ.pi fun e => if e ∈ t then s e else Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    refine forall_congr' fun e => ?_
    split_ifs with h <;> simp [h]
  unfold Measure.real P
  rw [this, Measure.pi_pi, ENNReal.toReal_prod]
  have e2 : ∀ e : Sym2 (Fin n), (law (if e ∈ t then s e else Set.univ)).toReal
      = if e ∈ t then (law (s e)).toReal else 1 := by
    intro e; split_ifs <;> simp
  simp_rw [e2]
  rw [Finset.prod_ite_mem, univ_inter]

/-- Reverse Markov inequality for a count of events. -/
lemma many {n : ℕ} (hn : 0 < n) (B : Fin n → Set (Sym2 (Fin n) → ℝ))
    [∀ i ω, Decidable (ω ∈ B i)] (hB : ∀ i, MeasurableSet (B i)) (a : ℝ) (a0 : 0 ≤ a)
    (h : ∀ i, a ≤ (P n).real (B i)) :
    a / 2 ≤ (P n).real {ω | a / 2 * n ≤ ((univ.filter fun i => ω ∈ B i).card : ℝ)} := by
  set X : (Sym2 (Fin n) → ℝ) → ℝ := fun ω => ∑ i, (B i).indicator 1 ω with hX
  have hXc : ∀ ω, X ω = ((univ.filter fun i => ω ∈ B i).card : ℝ) := by
    intro ω
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  have mX : Measurable X :=
    Finset.measurable_sum _ fun i _ => measurable_one.indicator (hB i)
  set G := {ω | a / 2 * n ≤ X ω} with hG
  have mG : MeasurableSet G := measurableSet_le measurable_const mX
  have e : {ω | a / 2 * n ≤ ((univ.filter fun i => ω ∈ B i).card : ℝ)} = G := by
    ext ω; simp [hG, hXc]
  rw [e]
  have ii : ∀ i, Integrable ((B i).indicator (1 : (Sym2 (Fin n) → ℝ) → ℝ)) (P n) :=
    fun i => (integrable_const (1:ℝ)).indicator (hB i)
  have iX : Integrable X (P n) := integrable_finsetSum _ fun i _ => ii i
  have iG : Integrable (G.indicator (1 : (Sym2 (Fin n) → ℝ) → ℝ)) (P n) :=
    (integrable_const (1:ℝ)).indicator mG
  have low : a * n ≤ ∫ ω, X ω ∂(P n) := by
    simp only [hX]
    rw [integral_finsetSum _ fun i _ => ii i]
    simp_rw [integral_indicator_one (hB _)]
    have := sum_le_sum (s := univ) fun i _ => h i
    simpa [mul_comm] using this
  have up : ∫ ω, X ω ∂(P n) ≤ ∫ ω, ((n:ℝ) * G.indicator 1 ω + a / 2 * n) ∂(P n) := by
    refine integral_mono iX ((iG.const_mul _).add (integrable_const _)) fun ω => ?_
    have an : (0:ℝ) ≤ a / 2 * n := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have Xn : X ω ≤ n := by
      rw [hXc]
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]; linarith
    · have : X ω < a / 2 * n := not_le.1 hω
      simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]; linarith
  rw [integral_add (iG.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one mG, integral_const, probReal_univ, one_smul] at up
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : a / 2 * n ≤ (P n).real G * n := by nlinarith
  exact le_of_mul_le_mul_right this hn'

/-! ### Isolated vertices and isolated edges -/

lemma small_block {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ r i, |E r i * v i| ≤ η * |v i|) :
    ∑ r, (E *ᵥ v) r ^ 2 ≤ (n * η) ^ 2 * ∑ i, v i ^ 2 := by
  have cs : (∑ i, |v i|) ^ 2 ≤ n * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => |v i|)
    simpa [sq_abs] using this
  have row : ∀ r, (E *ᵥ v) r ^ 2 ≤ η ^ 2 * (n * ∑ i, v i ^ 2) := by
    intro r
    have h1 : |(E *ᵥ v) r| ≤ η * ∑ i, |v i| := by
      rw [mul_sum]
      have e : (E *ᵥ v) r = ∑ i, E r i * v i := rfl
      rw [e]
      exact (abs_sum_le_sum_abs (fun i => E r i * v i) univ).trans (sum_le_sum fun i _ => h r i)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left cs (sq_nonneg _))
  refine (sum_le_sum fun r _ => row r).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def inc {n : ℕ} (i : Fin n) : Finset (Sym2 (Fin n)) := univ.image fun j => s(i, j)

lemma mem_inc {n : ℕ} (i j : Fin n) : s(i, j) ∈ inc i := mem_image.2 ⟨j, mem_univ _, rfl⟩

lemma card_inc {n : ℕ} (i : Fin n) : (inc i).card = n := by
  unfold inc
  rw [card_image_of_injective _ fun a b h => Sym2.congr_right.1 h]
  simp

lemma key (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : n = 4 ^ (k + 1)) :
    ∃ G1 G2 : Set (Sym2 (Fin n) → ℝ),
      exp (-8) / 4 ≤ (P n).real G1 ∧ exp (-8) / 4 ≤ (P n).real G2 ∧
      (∀ ω ∈ G1, exp (-8) / 4 * n ≤ ((univ.filter fun j =>
        |(Wig_herm ω).eigenvalues j| ≤ n * lvl (k - 1)).card : ℝ)) ∧
      (∀ ω ∈ G2, exp (-8) / 4 * n ≤ ((univ.filter fun j =>
        lvl k - n * lvl (k - 1) ≤ |(Wig_herm ω).eigenvalues j|).card : ℝ)) := by
  set η := lvl (k - 1) with hη
  set M := lvl k with hM
  have η0 : 0 ≤ η := (lvl_pos _).le
  have ηM : η < M := lvl_lt.2 (by omega)
  have n16 : 16 ≤ n := by
    rw [hn]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ k + 1 by omega))
  have n16' : (16:ℝ) ≤ n := by exact_mod_cast n16
  have npos : (0:ℝ) < n := by linarith
  have RM : (n:ℝ) * η ≤ M := by
    have : M = 4 ^ k * ((n:ℝ) * η) := by
      rw [hM, hη, hn]
      unfold lvl
      push_cast
      rw [← pow_add, ← pow_add]
      congr 1
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [this]
    exact le_mul_of_one_le_left (mul_nonneg npos.le η0) (one_le_pow₀ (by norm_num))
  set S : Set ℝ := {x | |x| ≤ η} with hS
  set T : Set ℝ := {x | |x| = M} with hT
  have mS : MeasurableSet S := measurableSet_le measurable_id.abs measurable_const
  have mT : MeasurableSet T := measurableSet_eq_fun measurable_id.abs measurable_const
  have wtk : wt k = 1 / n := by
    rw [hn]; unfold wt; push_cast; rw [div_pow, one_pow]
  set q := law.real S with hq
  have q1 : q ≤ 1 := measureReal_le_one
  have q0 : 0 ≤ q := measureReal_nonneg
  have qlow : exp (-4 / n) ≤ q := by
    have h1 := law_small k hk
    rw [wtk] at h1
    refine le_trans ?_ h1
    set x : ℝ := 2 * (1 / n) with hx
    have x0 : 0 ≤ x := by positivity
    have x2 : x ≤ 1 / 2 := by
      rw [hx, mul_one_div, div_le_iff₀ npos]; linarith
    have e : exp (-4 / n) = exp (-(2 * x)) := by rw [hx]; congr 1; ring
    rw [e, Real.exp_neg]
    refine inv_le_of_inv_le₀ (by linarith) ?_
    have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    exact this.trans (by linarith [add_one_le_exp (2 * x)])
  have qn : ∀ N : ℕ, exp (N * (-4 / n)) ≤ q ^ N := fun N => by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le qlow N
  set a := exp (-8) / 2 with ha
  have a0 : 0 ≤ a := by positivity
  set B1 : Fin n → Set (Sym2 (Fin n) → ℝ) := fun i => {ω | ∀ e ∈ inc i, ω e ∈ S} with hB1
  set C : Fin n → Fin n → Set (Sym2 (Fin n) → ℝ) := fun i j =>
    {ω | ∀ e ∈ inc i ∪ inc j, ω e ∈ (if e = s(i, j) then T else S)} with hC
  set B2 : Fin n → Set (Sym2 (Fin n) → ℝ) := fun i => ⋃ j ∈ univ.erase i, C i j with hB2
  have mbox : ∀ (t : Finset (Sym2 (Fin n))) (s : Sym2 (Fin n) → Set ℝ), (∀ e, MeasurableSet (s e)) →
      MeasurableSet {ω : Sym2 (Fin n) → ℝ | ∀ e ∈ t, ω e ∈ s e} := by
    intro t s hs
    have : {ω : Sym2 (Fin n) → ℝ | ∀ e ∈ t, ω e ∈ s e} = ⋂ e ∈ t, (fun ω => ω e) ⁻¹' s e := by
      ext ω; simp
    rw [this]
    exact t.measurableSet_biInter fun e _ => measurable_pi_apply e (hs e)
  have m1 : ∀ i, MeasurableSet (B1 i) := fun i => mbox _ _ fun _ => mS
  have mC : ∀ i j, MeasurableSet (C i j) := fun i j => mbox _ _ fun e => by
    split_ifs
    exacts [mT, mS]
  have m2 : ∀ i, MeasurableSet (B2 i) := fun i =>
    (univ.erase i).measurableSet_biUnion fun j _ => mC i j
  have p1 : ∀ i, a ≤ (P n).real (B1 i) := by
    intro i
    have e : (P n).real (B1 i) = q ^ n := by
      rw [hB1]
      simp only
      rw [box (inc i) (fun _ => S), prod_const, card_inc]
    rw [e]
    refine le_trans ?_ (qn n)
    have e2 : (n:ℝ) * (-4 / n) = -4 := by field_simp
    rw [e2, ha]
    have := exp_le_exp.2 (show (-8:ℝ) ≤ -4 by norm_num)
    linarith [exp_pos (-8)]
  have disj : ∀ i j j', j ≠ j' → ∀ ω, ω ∈ C i j → ω ∈ C i j' → False := by
    intro i j j' h ω h1 h2
    have a1 := h1 s(i, j') (mem_union_left _ (mem_inc _ _))
    have a2 := h2 s(i, j') (mem_union_left _ (mem_inc _ _))
    rw [if_neg fun e => h (Sym2.congr_right.1 e).symm] at a1
    rw [if_pos rfl] at a2
    have b1 : |ω s(i, j')| ≤ η := a1
    have b2 : |ω s(i, j')| = M := a2
    linarith
  have p2 : ∀ i, a ≤ (P n).real (B2 i) := by
    intro i
    have pC : ∀ j ∈ univ.erase i, 1 / n * exp (-8) ≤ (P n).real (C i j) := by
      intro j _
      have mem : s(i, j) ∈ inc i ∪ inc j := mem_union_left _ (mem_inc _ _)
      rw [hC]
      simp only
      rw [box (inc i ∪ inc j) (fun e => if e = s(i, j) then T else S),
        ← mul_prod_erase _ _ mem, if_pos rfl]
      have rest : ∏ e ∈ (inc i ∪ inc j).erase s(i, j), law.real (if e = s(i, j) then T else S)
          = q ^ ((inc i ∪ inc j).erase s(i, j)).card := by
        rw [← prod_const]
        exact prod_congr rfl fun e he => by rw [if_neg (mem_erase.1 he).1]
      rw [rest]
      refine mul_le_mul ?_ ?_ (exp_pos _).le measureReal_nonneg
      · rw [← wtk]; exact law_big k
      · have c : ((inc i ∪ inc j).erase s(i, j)).card ≤ 2 * n := by
          refine (card_le_card (erase_subset _ _)).trans ((card_union_le _ _).trans ?_)
          rw [card_inc, card_inc]; omega
        refine le_trans ?_ (pow_le_pow_of_le_one q0 q1 c)
        refine le_trans (le_of_eq ?_) (qn (2 * n))
        congr 1; push_cast; field_simp; ring
    have pd : (↑(univ.erase i) : Set (Fin n)).PairwiseDisjoint (C i) := by
      intro j _ j' _ h
      exact Set.disjoint_left.2 fun ω h1 h2 => disj i j j' h ω h1 h2
    have e : (P n).real (B2 i) = ∑ j ∈ univ.erase i, (P n).real (C i j) := by
      rw [hB2]
      exact measureReal_biUnion_finset pd (fun j _ => mC i j)
    rw [e]
    refine le_trans ?_ (sum_le_sum pC)
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, ha]
    have h1 : (1:ℝ) / 2 ≤ ((n:ℝ) - 1) * (1 / n) := by
      rw [mul_one_div, le_div_iff₀ npos]; linarith
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-8)).le
    linarith
  classical
  have g1 := many (by omega) B1 m1 a a0 p1
  have g2 := many (by omega) B2 m2 a a0 p2
  have a4 : a / 2 = exp (-8) / 4 := by rw [ha]; ring
  rw [a4] at g1 g2
  refine ⟨_, _, g1, g2, ?_, ?_⟩
  · intro ω hω
    set I := univ.filter fun i => ω ∈ B1 i with hI
    refine le_trans (show _ ≤ (I.card : ℝ) from hω) ?_
    have := count_le (Wig_herm ω) I (n * η) (mul_nonneg npos.le η0) fun v hv => by
      refine small_block (Wig ω) v η η0 fun r i => ?_
      by_cases hi : i ∈ I
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have : |ω s(i, r)| ≤ η := (mem_filter.1 hi).2 _ (mem_inc _ _)
        rw [Sym2.eq_swap] at this
        exact this
      · simp [hv i hi]
    exact_mod_cast this
  · intro ω hω
    set J := univ.filter fun i => ω ∈ B2 i with hJ
    refine le_trans (show _ ≤ (J.card : ℝ) from hω) ?_
    have partner : ∀ i, ∃ j, i ∈ J → j ≠ i ∧ ω ∈ C i j := by
      intro i
      by_cases hi : i ∈ J
      · have := (mem_filter.1 hi).2
        simp only [hB2, Set.mem_iUnion] at this
        obtain ⟨j, hj, h⟩ := this
        exact ⟨j, fun _ => ⟨(mem_erase.1 hj).1, h⟩⟩
      · exact ⟨i, fun h => absurd h hi⟩
    choose σ hσ using partner
    have Csymm : ∀ i j, ω ∈ C i j → ω ∈ C j i := by
      intro i j h e he
      rw [union_comm] at he
      have := h e he
      rwa [show s(j, i) = s(i, j) from Sym2.eq_swap]
    have σJ : ∀ i ∈ J, σ i ∈ J := by
      intro i hi
      obtain ⟨h1, h2⟩ := hσ i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [hB2, Set.mem_iUnion]
      exact ⟨i, mem_erase.2 ⟨h1.symm, mem_univ _⟩, Csymm _ _ h2⟩
    have σσ : ∀ i ∈ J, σ (σ i) = i := by
      intro i hi
      by_contra h
      exact disj (σ i) i (σ (σ i)) (Ne.symm h) ω (Csymm _ _ (hσ i hi).2) (hσ _ (σJ i hi)).2
    have big : ∀ i ∈ J, |ω s(i, σ i)| = M := by
      intro i hi
      have := (hσ i hi).2 s(i, σ i) (mem_union_left _ (mem_inc _ _))
      rwa [if_pos rfl] at this
    have small : ∀ i ∈ J, ∀ r, r ≠ σ i → |ω s(i, r)| ≤ η := by
      intro i hi r hr
      have := (hσ i hi).2 s(i, r) (mem_union_left _ (mem_inc _ _))
      rwa [if_neg fun e => hr (Sym2.congr_right.1 e)] at this
    have R0 : 0 ≤ M - n * η := sub_nonneg.2 RM
    have := count_ge (Wig_herm ω) J (M - n * η) R0 fun v hv => by
      set Pm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i => if r = σ i then ω s(r, i) else 0
        with hPm
      set Em : Matrix (Fin n) (Fin n) ℝ := Wig ω - Pm with hEm
      have hE : ∑ r, (Em *ᵥ v) r ^ 2 ≤ (n * η) ^ 2 * ∑ i, v i ^ 2 := by
        refine small_block Em v η η0 fun r i => ?_
        by_cases hi : i ∈ J
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simp only [hEm, hPm, Matrix.sub_apply, Wig, Matrix.of_apply]
          split_ifs with h
          · simpa using η0
          · rw [sub_zero, Sym2.eq_swap]
            exact small i hi r h
        · simp [hv i hi]
      have row : ∀ r ∈ J, (Pm *ᵥ v) r = ω s(r, σ r) * v (σ r) := by
        intro r hr
        simp only [Matrix.mulVec, dotProduct, hPm, Matrix.of_apply]
        rw [sum_eq_single (σ r)]
        · rw [if_pos (σσ r hr).symm]
        · intro i _ hi
          by_cases hiJ : i ∈ J
          · rw [if_neg, zero_mul]
            intro e
            exact hi (by rw [e, σσ i hiJ])
          · rw [hv i hiJ, mul_zero]
        · simp
      have hP : M ^ 2 * ∑ i, v i ^ 2 ≤ ∑ r, (Pm *ᵥ v) r ^ 2 := by
        have e1 : ∑ i, v i ^ 2 = ∑ i ∈ J, v i ^ 2 :=
          (sum_subset (subset_univ J) fun i _ hi => by rw [hv i hi]; ring).symm
        have e2 : ∑ i ∈ J, v i ^ 2 = ∑ r ∈ J, v (σ r) ^ 2 :=
          (sum_bij' (fun r _ => σ r) (fun r _ => σ r) σJ σJ σσ σσ fun _ _ => rfl).symm
        rw [e1, e2, mul_sum]
        refine le_trans (le_of_eq (sum_congr rfl fun r hr => ?_))
          (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => sq_nonneg _)
        rw [row r hr, mul_pow, ← sq_abs (ω s(r, σ r)), big r hr]
      have nsq : ∀ w : Fin n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ^ 2
          = ∑ i, w i ^ 2 := by
        intro w
        rw [EuclideanSpace.norm_sq_eq]
        simp [sq_abs]
      have split : Wig ω *ᵥ v = Pm *ᵥ v + Em *ᵥ v := by
        rw [← Matrix.add_mulVec, hEm, add_sub_cancel]
      set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v with hx
      set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pm *ᵥ v) with hy
      set z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Em *ᵥ v) with hz
      have yz : ‖(WithLp.toLp 2 (Wig ω *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ = ‖y + z‖ := by
        rw [split]; rfl
      have b1 : M * ‖x‖ ≤ ‖y‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, nsq, nsq]; exact hP
      have b2 : ‖z‖ ≤ n * η * ‖x‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg npos.le η0) (norm_nonneg _))
        rw [mul_pow, nsq, nsq]; exact hE
      have b3 : (M - n * η) * ‖x‖ ≤ ‖y + z‖ := by
        have := norm_sub_norm_le y (-z)
        rw [norm_neg, sub_neg_eq_add] at this
        linarith
      rw [← nsq, ← nsq, yz, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg R0 (norm_nonneg _)) b3 2
    exact_mod_cast this

/-! ### No limit law without an atom at 0, in particular no semicircle -/

lemma esd_ge {n : ℕ} (ω : Sym2 (Fin n) → ℝ) (c : ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (Q : ℝ → Prop) [DecidablePred Q] (b α : ℝ) (hb : 0 ≤ b) (hn : (0:ℝ) < n)
    (hQ : ∀ l, Q l → b ≤ f (l / c))
    (h : α * n ≤ ((univ.filter fun j => Q ((Wig_herm ω).eigenvalues j)).card : ℝ)) :
    b * α ≤ esd ω c f := by
  unfold esd
  rw [le_div_iff₀ hn]
  set F := univ.filter fun j => Q ((Wig_herm ω).eigenvalues j) with hF
  have h1 : (F.card : ℝ) * b ≤ ∑ j ∈ F, f ((Wig_herm ω).eigenvalues j / c) := by
    have := card_nsmul_le_sum F (fun j => f ((Wig_herm ω).eigenvalues j / c)) b
      fun j hj => hQ _ (mem_filter.1 hj).2
    rwa [nsmul_eq_mul] at this
  have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ F)
    (f := fun j => f ((Wig_herm ω).eigenvalues j / c)) fun _ _ _ => hf _
  nlinarith

/-- The empirical spectral distribution of this Wigner matrix converges, under no scaling, to a
probability measure without an atom at `0`. -/
theorem heavy_tail_no_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : ¬ ConvInProb μ c := by
  intro conv
  set α : ℝ := exp (-8) / 4 with hα
  have α0 : 0 < α := by positivity
  -- test functions
  set f : ℕ → ℝ → ℝ := fun m x => max 0 (1 - (m + 1) * |x|) with hf
  set g : ℕ → ℝ → ℝ := fun T x => min 1 (max 0 (|x| - T)) with hg
  have fc : ∀ m, Continuous (f m) := fun m => by simp only [hf]; fun_prop
  have gc : ∀ T, Continuous (g T) := fun T => by simp only [hg]; fun_prop
  have f0 : ∀ m x, 0 ≤ f m x := fun m x => le_max_left _ _
  have f1 : ∀ m x, |f m x| ≤ 1 := fun m x => by
    rw [abs_of_nonneg (f0 m x)]
    refine max_le zero_le_one ?_
    have : 0 ≤ ((m:ℝ) + 1) * |x| := by positivity
    linarith
  have g0 : ∀ m x, 0 ≤ g m x := fun m x => le_min zero_le_one (le_max_left _ _)
  have g1 : ∀ m x, |g m x| ≤ 1 := fun m x => by
    rw [abs_of_nonneg (g0 m x)]; exact min_le_left _ _
  have lf : Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (fc m).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact f1 m x) ?_
      have ae : ∀ᵐ x ∂μ, x ≠ 0 := by
        rw [ae_iff]; simpa using h0
      filter_upwards [ae] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hx' : 0 < |x| := abs_pos.2 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
      filter_upwards [eventually_ge_atTop N] with m hm
      have : 1 < ((m:ℝ) + 1) * |x| := by
        rw [div_lt_iff₀ hx'] at hN
        have : (N:ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      exact (max_eq_left (by linarith)).symm
    simpa using this
  have lg : Tendsto (fun T => ∫ x, g T x ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun T => ∫ x, g T x ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (gc m).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact g1 m x)
        (Eventually.of_forall fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N] with m hm
      have : (N:ℝ) ≤ m := by exact_mod_cast hm
      simp only [hg]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    simpa using this
  obtain ⟨m, hm⟩ := (lf.eventually (gt_mem_nhds (show 0 < α / 4 by positivity))).exists
  obtain ⟨T, hT⟩ := (lg.eventually (gt_mem_nhds (show 0 < α / 4 by positivity))).exists
  have cf := conv (f m) (fc m) (f1 m) (α / 4) (by positivity)
  have cg := conv (g T) (gc T) (g1 T) (α / 4) (by positivity)
  have nat : Tendsto (fun k : ℕ => 4 ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4)).comp (tendsto_add_atTop_nat 1)
  have big : Tendsto (fun k : ℕ => (2:ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have E := ((cf.comp nat).eventually (gt_mem_nhds α0)).and
    (((cg.comp nat).eventually (gt_mem_nhds α0)).and
    ((big.eventually_ge_atTop (2 * (m + 1) + T + 2)).and (eventually_ge_atTop 1)))
  obtain ⟨k, hPf, hPg, h2k, hk⟩ := E.exists
  simp only [Function.comp] at hPf hPg
  set n := 4 ^ (k + 1) with hn
  obtain ⟨G1, G2, p1, p2, e1, e2⟩ := key k hk n hn
  have npos : (0:ℝ) < n := by
    have : 0 < n := by rw [hn]; positivity
    exact_mod_cast this
  set R : ℝ := n * lvl (k - 1) with hR
  have R0 : 0 < R := mul_pos npos (lvl_pos _)
  have lvlR : lvl k = 4 ^ k * R := by
    rw [hR, hn]
    unfold lvl
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have two : (0:ℝ) < 2 ^ k := by positivity
  have hcn := hc n
  by_cases hcase : 2 ^ k * R ≤ c n
  · have sub : G1 ⊆ {ω : Sym2 (Fin n) → ℝ |
        α / 4 ≤ |esd ω (c n) (f m) - ∫ x, f m x ∂μ|} := by
      intro ω hω
      have h := esd_ge ω (c n) (f m) (f0 m) (fun l => |l| ≤ R) (1 / 2) α (by norm_num) npos
        (fun l hl => by
          refine le_trans ?_ (le_max_right _ _)
          have h1 : |l / c n| ≤ 1 / 2 ^ k := by
            rw [abs_div, abs_of_pos hcn, div_le_div_iff₀ hcn two, one_mul]
            exact (mul_le_mul_of_nonneg_right hl two.le).trans (by rwa [mul_comm])
          have h2 : ((m:ℝ) + 1) * (1 / 2 ^ k) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ two]; linarith
          have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m + 1 by positivity)
          linarith) (e1 ω hω)
      show α / 4 ≤ |esd ω (c n) (f m) - ∫ x, f m x ∂μ|
      exact le_trans (by linarith) (le_abs_self _)
    exact absurd ((p1.trans (measureReal_mono sub)).trans_lt hPf) (lt_irrefl _)
  · have sub : G2 ⊆ {ω : Sym2 (Fin n) → ℝ |
        α / 4 ≤ |esd ω (c n) (g T) - ∫ x, g T x ∂μ|} := by
      intro ω hω
      have h := esd_ge ω (c n) (g T) (g0 T) (fun l => lvl k - R ≤ |l|) 1 α zero_le_one npos
        (fun l hl => by
          refine le_min le_rfl (le_trans ?_ (le_max_right _ _))
          have h1 : (T:ℝ) + 1 ≤ |l / c n| := by
            rw [abs_div, abs_of_pos hcn, le_div_iff₀ hcn]
            have a1 : ((T:ℝ) + 1) * c n ≤ (2 ^ k - 1) * (2 ^ k * R) :=
              mul_le_mul (by linarith) (not_le.1 hcase).le hcn.le (by linarith)
            have a2 : (2 ^ k - 1) * (2 ^ k * R) ≤ lvl k - R := by
              have e4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
              have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
              rw [lvlR, e4]
              nlinarith [mul_le_mul_of_nonneg_right this R0.le]
            linarith
          linarith) (e2 ω hω)
      show α / 4 ≤ |esd ω (c n) (g T) - ∫ x, g T x ∂μ|
      exact le_trans (by linarith) (le_abs_self _)
    exact absurd ((p2.trans (measureReal_mono sub)).trans_lt hPg) (lt_irrefl _)

/-- Wigner's semicircle on `[-2, 2]` (every other radius is absorbed by the scaling `c`). -/
noncomputable def semicircle : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (√(4 - x ^ 2) / (2 * π))

instance : IsProbabilityMeasure semicircle := by
  refine ⟨?_⟩
  set d : ℝ → ℝ := fun x => √(4 - x ^ 2) / (2 * π) with hd
  have dc : Continuous d := by simp only [hd]; fun_prop
  have zero : ∀ x ∉ Set.Ioc (-2:ℝ) 2, d x = 0 := by
    intro x hx
    have : 4 - x ^ 2 ≤ 0 := by
      rcases not_and_or.1 hx with h | h
      · nlinarith [not_lt.1 h]
      · nlinarith [not_le.1 h]
    simp [hd, Real.sqrt_eq_zero'.2 this]
  have integ : Integrable d := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc (-2:ℝ) 2) ?_).1
      (dc.integrableOn_Ioc)
    intro x hx
    by_contra h
    exact hx (zero x h)
  have val : ∫ x, d x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero,
      ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
    have h := intervalIntegral.mul_integral_comp_mul_left (a := -1) (b := 1) (f := d) 2
    rw [show (2:ℝ) * -1 = -2 by norm_num, mul_one] at h
    rw [← h]
    have e : ∀ x : ℝ, d (2 * x) = √(1 - x ^ 2) / π := by
      intro x
      simp only [hd]
      rw [show 4 - (2 * x) ^ 2 = 2 ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
      have := pi_pos.ne'
      field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_div, integral_sqrt_one_sub_sq]
    have := pi_pos.ne'
    field_simp
  unfold semicircle
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integ
      (Eventually.of_forall fun x => div_nonneg (Real.sqrt_nonneg _) (by positivity)),
    val, ENNReal.ofReal_one]

/-- A real symmetric Wigner matrix with i.i.d. entries from the symmetric law `law` (infinite variance)
has no semicircle limit under any scaling. -/
theorem no_semicircle (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) :
    ¬ ConvInProb semicircle c := by
  refine heavy_tail_no_limit semicircle ?_ c hc
  exact withDensity_absolutelyContinuous _ _ (measure_singleton _)

end Main

end AppliedTheorems.HeavyTailWigner
