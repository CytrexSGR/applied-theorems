import Mathlib

/-!
Delay embedding in the style of Takens and of Sauer, Yorke and Casdagli: for almost every polynomial
perturbation of a `C¹` observable, the delay map of a `C¹` map is injective on a compact invariant set
`K`. Hypotheses: injective on `K`, no point of period below `2m`, Hausdorff dimension of `K × K` below
`m`. In particular no fixed points, which is more restrictive than the classical theorem.
Only injectivity and a topological embedding are proved, no immersion on manifolds.
-/

namespace AppliedTheorems.DelayEmbedding

section Takens
open Finset Filter Topology MeasureTheory
variable {d m : ℕ}

/-- Delay coordinates `p ↦ (x p, x (φ p), ..., x (φ^(m-1) p))`; `φ` is the time `-τ` map. -/
def delayMap (φ : (Fin d → ℝ) → (Fin d → ℝ)) (x : (Fin d → ℝ) → ℝ) (m : ℕ) (p : Fin d → ℝ) :
    Fin m → ℝ := fun i => x (φ^[i] p)

/-- Index set of the polynomial perturbations: exponents below `2m` in each variable. -/
abbrev Expo (d m : ℕ) := Fin d → Fin (2 * m)

def poly (α : Expo d m → ℝ) (y : Fin d → ℝ) : ℝ := ∑ e, α e * ∏ c, y c ^ (e c : ℕ)

/-- Polynomially perturbed observable. -/
def pert (x : (Fin d → ℝ) → ℝ) (α : Expo d m → ℝ) : (Fin d → ℝ) → ℝ := fun y => x y + poly α y

def monoSpan (d n : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun (e : Fin d → Fin n) (y : Fin d → ℝ) => ∏ c, y c ^ (e c : ℕ))

lemma monoSpan_mono {n n' : ℕ} (h : n ≤ n') : monoSpan d n ≤ monoSpan d n' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨e, rfl⟩
  exact ⟨fun c => Fin.castLE h (e c), by simp⟩

lemma monoSpan_mul {n : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : g ∈ monoSpan d n) (c₀ : Fin d) (a : ℝ) :
    (fun y => g y * (y c₀ - a)) ∈ monoSpan d (n + 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    have h1 : (fun y : Fin d → ℝ => (∏ c, y c ^ (e c : ℕ)) * y c₀) ∈ monoSpan d (n + 1) := by
      refine Submodule.subset_span ⟨fun c => ⟨(e c : ℕ) + (if c = c₀ then 1 else 0),
        by have := (e c).2; split_ifs <;> omega⟩, ?_⟩
      funext y
      simp only [pow_add, prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single c₀]
      · simp
      · intro c hc; simp [hc]
    have h2 : (fun y : Fin d → ℝ => ∏ c, y c ^ (e c : ℕ)) ∈ monoSpan d (n + 1) :=
      monoSpan_mono (Nat.le_succ n) (Submodule.subset_span ⟨e, rfl⟩)
    have := Submodule.sub_mem _ h1 (Submodule.smul_mem _ a h2)
    convert this using 1
    funext y; simp; ring
  | zero =>
    simp only [Pi.zero_apply, zero_mul]
    exact Submodule.zero_mem _
  | add g g' _ _ ih ih' =>
    convert Submodule.add_mem _ ih ih' using 1
    funext y; simp; ring
  | smul b g _ ih =>
    convert Submodule.smul_mem _ b ih using 1
    funext y; simp; ring

lemma monoSpan_prod (t : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → Fin d) :
    (fun y => ∏ z ∈ t, (y (c z) - z (c z))) ∈ monoSpan d (t.card + 1) := by
  classical
  induction t using Finset.induction with
  | empty =>
    refine Submodule.subset_span ⟨fun _ => 0, ?_⟩
    funext y; simp
  | insert z t hz ih =>
    rw [card_insert_of_notMem hz]
    convert monoSpan_mul ih (c z) (z (c z)) using 1
    funext y; rw [prod_insert hz]; ring

/-- Polynomials of bounded degree interpolate any values at at most `2m` points. -/
lemma interpolate (s : Finset (Fin d → ℝ)) (hs : s.card ≤ 2 * m) (f : (Fin d → ℝ) → ℝ) :
    ∃ α : Expo d m → ℝ, ∀ y ∈ s, poly α y = f y := by
  classical
  have key : ∀ z ∈ s, ∃ L ∈ monoSpan d (2 * m), L z = 1 ∧ ∀ y ∈ s, y ≠ z → L y = 0 := by
    intro z hz
    have hc : ∀ z' : Fin d → ℝ, ∃ c : Fin d → Fin d, z' ≠ z → ∀ c0, z (c c0) ≠ z' (c c0) := by
      intro z'
      by_cases h : z' = z
      · exact ⟨id, fun h' => absurd h h'⟩
      · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
        exact ⟨fun _ => c, fun _ _ => Ne.symm hc⟩
    have hd : ∀ z' : Fin d → ℝ, z' ≠ z → ∃ c : Fin d, z c ≠ z' c := fun z' h => by
      obtain ⟨c, hc⟩ := Function.ne_iff.1 h; exact ⟨c, Ne.symm hc⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      refine ⟨fun _ => 1, ?_, rfl, fun y _ h => absurd (Subsingleton.elim y z) h⟩
      have h2m : 0 < 2 * m := lt_of_lt_of_le (card_pos.2 ⟨z, hz⟩) hs
      exact Submodule.subset_span ⟨fun c => ⟨0, h2m⟩, by funext y; simp⟩
    let c : (Fin d → ℝ) → Fin d := fun z' =>
      if h : z' ≠ z then (hd z' h).choose else ⟨0, hd0⟩
    have hcz : ∀ z' ≠ z, z (c z') ≠ z' (c z') := fun z' h => by
      simp only [c, dif_pos h]; exact (hd z' h).choose_spec
    set P : (Fin d → ℝ) → ℝ := fun y => ∏ z' ∈ s.erase z, (y (c z') - z' (c z')) with hP
    have hPz : P z ≠ 0 := prod_ne_zero_iff.2 fun z' hz' =>
      sub_ne_zero.2 (hcz z' (ne_of_mem_erase hz'))
    refine ⟨(P z)⁻¹ • P, Submodule.smul_mem _ _ (monoSpan_mono ?_ (monoSpan_prod _ c)), ?_, ?_⟩
    · have := card_erase_add_one hz; omega
    · simp [hPz]
    · intro y hy h
      have : P y = 0 := prod_eq_zero (mem_erase.2 ⟨h, hy⟩) (sub_self _)
      simp [this]
  choose! L hL h1 h0 using key
  have hmem : (∑ z ∈ s, f z • L z) ∈ monoSpan d (2 * m) :=
    Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hL z hz)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨α, fun y hy => ?_⟩
  have := congrFun hα y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  unfold poly
  rw [this, sum_eq_single y]
  · rw [h1 y hy, mul_one]
  · intro z hz hzy; rw [h0 z hz y hy hzy.symm, mul_zero]
  · exact fun h => absurd hy h

variable {K : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → (Fin d → ℝ)}

lemma iter_cancel (hmaps : Set.MapsTo φ K K) (hinj : Set.InjOn φ K) {p q : Fin d → ℝ}
    (hp : p ∈ K) (hq : q ∈ K) (n : ℕ) (h : φ^[n] p = φ^[n] q) : p = q :=
  (hinj.iterate hmaps n) hp hq h

/-- Points of a segment of an orbit without short periods are pairwise distinct. -/
lemma orbit_inj (hmaps : Set.MapsTo φ K K) (hinj : Set.InjOn φ K)
    (hper : ∀ p ∈ K, ∀ k, 0 < k → k < 2 * m → φ^[k] p ≠ p) {p : Fin d → ℝ} (hp : p ∈ K)
    {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) (h : φ^[i] p = φ^[j] p) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (le_of_not_ge hij)).symm
  by_contra hne
  have e : φ^[i] p = φ^[i] (φ^[j - i] p) := by
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact h
  exact hper p hp (j - i) (by omega) (by omega)
    (iter_cancel hmaps hinj hp (hmaps.iterate _ hp) i e).symm

/-- Full rank: perturbations can prescribe all differences of delay coordinates. -/
lemma full_rank (hmaps : Set.MapsTo φ K K) (hinj : Set.InjOn φ K)
    (hper : ∀ p ∈ K, ∀ k, 0 < k → k < 2 * m → φ^[k] p ≠ p) {p q : Fin d → ℝ} (hp : p ∈ K)
    (hq : q ∈ K) (hpq : p ≠ q) (w : ℕ → ℝ) :
    ∃ α : Expo d m → ℝ, ∀ i < m, poly α (φ^[i] p) - poly α (φ^[i] q) = w i := by
  classical
  -- it suffices to find values on the finitely many delay points
  suffices h : ∃ f : (Fin d → ℝ) → ℝ, ∀ i < m, f (φ^[i] p) - f (φ^[i] q) = w i by
    obtain ⟨f, hf⟩ := h
    set s := (range m).image (fun i => φ^[i] p) ∪ (range m).image (fun i => φ^[i] q) with hs
    have hcard : s.card ≤ 2 * m := by
      refine (card_union_le _ _).trans ?_
      have h1 := card_image_le (s := range m) (f := fun i => φ^[i] p)
      have h2 := card_image_le (s := range m) (f := fun i => φ^[i] q)
      rw [card_range] at h1 h2; omega
    obtain ⟨α, hα⟩ := interpolate s hcard f
    refine ⟨α, fun i hi => ?_⟩
    rw [hα _ (mem_union_left _ (mem_image_of_mem _ (mem_range.2 hi))),
      hα _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 hi)))]
    exact hf i hi
  -- overlapping orbit segments
  have overlap : ∀ p ∈ K, ∀ k, 0 < k → k < m → ∀ w : ℕ → ℝ,
      ∃ f : (Fin d → ℝ) → ℝ, ∀ i < m, f (φ^[i] p) - f (φ^[i] (φ^[k] p)) = w i := by
    intro p hp k hk hkm w
    set g : ℕ → ℝ := fun n => ∑ j ∈ range m, if n + j * k < m then w (n + j * k) else 0 with hg
    have hgd : ∀ n < m, g n - g (n + k) = w n := by
      intro n hn
      have := sum_range_sub' (fun j => if n + j * k < m then w (n + j * k) else 0) m
      simp only [zero_mul, add_zero, if_pos hn] at this
      have hlast : ¬ n + m * k < m := by
        have : m ≤ m * k := Nat.le_mul_of_pos_right m hk
        omega
      rw [if_neg hlast, sub_zero, sum_sub_distrib] at this
      rw [← this]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show n + k + j * k = n + (j + 1) * k by ring]
    set f : (Fin d → ℝ) → ℝ := fun y => ∑ n ∈ range (m + k), if y = φ^[n] p then g n else 0
      with hf
    have hfz : ∀ n < m + k, f (φ^[n] p) = g n := by
      intro n hn
      simp only [hf]
      rw [sum_eq_single n]
      · rw [if_pos rfl]
      · intro n' hn' hne
        rw [if_neg]
        intro h
        exact hne (orbit_inj hmaps hinj hper hp (by rw [mem_range] at hn'; omega) (by omega) h.symm)
      · exact fun h => absurd (mem_range.2 hn) h
    refine ⟨f, fun i hi => ?_⟩
    rw [← Function.iterate_add_apply, hfz i (by omega), hfz (i + k) (by omega)]
    exact hgd i hi
  by_cases hcase : ∃ i < m, ∃ j < m, φ^[i] p = φ^[j] q
  · obtain ⟨i, hi, j, hj, h⟩ := hcase
    have hij : i ≠ j := by
      rintro rfl; exact hpq (iter_cancel hmaps hinj hp hq i h)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have e : p = φ^[j - i] q := by
        refine iter_cancel hmaps hinj hp (hmaps.iterate _ hq) i ?_
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact h
      obtain ⟨f, hf⟩ := overlap q hq (j - i) (by omega) (by omega) (fun n => -w n)
      refine ⟨f, fun n hn => ?_⟩
      have := hf n hn
      rw [← e] at this; linarith
    · have e : q = φ^[i - j] p := by
        refine iter_cancel hmaps hinj hq (hmaps.iterate _ hp) j ?_
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact h.symm
      obtain ⟨f, hf⟩ := overlap p hp (i - j) (by omega) (by omega) w
      exact ⟨f, fun n hn => by rw [e]; exact hf n hn⟩
  · push Not at hcase
    set f : (Fin d → ℝ) → ℝ := fun y => ∑ n ∈ range m, if y = φ^[n] p then w n else 0 with hf
    refine ⟨f, fun i hi => ?_⟩
    have h1 : f (φ^[i] p) = w i := by
      simp only [hf]
      rw [sum_eq_single i]
      · rw [if_pos rfl]
      · intro n' hn' hne
        rw [if_neg]
        intro h
        exact hne (orbit_inj hmaps hinj hper hp (by rw [mem_range] at hn'; omega) (by omega) h.symm)
      · exact fun h => absurd (mem_range.2 hi) h
    have h2 : f (φ^[i] q) = 0 :=
      sum_eq_zero fun n hn => if_neg fun h => hcase n (mem_range.1 hn) i hi h.symm
    rw [h1, h2, sub_zero]

/-- Fubini: a set which is null along every translate of a fixed family of directions is null. -/
lemma null_of_slices {ι κ : Type*} [Fintype ι] [Fintype κ] (V : (κ → ℝ) → (ι → ℝ))
    (hV : Continuous V) (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (h : ∀ α, volume {β | α + V β ∈ S} = 0) : volume S = 0 := by
  set T : Set ((ι → ℝ) × (κ → ℝ)) := {z | z.1 + V z.2 ∈ S} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst.add (hV.measurable.comp measurable_snd)) hS
  have h1 : (volume.prod volume) T = 0 := by
    rw [Measure.prod_apply hTm]
    exact (lintegral_congr fun α => h α).trans lintegral_zero
  rw [Measure.prod_apply_symm hTm] at h1
  have h2 : ∀ β, volume ((fun α => (α, β)) ⁻¹' T) = volume S := fun β =>
    measure_preimage_add_right volume (V β) S
  simp only [h2, lintegral_const, mul_eq_zero] at h1
  exact h1.resolve_right (Measure.measure_univ_ne_zero.2 (NeZero.ne _))

lemma volume_zero_of_dimH_lt {k : ℕ} (s : Set (Fin k → ℝ)) (h : dimH s < k) : volume s = 0 := by
  have h' : dimH s < ((k : NNReal) : ENNReal) := by simpa using h
  have := hausdorffMeasure_of_dimH_lt h'
  have e : (Measure.hausdorffMeasure ((k : NNReal) : ℝ) : Measure (Fin k → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin k)
    simpa using this
  rwa [e] at this

/-- Main theorem: injectivity of the delay map for almost every coefficient vector. -/

theorem delay_embedding (hK : IsCompact K) (hφ : ContDiff ℝ 1 φ) (hmaps : Set.MapsTo φ K K)
    (hinj : Set.InjOn φ K) (hper : ∀ p ∈ K, ∀ k, 0 < k → k < 2 * m → φ^[k] p ≠ p)
    (hdim : dimH (K ×ˢ K) < m) (x : (Fin d → ℝ) → ℝ) (hx : ContDiff ℝ 1 x) :
    ∀ᵐ α : Expo d m → ℝ, Set.InjOn (delayMap φ (pert x α) m) K := by
  classical
  have hpoly : ∀ α : Expo d m → ℝ, ContDiff ℝ 1 (poly α) := by
    intro α; unfold poly; fun_prop
  have hit : ∀ n, ContDiff ℝ 1 (φ^[n]) := by
    intro n
    induction n with
    | zero => exact contDiff_id
    | succ n ih => exact ih.comp hφ
  set c : (Expo d m → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) → (Fin m → ℝ) := fun α z i =>
    pert x α (φ^[i] z.1) - pert x α (φ^[i] z.2) with hc
  set s : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {z | z ∈ K ×ˢ K ∧ z.1 ≠ z.2} with hs
  have hlocal : ∀ z₀ ∈ s, ∃ W ∈ 𝓝 z₀,
      volume {α | ∃ z ∈ W ∩ K ×ˢ K, c α z = 0} = 0 := by
    rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hpq⟩
    have hv : ∀ j : Fin m, ∃ v : Expo d m → ℝ, ∀ i < m,
        poly v (φ^[i] p) - poly v (φ^[i] q) = if i = (j : ℕ) then 1 else 0 := fun j =>
      full_rank hmaps hinj hper hp hq hpq _
    choose v hv using hv
    set B : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun z =>
      Matrix.of fun i j => poly (v j) (φ^[i] z.1) - poly (v j) (φ^[i] z.2) with hB
    have hB0 : B (p, q) = 1 := by
      ext i j
      simp only [hB, Matrix.of_apply, hv j i i.2, Matrix.one_apply, Fin.val_inj]
    have hBd : ∀ i j, ContDiff ℝ 1 (fun z => B z i j) := by
      intro i j
      simp only [hB, Matrix.of_apply]
      exact ((hpoly _).comp ((hit _).comp contDiff_fst)).sub
        ((hpoly _).comp ((hit _).comp contDiff_snd))
    have hdet : ContDiff ℝ 1 (fun z => (B z).det) := by
      simp only [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hBd _ _)
    have hadj : ∀ i j, ContDiff ℝ 1 (fun z => (B z).adjugate i j) := by
      intro i j
      simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => ?_)
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact contDiff_const
      · exact hBd _ _
    have hU : {z | (B z).det ≠ 0} ∈ 𝓝 (p, q) := by
      refine (isOpen_ne.preimage hdet.continuous).mem_nhds ?_
      show (B (p, q)).det ≠ 0
      rw [hB0, Matrix.det_one]; exact one_ne_zero
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    refine ⟨Metric.closedBall (p, q) r, Metric.closedBall_mem_nhds _ hr, ?_⟩
    set C := Metric.closedBall (p, q) r ∩ K ×ˢ K with hC
    have hCc : IsCompact C := (hK.prod hK).inter_left Metric.isClosed_closedBall
    have hccont : Continuous fun w : (Expo d m → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        c w.1 w.2 := by
      have hxc := hx.continuous
      have hitc : ∀ n, Continuous (φ^[n]) := fun n => (hit n).continuous
      simp only [hc, pert, poly]
      fun_prop
    have hclosed : IsClosed {α | ∃ z ∈ C, c α z = 0} := by
      have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
      have h1 : IsClosed {w : (Expo d m → ℝ) × C | c w.1 w.2.1 = 0} :=
        isClosed_eq (hccont.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))) continuous_const
      have h2 := isClosedMap_fst_of_compactSpace _ h1
      convert h2 using 1
      ext α
      simp
    set V : (Fin m → ℝ) → (Expo d m → ℝ) := fun β => ∑ j, β j • v j with hV
    refine null_of_slices V (by simp only [hV]; fun_prop) _ hclosed.measurableSet fun α => ?_
    have hshift : ∀ β z, c (α + V β) z = c α z + (B z).mulVec β := by
      intro β z
      have hpv : ∀ y, poly (α + V β) y = poly α y + ∑ j, β j * poly (v j) y := by
        intro y
        simp only [poly, hV, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, sum_add_distrib, sum_mul, mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      funext i
      simp only [hc, pert, hpv, Pi.add_apply, Matrix.mulVec, dotProduct, hB, Matrix.of_apply,
        sub_mul, sum_sub_distrib]
      have e : ∀ y, ∑ j, β j * poly (v j) y = ∑ j, poly (v j) y * β j := fun y =>
        sum_congr rfl fun _ _ => mul_comm _ _
      rw [e, e]; ring
    set G : (Fin d → ℝ) × (Fin d → ℝ) → (Fin m → ℝ) := fun z =>
      -((B z).det⁻¹ • (B z).adjugate.mulVec (c α z)) with hG
    have hsub : {β | α + V β ∈ {α | ∃ z ∈ C, c α z = 0}} ⊆ G '' C := by
      rintro β ⟨z, hz, h0⟩
      refine ⟨z, hz, ?_⟩
      have hdz : (B z).det ≠ 0 := hrU hz.1
      rw [hshift] at h0
      have h1 : c α z = -((B z).mulVec β) := eq_neg_of_add_eq_zero_left h0
      simp only [hG, h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hdz, one_smul]
    refine measure_mono_null hsub (volume_zero_of_dimH_lt _ ?_)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (dimH_mono (Set.inter_subset_right
      (s := Metric.closedBall (p, q) r))) hdim)
    refine dimH_image_le_of_locally_lipschitzOn fun z hz => ?_
    have hdz : (B z).det ≠ 0 := hrU hz.1
    have hGd : ContDiffAt ℝ 1 G z := by
      have hca : ∀ i, ContDiff ℝ 1 (fun z => c α z i) := by
        intro i
        have hpa : ContDiff ℝ 1 (pert x α) := hx.add (hpoly α)
        exact (hpa.comp ((hit _).comp contDiff_fst)).sub (hpa.comp ((hit _).comp contDiff_snd))
      refine contDiffAt_pi.2 fun i => ?_
      simp only [hG, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact ((hdet.contDiffAt.inv hdz).mul
        (ContDiff.sum fun j _ => (hadj i j).mul (hca j)).contDiffAt).neg
    obtain ⟨L, t, ht, hL⟩ := hGd.exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  choose! W hW hnull using hlocal
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := s) (f := W) fun z hz => mem_nhdsWithin_of_mem_nhds (hW z hz)
  have hbad : volume (⋃ z₀ ∈ t, {α | ∃ z ∈ W z₀ ∩ K ×ˢ K, c α z = 0}) = 0 :=
    (measure_biUnion_null_iff htc).2 fun z hz => hnull z (hts hz)
  rw [ae_iff]
  refine measure_mono_null (fun α hα => ?_) hbad
  simp only [Set.InjOn, Set.mem_setOf_eq, not_forall] at hα
  obtain ⟨p, hp, q, hq, he, hne⟩ := hα
  have hz : (p, q) ∈ s := ⟨⟨hp, hq⟩, hne⟩
  obtain ⟨z₀, hz₀, hzW⟩ := Set.mem_iUnion₂.1 (hcov hz)
  refine Set.mem_iUnion₂.2 ⟨z₀, hz₀, (p, q), ⟨hzW, hp, hq⟩, ?_⟩
  funext i
  exact sub_eq_zero.2 (congrFun he i)

/-- Reconstruction: for almost every perturbation the delay map is a homeomorphism of the
attractor onto its image. -/
theorem delay_reconstruction (hK : IsCompact K) (hφ : ContDiff ℝ 1 φ)
    (hmaps : Set.MapsTo φ K K) (hinj : Set.InjOn φ K)
    (hper : ∀ p ∈ K, ∀ k, 0 < k → k < 2 * m → φ^[k] p ≠ p)
    (hdim : dimH (K ×ˢ K) < m) (x : (Fin d → ℝ) → ℝ) (hx : ContDiff ℝ 1 x) :
    ∀ᵐ α : Expo d m → ℝ, IsEmbedding (K.domRestrict (delayMap φ (pert x α) m)) := by
  filter_upwards [delay_embedding hK hφ hmaps hinj hper hdim x hx] with α hα
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont : Continuous (delayMap φ (pert x α) m) := by
    have : Continuous (pert x α) := by
      have := hx.continuous; unfold pert poly; fun_prop
    exact continuous_pi fun i => this.comp (hφ.continuous.iterate _)
  exact ((hcont.comp continuous_subtype_val).isClosedEmbedding
    (Set.injOn_iff_injective.1 hα)).isEmbedding

/-! ### Examples on the circle -/

def circleSet : Set (Fin 2 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1}

noncomputable def circ (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

noncomputable def rot (a : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos a * p 0 - Real.sin a * p 1, Real.sin a * p 0 + Real.cos a * p 1]

lemma circ_mem (θ : ℝ) : circ θ ∈ circleSet := by simp [circleSet, circ]

lemma circle_compact : IsCompact circleSet := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> constructor <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

lemma circle_eq_range : circleSet ⊆ Set.range circ := by
  intro p hp
  have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hp', Real.sqrt_one]
  refine ⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
  rw [hn, one_mul] at h1 h2
  funext i; fin_cases i <;> simp [circ, h1, h2]

lemma circle_dim : dimH (circleSet ×ˢ circleSet) < (3 : ℕ) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ × ℝ => (circ t.1, circ t.2)) := by
    have : ContDiff ℝ 1 circ := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i <;> simp [circ] <;> fun_prop
    exact (this.comp contDiff_fst).prodMk (this.comp contDiff_snd)
  have hsub : circleSet ×ˢ circleSet ⊆ Set.range (fun t : ℝ × ℝ => (circ t.1, circ t.2)) := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    obtain ⟨a, rfl⟩ := circle_eq_range hp
    obtain ⟨b, rfl⟩ := circle_eq_range hq
    exact ⟨(a, b), rfl⟩
  have := (dimH_mono hsub).trans (hf.differentiable one_ne_zero).dimH_range_le
  refine lt_of_le_of_lt this ?_
  rw [Module.finrank_prod]
  norm_num

/-- Counterexample without the period condition: rotation by half a turn (delay = half the
period). Compact invariant set, smooth invertible dynamics, small dimension, but NO continuous
observable reconstructs the circle, for any number `m` of delays. -/
theorem no_embedding_at_half_period (x : (Fin 2 → ℝ) → ℝ) (hx : Continuous x)
    (m : ℕ) : ¬ Set.InjOn (delayMap (fun p => -p) x m) circleSet := by
  intro h
  set g : ℝ → ℝ := fun θ => x (circ θ) - x (-circ θ) with hg
  have hcirc : Continuous circ := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [circ] <;> fun_prop
  have hgc : Continuous g := (hx.comp hcirc).sub (hx.comp hcirc.neg)
  have hpi : circ Real.pi = -circ 0 := by
    funext i; fin_cases i <;> simp [circ]
  have hgpi : g Real.pi = -g 0 := by simp [hg, hpi]
  have : ∃ θ, g θ = 0 := by
    have h0 : (0:ℝ) ∈ Set.uIcc (g 0) (g Real.pi) := by
      rw [hgpi, Set.mem_uIcc]
      rcases le_total (g 0) 0 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩
    obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hgc.continuousOn h0
    exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := this
  have hxe : x (-circ θ) = x (circ θ) := (sub_eq_zero.1 hθ).symm
  have hmem : -circ θ ∈ circleSet := by
    have := circ_mem θ
    simpa [circleSet] using this
  have hit : ∀ (n : ℕ) (p : Fin 2 → ℝ), (fun p => -p)^[n] p = p ∨ (fun p => -p)^[n] p = -p := by
    intro n p
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h] <;> simp
  have hd : delayMap (fun p => -p) x m (circ θ) = delayMap (fun p => -p) x m (-circ θ) := by
    funext i
    have e : (fun p : Fin 2 → ℝ => -p)^[i] (-circ θ) = -((fun p => -p)^[i] (circ θ)) :=
      (Function.Commute.iterate_self (fun p : Fin 2 → ℝ => -p) i).eq (circ θ)
    unfold delayMap
    rw [e]
    rcases hit i (circ θ) with h | h <;> rw [h]
    · exact hxe.symm
    · rw [neg_neg]; exact hxe
  have := h (circ_mem θ) hmem hd
  have h0 := congrFun this 0
  have h1 := congrFun this 1
  simp [circ] at h0 h1
  have := Real.cos_sq_add_sin_sq θ
  have c0 : Real.cos θ = 0 := by linarith
  have s0 : Real.sin θ = 0 := by linarith
  rw [c0, s0] at this; simp at this

lemma half_turn_other_hypotheses :
    IsCompact circleSet ∧ ContDiff ℝ 1 (fun p : Fin 2 → ℝ => -p) ∧
      Set.MapsTo (fun p : Fin 2 → ℝ => -p) circleSet circleSet ∧
      Set.InjOn (fun p : Fin 2 → ℝ => -p) circleSet ∧ dimH (circleSet ×ˢ circleSet) < (3 : ℕ) :=
  ⟨circle_compact, contDiff_neg, fun p hp => by simpa [circleSet] using hp,
    neg_injective.injOn, circle_dim⟩

/-- The hypotheses of the theorem are satisfiable: rotation by one radian on the circle, with
`m = 3 = 2 * 1 + 1` delays. -/
theorem rotation_example (x : (Fin 2 → ℝ) → ℝ) (hx : ContDiff ℝ 1 x) :
    ∀ᵐ α : Expo 2 3 → ℝ, Set.InjOn (delayMap (rot 1) (pert x α) 3) circleSet := by
  have hsq : ∀ a p, rot a p 0 ^ 2 + rot a p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    intro a p
    simp [rot]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq a
  have hcomp : ∀ a b p, rot a (rot b p) = rot (a + b) p := by
    intro a b p
    funext i; fin_cases i <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring
  have h0 : ∀ p, rot 0 p = p := by
    intro p; funext i; fin_cases i <;> simp [rot]
  have hiter : ∀ (n : ℕ) p, (rot 1)^[n] p = rot n p := by
    intro n p
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hcomp]; push_cast; rw [add_comm]
  refine delay_embedding circle_compact ?_ ?_ ?_ ?_ circle_dim x hx
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp [rot] <;> fun_prop
  · intro p hp
    exact (hsq 1 p).trans hp
  · intro p _ q _ h
    have := congrArg (rot (-1)) h
    rwa [hcomp, hcomp, neg_add_cancel, h0, h0] at this
  · intro p hp k hk _ h
    rw [hiter] at h
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [rot] at e0 e1
    have hcos : Real.cos k = 1 := by
      linear_combination (p 0) * e0 + (p 1) * e1 - (Real.cos k - 1) * hp'
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos
    have hn0 : n ≠ 0 := by
      intro h0
      have : (k:ℝ) = 0 := by rw [← hn, h0]; simp
      exact hk.ne' (Nat.cast_eq_zero.1 this)
    have : Irrational ((n : ℝ) * (2 * Real.pi)) :=
      (irrational_pi.natCast_mul two_ne_zero).intCast_mul hn0
    rw [hn] at this
    exact Nat.not_irrational k this

/-- Genericity of the observable is also needed: a constant measurement reconstructs nothing. -/
theorem no_embedding_constant_observable (m : ℕ) :
    ¬ Set.InjOn (delayMap (rot 1) (fun _ => 0) m) circleSet := by
  intro h
  have := congrFun (h (circ_mem 0) (circ_mem Real.pi) rfl) 0
  simp [circ] at this
  norm_num at this

end Takens

end AppliedTheorems.DelayEmbedding
