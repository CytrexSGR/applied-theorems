import Mathlib

/-!
Small-perturbation targeting for the logistic map at `r = 4`: for every periodic orbit of `x ↦ 4x(1-x)` in
`[0,1]` and every `ε > 0` there is a state feedback `u` with `|u x - 4| ≤ ε` such that from almost every `x`
in `[0,1]` the controlled orbit eventually follows that periodic orbit exactly. The proof waits until the
chaotic orbit enters a small window and then corrects in one step. This follows the idea of Ott, Grebogi
and Yorke (small parameter changes, wait for a close approach) but not their linearised feedback; exact
state, no noise, and no stability under perturbations is proved.
-/

namespace AppliedTheorems.LogisticControl

open scoped BigOperators

section OGY

open MeasureTheory Set

/-- The logistic map at `r = 4`. -/
def f4 (x : ℝ) : ℝ := 4 * x * (1 - x)

/-- The logistic map with state feedback `u` on the parameter. -/
def ctrl (u : ℝ → ℝ) (x : ℝ) : ℝ := u x * x * (1 - x)

noncomputable def hsin (θ : ℝ) : ℝ := Real.sin (Real.pi * θ) ^ 2

lemma f4_hsin (θ : ℝ) : f4 (hsin θ) = hsin (2 * θ) := by
  unfold f4 hsin
  have e : Real.pi * (2 * θ) = 2 * (Real.pi * θ) := by ring
  rw [e, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * θ)
  have c : Real.cos (Real.pi * θ) ^ 2 = 1 - Real.sin (Real.pi * θ) ^ 2 := by linarith
  rw [mul_pow, mul_pow, c]; ring

lemma f4_iter_hsin (n : ℕ) (θ : ℝ) : f4^[n] (hsin θ) = hsin (2 ^ n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, f4_hsin, pow_succ]
    congr 1; ring

lemma hsin_periodic : Function.Periodic hsin 1 := by
  intro θ
  unfold hsin
  rw [mul_add, mul_one, Real.sin_add_pi, neg_sq]

lemma hsin_cont : Continuous hsin := by unfold hsin; fun_prop

lemma hsin_surj (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ∃ θ ∈ Icc (0:ℝ) (1/2), hsin θ = x := by
  have h1 : Real.sqrt x ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hx.2
  have h0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have a0 : 0 ≤ Real.arcsin (Real.sqrt x) := Real.arcsin_nonneg.2 h0
  have a1 : Real.arcsin (Real.sqrt x) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  refine ⟨Real.arcsin (Real.sqrt x) / Real.pi, ⟨div_nonneg a0 Real.pi_pos.le, ?_⟩, ?_⟩
  · rw [div_le_iff₀ Real.pi_pos]; linarith
  · unfold hsin
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (by linarith) h1, Real.sq_sqrt hx.1]

/-- Almost every orbit of the uncontrolled map visits every open set that meets `[0,1]`. -/
lemma ae_visits (V : Set ℝ) (hV : IsOpen V) (hne : ∃ y ∈ Icc (0:ℝ) 1, y ∈ V) :
    volume {x | x ∈ Icc (0:ℝ) 1 ∧ ∀ n, f4^[n] x ∉ V} = 0 := by
  set H : AddCircle (1:ℝ) → ℝ := hsin_periodic.lift with hH
  have Hc : Continuous H := hsin_cont.quotient_liftOn' _
  have Hmk : ∀ θ : ℝ, H (θ : AddCircle (1:ℝ)) = hsin θ := fun θ => rfl
  set T : AddCircle (1:ℝ) → AddCircle (1:ℝ) := fun z => (2:ℕ) • z with hT
  set A : Set (AddCircle (1:ℝ)) := {z | ∀ n, H (T^[n] z) ∉ V} with hA
  have Tc : Continuous T := continuous_nsmul 2
  have Am : MeasurableSet A := by
    have : A = ⋂ n, (fun z => H (T^[n] z)) ⁻¹' Vᶜ := by
      ext z; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun n =>
      (Hc.comp (Tc.iterate n)).measurable hV.measurableSet.compl
  have inv : A ≤ T ⁻¹' A := by
    intro z hz n
    have := hz (n+1)
    rwa [Function.iterate_succ_apply] at this
  have erg : Ergodic T volume := AddCircle.ergodic_nsmul (by norm_num)
  have Wne : (H ⁻¹' V).Nonempty := by
    obtain ⟨y, hy, hyV⟩ := hne
    obtain ⟨θ, -, hθ⟩ := hsin_surj y hy
    exact ⟨(θ : AddCircle (1:ℝ)), by rw [mem_preimage, Hmk, hθ]; exact hyV⟩
  have Wpos : 0 < volume (H ⁻¹' V) := (hV.preimage Hc).measure_pos volume Wne
  have A0 : volume A = 0 := by
    rcases (erg.ae_empty_or_univ_of_ae_le_preimage Am.nullMeasurableSet
      (Filter.Eventually.of_forall inv)) with h | h
    · simpa using measure_congr h
    · exfalso
      have c : volume Aᶜ = 0 := by
        have := ae_eq_univ.1 h
        exact this
      have : H ⁻¹' V ⊆ Aᶜ := fun z hz hzA => hzA 0 hz
      exact Wpos.ne' (measure_mono_null this c)
  have S0 : volume (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' A ∩ Ioc 0 (0+1)) = 0 := by
    have mp := AddCircle.measurePreserving_mk (1:ℝ) 0
    have := mp.measure_preimage Am.nullMeasurableSet
    rw [A0, Measure.restrict_apply (mp.measurable Am)] at this
    exact this
  set S : Set ℝ := ((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' A ∩ Ioc 0 (0+1) with hS
  have img : volume (hsin '' S) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ S0
    have : Differentiable ℝ hsin := by unfold hsin; fun_prop
    exact this.differentiableOn
  have sub : {x | x ∈ Icc (0:ℝ) 1 ∧ ∀ n, f4^[n] x ∉ V} ⊆ hsin '' S ∪ {0} := by
    rintro x ⟨hx, hn⟩
    obtain ⟨θ, hθ, rfl⟩ := hsin_surj x hx
    rcases hθ.1.lt_or_eq with h | h
    · left
      refine ⟨θ, ⟨?_, h, by linarith [hθ.2]⟩, rfl⟩
      intro n
      have e : T^[n] (θ : AddCircle (1:ℝ)) = ((2 ^ n * θ : ℝ) : AddCircle (1:ℝ)) := by
        rw [hT, smul_iterate_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
        push_cast; rfl
      rw [e, Hmk, ← f4_iter_hsin]
      exact hn n
    · right
      rw [← h]; simp [hsin]
  exact measure_mono_null sub (measure_union_null img (by simp))

/-- Stabilisation of the orbit through `p = 4q(1-q)`: arbitrarily small parameter changes. -/
theorem stabilise_orbit (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, (∀ x, |u x - 4| ≤ ε) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)),
        ∃ N k : ℕ, ∀ m, (ctrl u)^[N + m] x = f4^[m + k] (f4 q) := by
  classical
  set p := f4 q with hp
  set O : Set ℝ := range (fun k => f4^[k] p) with hO
  set V : Set ℝ := Ioo (0:ℝ) 1 ∩ (fun x => p / (x * (1 - x))) ⁻¹' Ioo (4 - ε) (4 + ε) with hV
  set u : ℝ → ℝ := fun x => if x ∈ O then 4 else if x ∈ V then p / (x * (1 - x)) else 4 with hu
  have den : ∀ x ∈ Ioo (0:ℝ) 1, x * (1 - x) ≠ 0 := fun x hx =>
    (mul_pos hx.1 (by linarith [hx.2])).ne'
  have Vo : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_Ioo isOpen_Ioo
    exact continuousOn_const.div (by fun_prop) den
  have qV : q ∈ V := by
    have : p / (q * (1 - q)) = 4 := by
      rw [hp, f4, div_eq_iff (den q hq)]; ring
    refine ⟨hq, ?_⟩
    simp only [mem_preimage, this]
    exact ⟨by linarith, by linarith⟩
  refine ⟨u, ?_, ?_⟩
  · intro x
    simp only [hu]
    split_ifs with h1 h2
    · simpa using hε.le
    · have := h2.2
      simp only [mem_preimage, mem_Ioo] at this
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · simpa using hε.le
  have onO : ∀ y ∈ O, ctrl u y = f4 y := by
    intro y hy
    simp only [ctrl, hu, if_pos hy, f4]
  have orbit : ∀ k m, (ctrl u)^[m] (f4^[k] p) = f4^[m + k] p := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, onO _ ⟨m + k, rfl⟩, Nat.succ_add,
        Function.iterate_succ_apply' f4 (m + k)]
  have ae : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), ∃ n, f4^[n] x ∈ V := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null ?_ (ae_visits V Vo ⟨q, ⟨hq.1.le, hq.2.le⟩, qV⟩)
    intro x hx
    simp only [mem_setOf_eq, Classical.not_imp, not_exists] at hx
    exact hx
  filter_upwards [ae] with x hx
  -- first entry into the control window
  set n := Nat.find hx with hn
  have before : ∀ m ≤ n, (ctrl u)^[m] x = f4^[m] x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have nV : f4^[m] x ∉ V := Nat.find_min hx hm'
      rw [Function.iterate_succ_apply', ih hm'.le, Function.iterate_succ_apply']
      have : u (f4^[m] x) = 4 := by
        simp only [hu, if_neg nV, ite_self]
      simp only [ctrl, this, f4]
  have inV : f4^[n] x ∈ V := Nat.find_spec hx
  have step : ∀ N k, (ctrl u)^[N] x = f4^[k] p → ∀ m, (ctrl u)^[N + m] x = f4^[m + k] p := by
    intro N k h m
    rw [Nat.add_comm N m, Function.iterate_add_apply, h, orbit]
  by_cases h : f4^[n] x ∈ O
  · obtain ⟨k, hk⟩ := h
    exact ⟨n, k, step n k (by rw [before n le_rfl]; exact hk.symm)⟩
  · refine ⟨n+1, 0, step (n+1) 0 ?_⟩
    rw [Function.iterate_succ_apply', before n le_rfl]
    have : u (f4^[n] x) = p / (f4^[n] x * (1 - f4^[n] x)) := by
      simp only [hu, if_neg h, if_pos inV]
    rw [ctrl, this, Function.iterate_zero_apply, mul_assoc,
      div_mul_cancel₀ _ (den _ inV.1)]

/-- Every periodic orbit of the logistic map at `r = 4` in `[0,1]` other than the fixed point `0`
can be stabilised by arbitrarily small parameter perturbations. -/
theorem stabilise_periodic (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hp0 : p ≠ 0)
    (k : ℕ) (hk : 0 < k) (per : f4^[k] p = p) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, (∀ x, |u x - 4| ≤ ε) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)),
        ∃ N j : ℕ, ∀ m, (ctrl u)^[N + m] x = f4^[m + j] p := by
  set q := f4^[k-1] p with hq
  have fq : f4 q = p := by
    rw [hq, ← Function.iterate_succ_apply' f4]
    have : (k-1).succ = k := by omega
    rw [this, per]
  have maps : ∀ x ∈ Icc (0:ℝ) 1, f4 x ∈ Icc (0:ℝ) 1 := by
    intro x hx
    unfold f4
    constructor
    · have := mul_nonneg hx.1 (sub_nonneg.2 hx.2); nlinarith
    · nlinarith [sq_nonneg (2*x - 1)]
  have qI : q ∈ Icc (0:ℝ) 1 := by
    have : ∀ n, f4^[n] p ∈ Icc (0:ℝ) 1 := by
      intro n
      induction n with
      | zero => exact hp
      | succ n ih => rw [Function.iterate_succ_apply']; exact maps _ ih
    exact this _
  have qO : q ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne qI.1 fun h => ?_, lt_of_le_of_ne qI.2 fun h => ?_⟩
    · exact hp0 (by rw [← fq, ← h]; simp [f4])
    · exact hp0 (by rw [← fq, h]; simp [f4])
  have := stabilise_orbit q qO ε hε
  rwa [fq] at this

/-- The fixed point `3/4` is embedded in the chaotic interval and unstable (multiplier `-2`), and
it is stabilised: a.e. initial point reaches it and stays. -/
theorem fixed_point (ε : ℝ) (hε : 0 < ε) :
    f4 (3/4) = 3/4 ∧ deriv f4 (3/4) = -2 ∧
    ∃ u : ℝ → ℝ, (∀ x, |u x - 4| ≤ ε) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), ∃ N : ℕ, ∀ n ≥ N, (ctrl u)^[n] x = 3/4 := by
  have fp : f4 (3/4) = 3/4 := by norm_num [f4]
  have it : ∀ n, f4^[n] (3/4) = 3/4 := fun n => Function.iterate_fixed fp n
  refine ⟨fp, ?_, ?_⟩
  · have h : HasDerivAt f4 (4 * 1 * (1 - 3/4) + 4 * (3/4) * (-1)) (3/4) :=
      ((hasDerivAt_id (3/4:ℝ)).const_mul 4).mul ((hasDerivAt_id (3/4:ℝ)).const_sub 1)
    rw [h.deriv]; norm_num
  · obtain ⟨u, hu, ae⟩ := stabilise_periodic (3/4) (by constructor <;> norm_num)
      (by norm_num) 1 one_pos (it 1) ε hε
    refine ⟨u, hu, ?_⟩
    filter_upwards [ae] with x hx
    obtain ⟨N, j, h⟩ := hx
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h m, it]

/-- The fixed point `0` can be reached and held as well, through `1/2 ↦ 1 ↦ 0`. -/
theorem origin_is_reached (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, (∀ x, |u x - 4| ≤ ε) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), ∃ N : ℕ, ∀ n ≥ N, (ctrl u)^[n] x = 0 := by
  obtain ⟨u, hu, ae⟩ := stabilise_orbit (1/2) (by constructor <;> norm_num) ε hε
  refine ⟨u, hu, ?_⟩
  filter_upwards [ae] with x hx
  obtain ⟨N, k, h⟩ := hx
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : f4 (1/2) = 1 := by norm_num [f4]
  have z : f4 0 = 0 := by norm_num [f4]
  have one : f4 1 = 0 := by norm_num [f4]
  rw [Nat.add_assoc, h (1+m), e, show 1 + m + k = (m + k) + 1 by omega,
    Function.iterate_succ_apply, one, Function.iterate_fixed z]

/-- It cannot be approached slowly, however: if `|u x - 4| ≤ 1` for all `x`, a controlled orbit
that stays in `(0,1)` never converges to `0`. -/
theorem origin_not_approached (u : ℝ → ℝ) (hu : ∀ x, |u x - 4| ≤ 1)
    (x : ℝ) (hx : ∀ n, (ctrl u)^[n] x ∈ Ioo (0:ℝ) 1) :
    ¬ Filter.Tendsto (fun n => (ctrl u)^[n] x) Filter.atTop (nhds 0) := by
  intro h
  have ev : ∀ᶠ n in Filter.atTop, (ctrl u)^[n] x < 1/2 :=
    h.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ev
  have grow : ∀ m, (ctrl u)^[N] x ≤ (ctrl u)^[N + m] x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      rw [← Nat.add_assoc, Function.iterate_succ_apply' (ctrl u) (N+m)]
      set y := (ctrl u)^[N+m] x with hy
      have y0 : 0 < y := (hx (N+m)).1
      have y1 : y < 1/2 := hN (N+m) (by omega)
      have r3 : 3 ≤ u y := by
        have := (abs_le.1 (hu y)).1; linarith
      have : 1 ≤ u y * (1 - y) := by nlinarith
      unfold ctrl
      nlinarith
  have : (ctrl u)^[N] x ≤ 0 := by
    refine ge_of_tendsto (h.comp (Filter.tendsto_add_atTop_nat N)) ?_
    exact Filter.Eventually.of_forall fun m => by
      simpa [Nat.add_comm] using grow m
  exact absurd (hx N).1 (not_lt.2 this)

end OGY

end AppliedTheorems.LogisticControl
