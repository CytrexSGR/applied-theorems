import Mathlib

/-!
The turbo decoder computes, step by step, the messages of belief propagation on the two-code network
(after McEliece, MacKay and Cheng), for every block length and interleaver and every pair of binary-input
trellis codes with a common finite state set, positive channel weights and priors and strictly
positive end-state
weights (a trellis forced into a fixed end state is not covered). Each constituent code is one factor node.
-/

noncomputable section

namespace AppliedTheorems.TurboBeliefPropagation

section Main
open Finset

section Turbo
variable {S : Type} [Fintype S] [DecidableEq S]

/-! ### constituent convolutional code on a trellis, decoded by forward-backward (BCJR) -/

/-- backward recursion: `fin` weights the final state, `w k s b` is the branch weight -/
def Bwd (step : S → Bool → S) (fin : S → ℝ) : (n : ℕ) → (Fin n → S → Bool → ℝ) → S → ℝ
  | 0, _, s => fin s
  | n+1, w, s => ∑ b, w 0 s b * Bwd step fin n (Fin.tail w) (step s b)

/-- weight of the trellis path taken by input word `u` from state `s` -/
def Path (step : S → Bool → S) (fin : S → ℝ) : (n : ℕ) → (Fin n → S → Bool → ℝ) → S → (Fin n → Bool) → ℝ
  | 0, _, s, _ => fin s
  | n+1, w, s, u => w 0 s (u 0) * Path step fin n (Fin.tail w) (step s (u 0)) (Fin.tail u)

/-- one step of the forward recursion -/
def push (step : S → Bool → S) (α : S → ℝ) (g : S → Bool → ℝ) (s' : S) : ℝ :=
  ∑ s, ∑ b, if step s b = s' then α s * g s b else 0

/-- BCJR a-posteriori weight of bit `i` having value `b` -/
def bcjr (step : S → Bool → S) (fin : S → ℝ) :
    (n : ℕ) → (Fin n → S → Bool → ℝ) → (S → ℝ) → Fin n → Bool → ℝ
  | 0, _, _, i, _ => i.elim0
  | n+1, w, α, i, b =>
      Fin.cases (motive := fun _ => ℝ) (∑ s, α s * (w 0 s b * Bwd step fin n (Fin.tail w) (step s b)))
        (fun j => bcjr step fin n (Fin.tail w) (push step α (w 0)) j b) i

lemma sum_bits {n : ℕ} (F : (Fin (n+1) → Bool) → ℝ) :
    ∑ u, F u = ∑ b, ∑ u : Fin n → Bool, F (Fin.cons b u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F, Fintype.sum_prod_type]
  rfl

lemma sum_path (step : S → Bool → S) (fin : S → ℝ) (n : ℕ) (w : Fin n → S → Bool → ℝ) (s : S) :
    ∑ u, Path step fin n w s u = Bwd step fin n w s := by
  induction n generalizing s with
  | zero => simp [Path, Bwd]
  | succ n ih =>
    rw [sum_bits]
    simp only [Path, Bwd, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih]

lemma sum_push (step : S → Bool → S) (α : S → ℝ) (g : S → Bool → ℝ) (f : S → ℝ) :
    ∑ s', push step α g s' * f s' = ∑ s, ∑ b, α s * g s b * f (step s b) := by
  unfold push
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp

/-- forward-backward computes the exact marginal -/
theorem bcjr_eq (step : S → Bool → S) (fin : S → ℝ) (n : ℕ) (w : Fin n → S → Bool → ℝ)
    (α : S → ℝ) (i : Fin n) (b : Bool) :
    bcjr step fin n w α i b = ∑ s, α s * ∑ u, if u i = b then Path step fin n w s u else 0 := by
  induction n generalizing α with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [bcjr, Fin.cases_zero]
      refine sum_congr rfl fun s _ => ?_
      congr 1
      rw [sum_bits]
      simp only [Path, Fin.cons_zero, Fin.tail_cons]
      rw [sum_eq_single b]
      · simp only [if_true, ← mul_sum, sum_path]
      · intro c _ hc; simp [hc]
      · simp
    | succ j =>
      simp only [bcjr, Fin.cases_succ]
      rw [ih, sum_push]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_bits, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_assoc, mul_sum (s := univ) (a := w 0 s c)]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      simp [Path, mul_ite]

lemma path_factor (step : S → Bool → S) (fin : S → ℝ) (n : ℕ) (w : Fin n → S → Bool → ℝ)
    (f : Fin n → Bool → ℝ) (s : S) (u : Fin n → Bool) :
    Path step fin n (fun k s b => w k s b * f k b) s u
      = Path step fin n w s u * ∏ k, f k (u k) := by
  induction n generalizing s with
  | zero => simp [Path]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have : (Fin.tail fun k s b => w k s b * f k b)
        = fun k s b => Fin.tail w k s b * Fin.tail f k b := rfl
    simp only [Path]
    rw [this, ih]
    simp only [Fin.tail]
    ring

/-! ### turbo code -/

/-- a constituent code: trellis, start weights, end weights, parity-observation likelihoods -/
structure Code (S : Type) (N : ℕ) where
  step : S → Bool → S
  start : S → ℝ
  fin : S → ℝ
  par : Fin N → S → Bool → ℝ
  start_nonneg : ∀ s, 0 ≤ start s
  start_pos : ∃ s, 0 < start s
  fin_pos : ∀ s, 0 < fin s
  par_pos : ∀ k s b, 0 < par k s b

variable {N : ℕ}

/-- likelihood of the parity observations of a constituent code, given its input word -/
def Code.lik (C : Code S N) (u : Fin N → Bool) : ℝ :=
  ∑ s, C.start s * Path C.step C.fin N C.par s u

/-- normalisation of a binary message -/
def nu (f : Bool → ℝ) (b : Bool) : ℝ := f b / (f false + f true)

/-! ### Pearl belief propagation on the network
`U_i` (independent, weight `q i` = prior times systematic likelihood) are all parents of two
observed code nodes with likelihoods `ℓ1`, `ℓ2`. -/

/-- message from an observed code node with likelihood `ℓ` to parent `U_i` -/
def lamMsg (ℓ : (Fin N → Bool) → ℝ) (π : Fin N → Bool → ℝ) (i : Fin N) (b : Bool) : ℝ :=
  ∑ u, if u i = b then ℓ u * ∏ j ∈ univ.erase i, π j (u j) else 0

/-- BP messages `(λ_{C1→U}, λ_{C2→U})` after `n` rounds (C1 then C2), initially uniform -/
def bp (q : Fin N → Bool → ℝ) (ℓ1 ℓ2 : (Fin N → Bool) → ℝ) :
    ℕ → (Fin N → Bool → ℝ) × (Fin N → Bool → ℝ)
  | 0 => (fun _ _ => 1, fun _ _ => 1)
  | n+1 =>
    let l1 := fun i => nu (lamMsg ℓ1 (fun j b => q j b * (bp q ℓ1 ℓ2 n).2 j b) i)
    let l2 := fun i => nu (lamMsg ℓ2 (fun j b => q j b * l1 j b) i)
    (l1, l2)

/-! ### Berrou's turbo decoder -/

/-- one soft-in/soft-out constituent decoder: BCJR with a-priori input `a`, then the
extrinsic output = APP with the a-priori and systematic factors divided out -/
def siso (C : Code S N) (q a : Fin N → Bool → ℝ) (i : Fin N) : Bool → ℝ :=
  nu (fun b => bcjr C.step C.fin N (fun k s c => C.par k s c * (q k c * a k c)) C.start i b
    / (q i b * a i b))

/-- turbo iterations; decoder 2 works in the interleaved order `σ` and its output is
de-interleaved -/
def turbo (C1 C2 : Code S N) (σ : Equiv.Perm (Fin N)) (q : Fin N → Bool → ℝ) :
    ℕ → (Fin N → Bool → ℝ) × (Fin N → Bool → ℝ)
  | 0 => (fun _ _ => 1, fun _ _ => 1)
  | n+1 =>
    let e1 := fun i => siso C1 q (turbo C1 C2 σ q n).2 i
    let e2 := fun i => siso C2 (fun k => q (σ k)) (fun k => e1 (σ k)) (σ.symm i)
    (e1, e2)

lemma turbo_succ (C1 C2 : Code S N) (σ : Equiv.Perm (Fin N)) (q : Fin N → Bool → ℝ) (n : ℕ) :
    turbo C1 C2 σ q (n+1) =
      (fun i => siso C1 q (turbo C1 C2 σ q n).2 i,
       fun i => siso C2 (fun k => q (σ k))
         (fun k => siso C1 q (turbo C1 C2 σ q n).2 (σ k)) (σ.symm i)) := by
  rw [turbo]

lemma bp_succ1 (q : Fin N → Bool → ℝ) (ℓ1 ℓ2 : (Fin N → Bool) → ℝ) (n : ℕ) (i : Fin N) :
    (bp q ℓ1 ℓ2 (n+1)).1 i = nu (lamMsg ℓ1 (fun j b => q j b * (bp q ℓ1 ℓ2 n).2 j b) i) := by
  rw [bp]
lemma bp_succ2 (q : Fin N → Bool → ℝ) (ℓ1 ℓ2 : (Fin N → Bool) → ℝ) (n : ℕ) (i : Fin N) :
    (bp q ℓ1 ℓ2 (n+1)).2 i = nu (lamMsg ℓ2 (fun j b => q j b * (bp q ℓ1 ℓ2 (n+1)).1 j b) i) := by
  simp only [bp]

/-- likelihood of the second code as a function of the (not interleaved) information word -/
def lik2 (C2 : Code S N) (σ : Equiv.Perm (Fin N)) (u : Fin N → Bool) : ℝ := C2.lik (u ∘ σ)

lemma Code.lik_pos (C : Code S N) (u) : 0 < C.lik u := by
  have pp : ∀ (n) (w : Fin n → S → Bool → ℝ), (∀ k s b, 0 < w k s b) → ∀ s u,
      0 < Path C.step C.fin n w s u := by
    intro n
    induction n with
    | zero => intro w _ s u; exact C.fin_pos s
    | succ n ih =>
      intro w hw s u
      exact mul_pos (hw _ _ _) (ih _ (fun k s b => hw _ _ _) _ _)
  obtain ⟨s0, h0⟩ := C.start_pos
  exact sum_pos' (fun s _ => mul_nonneg (C.start_nonneg s) (pp _ _ C.par_pos _ _).le)
    ⟨s0, mem_univ _, mul_pos h0 (pp _ _ C.par_pos _ _)⟩

lemma lamMsg_pos (ℓ : (Fin N → Bool) → ℝ) (hℓ : ∀ u, 0 < ℓ u) (π : Fin N → Bool → ℝ)
    (hπ : ∀ j b, 0 < π j b) (i b) : 0 < lamMsg ℓ π i b := by
  have hp : ∀ u : Fin N → Bool, 0 < ℓ u * ∏ j ∈ univ.erase i, π j (u j) := fun u =>
    mul_pos (hℓ u) (prod_pos fun _ _ => hπ _ _)
  unfold lamMsg
  refine sum_pos' (fun u _ => ?_) ⟨fun _ => b, mem_univ _, by simpa using hp _⟩
  split_ifs
  exacts [(hp u).le, le_rfl]

lemma nu_pos (f : Bool → ℝ) (h : ∀ b, 0 < f b) (b) : 0 < nu f b :=
  div_pos (h b) (add_pos (h _) (h _))

/-- BCJR a-posteriori = systematic x a-priori x BP message -/
lemma app_eq (C : Code S N) (q a : Fin N → Bool → ℝ) (i : Fin N) (b : Bool) :
    bcjr C.step C.fin N (fun k s c => C.par k s c * (q k c * a k c)) C.start i b
      = lamMsg C.lik (fun j b => q j b * a j b) i b * (q i b * a i b) := by
  rw [bcjr_eq]
  unfold lamMsg Code.lik
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u i = b
  · simp only [h, if_true]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [path_factor C.step C.fin N C.par (fun k c => q k c * a k c),
      ← mul_prod_erase univ (fun k => q k (u k) * a k (u k)) (mem_univ i), h]
    ring
  · simp [h]

/-- the constituent decoder's extrinsic output is exactly the BP message of its code node -/
lemma siso_eq (C : Code S N) (q a : Fin N → Bool → ℝ) (hq : ∀ i b, 0 < q i b)
    (ha : ∀ i b, 0 < a i b) (i : Fin N) :
    siso C q a i = nu (lamMsg C.lik (fun j b => q j b * a j b) i) := by
  unfold siso
  congr 1
  funext b
  rw [div_eq_iff (mul_pos (hq i b) (ha i b)).ne', app_eq]

/-- interleaving: decoding in permuted order and de-interleaving is the message of `lik2` -/
lemma lamMsg_perm (ℓ : (Fin N → Bool) → ℝ) (π : Fin N → Bool → ℝ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) (b : Bool) :
    lamMsg ℓ (fun k => π (σ k)) (σ.symm i) b = lamMsg (fun u => ℓ (u ∘ σ)) π i b := by
  unfold lamMsg
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun v => ?_
  have h1 : (Equiv.arrowCongr σ (Equiv.refl Bool)) v = fun j => v (σ.symm j) := rfl
  have h2 : (fun j => v (σ.symm j)) ∘ σ = v := by funext k; simp
  rw [h1]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  congr 1
  congr 1
  refine prod_equiv σ (fun k => ?_) (fun k _ => by simp)
  simp [Equiv.eq_symm_apply]

/-- The iterates of the turbo decoder (forward-backward plus extrinsic information) equal the messages of
belief propagation. -/
theorem turbo_is_bp (C1 C2 : Code S N) (σ : Equiv.Perm (Fin N))
    (q : Fin N → Bool → ℝ) (hq : ∀ i b, 0 < q i b) (n : ℕ) :
    turbo C1 C2 σ q n = bp q C1.lik (lik2 C2 σ) n := by
  have pos : ∀ n, (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).1 i b) ∧
      (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).2 i b) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ => one_pos, fun _ _ => one_pos⟩
    | succ n ih =>
      have h1 : ∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) (n+1)).1 i b := by
        intro i b
        rw [bp_succ1]
        exact nu_pos _ (fun c => lamMsg_pos _ C1.lik_pos _
          (fun j d => mul_pos (hq _ _) (ih.2 _ _)) _ _) _
      refine ⟨h1, fun i b => ?_⟩
      rw [bp_succ2]
      exact nu_pos _ (fun c => lamMsg_pos (lik2 C2 σ) (fun u => C2.lik_pos _) _
          (fun j d => mul_pos (hq _ _) (h1 _ _)) _ _) _
  induction n with
  | zero => simp only [turbo, bp]
  | succ n ih =>
    have e1 : ∀ i, siso C1 q (turbo C1 C2 σ q n).2 i = (bp q C1.lik (lik2 C2 σ) (n+1)).1 i := by
      intro i
      rw [ih, siso_eq C1 q _ hq (pos n).2, bp_succ1]
    rw [turbo_succ]
    refine Prod.ext (funext e1) (funext fun i => ?_)
    simp only [e1]
    rw [bp_succ2, siso_eq C2 (fun k => q (σ k)) (fun k => (bp q C1.lik (lik2 C2 σ) (n+1)).1 (σ k))
      (fun _ _ => hq _ _) (fun _ _ => (pos (n+1)).1 _ _)]
    congr 1
    funext b
    exact lamMsg_perm C2.lik (fun j b => q j b * (bp q C1.lik (lik2 C2 σ) (n+1)).1 j b) σ i b

/-- Also the decoder's final soft output (APP of decoder 2) is the BP belief of `U_i`. -/
theorem turbo_output_is_bp_belief (C1 C2 : Code S N) (σ : Equiv.Perm (Fin N))
    (q : Fin N → Bool → ℝ) (hq : ∀ i b, 0 < q i b) (n : ℕ) (i : Fin N) :
    let e1 := (turbo C1 C2 σ q (n+1)).1
    nu (fun b => bcjr C2.step C2.fin N
          (fun k s c => C2.par k s c * (q (σ k) c * e1 (σ k) c)) C2.start (σ.symm i) b)
      = nu (fun b => q i b * (bp q C1.lik (lik2 C2 σ) (n+1)).1 i b
          * (bp q C1.lik (lik2 C2 σ) (n+1)).2 i b) := by
  intro e1
  have he1 : e1 = (bp q C1.lik (lik2 C2 σ) (n+1)).1 := by
    simp only [e1, turbo_is_bp C1 C2 σ q hq]
  rw [he1]
  set l1 := (bp q C1.lik (lik2 C2 σ) (n+1)).1 with hl1
  set M : Bool → ℝ := fun b => lamMsg (lik2 C2 σ) (fun j b => q j b * l1 j b) i b with hM
  have l2 : (bp q C1.lik (lik2 C2 σ) (n+1)).2 i = nu M := bp_succ2 _ _ _ _ _
  have l1pos : ∀ b, 0 < l1 i b := by
    intro b
    have pos : ∀ n, (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).1 i b) ∧
        (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).2 i b) := by
      intro n
      induction n with
      | zero => simp only [bp]; exact ⟨fun _ _ => one_pos, fun _ _ => one_pos⟩
      | succ n ih =>
        have h1 : ∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) (n+1)).1 i b := by
          intro i b
          rw [bp_succ1]
          exact nu_pos _ (fun c => lamMsg_pos _ C1.lik_pos _
            (fun j d => mul_pos (hq _ _) (ih.2 _ _)) _ _) _
        refine ⟨h1, fun i b => ?_⟩
        rw [bp_succ2]
        exact nu_pos _ (fun c => lamMsg_pos (lik2 C2 σ) (fun u => C2.lik_pos _) _
            (fun j d => mul_pos (hq _ _) (h1 _ _)) _ _) _
    exact (pos (n+1)).1 i b
  have app : ∀ b, bcjr C2.step C2.fin N
      (fun k s c => C2.par k s c * (q (σ k) c * l1 (σ k) c)) C2.start (σ.symm i) b
      = M b * (q i b * l1 i b) := by
    intro b
    rw [app_eq C2 (fun k => q (σ k)) (fun k => l1 (σ k)),
      lamMsg_perm C2.lik (fun j b => q j b * l1 j b)]
    simp only [Equiv.apply_symm_apply]
    rfl
  have Mpos : ∀ b, 0 < M b := by
    intro b
    refine lamMsg_pos (lik2 C2 σ) (fun u => C2.lik_pos _) _ (fun j d => mul_pos (hq _ _) ?_) _ _
    have : (bp q C1.lik (lik2 C2 σ) (n+1)).1 j d = l1 j d := rfl
    rw [hl1, bp_succ1]
    refine nu_pos _ (fun c => lamMsg_pos _ C1.lik_pos _ (fun j d => mul_pos (hq _ _) ?_) _ _) _
    cases n with
    | zero => simp [bp]
    | succ m =>
      rw [bp_succ2]
      refine nu_pos _ (fun c => lamMsg_pos (lik2 C2 σ) (fun u => C2.lik_pos _) _
        (fun j d => mul_pos (hq _ _) ?_) _ _) _
      rw [bp_succ1]
      refine nu_pos _ (fun c => lamMsg_pos _ C1.lik_pos _ (fun j d => mul_pos (hq _ _) ?_) _ _) _
      clear app l2 M hM this l1pos hl1 l1 he1 e1
      have pos : ∀ n, (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).1 i b) ∧
          (∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) n).2 i b) := by
        intro n
        induction n with
        | zero => simp only [bp]; exact ⟨fun _ _ => one_pos, fun _ _ => one_pos⟩
        | succ n ih =>
          have h1 : ∀ i b, 0 < (bp q C1.lik (lik2 C2 σ) (n+1)).1 i b := by
            intro i b
            rw [bp_succ1]
            exact nu_pos _ (fun c => lamMsg_pos _ C1.lik_pos _
              (fun j d => mul_pos (hq _ _) (ih.2 _ _)) _ _) _
          refine ⟨h1, fun i b => ?_⟩
          rw [bp_succ2]
          exact nu_pos _ (fun c => lamMsg_pos (lik2 C2 σ) (fun u => C2.lik_pos _) _
              (fun j d => mul_pos (hq _ _) (h1 _ _)) _ _) _
      exact (pos m).2 _ _
  have sc : ∀ (c : ℝ) (f : Bool → ℝ), 0 < c → nu (fun b => c * f b) = nu f := by
    intro c f hc; funext b; unfold nu; rw [← mul_add, mul_div_mul_left _ _ hc.ne']
  simp only [app, l2]
  have : (fun b => q i b * l1 i b * nu M b)
      = fun b => (M false + M true)⁻¹ * (M b * (q i b * l1 i b)) := by
    funext b; unfold nu; ring
  rw [this, sc _ _ (inv_pos.2 (add_pos (Mpos _) (Mpos _)))]

end Turbo

end Main

end AppliedTheorems.TurboBeliefPropagation
