import Mathlib

/-!
# Epidemic threshold of star-class mobility networks (Das and Stolerman, Conjectures 1 to 4)

## Source
Haridas K. Das and Lucas M. Stolerman, "Epidemic thresholds and disease dynamics in
metapopulations: the role of network geometry and human mobility", arXiv:2308.01998v1.
Journal version: SIAM J. Appl. Dyn. Syst. 23 (2024) 1579-1609, doi 10.1137/23M1579522.
The file follows arXiv version 1; the body of the journal version was not read.
Formula and conjecture numbers below are those of version 1.

## The model
An SIR metapopulation with `M = n + 1` nodes. `Phi i j` is the fraction of the residents of
node `i` who spend the day at node `j`. `Phi` is symmetric, has nonnegative entries and row
sums 1, and all nodes have the same population. The last node is the hub. It has infection
rate `z * b0`, all other nodes have rate `b0`, and the recovery rate is `g`. Every outer node
sends the same fraction `x` to the hub (`IsFlux`). The links between outer nodes are arbitrary.
The next generation matrix is formula (4) of the paper, `ngm` below (`ngm_eq_general` derives
it from formula (3) for equal populations). `R0` is its spectral radius over the complex
numbers, and `R0_isEigenvalue` shows that it is also a real eigenvalue, hence the largest
eigenvalue as in the paper. `R = b0 / g` is the number called `R0hom` in the paper, `z` is its
`zeta`, and `x` is its `phi0`.

The four conjectures concern the flux matrices (31), (35), (40) and (41). Each is read here as
a matrix satisfying `IsFlux`. Two of them need a correction for this:
* In (40), and in its version (72) for even `M`, the printed diagonal entry gives outer row
  sums `1 - 2 x`. It is read with the term `x` subtracted once, so that rows sum to 1, as the
  paper's model requires.
* In (41) as printed, the diagonal formula omits the hub column and the index rule does not
  match the text on the hub flux. It is read as a symmetric stochastic matrix in which all
  outer nodes send the same flux to the hub.
The inclusion of the four families in `IsFlux` is read off the paper and is not itself a Lean
statement. Only particular matrices with `M = 5` are written out.

## What is proved
Throughout, `M = n + 1 >= 3`, `Phi` satisfies `IsFlux n x Phi`, `0 < x <= 1/(M-1)`, `b0 > 0`,
`g > 0` and `R = b0 / g < 1`. Let `zc = 1 + M (1-R) / R` (formula (15)) and let `phi` be the
half width of formula (7).
* `threshold_middle`: if `1/R < z < zc` then `R0 < 1` iff `|x - 1/M| < phi`,
  `R0 > 1` iff `|x - 1/M| > phi`, and `R0 = 1` iff `|x - 1/M| = phi`.
* `threshold_low`: if `0 < z <= 1/R` then `R0 < 1` for every admissible `x`.
* `threshold_high`: if `z > zc` then `R0 > 1` for every admissible `x`.
* `R0_isEigenvalue`: for every `z > 0`, `R0` is a real eigenvalue of the next generation matrix.
* `R0_eq_of_isFlux`: for every `z > 0`, `R0` does not depend on the links between outer nodes.
The paper's restriction to odd `M` is not needed.

Further statements: `isFlux_star` (the star network satisfies `IsFlux` when `0 <= x <= 1` and
`n x <= 1`) and `star_example` (one star network that meets the hypotheses of
`threshold_middle` and has `R0 < 1`).

## What is refuted
Only a detail of the wording. The conjectures use the OPEN interval
`(max {0, 1/M - phi}, min {1/(M-1), 1/M + phi})` for `x` and say "otherwise unstable", while
`x = 1/(M-1)` is allowed. At that end point `R0 < 1` is possible.
* `open_interval_fails`: for `M = 5`, `x = 1/4`, `R = 1/2`, `z = 5/2` and every `Phi` with
  `IsFlux 4 (1/4) Phi`, the point `x` is outside the open interval and `R0 < 1`.
* `literal_wording_fails` (matrix (31)), `pairs_wording_fails` (matrix (35)) and
  `complete_wording_fails` (all fluxes `1/4`, a case of (40) and (41) as read above) apply this
  to explicit matrices.
The threshold itself holds once the interval is replaced by the condition `|x - 1/M| < phi`
on `(0, 1/(M-1)]`. Also, at the points with `|x - 1/M| = phi` one has `R0 = 1`. There the
linearised system is neutral, so "otherwise unstable" is not supported there either.

## What is not proved
The link between `R0 < 1` and stability of the differential equations (the paper's Remark 1,
with Jacobian `g (K - I)` for the next generation matrix `K`) is taken from the paper and not
formalised. Unequal populations are not treated.

## Proof idea
Vectors that are constant on the outer nodes form an invariant plane of `Phi`, on which `Phi`
acts by `[[1-x, x], [n x, 1 - n x]]`, whatever the outer links are. A positive eigenvector of
the resulting 2 by 2 matrix lifts to a positive eigenvector of the next generation matrix, and
for a nonnegative matrix such an eigenvalue is the spectral radius. It remains to study the
sign of a 2 by 2 determinant, which is affine in `s = (1 - M x)^2`. The reduction is the usual
quotient by an equitable partition; see Bonaccorsi, Ottaviano, Mugnolo and De Pellegrini,
arXiv:1412.6157, Proposition 3.3, for its use on adjacency matrices in epidemic thresholds.

## Known before
Important special cases were already stated as theorems.
* The fully connected network: Stolerman, Coombs and Boatto (2015), as quoted by the source.
* The source states results for every `M` for the star network (Theorem 1), the star-triangle
  matrix (34) (Theorem 2) and the star-background matrix (38) (Theorem 3), which contains both
  the star and the fully connected network.
* The source proves fixed sizes of the further families: Proposition 4 ((31), `M = 5`),
  Proposition 5 ((35), `M = 11`), Proposition 6 ((40), `M = 9`) and Proposition 7 ((41),
  `M = 7`), and reports symbolic computations for other small `M`. The eigenvalues in its
  appendix for `M = 7` already show that the pair belonging to the hub does not depend on the
  fluxes between outer nodes.
The general families are stated in the source as Conjectures 1 to 4. H. K. Das, PhD thesis,
Oklahoma State University, 2025, Chapter 2, still lists them as conjectures, worded with the
"Standard Threshold Property" and the same open interval. A search found no published proof of
the general families. It was not exhaustive. The argument here is elementary.
-/

namespace AppliedTheorems.MetapopulationThreshold

open Matrix Finset

/-! ### Spectral radius of a nonnegative matrix with a positive eigenvector -/

section Perron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral radius of a real matrix, computed over the complex numbers. -/
noncomputable def R0 (K : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun μ : ℂ => ‖μ‖) '' spectrum ℂ (K.map (algebraMap ℝ ℂ)))

lemma mem_spectrum_iff_eigen {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (μ : 𝕜) :
    μ ∈ spectrum 𝕜 A ↔ ∃ v : ι → 𝕜, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    have := Module.End.mem_eigenspace_iff.mp hv.1
    simpa [Matrix.toLin'_apply] using this
  · rintro ⟨v, hv0, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hv

lemma norm_le_of_pos_eigen (K : Matrix ι ι ℝ) (hK : ∀ i j, 0 ≤ K i j) (u : ι → ℝ)
    (hu : ∀ i, 0 < u i) (lam : ℝ) (he : K *ᵥ u = lam • u) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ))) : ‖μ‖ ≤ lam := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_eigen _ _).mp hμ
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖v i‖ / u i) univ_nonempty
  set t := ‖v i‖ / u i with ht
  have htpos : 0 < t :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hk) (hu k)) (hi k (mem_univ _))
  have hbound : ∀ j, ‖v j‖ ≤ t * u j := fun j => (div_le_iff₀ (hu j)).mp (hi j (mem_univ _))
  have hvi : ‖v i‖ = t * u i := by rw [ht, div_mul_cancel₀ _ (hu i).ne']
  have h1 : ‖μ‖ * (t * u i) ≤ lam * (t * u i) := by
    calc ‖μ‖ * (t * u i) = ‖(μ • v) i‖ := by rw [Pi.smul_apply, norm_smul, hvi]
      _ = ‖∑ j, (K i j : ℂ) * v j‖ := by rw [← hv]; rfl
      _ ≤ ∑ j, ‖(K i j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, K i j * (t * u j) := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK i j)]
          exact mul_le_mul_of_nonneg_left (hbound j) (hK i j)
      _ = t * (K *ᵥ u) i := by
          simp only [mulVec, dotProduct, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = lam * (t * u i) := by rw [he, Pi.smul_apply, smul_eq_mul]; ring
  exact le_of_mul_le_mul_right h1 (mul_pos htpos (hu i))

/-- A positive eigenvector of a nonnegative matrix gives the spectral radius, and the
eigenvalue is a real eigenvalue. -/
lemma R0_of_pos_eigen [Nonempty ι] (K : Matrix ι ι ℝ) (hK : ∀ i j, 0 ≤ K i j) (u : ι → ℝ)
    (hu : ∀ i, 0 < u i) (lam : ℝ) (he : K *ᵥ u = lam • u) :
    R0 K = lam ∧ lam ∈ spectrum ℝ K := by
  have hu0 : u ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hu i).ne' (congrFun h i)
  have hreal : lam ∈ spectrum ℝ K := (mem_spectrum_iff_eigen _ _).mpr ⟨u, hu0, he⟩
  have hC : (lam : ℂ) ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)) := by
    refine (mem_spectrum_iff_eigen _ _).mpr ⟨fun i => (u i : ℂ), ?_, ?_⟩
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have : (u i : ℂ) = 0 := congrFun h i
      exact (hu i).ne' (by exact_mod_cast this)
    · funext i
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun he i)
      simpa [mulVec, dotProduct] using this
  have hlam : 0 ≤ lam := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h0 : 0 ≤ (K *ᵥ u) i := sum_nonneg fun j _ => mul_nonneg (hK i j) (hu j).le
    rw [he, Pi.smul_apply, smul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_left h0 (hu i)
  refine ⟨?_, hreal⟩
  refine IsGreatest.csSup_eq ⟨⟨(lam : ℂ), hC, ?_⟩, ?_⟩
  · simp [abs_of_nonneg hlam]
  · rintro _ ⟨μ, hμ, rfl⟩
    exact norm_le_of_pos_eigen K hK u hu lam he μ hμ

end Perron

/-! ### 2 by 2 facts -/

/-- Larger root of the characteristic polynomial of `[[a, b], [c, d]]`. -/
noncomputable def top (a b c d : ℝ) : ℝ := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * (b * c))) / 2

lemma top_char (a b c d : ℝ) (h : 0 ≤ b * c) :
    (top a b c d - a) * (top a b c d - d) = b * c := by
  have hs := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * (b * c) by positivity)
  unfold top
  linear_combination hs / 4

lemma lt_top (a b c d : ℝ) (h : 0 < b * c) : a < top a b c d ∧ d < top a b c d := by
  have h1 : |a - d| < Real.sqrt ((a - d) ^ 2 + 4 * (b * c)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h2 := abs_lt.mp h1
  unfold top
  constructor <;> linarith [h2.1, h2.2]

lemma top_cmp (a b c d : ℝ) (h : 0 < b * c) (ha : a < 1) :
    (top a b c d < 1 ↔ 0 < (1 - a) * (1 - d) - b * c) ∧
    (1 < top a b c d ↔ (1 - a) * (1 - d) - b * c < 0) := by
  have hc := top_char a b c d h.le
  obtain ⟨h1, h2⟩ := lt_top a b c d h
  set l := top a b c d
  -- the determinant factors through the two roots `l` and `a + d - l`
  have key : (1 - a) * (1 - d) - b * c = (1 - l) * (1 - (a + d - l)) := by
    linear_combination hc
  have hpos : 0 < 1 - (a + d - l) := by linarith
  rw [key]
  refine ⟨?_, ?_⟩
  · rw [mul_pos_iff_of_pos_right hpos, sub_pos]
  · rw [mul_neg_iff]
    constructor
    · intro hl; exact Or.inr ⟨by linarith, hpos⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith

/-! ### The network -/

/-- Flux matrix: symmetric, stochastic, every outer node sends the fraction `x` to the hub. -/
structure IsFlux (n : ℕ) (x : ℝ) (Phi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop where
  symm : ∀ i j, Phi i j = Phi j i
  nonneg : ∀ i j, 0 ≤ Phi i j
  row : ∀ i, ∑ j, Phi i j = 1
  hub : ∀ i : Fin n, Phi i.castSucc (Fin.last n) = x

/-- Vector with value `p` on the outer nodes and `q` on the hub. -/
def lift (n : ℕ) (p q : ℝ) : Fin (n + 1) → ℝ := Fin.lastCases q (fun _ => p)

@[simp] lemma lift_outer (n : ℕ) (p q : ℝ) (i : Fin n) : lift n p q i.castSucc = p := by
  simp [lift]

@[simp] lemma lift_hub (n : ℕ) (p q : ℝ) : lift n p q (Fin.last n) = q := by
  simp [lift]

/-- Infection rates, formula (8). -/
def beta (n : ℕ) (b0 z : ℝ) : Fin (n + 1) → ℝ := lift n b0 (z * b0)

/-- Next generation matrix, formula (4). -/
noncomputable def ngm {n : ℕ} (Phi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : Fin (n + 1) → ℝ) (g : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k => (∑ j, β j * Phi i j * Phi k j) / g

/-- Formula (3) with equal populations `N` is formula (4). -/
lemma ngm_eq_general {n : ℕ} {x : ℝ} {Phi} (h : IsFlux n x Phi) (β : Fin (n + 1) → ℝ)
    (g N : ℝ) (hN : N ≠ 0) (i k) :
    (∑ j, β j * Phi i j * Phi k j * (N / ∑ l, Phi l j * N)) / g = ngm Phi β g i k := by
  have hp : ∀ j, ∑ l, Phi l j * N = N := fun j => by
    rw [← sum_mul, sum_congr rfl (fun l _ => h.symm l j), h.row, one_mul]
  simp [ngm, hp, div_self hN]

lemma flux_mulVec {n : ℕ} {x : ℝ} {Phi} (h : IsFlux n x Phi) (p q : ℝ) :
    Phi *ᵥ lift n p q = lift n ((1 - x) * p + x * q) (n * x * p + (1 - n * x) * q) := by
  have hrow : ∀ i, (Phi *ᵥ lift n p q) i =
      (1 - Phi i (Fin.last n)) * p + Phi i (Fin.last n) * q := by
    intro i
    have hr := h.row i
    rw [Fin.sum_univ_castSucc] at hr
    have : ∑ j : Fin n, Phi i j.castSucc = 1 - Phi i (Fin.last n) := by linarith
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp only [lift_outer, lift_hub]
    rw [← sum_mul, this]
  have hlast : Phi (Fin.last n) (Fin.last n) = 1 - n * x := by
    have hr := h.row (Fin.last n)
    rw [Fin.sum_univ_castSucc, sum_congr rfl (fun (j : Fin n) _ => h.symm (Fin.last n) j.castSucc),
      sum_congr rfl (fun (j : Fin n) _ => h.hub j)] at hr
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
    linarith
  funext i
  induction i using Fin.lastCases with
  | last => rw [hrow, hlast, lift_hub]; ring
  | cast i => rw [hrow, h.hub, lift_outer]

lemma diag_mulVec (n : ℕ) (b0 z p q : ℝ) :
    diagonal (beta n b0 z) *ᵥ lift n p q = lift n (b0 * p) (z * b0 * q) := by
  funext i
  rw [mulVec_diagonal]
  induction i using Fin.lastCases <;> simp [beta]

lemma ngm_eq_mul {n : ℕ} {x : ℝ} {Phi} (h : IsFlux n x Phi) (β : Fin (n + 1) → ℝ) (g : ℝ) :
    ngm Phi β g = g⁻¹ • (Phi * diagonal β * Phi) := by
  ext i k
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, ngm, of_apply, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, h.symm k j]; ring

lemma ngm_lift {n : ℕ} {x : ℝ} {Phi} (h : IsFlux n x Phi) (b0 z g p q : ℝ) :
    ngm Phi (beta n b0 z) g *ᵥ lift n p q =
      g⁻¹ • (Phi *ᵥ (diagonal (beta n b0 z) *ᵥ (Phi *ᵥ lift n p q))) := by
  rw [ngm_eq_mul h, smul_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma smul_lift (n : ℕ) (r p q : ℝ) : r • lift n p q = lift n (r * p) (r * q) := by
  funext i
  induction i using Fin.lastCases <;> simp

/-! ### Reduction to 2 by 2 -/

/-- The affine function of `s = (1 - M x)^2` whose sign decides the threshold. -/
def f (n : ℕ) (x R z : ℝ) : ℝ :=
  (n + 1) - R * n - R * z - (1 - (n + 1) * x) ^ 2 * (R * (1 + n * z - (n + 1) * R * z))

/-- Main reduction: `R0` is the top root of an explicit 2 by 2 matrix, its position relative to 1
is decided by the sign of `f`, and it is a real eigenvalue. -/
lemma reduction {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi} (h : IsFlux n x Phi) (hx : 0 < x)
    (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g) (hz : 0 < z) (hR : b0 / g < 1) :
    (R0 (ngm Phi (beta n b0 z) g) < 1 ↔ 0 < f n x (b0 / g) z) ∧
    (1 < R0 (ngm Phi (beta n b0 z) g) ↔ f n x (b0 / g) z < 0) ∧
    R0 (ngm Phi (beta n b0 z) g) ∈ spectrum ℝ (ngm Phi (beta n b0 z) g) ∧
    R0 (ngm Phi (beta n b0 z) g) = top ((b0 / g) * ((1 - x) ^ 2 + n * x ^ 2))
      ((b0 / g) * ((1 - x) * x + x * (1 - n * x)))
      ((b0 / g) * z * (n * x * (1 - x) + (1 - n * x) * (n * x)))
      ((b0 / g) * z * (n * x * x + (1 - n * x) ^ 2)) := by
  set R := b0 / g with hRdef
  have hRpos : 0 < R := div_pos hb hg
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx : (n : ℝ) * x ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hx'; linarith
  have h2x : 2 * x ≤ n * x := mul_le_mul_of_nonneg_right hn' hx.le
  have hx1 : x < 1 := by linarith
  have hsx : 0 < x * (2 - (n + 1) * x) := mul_pos hx (by linarith)
  set a := R * ((1 - x) ^ 2 + n * x ^ 2) with ha
  set b := R * ((1 - x) * x + x * (1 - n * x)) with hbdef
  set c := R * z * (n * x * (1 - x) + (1 - n * x) * (n * x)) with hc
  set d := R * z * (n * x * x + (1 - n * x) ^ 2) with hd
  have hbpos : 0 < b := by
    have : b = R * (x * (2 - (n + 1) * x)) := by rw [hbdef]; ring
    rw [this]; exact mul_pos hRpos hsx
  have hcpos : 0 < c := by
    have : c = z * n * b := by rw [hc, hbdef]; ring
    rw [this]
    exact mul_pos (mul_pos hz (by linarith)) hbpos
  have ha1 : a < 1 := by
    have : a = R - R * (x * (2 - (n + 1) * x)) := by rw [ha]; ring
    have := mul_pos hRpos hsx
    linarith
  have hbc := mul_pos hbpos hcpos
  set l := top a b c d with hl
  have hla : a < l := (lt_top a b c d hbc).1
  have hchar : (l - a) * (l - d) = b * c := top_char a b c d hbc.le
  -- eigenvector (y1, y2) of [[a, b], [c, d]], then apply Phi
  set y2 := l - a with hy2
  have hy2pos : 0 < y2 := sub_pos.mpr hla
  have e1 : a * b + b * y2 = l * b := by rw [hy2]; ring
  have e2 : c * b + d * y2 = l * y2 := by
    rw [hy2]; linear_combination -hchar
  set p := (1 - x) * b + x * y2 with hp
  set q := n * x * b + (1 - n * x) * y2 with hq
  have hppos : 0 < p := add_pos (mul_pos (by linarith) hbpos) (mul_pos hx hy2pos)
  have hqpos : 0 < q :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by linarith) hx) hbpos)
      (mul_nonneg (by linarith) hy2pos.le)
  have hu : ∀ i, 0 < lift n p q i := by
    intro i
    induction i using Fin.lastCases <;> simp [hppos, hqpos]
  have hgR : g⁻¹ * b0 = R := by rw [hRdef, div_eq_inv_mul]
  have heig : ngm Phi (beta n b0 z) g *ᵥ lift n p q = l • lift n p q := by
    rw [ngm_lift h, flux_mulVec h, diag_mulVec, flux_mulVec h, smul_lift, smul_lift]
    have k1 : R * ((1 - x) * p + x * q) = a * b + b * y2 := by rw [hp, hq, ha, hbdef]; ring
    have k2 : R * z * (n * x * p + (1 - n * x) * q) = c * b + d * y2 := by
      rw [hp, hq, hc, hd]; ring
    congr 1
    · calc _ = (1 - x) * (R * ((1 - x) * p + x * q))
            + x * (R * z * (n * x * p + (1 - n * x) * q)) := by rw [← hgR]; ring
        _ = l * p := by rw [k1, k2, e1, e2, hp]; ring
    · calc _ = n * x * (R * ((1 - x) * p + x * q))
            + (1 - n * x) * (R * z * (n * x * p + (1 - n * x) * q)) := by rw [← hgR]; ring
        _ = l * q := by rw [k1, k2, e1, e2, hq]; ring
  have hKnn : ∀ i j, 0 ≤ ngm Phi (beta n b0 z) g i j := by
    intro i j
    refine div_nonneg (sum_nonneg fun k _ => mul_nonneg (mul_nonneg ?_ (h.nonneg _ _))
      (h.nonneg _ _)) hg.le
    induction k using Fin.lastCases with
    | last => simpa [beta] using (mul_pos hz hb).le
    | cast k => simpa [beta] using hb.le
  obtain ⟨hR0, hspec⟩ := R0_of_pos_eigen _ hKnn _ hu l heig
  have hdet : (n + 1 : ℝ) * ((1 - a) * (1 - d) - b * c) = f n x R z := by
    rw [ha, hbdef, hc, hd, f]; ring
  have hM : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨c1, c2⟩ := top_cmp a b c d hbc ha1
  rw [hR0]
  refine ⟨?_, ?_, hspec, rfl⟩
  · rw [← hdet, hl, c1, mul_pos_iff_of_pos_left hM]
  · rw [← hdet, hl, c2]
    constructor
    · exact fun h => mul_neg_of_pos_of_neg hM h
    · exact fun h => neg_of_mul_neg_right h hM.le

/-! ### The theorems -/

/-- Critical ratio, formula (15), with `M = n + 1`. -/
noncomputable def zc (n : ℕ) (R : ℝ) : ℝ := 1 + (1 - R) / R * (n + 1)

/-- Half width of the stability window, formula (7), with `M = n + 1`. -/
noncomputable def phi (n : ℕ) (R z : ℝ) : ℝ :=
  1 / (n + 1) * Real.sqrt (((n + 1) * (1 - R) - R * (z - 1)) /
    (R * ((n + 1) * z * (1 - R) - (z - 1))))

/-- `R0` is an eigenvalue of the next generation matrix, so it is its largest eigenvalue. -/
theorem R0_isEigenvalue {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi} (h : IsFlux n x Phi) (hx : 0 < x)
    (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g) (hz : 0 < z) (hR : b0 / g < 1) :
    R0 (ngm Phi (beta n b0 z) g) ∈ spectrum ℝ (ngm Phi (beta n b0 z) g) :=
  (reduction hn h hx hx' hb hg hz hR).2.2.1

/-- `R0` does not depend on the links between outer nodes: two flux matrices with the same hub
flux `x` give the same `R0`. -/
theorem R0_eq_of_isFlux {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi Psi} (h : IsFlux n x Phi)
    (h' : IsFlux n x Psi) (hx : 0 < x) (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g)
    (hz : 0 < z) (hR : b0 / g < 1) :
    R0 (ngm Phi (beta n b0 z) g) = R0 (ngm Psi (beta n b0 z) g) :=
  (reduction hn h hx hx' hb hg hz hR).2.2.2.trans (reduction hn h' hx hx' hb hg hz hR).2.2.2.symm

theorem threshold_middle {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi} (h : IsFlux n x Phi) (hx : 0 < x)
    (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g) (hR : b0 / g < 1)
    (hz1 : 1 / (b0 / g) < z) (hz2 : z < zc n (b0 / g)) :
    (R0 (ngm Phi (beta n b0 z) g) < 1 ↔ |x - 1 / (n + 1)| < phi n (b0 / g) z) ∧
    (1 < R0 (ngm Phi (beta n b0 z) g) ↔ phi n (b0 / g) z < |x - 1 / (n + 1)|) ∧
    (R0 (ngm Phi (beta n b0 z) g) = 1 ↔ |x - 1 / (n + 1)| = phi n (b0 / g) z) := by
  have hRpos : 0 < b0 / g := div_pos hb hg
  have hz : 0 < z := lt_trans (one_div_pos.mpr hRpos) hz1
  obtain ⟨c1, c2, -⟩ := reduction hn h hx hx' hb hg hz hR
  set R := b0 / g
  set r := R0 (ngm Phi (beta n b0 z) g)
  have hM : (0 : ℝ) < n + 1 := by positivity
  have hRz : 1 < R * z := by
    rw [div_lt_iff₀ hRpos] at hz1; linarith
  set N := ((n : ℝ) + 1) * (1 - R) - R * (z - 1) with hN
  set D := R * (((n : ℝ) + 1) * z * (1 - R) - (z - 1)) with hD
  have hNpos : 0 < N := by
    have h1 : z - 1 < (1 - R) / R * (n + 1) := by unfold zc at hz2; linarith
    have h2 := mul_lt_mul_of_pos_left h1 hRpos
    have h3 : R * ((1 - R) / R * (n + 1)) = (n + 1) * (1 - R) := by
      field_simp
    rw [hN]; linarith
  have hDN : D - N = ((n : ℝ) + 1) * (1 - R) * (R * z - 1) := by rw [hD, hN]; ring
  have hDpos : 0 < D := by
    have := mul_pos (mul_pos hM (sub_pos.mpr hR)) (sub_pos.mpr hRz)
    linarith
  set w := x - 1 / (n + 1) with hw
  have hf : f n x R z = N - (((n : ℝ) + 1) * w) ^ 2 * D := by
    have : (((n : ℝ) + 1) * w) ^ 2 = (1 - (n + 1) * x) ^ 2 := by
      have : ((n : ℝ) + 1) * w = -(1 - (n + 1) * x) := by rw [hw]; field_simp; ring
      rw [this, neg_sq]
    rw [this, f, hN, hD]; ring
  have hphi : (((n : ℝ) + 1) * phi n R z) ^ 2 = N / D := by
    have : ((n : ℝ) + 1) * phi n R z = Real.sqrt (N / D) := by
      unfold phi
      rw [← hN, ← hD]; field_simp
    rw [this, Real.sq_sqrt (div_pos hNpos hDpos).le]
  have hphi0 : 0 ≤ phi n R z := by
    unfold phi
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have key : f n x R z = ((n : ℝ) + 1) ^ 2 * D * (phi n R z ^ 2 - |w| ^ 2) := by
    have hN' : N = (((n : ℝ) + 1) * phi n R z) ^ 2 * D := by
      rw [hphi, div_mul_cancel₀ _ hDpos.ne']
    rw [hf, sq_abs, hN']; ring
  have hK : 0 < ((n : ℝ) + 1) ^ 2 * D := mul_pos (pow_pos hM 2) hDpos
  have L : r < 1 ↔ |w| < phi n R z := by
    rw [c1, key, mul_pos_iff_of_pos_left hK, sub_pos,
      pow_lt_pow_iff_left₀ (abs_nonneg _) hphi0 two_ne_zero]
  have G : 1 < r ↔ phi n R z < |w| := by
    have : f n x R z < 0 ↔ phi n R z ^ 2 < |w| ^ 2 := by
      rw [key]
      constructor
      · intro h
        have := neg_of_mul_neg_right h hK.le
        linarith
      · exact fun h => mul_neg_of_pos_of_neg hK (by linarith)
    rw [c2, this, pow_lt_pow_iff_left₀ hphi0 (abs_nonneg _) two_ne_zero]
  refine ⟨L, G, ?_⟩
  constructor
  · intro hr
    exact le_antisymm (not_lt.mp fun hlt => by have := G.mpr hlt; linarith)
      (not_lt.mp fun hlt => by have := L.mpr hlt; linarith)
  · intro hr
    exact le_antisymm (not_lt.mp fun hlt => by have := G.mp hlt; linarith)
      (not_lt.mp fun hlt => by have := L.mp hlt; linarith)

theorem threshold_low {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi} (h : IsFlux n x Phi) (hx : 0 < x)
    (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g) (hz : 0 < z) (hR : b0 / g < 1)
    (hz1 : z ≤ 1 / (b0 / g)) : R0 (ngm Phi (beta n b0 z) g) < 1 := by
  have hRpos : 0 < b0 / g := div_pos hb hg
  rw [(reduction hn h hx hx' hb hg hz hR).1]
  set R := b0 / g
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRz : R * z ≤ 1 := by
    rw [le_div_iff₀ hRpos] at hz1; linarith
  set s := (1 - ((n : ℝ) + 1) * x) ^ 2 with hs
  have hnx : (n : ℝ) * x ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hx'; linarith
  have h2x : 2 * x ≤ n * x := mul_le_mul_of_nonneg_right hn' hx.le
  have hs1 : s < 1 := by
    have : 0 < ((n : ℝ) + 1) * x * (2 - (n + 1) * x) :=
      mul_pos (mul_pos (by linarith) hx) (by linarith)
    have e : 1 - s = ((n : ℝ) + 1) * x * (2 - (n + 1) * x) := by rw [hs]; ring
    linarith
  have hs0 : 0 ≤ s := sq_nonneg _
  have e : f n x R z = (1 - s) * ((n + 1) - R * n - R * z)
      + s * ((n + 1) * (1 - R) * (1 - R * z)) := by rw [f, ← hs]; ring
  have h0 : 0 < (n + 1 : ℝ) - R * n - R * z := by
    have : R * n < n := by
      have := mul_lt_mul_of_pos_right hR (show (0 : ℝ) < n by linarith)
      linarith
    linarith
  have h1 : 0 ≤ (n + 1 : ℝ) * (1 - R) * (1 - R * z) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h0) (mul_nonneg hs0 h1)

theorem threshold_high {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {Phi} (h : IsFlux n x Phi) (hx : 0 < x)
    (hx' : x ≤ 1 / n) {b0 g z : ℝ} (hb : 0 < b0) (hg : 0 < g) (hR : b0 / g < 1)
    (hz1 : zc n (b0 / g) < z) : 1 < R0 (ngm Phi (beta n b0 z) g) := by
  have hRpos : 0 < b0 / g := div_pos hb hg
  set R := b0 / g with hRdef
  have hM : (0 : ℝ) < n + 1 := by positivity
  have hq : 0 < (1 - R) / R * (n + 1) := mul_pos (div_pos (by linarith) hRpos) hM
  have hz : 0 < z := by unfold zc at hz1; linarith
  rw [(reduction hn h hx hx' hb hg hz hR).2.1, ← hRdef]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n + 1 : ℝ) - R * n - R * z < 0 := by
    have h1 : (1 - R) / R * (n + 1) < z - 1 := by unfold zc at hz1; linarith
    have h2 := mul_lt_mul_of_pos_left h1 hRpos
    have h3 : R * ((1 - R) / R * (n + 1)) = (n + 1) * (1 - R) := by field_simp
    linarith
  have hRz : 1 < R * z := by
    have : R * n < n := by
      have := mul_lt_mul_of_pos_right hR (show (0 : ℝ) < n by linarith)
      linarith
    linarith
  set s := (1 - ((n : ℝ) + 1) * x) ^ 2 with hs
  have hnx : (n : ℝ) * x ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hx'; linarith
  have h2x : 2 * x ≤ n * x := mul_le_mul_of_nonneg_right hn' hx.le
  have hs1 : s < 1 := by
    have : 0 < ((n : ℝ) + 1) * x * (2 - (n + 1) * x) :=
      mul_pos (mul_pos (by linarith) hx) (by linarith)
    have e : 1 - s = ((n : ℝ) + 1) * x * (2 - (n + 1) * x) := by rw [hs]; ring
    linarith
  have hs0 : 0 ≤ s := sq_nonneg _
  have e : f n x R z = (1 - s) * ((n + 1) - R * n - R * z)
      + s * ((n + 1) * (1 - R) * (1 - R * z)) := by rw [f, ← hs]; ring
  have h1 : (n + 1 : ℝ) * (1 - R) * (1 - R * z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hM.le (by linarith)) (by linarith)
  rw [e]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) h0)
    (mul_nonpos_of_nonneg_of_nonpos hs0 h1)

/-! ### The hypotheses can be met -/

/-- The star network is a flux matrix for every admissible `x`. -/
def star (n : ℕ) (x : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => ℝ)
      (Fin.lastCases (motive := fun _ => ℝ) (1 - n * x) (fun _ => x) j)
      (fun i' => Fin.lastCases (motive := fun _ => ℝ) x
        (fun j' => if i' = j' then 1 - x else 0) j) i

lemma isFlux_star (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hnx : n * x ≤ 1) :
    IsFlux n x (star n x) where
  symm i j := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [star, eq_comm]
  nonneg i j := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [star, hx, hnx]
    split <;> linarith
  row i := by
    induction i using Fin.lastCases <;> rw [Fin.sum_univ_castSucc] <;> simp [star]
  hub i := by simp [star]

/-- The star-cycle matrix, formula (31), for `M = 5` and flux `1/4`. -/
noncomputable def cyc5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1/4, 1/4, 0,   1/4, 1/4;
     1/4, 1/4, 1/4, 0,   1/4;
     0,   1/4, 1/4, 1/4, 1/4;
     1/4, 0,   1/4, 1/4, 1/4;
     1/4, 1/4, 1/4, 1/4, 0]

lemma isFlux_cyc5 : IsFlux 4 (1/4) cyc5 where
  symm i j := by fin_cases i <;> fin_cases j <;> simp [cyc5]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [cyc5]
  row i := by fin_cases i <;> simp [cyc5, Fin.sum_univ_succ] <;> norm_num
  hub i := by fin_cases i <;> simp [cyc5, Fin.last]

/-- The open interval of Conjectures 1 to 4 misses the end point `1/(M-1)`: all hypotheses of
Conjecture 1 hold, `x` is outside the interval, and still `R0 < 1`. -/
theorem literal_wording_fails :
    IsFlux 4 (1/4) cyc5 ∧
    1 / ((1:ℝ)/2 / 1) < 5/2 ∧ (5:ℝ)/2 < zc 4 (1/2 / 1) ∧
    (1:ℝ)/4 ∉ Set.Ioo (max 0 (1/5 - phi 4 (1/2 / 1) (5/2)))
      (min (1/4) (1/5 + phi 4 (1/2 / 1) (5/2))) ∧
    R0 (ngm cyc5 (beta 4 (1/2) (5/2)) 1) < 1 := by
  refine ⟨isFlux_cyc5, by norm_num, by norm_num [zc], ?_, ?_⟩
  · intro h
    exact lt_irrefl _ (lt_of_lt_of_le h.2 (min_le_left _ _))
  · rw [(reduction (n := 4) (by norm_num) isFlux_cyc5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1]
    norm_num [f]

/-! ### The open interval at the end point, for every outer pattern -/

/-- For `M = 5`, `x = 1/4`, `R = 1/2`, `z = 5/2` and any outer links: the hypotheses of the
conjectures hold, `x` is outside the open interval, and still `R0 < 1`. -/
theorem open_interval_fails {Phi : Matrix (Fin 5) (Fin 5) ℝ} (h : IsFlux 4 (1/4) Phi) :
    1 / ((1:ℝ)/2 / 1) < 5/2 ∧ (5:ℝ)/2 < zc 4 (1/2 / 1) ∧
    (1:ℝ)/4 ∉ Set.Ioo (max 0 (1/5 - phi 4 (1/2 / 1) (5/2)))
      (min (1/4) (1/5 + phi 4 (1/2 / 1) (5/2))) ∧
    R0 (ngm Phi (beta 4 (1/2) (5/2)) 1) < 1 := by
  refine ⟨by norm_num, by norm_num [zc], ?_, ?_⟩
  · intro hm
    exact lt_irrefl _ (lt_of_lt_of_le hm.2 (min_le_left _ _))
  · rw [(reduction (n := 4) (by norm_num) h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1]
    norm_num [f]

/-- The matrix of formula (35) for `M = 5` with all fluxes `1/4`. -/
noncomputable def pairs5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1/2, 1/4, 0,   0,   1/4;
     1/4, 1/2, 0,   0,   1/4;
     0,   0,   1/2, 1/4, 1/4;
     0,   0,   1/4, 1/2, 1/4;
     1/4, 1/4, 1/4, 1/4, 0]

lemma isFlux_pairs5 : IsFlux 4 (1/4) pairs5 where
  symm i j := by fin_cases i <;> fin_cases j <;> simp [pairs5]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [pairs5]
  row i := by fin_cases i <;> simp [pairs5, Fin.sum_univ_succ] <;> norm_num
  hub i := by fin_cases i <;> simp [pairs5, Fin.last]

/-- The fully connected network with `M = 5` and all fluxes `1/4`. -/
noncomputable def complete5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,   1/4, 1/4, 1/4, 1/4;
     1/4, 0,   1/4, 1/4, 1/4;
     1/4, 1/4, 0,   1/4, 1/4;
     1/4, 1/4, 1/4, 0,   1/4;
     1/4, 1/4, 1/4, 1/4, 0]

lemma isFlux_complete5 : IsFlux 4 (1/4) complete5 where
  symm i j := by fin_cases i <;> fin_cases j <;> simp [complete5]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [complete5]
  row i := by fin_cases i <;> simp [complete5, Fin.sum_univ_succ] <;> norm_num
  hub i := by fin_cases i <;> simp [complete5, Fin.last]

theorem pairs_wording_fails :
    IsFlux 4 (1/4) pairs5 ∧
    (1:ℝ)/4 ∉ Set.Ioo (max 0 (1/5 - phi 4 (1/2 / 1) (5/2)))
      (min (1/4) (1/5 + phi 4 (1/2 / 1) (5/2))) ∧
    R0 (ngm pairs5 (beta 4 (1/2) (5/2)) 1) < 1 :=
  ⟨isFlux_pairs5, (open_interval_fails isFlux_pairs5).2.2⟩

theorem complete_wording_fails :
    IsFlux 4 (1/4) complete5 ∧
    (1:ℝ)/4 ∉ Set.Ioo (max 0 (1/5 - phi 4 (1/2 / 1) (5/2)))
      (min (1/4) (1/5 + phi 4 (1/2 / 1) (5/2))) ∧
    R0 (ngm complete5 (beta 4 (1/2) (5/2)) 1) < 1 :=
  ⟨isFlux_complete5, (open_interval_fails isFlux_complete5).2.2⟩

/-- The hypotheses of `threshold_middle` can be met: a star network with `R0 < 1`. -/
theorem star_example :
    IsFlux 4 (1/5) (star 4 (1/5)) ∧
    1 / ((1:ℝ)/2 / 1) < 5/2 ∧ (5:ℝ)/2 < zc 4 (1/2 / 1) ∧
    R0 (ngm (star 4 (1/5)) (beta 4 (1/2) (5/2)) 1) < 1 := by
  have h : IsFlux 4 (1/5) (star 4 (1/5)) :=
    isFlux_star 4 (1/5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h, by norm_num, by norm_num [zc], ?_⟩
  rw [(reduction (n := 4) (by norm_num) h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num [f]

end AppliedTheorems.MetapopulationThreshold
