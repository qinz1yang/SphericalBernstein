import Cartan.Lib.NormalGraphJacobiTime
import Cartan.Lib.NormalGraphElliptic
import Cartan.Lib.NormalTubeLocal

/-!
The linearization of the normal graph mean curvature at the center is the spherical Jacobi
operator.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

theorem fderiv_const_mul_fun (t : ℝ) (u : Space n → ℝ) (b : Space n) :
    fderiv ℝ (fun b => t * u b) b = t • fderiv ℝ u b := by
  have : (fun b => t * u b) = t • u := rfl
  rw [this, fderiv_const_smul_field]
  rfl

theorem first_const_mul (t : ℝ) (u : Space n → ℝ) (b : Space n) (i : Fin n) :
    first (fun b => t * u b) b i = t * first u b i := by
  simp [first, fderiv_const_mul_fun]

theorem second_const_mul (t : ℝ) (u : Space n → ℝ) (b : Space n) (i j : Fin n) :
    second (fun b => t * u b) b i j = t * second u b i j := by
  unfold second
  simp_rw [first_const_mul]

namespace IsNormalChart

variable {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)} {X : Space n → Space (n + 2)}
  {U : Set (Space n)} (h : IsNormalChart P N X U)
include h

theorem metric_isUnit_det {y : Space n} (hy : y ∈ U) : IsUnit (metric X y).det := by
  have hli : LinearIndependent ℝ (fun i => first X y i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv : fderiv ℝ X y (∑ i, c i • axis i) = 0 := by
      simp only [map_sum, map_smul]; exact hc
    have h0 := h.injective_fderiv hy (hv.trans (map_zero _).symm)
    intro i
    have := congrArg (fun w : Space n => w i) h0
    simpa [sum_axis_apply] using this
  have hg : (metric X y).PosDef := by
    have : metric X y = Matrix.gram ℝ (fun i => first X y i) := by ext i j; rfl
    rw [this]; exact Matrix.posDef_gram_of_linearIndependent hli
  exact (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit

/-- A vector orthogonal to the point and to the normal is tangent. -/
theorem eq_tangentPart {y : Space n} (hy : y ∈ U) (w : Space (n + 2)) (hwx : ⟪w, X y⟫_ℝ = 0)
    (hwν : ⟪w, N (X y)⟫_ℝ = 0) : w = tangentPart X y w := by
  have hdet := h.metric_isUnit_det hy
  set r := w - tangentPart X y w with hr
  have hrX : ∀ k, ⟪r, first X y k⟫_ℝ = 0 := by
    intro k
    rw [hr, inner_sub_left, inner_tangentPart_first X y hdet w k, real_inner_comm]; ring
  have htx : ⟪tangentPart X y w, X y⟫_ℝ = 0 := by
    unfold tangentPart; rw [sum_inner]
    exact Finset.sum_eq_zero fun k _ => by
      rw [inner_smul_left]; simp [first, h.inner_dX_X hy]
  have htν : ⟪tangentPart X y w, N (X y)⟫_ℝ = 0 := by
    unfold tangentPart; rw [sum_inner]
    exact Finset.sum_eq_zero fun k _ => by
      rw [inner_smul_left]; simp [first, h.inner_dX_N hy]
  have hrx : ⟪r, X y⟫_ℝ = 0 := by rw [hr, inner_sub_left, hwx, htx]; ring
  have hrν : ⟪r, N (X y)⟫_ℝ = 0 := by rw [hr, inner_sub_left, hwν, htν]; ring
  obtain ⟨⟨v, b, c⟩, hz⟩ := h.frameMap_surjective hy r
  rw [frameMap_apply] at hz
  have hrr : ⟪r, r⟫_ℝ = 0 := by
    have e : ⟪r, r⟫_ℝ = ⟪r, fderiv ℝ X y v + b • N (X y) + c • X y⟫_ℝ := by rw [hz]
    rw [e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hrν, hrx,
      clm_apply_eq_sum, inner_sum]
    simp only [inner_smul_right]
    simp [first] at hrX
    simp [hrX]
  have : r = 0 := by
    rw [real_inner_self_eq_norm_sq] at hrr
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg r])
  exact (sub_eq_zero.mp this)

theorem inner_firstN_firstN {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    ⟪first (N ∘ X) y i, first (N ∘ X) y j⟫_ℝ =
      (secondForm X y (N (X y)) * (metric X y)⁻¹ * secondForm X y (N (X y))) i j := by
  set G := (metric X y)⁻¹
  set B := secondForm X y (N (X y))
  have hdet := h.metric_isUnit_det hy
  have hNx : ⟪first (N ∘ X) y i, X y⟫_ℝ = 0 := h.inner_dN_X hy (axis i)
  have hNν : ⟪first (N ∘ X) y i, N (X y)⟫_ℝ = 0 := h.inner_dN_N hy (axis i)
  have ht := h.eq_tangentPart hy _ hNx hNν
  have hNX : ∀ a b, ⟪first (N ∘ X) y a, first X y b⟫_ℝ = -B a b := by
    intro a b
    rw [h.inner_firstN_firstX hy a b, real_inner_comm]; rfl
  have hB : ∀ a b, B a b = B b a := by
    intro a b; simp only [B, secondForm]; rw [h.secondX_symm hy]
  have hG : ∀ a b, G a b = G b a := fun a b => metric_inv_symm X y a b
  rw [ht]
  unfold tangentPart tangentCoeffs
  rw [sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm, hNX j k, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_comm, hNX i l, hB j k]
  have := hG k l
  simp only [G] at this
  rw [this]
  ring

end IsNormalChart

theorem trace_mul_sum (M K : Matrix (Fin n) (Fin n) ℝ) :
    (M * K).trace = ∑ i, ∑ j, M i j * K j i := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem sum_sum_symm {G : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i j, G i j = G j i)
    (f : Fin n → Fin n → ℝ) : ∑ i, ∑ j, G i j * f j i = ∑ i, ∑ j, G i j * f i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hG]

/-- The jets of a chart, its normal and a height at a point. -/
def jetsAt (X Nc : Space n → Space (n + 2)) (u : Space n → ℝ) (y : Space n) :
    JetData (Space (n + 2)) n :=
  ⟨X y, Nc y, first X y, first Nc y, second X y, second Nc y, u y, first u y, second u y⟩

theorem graphTrace_eq_H {X Nc : Space n → Space (n + 2)} {u : Space n → ℝ} {y : Space n}
    (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y) (hu : ContDiffAt ℝ 2 u y) (t : ℝ) :
    graphTrace X Nc (fun b => t * u b) y = (jetsAt X Nc u y).H t := by
  have hut : ContDiffAt ℝ 2 (fun b => t * u b) y := contDiffAt_const.mul hu
  have hfirst : ∀ j, first (graphChart X Nc (fun b => t * u b)) y j = (jetsAt X Nc u y).A j t := by
    intro j
    rw [first_graphChart (hX.differentiableAt (by simp)) (hN.differentiableAt (by simp))
      (hut.differentiableAt (by simp)), first_const_mul]
    simp [JetData.A, JetData.D, jetsAt, normalDirection]
  have hfirst' : first (graphChart X Nc (fun b => t * u b)) y = fun j => (jetsAt X Nc u y).A j t :=
    funext hfirst
  have hsecond : ∀ i j, second (graphChart X Nc (fun b => t * u b)) y i j =
      (jetsAt X Nc u y).S i j t := by
    intro i j
    rw [second_graphChart hX hN hut, first_const_mul, first_const_mul, second_const_mul]
    simp [JetData.S, JetData.D, jetsAt, normalDirection]
  have hray : normalDirection (X y) (Nc y) ((fun b => t * u b) y) = (jetsAt X Nc u y).D t := by
    simp [JetData.D, jetsAt, normalDirection]
  have hmetric : metric (graphChart X Nc (fun b => t * u b)) y = (jetsAt X Nc u y).gm t := by
    ext i j; simp [metric, JetData.gm, hfirst]
  have hsf : ∀ w, secondForm (graphChart X Nc (fun b => t * u b)) y w =
      Matrix.of fun i j => ⟪(jetsAt X Nc u y).S i j t, w⟫_ℝ := by
    intro w; ext i j; simp [secondForm, hsecond]
  have htp : ∀ w, tangentPart (graphChart X Nc (fun b => t * u b)) y w =
      ∑ k, (((jetsAt X Nc u y).gm t)⁻¹ *ᵥ fun c => ⟪(jetsAt X Nc u y).A c t, w⟫_ℝ) k •
        (jetsAt X Nc u y).A k t := by
    intro w
    simp only [tangentPart, tangentCoeffs, hmetric, hfirst']
  have hnormal : graphNormal X Nc (fun b => t * u b) y = (jetsAt X Nc u y).nu t := by
    simp only [graphNormal, hray, htp]
    rfl
  simp only [graphTrace, mean, shape, hmetric, hnormal, hsf]
  rfl

namespace IsNormalChart

variable {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)} {X : Space n → Space (n + 2)}
  {U : Set (Space n)} (h : IsNormalChart P N X U)
include h

theorem Hd_eq_jacobi {y : Space n} (hy : y ∈ U) (u : Space n → ℝ) :
    (jetsAt X (N ∘ X) u y).Hd = jacobi X y (N (X y)) u := by
  set G := (metric X y)⁻¹ with hGdef
  set B := secondForm X y (N (X y)) with hBdef
  set u0 := u y
  have hdet := h.metric_isUnit_det hy
  have hB : ∀ a b, B a b = B b a := by
    intro a b; simp only [B, secondForm]; rw [h.secondX_symm hy]
  have hG : ∀ a b, G a b = G b a := fun a b => metric_inv_symm X y a b
  have hNX : ∀ a b, ⟪first (N ∘ X) y a, first X y b⟫_ℝ = -B a b := by
    intro a b
    rw [h.inner_firstN_firstX hy a b, real_inner_comm]; rfl
  have hXN : ∀ a b, ⟪first X y a, first (N ∘ X) y b⟫_ℝ = -B b a := by
    intro a b; rw [real_inner_comm, hNX]
  have hXν : ∀ a, ⟪first X y a, N (X y)⟫_ℝ = 0 := h.inner_first_N hy
  have hνX : ∀ a, ⟪N (X y), first X y a⟫_ℝ = 0 := fun a => by rw [real_inner_comm]; exact hXν a
  have hNν : ∀ a, ⟪first (N ∘ X) y a, N (X y)⟫_ℝ = 0 := fun a => h.inner_dN_N hy (axis a)
  have hXx : ∀ a, ⟪first X y a, X y⟫_ℝ = 0 := fun a => h.inner_dX_X hy (axis a)
  have hνν : ⟪N (X y), N (X y)⟫_ℝ = 1 := h.inner_N_N hy
  have hXsx : ∀ a b, ⟪second X y a b, X y⟫_ℝ = -metric X y a b := fun a b =>
    h.inner_secondX_X hy a b
  have hNsν : ∀ a b, ⟪second (N ∘ X) y a b, N (X y)⟫_ℝ = -(B * G * B) a b := by
    intro a b; rw [h.inner_secondN_N hy, h.inner_firstN_firstN hy]
  -- the pieces of the derivative
  have hgd : (jetsAt X (N ∘ X) u y).gd = -(2 * u0) • B := by
    ext a b
    simp only [JetData.gd, JetData.Ad, jetsAt, Function.comp_apply, Matrix.of_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Matrix.smul_apply, smul_eq_mul, hXN, hNX, hXν, hνX]
    rw [hB b a]; ring
  have hwd : (jetsAt X (N ∘ X) u y).wd = first u y := by
    funext c
    simp only [JetData.wd, JetData.Ad, jetsAt, Function.comp_apply, inner_add_left, inner_smul_left,
      inner_smul_right, inner_neg_right, RCLike.conj_to_real, hXx, hNν, hνν]
    ring
  have hGi : (jetsAt X (N ∘ X) u y).Gi = G := rfl
  have hPrd : (jetsAt X (N ∘ X) u y).Prd = -u0 • X y - ∑ k, (G *ᵥ first u y) k • first X y k := by
    simp only [JetData.Prd, hwd, hGi]; rfl
  have hC : ∀ a b, ⟪second X y a b, (jetsAt X (N ∘ X) u y).Prd⟫_ℝ =
      u0 * metric X y a b - ∑ k, (G *ᵥ first u y) k * ⟪second X y a b, first X y k⟫_ℝ := by
    intro a b
    rw [hPrd, inner_sub_right, inner_smul_right, inner_sum, hXsx]
    simp only [inner_smul_right]
    ring
  have hD : ∀ a b, ⟪(jetsAt X (N ∘ X) u y).Sd a b, (jetsAt X (N ∘ X) u y).ν⟫_ℝ =
      -u0 * (B * G * B) a b + second u y a b := by
    intro a b
    simp only [JetData.Sd, jetsAt, Function.comp_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hNν, hνν]
    rw [hNsν]; ring
  have hE : ∀ a b, ⟪(jetsAt X (N ∘ X) u y).Xs a b, (jetsAt X (N ∘ X) u y).ν⟫_ℝ = B a b := by
    intro a b; rfl
  have hGgdG : -((jetsAt X (N ∘ X) u y).Gi * (jetsAt X (N ∘ X) u y).gd *
      (jetsAt X (N ∘ X) u y).Gi) = (2 * u0) • (G * B * G) := by
    rw [hgd, hGi, Matrix.mul_smul, Matrix.smul_mul, neg_smul, neg_neg]
  have hpt : ∀ i j, (-((jetsAt X (N ∘ X) u y).Gi * (jetsAt X (N ∘ X) u y).gd *
      (jetsAt X (N ∘ X) u y).Gi)) i j * ⟪(jetsAt X (N ∘ X) u y).Xs j i, (jetsAt X (N ∘ X) u y).ν⟫_ℝ +
      (jetsAt X (N ∘ X) u y).Gi i j * (⟪(jetsAt X (N ∘ X) u y).Xs j i, (jetsAt X (N ∘ X) u y).Prd⟫_ℝ +
        ⟪(jetsAt X (N ∘ X) u y).Sd j i, (jetsAt X (N ∘ X) u y).ν⟫_ℝ) =
      2 * u0 * ((G * B * G) i j * B j i) + u0 * (G i j * metric X y j i) -
        u0 * (G i j * (B * G * B) j i) +
        G i j * (second u y j i - ∑ k, (G *ᵥ first u y) k * ⟪second X y j i, first X y k⟫_ℝ) := by
    intro i j
    rw [hGgdG, hE, hD, hGi]
    have := hC j i
    simp only [jetsAt] at this ⊢
    rw [this, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold JetData.Hd
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← trace_mul_sum, ← trace_mul_sum, ← trace_mul_sum]
  have h1 : (G * metric X y).trace = n := by
    have : G * metric X y = 1 := Matrix.nonsing_inv_mul _ hdet
    rw [this, Matrix.trace_one, Fintype.card_fin]
  have hsh : shape X y (N (X y)) = G * B := rfl
  have h2 : (G * B * G * B).trace = (shape X y (N (X y)) * shape X y (N (X y))).trace := by
    rw [hsh]; simp only [Matrix.mul_assoc]
  have h3 : (G * (B * G * B)).trace = (shape X y (N (X y)) * shape X y (N (X y))).trace := by
    rw [hsh]; simp only [Matrix.mul_assoc]
  have h4 : ∑ i, ∑ j, G i j * (second u y j i -
      ∑ k, (G *ᵥ first u y) k * ⟪second X y j i, first X y k⟫_ℝ) = laplace X y u := by
    rw [sum_sum_symm hG (fun a b => second u y a b -
      ∑ k, (G *ᵥ first u y) k * ⟪second X y a b, first X y k⟫_ℝ)]
    unfold laplace tangentCoeffs
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hG b a, real_inner_comm]
    ring
  rw [h1, h2, h3, h4]
  unfold jacobi
  simp only
  ring

/-- The linearization of the graph mean curvature is the Jacobi operator. -/
theorem hasDerivAt_graphTrace {y : Space n} (hy : y ∈ U) {u : Space n → ℝ}
    (hu : ContDiffAt ℝ 2 u y) :
    HasDerivAt (fun t => graphTrace X (N ∘ X) (fun b => t * u b) y) (jacobi X y (N (X y)) u) 0 := by
  have hX2 : ContDiffAt ℝ 2 X y := (h.contDiffAt_X hy).of_le (by simp)
  have hN2 : ContDiffAt ℝ 2 (N ∘ X) y := (h.contDiffAt_N hy).of_le (by simp)
  have e : (fun t => graphTrace X (N ∘ X) (fun b => t * u b) y) = (jetsAt X (N ∘ X) u y).H :=
    funext (graphTrace_eq_H hX2 hN2 hu)
  rw [e, ← h.Hd_eq_jacobi hy u]
  exact (jetsAt X (N ∘ X) u y).hasDerivAt_H (h.metric_isUnit_det hy) (h.inner_first_N hy)
    (h.norm_N hy) (h.inner_X_N hy)

end IsNormalChart

end Cartan.NormalTube
