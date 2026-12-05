import Cartan.Lib.RoundFirstVariation
import Cartan.Lib.RoundSphereDiffeo

/-!
Shared facts for the stationarity criterion of closed round hypersurfaces.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric Manifold
open scoped ContDiff InnerProductSpace ENNReal NNReal Manifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

theorem exists_normalAt {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)}
    {D : Set (Space n)} {b : Space n} :
    ∃ ν, NormalAt (⟨X, b⟩ : Patch n (n + 2)) ν := by
  let v : Fin (n + 1) → Space (n + 2) := Fin.cons (X b) (fun i => first X b i)
  set L := Submodule.span ℝ (range v)
  have hL : Module.finrank ℝ L ≤ n + 1 := (finrank_range_le_card v).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Lᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hperp : ∀ j, ⟪v j, w⟫_ℝ = 0 := fun j =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self j)) hwL
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · show ⟪X b, ‖w‖⁻¹ • w⟫_ℝ = 0
    have := hperp 0
    simp only [v, Fin.cons_zero] at this
    rw [inner_smul_right, this, mul_zero]
  · intro i
    show ⟪first X b i, ‖w‖⁻¹ • w⟫_ℝ = 0
    have := hperp i.succ
    simp only [v, Fin.cons_succ] at this
    rw [inner_smul_right, this, mul_zero]

theorem meanCurvature_chart' {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)}
    {D : Set (Space n)} {b : Space n} (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S)
    (hpar : ParametrizesOn S X D) (hb : b ∈ D) {y : Space (n + 2)} (hy : y ∈ S) (hXb : X b = y)
    {ν : Space (n + 2)} (hν : NormalAt (⟨X, b⟩ : Patch n (n + 2)) ν) :
    meanCurvature S y hy = mean X b ν • ν - (n : ℝ) • y := by
  subst hXb
  exact meanCurvature_chart hsph hS hpar hb hy hν

theorem inner_self_meanCurvature {n : ℕ} {S : Set (Space (n + 2))} (hsph : ∀ y ∈ S, ‖y‖ = 1)
    (hS : IsCompact S) (hreg : Regular n S) {y : Space (n + 2)} (hy : y ∈ S) :
    ⟪y, meanCurvature S y hy⟫_ℝ = -(n : ℝ) := by
  obtain ⟨hXb, D, hbD, hpar⟩ := patchAt_spec hreg hy
  obtain ⟨ν, hν⟩ := exists_normalAt (n := n) (S := S) (X := (patchAt n S y).chart)
    (D := D) (b := (patchAt n S y).base)
  rw [meanCurvature_chart' hsph hS hpar hbD hy hXb hν]
  have h1 : ⟪y, ν⟫_ℝ = 0 := by rw [← hXb]; exact hν.2.1
  have h2 : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hsph y hy]; norm_num
  rw [inner_sub_right, inner_smul_right, inner_smul_right, h1, h2]
  ring

theorem meanCurvature_of_minimal {n : ℕ} {S : Set (Space (n + 2))} (hsph : ∀ y ∈ S, ‖y‖ = 1)
    (hS : IsCompact S) (hreg : Regular n S) (hmin : Minimal n S) {y : Space (n + 2)} (hy : y ∈ S) :
    meanCurvature S y hy = -(n : ℝ) • y := by
  obtain ⟨hXb, D, hbD, hpar⟩ := patchAt_spec hreg hy
  obtain ⟨ν, hν⟩ := exists_normalAt (n := n) (S := S) (X := (patchAt n S y).chart)
    (D := D) (b := (patchAt n S y).base)
  rw [meanCurvature_chart' hsph hS hpar hbD hy hXb hν]
  have := hmin y (patchAt n S y) (patchAt_spec hreg hy) ν hν
  rw [this, zero_smul, zero_sub, neg_smul]

/-! ### Measures of surfaces and their images -/

theorem area_eq_muH {k : ℕ} (s : Set (Cartan.Sphere (k + 5))) :
    Cartan.area s = (μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6))) (Subtype.val '' s) := by
  unfold Cartan.area
  rw [cast_dim]
  exact muH_sphere_image (k + 5) _ (by positivity) s

theorem muHE_apply_eq {N : ℕ} (d : ℕ) (s : Set (Space N)) :
    (μHE[d] : Measure (Space N)) s = (hFactor d : ℝ≥0∞) * (μH[d] : Measure (Space N)) s := by
  rw [muHE_eq d, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

theorem muH_pos_of_muHE_pos {N : ℕ} {d : ℕ} {s : Set (Space N)}
    (h : 0 < (μHE[d] : Measure (Space N)) s) : 0 < ((μH[d] : Measure (Space N)) s) := by
  rw [muHE_apply_eq] at h
  exact pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h

theorem muH_lt_top_of_muHE {N : ℕ} {d : ℕ} {s : Set (Space N)}
    (h : (μHE[d] : Measure (Space N)) s < ⊤) : (μH[d] : Measure (Space N)) s < ⊤ := by
  rw [muHE_apply_eq] at h
  have hc : (hFactor d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hFactor_ne_zero d
  exact lt_top_iff_ne_top.2 fun htop => by
    rw [htop, ENNReal.mul_top hc] at h; exact lt_irrefl _ h

theorem image_sphere_map {m : ℕ} (F : Cartan.Sphere m → Cartan.Sphere m)
    (G : Space (m + 1) → Space (m + 1)) (hFG : ∀ x : Cartan.Sphere m, (F x : Space (m + 1)) = G x)
    (s : Set (Cartan.Sphere m)) : Subtype.val '' (F '' s) = G '' (Subtype.val '' s) := by
  rw [image_image, image_image]
  exact image_congr fun x _ => hFG x

/-! ### Calculus helpers -/

theorem inner_deriv_of_norm_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {γ' : E} (hγ : HasDerivAt γ γ' 0) (hn : ∀ t, ‖γ t‖ = 1) : ⟪γ', γ 0⟫_ℝ = 0 := by
  have h1 := hγ.inner ℝ hγ
  have h2 : HasDerivAt (fun t => ⟪γ t, γ t⟫_ℝ) 0 0 := by
    have : (fun t => ⟪γ t, γ t⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext t; rw [real_inner_self_eq_norm_sq, hn t]; norm_num
    rw [this]; exact hasDerivAt_const _ _
  have h3 := h1.unique h2
  have h4 := real_inner_comm (γ 0) γ'
  linarith

theorem initialVelocity_eq {N : ℕ} {φ : ℝ → Space N → Space N}
    (hφ : ContDiff ℝ ∞ (fun q : ℝ × Space N => φ q.1 q.2)) (y : Space N) :
    HasDerivAt (fun t => φ t y) (fderiv ℝ (fun q : ℝ × Space N => φ q.1 q.2) (0, y) (1, 0)) 0 := by
  have hd : HasFDerivAt (fun q : ℝ × Space N => φ q.1 q.2)
      (fderiv ℝ (fun q : ℝ × Space N => φ q.1 q.2) (0, y)) ((fun t : ℝ => (t, y)) 0) :=
    (hφ.differentiable (by simp) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : Space N)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
  exact hd.comp_hasDerivAt 0 hl

theorem initialVelocity_contDiff {N : ℕ} {φ : ℝ → Space N → Space N}
    (hφ : ContDiff ℝ ∞ (fun q : ℝ × Space N => φ q.1 q.2)) :
    ContDiff ℝ ∞ (initialVelocity φ) := by
  have : initialVelocity φ = fun y => fderiv ℝ (fun q : ℝ × Space N => φ q.1 q.2) (0, y) (1, 0) := by
    funext y
    exact (initialVelocity_eq hφ y).deriv
  rw [this]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (fun q : ℝ × Space N => φ q.1 q.2)) :=
    hφ.fderiv_right (by simp)
  exact (h1.comp (contDiff_prodMk_right 0)).clm_apply contDiff_const

theorem initialVelocity_of_fixed {N : ℕ} {φ : ℝ → Space N → Space N} {y : Space N}
    (h : ∀ t, φ t y = y) : initialVelocity φ y = 0 := by
  unfold initialVelocity
  simp [h]

end Cartan.RoundVar
