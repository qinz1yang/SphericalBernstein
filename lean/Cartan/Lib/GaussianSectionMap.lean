import Cartan.Lib.GaussianSectionTransition
import Cartan.Lib.NormalTubeLocal

/-!
The affine Gaussian map `p ↦ (√3 / y) x` from the open upper hemisphere of `S⁶` onto `ℝ⁶`, its
inverse, and the regularity of the Gaussian image of a regular surface.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round

/-- The horizontal block as a continuous linear map. -/
def horizontalL : Space 7 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := horizontal
      map_add' := fun p q => by ext i; simp [horizontal]
      map_smul' := fun c p => by ext i; simp [horizontal] }

/-- The axial coordinate as a continuous linear map. -/
def axialL : Space 7 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := axial
      map_add' := fun p q => by simp [axial]
      map_smul' := fun c p => by simp [axial] }

@[simp] theorem horizontalL_apply (p : Space 7) : horizontalL p = horizontal p := rfl

@[simp] theorem axialL_apply (p : Space 7) : axialL p = axial p := rfl

theorem horizontal_add (p q : Space 7) : horizontal (p + q) = horizontal p + horizontal q :=
  horizontalL.map_add p q

theorem horizontal_smul (c : ℝ) (p : Space 7) : horizontal (c • p) = c • horizontal p :=
  horizontalL.map_smul c p

theorem axial_add (p q : Space 7) : axial (p + q) = axial p + axial q := axialL.map_add p q

theorem axial_smul (c : ℝ) (p : Space 7) : axial (c • p) = c * axial p := axialL.map_smul c p

theorem inner_split (p q : Space 7) :
    ⟪p, q⟫_ℝ = ⟪horizontal p, horizontal q⟫_ℝ + axial p * axial q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, horizontal, axial]
  rw [Fin.sum_univ_castSucc]
  ring

theorem norm_sq_split (p : Space 7) : ‖p‖ ^ 2 = ‖horizontal p‖ ^ 2 + axial p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_split]; ring

@[simp] theorem horizontal_appendReal (v : Space 6) (t : ℝ) : horizontal (appendReal v t) = v := by
  ext i; simp only [horizontal, appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]

@[simp] theorem axial_appendReal (v : Space 6) (t : ℝ) : axial (appendReal v t) = t := by
  simp only [axial, appendReal, PiLp.toLp_apply, Fin.snoc_last]

theorem appendReal_apply_last (v : Space 6) (t : ℝ) : appendReal v t (Fin.last 6) = t :=
  axial_appendReal v t

theorem appendReal_apply_castSucc (v : Space 6) (t : ℝ) (j : Fin 6) :
    appendReal v t j.castSucc = v j := by
  simp only [appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]

theorem appendReal_horizontal_axial (p : Space 7) : appendReal (horizontal p) (axial p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [appendReal_apply_last]; rfl
  · rw [appendReal_apply_castSucc]; rfl

theorem appendReal_ext {v : Space 6} {t : ℝ} {p : Space 7} (hv : v = horizontal p)
    (ht : t = axial p) : appendReal v t = p := by
  rw [hv, ht, appendReal_horizontal_axial]

theorem eq_of_split {p q : Space 7} (hh : horizontal p = horizontal q) (ha : axial p = axial q) :
    p = q := by
  rw [← appendReal_horizontal_axial p, hh, ha, appendReal_horizontal_axial]

theorem inner_axis_last (p : Space 7) : ⟪p, axis (Fin.last 6)⟫_ℝ = axial p := by
  simp [axis, axial, EuclideanSpace.inner_single_right]

/-- The affine Gaussian map. -/
def gaussMap (p : Space 7) : Space 6 := (Real.sqrt 3 / axial p) • horizontal p

/-- Its inverse onto the upper hemisphere. -/
def gaussInv (v : Space 6) : Space 7 :=
  (Real.sqrt (‖v‖ ^ 2 + 3))⁻¹ • appendReal v (Real.sqrt 3)

theorem gaussianImage_eq (surface : Set (Cartan.Sphere 6)) :
    Cartan.Axial.gaussianImage surface = gaussMap '' Cartan.Axial.positivePart surface := rfl

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem gaussInv_gaussMap {p : Space 7} (hp : ‖p‖ = 1) (hy : 0 < axial p) :
    gaussInv (gaussMap p) = p := by
  have hsplit := norm_sq_split p
  rw [hp] at hsplit
  have hnorm : ‖gaussMap p‖ ^ 2 + 3 = (Real.sqrt 3 / axial p) ^ 2 := by
    rw [gaussMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, sqrt3_sq]
    have : ‖horizontal p‖ ^ 2 = 1 - axial p ^ 2 := by linarith
    rw [this]; field_simp; ring
  have hc : 0 < Real.sqrt 3 / axial p := div_pos sqrt3_pos hy
  rw [gaussInv, hnorm, Real.sqrt_sq hc.le]
  apply eq_of_split
  · rw [horizontal_smul, horizontal_appendReal, gaussMap, smul_smul]
    have : (Real.sqrt 3 / axial p)⁻¹ * (Real.sqrt 3 / axial p) = 1 := inv_mul_cancel₀ hc.ne'
    rw [this, one_smul]
  · rw [axial_smul, axial_appendReal]
    field_simp

theorem norm_gaussInv_sq (v : Space 6) : ‖gaussInv v‖ ^ 2 = 1 := by
  have h3 : 0 < ‖v‖ ^ 2 + 3 := by positivity
  rw [norm_sq_split, gaussInv, horizontal_smul, axial_smul, horizontal_appendReal,
    axial_appendReal, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt h3.le, sqrt3_sq]
  field_simp

theorem norm_gaussInv (v : Space 6) : ‖gaussInv v‖ = 1 := by
  have := norm_gaussInv_sq v
  have h0 : 0 ≤ ‖gaussInv v‖ := norm_nonneg _
  nlinarith

theorem axial_gaussInv (v : Space 6) : axial (gaussInv v) = Real.sqrt 3 / Real.sqrt (‖v‖ ^ 2 + 3) := by
  rw [gaussInv, axial_smul, axial_appendReal]; ring

theorem axial_gaussInv_pos (v : Space 6) : 0 < axial (gaussInv v) := by
  rw [axial_gaussInv]
  exact div_pos sqrt3_pos (Real.sqrt_pos.mpr (by positivity))

theorem gaussMap_gaussInv (v : Space 6) : gaussMap (gaussInv v) = v := by
  have hr : 0 < Real.sqrt (‖v‖ ^ 2 + 3) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussMap, axial_gaussInv, gaussInv, horizontal_smul, horizontal_appendReal, smul_smul]
  have : Real.sqrt 3 / (Real.sqrt 3 / Real.sqrt (‖v‖ ^ 2 + 3)) * (Real.sqrt (‖v‖ ^ 2 + 3))⁻¹ = 1 := by
    field_simp [sqrt3_pos.ne']
  rw [this, one_smul]

theorem contDiff_gaussInv : ContDiff ℝ ∞ gaussInv := by
  unfold gaussInv
  have happ : ContDiff ℝ ∞ (fun v : Space 6 => appendReal v (Real.sqrt 3)) := by
    rw [contDiff_piLp]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [appendReal, PiLp.toLp_apply, Fin.snoc_last]
      exact contDiff_const
    · simp only [appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hs : ContDiff ℝ ∞ (fun v : Space 6 => Real.sqrt (‖v‖ ^ 2 + 3)) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact ((contDiffAt_id.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity)
  exact (hs.inv fun v => (Real.sqrt_pos.mpr (by positivity)).ne').smul happ

theorem contDiffAt_gaussMap {p : Space 7} (hy : axial p ≠ 0) : ContDiffAt ℝ ∞ gaussMap p := by
  unfold gaussMap
  have ha : ContDiffAt ℝ ∞ (fun q : Space 7 => axial q) p := axialL.contDiff.contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun q : Space 7 => horizontal q) p := horizontalL.contDiff.contDiffAt
  exact (contDiffAt_const.div ha hy).smul hh

/-- A chart of the surface gives a chart of the Gaussian image on its positive part. -/
theorem gaussChart_parametrizes {surface : Set (Cartan.Sphere 6)} {X : Space 5 → Space 7}
    {D : Set (Space 5)} (hX : ParametrizesOn (inSpace surface) X D) :
    ParametrizesOn (Cartan.Axial.gaussianImage surface) (gaussMap ∘ X)
      (D ∩ X ⁻¹' {p | 0 < axial p}) := by
  obtain ⟨hD, hc, hinj, hemb, U, hU, himg⟩ := hX
  have hsph : ∀ p ∈ inSpace surface, ‖p‖ = 1 := by
    rintro _ ⟨q, _, rfl⟩; simpa using q.2
  have hmemS : ∀ b ∈ D, X b ∈ inSpace surface := fun b hb => by
    have : X b ∈ X '' D := mem_image_of_mem X hb
    rw [himg] at this; exact this.1
  set D' := D ∩ X ⁻¹' {p | 0 < axial p}
  have hD' : IsOpen D' := hc.continuousOn.isOpen_inter_preimage hD
    (isOpen_lt continuous_const axialL.continuous)
  have hcD' : ContDiffOn ℝ ∞ X D' := hc.mono inter_subset_left
  have hinv : ∀ b ∈ D', gaussInv (gaussMap (X b)) = X b := fun b hb =>
    gaussInv_gaussMap (hsph _ (hmemS b hb.1)) hb.2
  refine ⟨hD', ?_, ?_, ?_, gaussInv ⁻¹' U, hU.preimage contDiff_gaussInv.continuous, ?_⟩
  · intro b hb
    exact ((contDiffAt_gaussMap (hb.2 : 0 < axial (X b)).ne').comp b
      (hcD'.contDiffAt (hD'.mem_nhds hb))).contDiffWithinAt
  · intro b hb
    have hXb : ContDiffAt ℝ ∞ X b := hcD'.contDiffAt (hD'.mem_nhds hb)
    have hYb : DifferentiableAt ℝ (gaussMap ∘ X) b :=
      ((contDiffAt_gaussMap (hb.2 : 0 < axial (X b)).ne').comp b hXb).differentiableAt (by simp)
    have heq : X =ᶠ[𝓝 b] gaussInv ∘ (gaussMap ∘ X) := by
      filter_upwards [hD'.mem_nhds hb] with c hcm
      exact (hinv c hcm).symm
    have hfd : fderiv ℝ X b = (fderiv ℝ gaussInv (gaussMap (X b))).comp (fderiv ℝ (gaussMap ∘ X) b) := by
      rw [heq.fderiv_eq, fderiv_comp b (contDiff_gaussInv.differentiable (by simp) _) hYb]
      rfl
    intro v1 v2 hv
    apply hinj b hb.1
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
  · have hYc : ContinuousOn (gaussMap ∘ X) D' := fun b hb =>
      ((contDiffAt_gaussMap (hb.2 : 0 < axial (X b)).ne').comp b
        (hcD'.contDiffAt (hD'.mem_nhds hb))).continuousAt.continuousWithinAt
    have hcont : Continuous fun b : D' => (gaussMap ∘ X) b :=
      continuousOn_iff_continuous_restrict.mp hYc
    apply Topology.IsEmbedding.of_comp hcont contDiff_gaussInv.continuous
    have : (gaussInv ∘ fun b : D' => (gaussMap ∘ X) b) =
        (fun b : D => X b) ∘ (fun b : D' => (⟨b.1, b.2.1⟩ : D)) := by
      funext b; exact hinv b b.2
    rw [this]
    exact hemb.comp (Topology.IsEmbedding.inclusion inter_subset_left)
  · ext v
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨X b, ⟨hmemS b hb.1, hb.2⟩, rfl⟩, ?_⟩
      show gaussInv (gaussMap (X b)) ∈ U
      rw [hinv b hb]
      have : X b ∈ X '' D := mem_image_of_mem X hb.1
      rw [himg] at this; exact this.2
    · rintro ⟨⟨q, ⟨hqS, hqy⟩, rfl⟩, hqU⟩
      have hq : gaussInv (gaussMap q) = q := gaussInv_gaussMap (hsph q hqS) hqy
      have hqU' : q ∈ U := by rw [← hq]; exact hqU
      have : q ∈ X '' D := by rw [himg]; exact ⟨hqS, hqU'⟩
      obtain ⟨b, hbD, rfl⟩ := this
      exact ⟨b, ⟨hbD, hqy⟩, rfl⟩

theorem regular_gaussianImage {surface : Set (Cartan.Sphere 6)} (hreg : Regular 5 (inSpace surface)) :
    Regular 5 (Cartan.Axial.gaussianImage surface) := by
  rintro v ⟨p, ⟨hpS, hpy⟩, rfl⟩
  obtain ⟨P, hPp, D, hbD, hP⟩ := hreg p hpS
  refine ⟨⟨gaussMap ∘ P.chart, P.base⟩, ?_, D ∩ P.chart ⁻¹' {p | 0 < axial p}, ?_,
    gaussChart_parametrizes hP⟩
  · simp [hPp]; rfl
  · exact ⟨hbD, by simpa [hPp] using hpy⟩

end Cartan.GaussianSection
