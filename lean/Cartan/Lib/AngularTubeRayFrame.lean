import Cartan.Lib.MovingAngularTubeJets

noncomputable section

open scoped ContDiff Topology
open Filter

namespace Cartan.AngularCylinder.AngularTube

variable {dim : ℕ} (tube : AngularTube dim) {base : Point dim}

def rayPosition (height : ℝ) (label : Point dim) :=
  Real.cos height • tube.center label + Real.sin height • tube.normal label

def tubeRayNormal (height : ℝ) (label : Point dim) :=
  -Real.sin height • tube.center label + Real.cos height • tube.normal label

def axis (index : Fin dim) : Point dim := (0, EuclideanSpace.single index 1)

def principalAxis (label : Point dim) (index : Fin dim) := fderiv ℝ tube.center label (axis index)

theorem centerSmooth (hb : base ∈ tube.patch) : ContDiffAt ℝ ∞ tube.center base :=
  (tube.smooth_center base hb).contDiffAt (tube.patch_open.mem_nhds hb)

theorem normalSmooth (hb : base ∈ tube.patch) : ContDiffAt ℝ ∞ tube.normal base :=
  (tube.smooth_normal base hb).contDiffAt (tube.patch_open.mem_nhds hb)

theorem positionSmooth (hb : base ∈ tube.patch) (height : ℝ) :
    ContDiffAt ℝ ∞ (tube.rayPosition height) base :=
  ((tube.centerSmooth hb).const_smul _).add ((tube.normalSmooth hb).const_smul _)

theorem rayNormalSmooth (hb : base ∈ tube.patch) (height : ℝ) :
    ContDiffAt ℝ ∞ (tube.tubeRayNormal height) base :=
  ((tube.centerSmooth hb).const_smul _).add ((tube.normalSmooth hb).const_smul _)

theorem normalSpeedSmooth (hb : base ∈ tube.patch) : ContDiffAt ℝ ∞ tube.normalSpeed base :=
  (((tube.centerSmooth hb).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).inner ℝ
    (tube.normalSmooth hb)

theorem positionDerivative (hb : base ∈ tube.patch) (height : ℝ) (direction : Point dim) :
    fderiv ℝ (tube.rayPosition height) base direction =
      Real.cos height • fderiv ℝ tube.center base direction +
      Real.sin height • fderiv ℝ tube.normal base direction := by
  have hc := (tube.centerSmooth hb).differentiableAt (by simp)
  have hn := (tube.normalSmooth hb).differentiableAt (by simp)
  exact DFunLike.congr_fun (((hc.hasFDerivAt.const_smul (Real.cos height)).add
    (hn.hasFDerivAt.const_smul (Real.sin height))).fderiv) direction

theorem rayNormalDerivative (hb : base ∈ tube.patch) (height : ℝ) (direction : Point dim) :
    fderiv ℝ (tube.tubeRayNormal height) base direction =
      -Real.sin height • fderiv ℝ tube.center base direction +
      Real.cos height • fderiv ℝ tube.normal base direction := by
  have hc := (tube.centerSmooth hb).differentiableAt (by simp)
  have hn := (tube.normalSmooth hb).differentiableAt (by simp)
  exact DFunLike.congr_fun (((hc.hasFDerivAt.const_smul (-Real.sin height)).add
    (hn.hasFDerivAt.const_smul (Real.cos height))).fderiv) direction

theorem derivative_inner_const {domain target : Type*} [NormedAddCommGroup domain]
    [NormedSpace ℝ domain] [NormedAddCommGroup target] [InnerProductSpace ℝ target]
    {point : domain} {left right : domain → target} {value : ℝ}
    (hl : DifferentiableAt ℝ left point) (hr : DifferentiableAt ℝ right point)
    (hc : (fun pos => inner ℝ (left pos) (right pos)) =ᶠ[𝓝 point] fun _ => value)
    (vec : domain) : inner ℝ (left point) (fderiv ℝ right point vec) +
      inner ℝ (fderiv ℝ left point vec) (right point) = 0 := by
  rw [← fderiv_inner_apply ℝ hl hr, hc.fderiv_eq]
  simp

theorem frameDerivative (hb : base ∈ tube.patch) (vec : Point dim) :
    inner ℝ (fderiv ℝ tube.center base vec) (tube.center base) = 0 ∧
    inner ℝ (fderiv ℝ tube.normal base vec) (tube.normal base) = 0 ∧
    inner ℝ (fderiv ℝ tube.normal base vec) (tube.center base) =
      -inner ℝ (fderiv ℝ tube.center base vec) (tube.normal base) := by
  have hc := (tube.centerSmooth hb).differentiableAt (by simp)
  have hn := (tube.normalSmooth hb).differentiableAt (by simp)
  have first := derivative_inner_const hc hc (value := 1) (by
    filter_upwards [tube.patch_open.mem_nhds hb] with pos hp
    simp [(tube.frame pos hp).1, real_inner_self_eq_norm_sq]) vec
  have second := derivative_inner_const hn hn (value := 1) (by
    filter_upwards [tube.patch_open.mem_nhds hb] with pos hp
    simp [(tube.frame pos hp).2.1, real_inner_self_eq_norm_sq]) vec
  have mixed := derivative_inner_const hc hn (value := 0) (by
    filter_upwards [tube.patch_open.mem_nhds hb] with pos hp using (tube.frame pos hp).2.2) vec
  rw [real_inner_comm _ (tube.center base)] at first mixed
  rw [real_inner_comm _ (tube.normal base)] at second
  exact ⟨by linarith, by linarith, by linarith⟩

theorem rayFrameInner (hb : base ∈ tube.patch) (height : ℝ) :
    inner ℝ (tube.rayPosition height base) (tube.rayPosition height base) = 1 ∧
    inner ℝ (tube.tubeRayNormal height base) (tube.tubeRayNormal height base) = 1 ∧
    inner ℝ (tube.rayPosition height base) (tube.tubeRayNormal height base) = 0 := by
  obtain ⟨hc, hn, hcn⟩ := tube.frame base hb
  have hnc : inner ℝ (tube.normal base) (tube.center base) = 0 := (real_inner_comm ..).trans hcn
  simp only [rayPosition, tubeRayNormal, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hcn, hnc]
  simp only [real_inner_self_eq_norm_sq, hc, hn]
  exact ⟨by nlinarith [Real.sin_sq_add_cos_sq height], by nlinarith [Real.sin_sq_add_cos_sq height], by ring⟩

theorem rayDerivativeInner (hb : base ∈ tube.patch) (height : ℝ) (vec : Point dim) :
    inner ℝ (fderiv ℝ (tube.rayPosition height) base vec) (tube.rayPosition height base) = 0 ∧
    inner ℝ (fderiv ℝ (tube.rayPosition height) base vec) (tube.tubeRayNormal height base) =
      inner ℝ (fderiv ℝ tube.center base vec) (tube.normal base) ∧
    inner ℝ (fderiv ℝ (tube.tubeRayNormal height) base vec) (tube.tubeRayNormal height base) = 0 := by
  obtain ⟨hcc, hnn, hnc⟩ := tube.frameDerivative hb vec
  simp only [positionDerivative tube hb, rayNormalDerivative tube hb, rayPosition, tubeRayNormal,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hcc, hnn, hnc]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination inner ℝ (fderiv ℝ tube.center base vec) (tube.normal base) *
    Real.sin_sq_add_cos_sq height

theorem principalDerivatives {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hprincipal : tube.principalCoordinates base curvatures) (height : ℝ) (index : Fin dim) :
    fderiv ℝ (tube.rayPosition height) base (axis index) =
      (Real.cos height - curvatures index * Real.sin height) • tube.principalAxis base index ∧
    fderiv ℝ (tube.tubeRayNormal height) base (axis index) =
      -(Real.sin height + curvatures index * Real.cos height) • tube.principalAxis base index := by
  have hn : fderiv ℝ tube.normal base (axis index) = -curvatures index • tube.principalAxis base index :=
    hprincipal.2 index
  rw [tube.positionDerivative hb, tube.rayNormalDerivative hb, hn]
  change _ • tube.principalAxis base index + _ • _ = _ ∧ _ • tube.principalAxis base index + _ • _ = _
  constructor <;> simp only [smul_smul, ← add_smul] <;> congr 1 <;> ring

theorem rayAxisInner (hb : base ∈ tube.patch) (height : ℝ) (index : Fin dim) :
    inner ℝ (tube.principalAxis base index) (tube.rayPosition height base) = 0 ∧
    inner ℝ (tube.principalAxis base index) (tube.tubeRayNormal height base) = 0 := by
  have hcc := (tube.frameDerivative hb (axis index)).1
  have hcn : inner ℝ (fderiv ℝ tube.center base (axis index)) (tube.normal base) = 0 :=
    tube.perpendicular base hb _
  simp [principalAxis, rayPosition, tubeRayNormal, inner_add_right, real_inner_smul_right, hcc, hcn]

end Cartan.AngularCylinder.AngularTube
