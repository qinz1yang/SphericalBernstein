import Cartan.Lib.AngularTubeRayFrame

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder.AngularTube

variable {dim : ℕ} (tube : AngularTube dim) {base : Point dim}

def centerShift (label : Point dim) (index : Fin dim) : ℝ :=
  inner ℝ (fderiv ℝ tube.center label (1, 0)) (tube.principalAxis label index)

def speedAxis (label : Point dim) (index : Fin dim) : ℝ :=
  fderiv ℝ tube.normalSpeed label (axis index)

theorem velocityShift {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hp : tube.principalCoordinates base curvatures) (height : ℝ) (i : Fin dim) :
    inner ℝ (tube.principalAxis base i) (fderiv ℝ (tube.rayPosition height) base (1, 0)) =
      (Real.cos height - curvatures i * Real.sin height) * tube.centerShift base i -
        Real.sin height * tube.speedAxis base i := by
  have hc := tube.centerSmooth hb
  have hdc := hc.fderiv_right (m := ∞) (by simp)
  have hd (vec : Point dim) := (hdc.clm_apply (contDiffAt_const (c := vec))).differentiableAt (by simp)
  have hn := (tube.normalSmooth hb).differentiableAt (by simp)
  have derivAxis (left right : Point dim) :
      fderiv ℝ (fun label => fderiv ℝ tube.center label right) base left =
      fderiv ℝ (fderiv ℝ tube.center) base left right := by
    rw [fderiv_clm_apply (hdc.differentiableAt (by simp)) (differentiableAt_const right)]
    simp
  have hperp := derivative_inner_const (hd (axis i)) hn (value := 0) (by
    filter_upwards [tube.patch_open.mem_nhds hb] with label hlabel using
      tube.perpendicular label hlabel (EuclideanSpace.single i 1)) ((1, 0) : Point dim)
  have hspeed : tube.speedAxis base i = _ := fderiv_inner_apply ℝ (hd (1, 0)) hn (axis i)
  have hni : fderiv ℝ tube.normal base (axis i) = -curvatures i • tube.principalAxis base i := hp.2 i
  rw [derivAxis, (hc.isSymmSndFDerivAt (by simp)).eq (1, 0) (axis i)] at hperp
  rw [derivAxis, hni, real_inner_smul_right] at hspeed
  change inner ℝ (tube.principalAxis base i) _ + _ = 0 at hperp
  rw [tube.positionDerivative hb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm _ (tube.principalAxis base i)]
  unfold centerShift
  linear_combination Real.sin height * (hperp + hspeed)

end Cartan.AngularCylinder.AngularTube
