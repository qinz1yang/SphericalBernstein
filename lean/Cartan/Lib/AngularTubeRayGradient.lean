import Cartan.Lib.AngularTubeRayFrame
import Cartan.Lib.AngularCylinderFrameBasis
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open scoped ContDiff Topology
open Filter

namespace Cartan.AngularCylinder.AngularTube

variable {dim : ℕ} (tube : AngularTube dim) {base : Point dim} {height : ℝ}

theorem rayLabelFDeriv (hb : base ∈ tube.patch) (height : ℝ) :
    HasFDerivAt (fun label => tube.ray label height)
      ((ContinuousLinearMap.fst ℝ ℝ (Vector dim)).prod (fderiv ℝ (tube.rayPosition height) base)) base :=
  hasFDerivAt_fst.prodMk ((tube.positionSmooth hb height).differentiableAt (by simp)).hasFDerivAt

theorem gradLabelPairing (hb : base ∈ tube.patch) (hh : |height| < tube.radius) (vec : Point dim) :
    (grad tube.distance (tube.ray base height)).1 * vec.1 +
    inner ℝ (grad tube.distance (tube.ray base height)).2 (fderiv ℝ (tube.rayPosition height) base vec) = 0 := by
  have hd := (tube.smooth_distance base hb height hh).differentiableAt (by simp)
  have hc : (tube.distance ∘ (fun label => tube.ray label height)) =ᶠ[𝓝 base] fun _ => height := by
    filter_upwards [tube.patch_open.mem_nhds hb] with label hm using tube.inverse_height label hm height hh
  have hz := (hd.hasFDerivAt.comp base (tube.rayLabelFDeriv hb height)).fderiv
  rw [hc.fderiv_eq] at hz
  simp only [fderiv_fun_const] at hz
  have horth : inner ℝ (tube.ray base height).2 (fderiv ℝ (tube.rayPosition height) base vec) = 0 :=
    (real_inner_comm ..).trans (tube.rayDerivativeInner hb height vec).1
  exact (pairing_grad_apply hd (vec.1, fderiv ℝ (tube.rayPosition height) base vec) horth).trans
    (DFunLike.congr_fun hz.symm vec)

theorem gradRayPairing (hb : base ∈ tube.patch) (hh : |height| < tube.radius) :
    inner ℝ (grad tube.distance (tube.ray base height)).2 (tube.tubeRayNormal height base) = 1 := by
  have hd := (tube.smooth_distance base hb height hh).differentiableAt (by simp)
  have hr : HasDerivAt (tube.ray base) (0, tube.tubeRayNormal height base) height :=
    (hasDerivAt_const _ base.1).prodMk (((Real.hasDerivAt_cos height).smul_const _).add
      ((Real.hasDerivAt_sin height).smul_const _))
  have hc : (tube.distance ∘ tube.ray base) =ᶠ[𝓝 height] id := by
    filter_upwards [(continuous_abs.tendsto height).eventually_lt tendsto_const_nhds hh] with a ha
    exact tube.inverse_height base hb a ha
  have hr' := (hd.hasFDerivAt.comp_hasDerivAt height hr).congr_of_eventuallyEq hc.symm
  have hz := hr'.deriv
  rw [deriv_id] at hz
  have horth := (tube.rayFrameInner hb height).2.2
  simpa [pairing, ray] using (pairing_grad_apply hd (0, tube.tubeRayNormal height base) horth).trans hz.symm

def rayBasisVectors (scale : Fin dim → ℝ) (height : ℝ) (label : Point dim) :
    Fin (dim + 2) → Vector (dim + 2) := Fin.cons (tube.rayPosition height label)
      (Fin.cons (tube.tubeRayNormal height label) (fun i => scale i • fderiv ℝ (tube.rayPosition height) label (axis i)))

theorem grad_of_rayBasis {scale : Fin dim → ℝ} (hb : base ∈ tube.patch) (hh : |height| < tube.radius)
    (hfull : LinearIndependent ℝ (tube.rayBasisVectors scale height base)) :
    grad tube.distance (tube.ray base height) = (-tube.normalSpeed base, tube.tubeRayNormal height base) := by
  obtain ⟨hrr, hnn, hrn⟩ := tube.rayFrameInner hb height
  have hang : (grad tube.distance (tube.ray base height)).2 = tube.tubeRayNormal height base := by
    let left := (innerSL ℝ (grad tube.distance (tube.ray base height)).2).toLinearMap
    let right := (innerSL ℝ (tube.tubeRayNormal height base)).toLinearMap
    have eqmaps : left = right := by
      apply LinearMap.ext_on_range (hfull.span_eq_top_of_card_eq_finrank' (by simp))
      intro i
      change inner ℝ (grad tube.distance (tube.ray base height)).2 (tube.rayBasisVectors scale height base i) =
        inner ℝ (tube.tubeRayNormal height base) (tube.rayBasisVectors scale height base i)
      refine Fin.cases ?_ (fun j => ?_) i
      · change inner ℝ _ (tube.ray base height).2 = inner ℝ _ (tube.rayPosition height base)
        rw [grad_radial_inner hrr, real_inner_comm (tube.rayPosition height base), hrn]
      · refine Fin.cases ?_ (fun k => ?_) j
        · exact (tube.gradRayPairing hb hh).trans hnn.symm
        · have hzero := tube.gradLabelPairing hb hh (axis k)
          have hn := (tube.rayDerivativeInner hb height (axis k)).2.1.trans
            (tube.perpendicular base hb (EuclideanSpace.single k 1))
          simp only [axis, mul_zero, zero_add] at hzero
          change inner ℝ _ (scale k • _) = inner ℝ _ (scale k • _)
          simp only [real_inner_smul_right]
          exact congrArg (scale k * ·) (hzero.trans ((real_inner_comm ..).trans hn).symm)
    apply ext_inner_right ℝ
    exact DFunLike.congr_fun eqmaps
  have htime := tube.gradLabelPairing hb hh (1, 0)
  rw [hang, real_inner_comm _ (tube.tubeRayNormal height base), (tube.rayDerivativeInner hb height _).2.1] at htime
  exact Prod.ext (by dsimp [normalSpeed] at htime ⊢; linarith) hang

theorem principalFrameOrthonormal {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hp : tube.principalCoordinates base curvatures) (height : ℝ) :
    Orthonormal ℝ (Fin.cons (tube.rayPosition height base)
      (Fin.cons (tube.tubeRayNormal height base) (tube.principalAxis base))) := by
  obtain ⟨hrr, hnn, hrn⟩ := tube.rayFrameInner hb height
  exact frameBasisOrthonormal hp.1 hrr hnn hrn (fun i => (tube.rayAxisInner hb height i).1)
    (fun i => (tube.rayAxisInner hb height i).2)

theorem eventually_grad_ray {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hh : |height| < tube.radius) (hp : tube.principalCoordinates base curvatures)
    (hscale : ∀ i, Real.cos height - curvatures i * Real.sin height ≠ 0) :
    (fun label => grad tube.distance (tube.ray label height)) =ᶠ[𝓝 base]
      fun label => (-tube.normalSpeed label, tube.tubeRayNormal height label) := by
  let scale := fun i => (Real.cos height - curvatures i * Real.sin height)⁻¹
  let frame := tube.rayBasisVectors scale height
  have hframe : frame base = Fin.cons (tube.rayPosition height base)
      (Fin.cons (tube.tubeRayNormal height base) (tube.principalAxis base)) := by
    change Fin.cons _ (Fin.cons _ _) = Fin.cons _ (Fin.cons _ _)
    congr 2
    funext i
    simp [scale, (tube.principalDerivatives hb hp height i).1, smul_smul, hscale]
  have hind : LinearIndependent ℝ (frame base) := hframe ▸ (tube.principalFrameOrthonormal hb hp height).linearIndependent
  have hcont : ContinuousAt frame base := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.cases (tube.positionSmooth hb height).continuousAt (fun j => ?_) i
    refine Fin.cases (tube.rayNormalSmooth hb height).continuousAt (fun k => ?_) j
    exact ((((tube.positionSmooth hb height).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := axis k))).continuousAt.const_smul (scale k))
  filter_upwards [hcont.tendsto.eventually hind.eventually, tube.patch_open.mem_nhds hb] with label hi hm
  exact tube.grad_of_rayBasis hm hh hi

theorem rayGradDerivative {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hh : |height| < tube.radius) (hp : tube.principalCoordinates base curvatures)
    (hscale : ∀ i, Real.cos height - curvatures i * Real.sin height ≠ 0) (vec : Point dim) :
    fderiv ℝ (grad tube.distance) (tube.ray base height)
        (vec.1, fderiv ℝ (tube.rayPosition height) base vec) =
      (-fderiv ℝ tube.normalSpeed base vec, fderiv ℝ (tube.tubeRayNormal height) base vec) := by
  have hd := (gradSmoothAt (tube.smooth_distance base hb height hh)).differentiableAt (by simp)
  have lhs := (hd.hasFDerivAt.comp base (tube.rayLabelFDeriv hb height)).fderiv
  have hv := ((tube.normalSpeedSmooth hb).differentiableAt (by simp)).hasFDerivAt
  have hn := ((tube.rayNormalSmooth hb height).differentiableAt (by simp)).hasFDerivAt
  have eqn := (tube.eventually_grad_ray hb hh hp hscale).fderiv_eq (𝕜 := ℝ)
  exact DFunLike.congr_fun ((lhs.symm.trans eqn).trans (hv.neg.prodMk hn).fderiv) vec

end Cartan.AngularCylinder.AngularTube
