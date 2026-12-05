import Cartan.Lib.AngularTubeRayGradient
import Cartan.Lib.AngularTubeVelocityShift
import Cartan.Lib.AngularCylinderAdaptedTrace

noncomputable section

namespace Cartan.AngularCylinder.AngularTube

variable {dim : ℕ} (tube : AngularTube dim) {base : Point dim} {height : ℝ}

def stretch (curvature height : ℝ) := Real.cos height - curvature * Real.sin height

def labelShift (base : Point dim) (curvatures : Fin dim → ℝ) (height : ℝ) (i : Fin dim) :=
  tube.centerShift base i - Real.sin height / stretch (curvatures i) height * tube.speedAxis base i

theorem angularTraceEntry {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hh : |height| < tube.radius) (hp : tube.principalCoordinates base curvatures)
    (hs : ∀ i, stretch (curvatures i) height ≠ 0) (i : Fin dim) :
    pairing (fderiv ℝ (grad tube.distance) (tube.ray base height) (0, tube.principalAxis base i))
      (0, tube.principalAxis base i) =
      -(Real.sin height + curvatures i * Real.cos height) / stretch (curvatures i) height := by
  let vec : Point (dim + 2) := (0, tube.principalAxis base i)
  let derivMap := fderiv ℝ (grad tube.distance) (tube.ray base height)
  have he := tube.rayGradDerivative hb hh hp hs (axis i)
  obtain ⟨hpos, hnormal⟩ := tube.principalDerivatives hb hp height i
  rw [hpos, hnormal] at he
  have he' : derivMap (stretch (curvatures i) height • vec) =
      (-tube.speedAxis base i, -(Real.sin height + curvatures i * Real.cos height) • tube.principalAxis base i) := by
    simpa [vec, derivMap, stretch, axis, speedAxis] using he
  have hdot := congrArg (fun out => pairingForm out vec) he'
  have hunit : inner ℝ (tube.principalAxis base i) (tube.principalAxis base i) = 1 := by
    exact (orthonormal_iff_ite.mp hp.1 i i).trans (if_pos rfl)
  rw [map_smul, map_smul, LinearMap.smul_apply] at hdot
  change stretch (curvatures i) height * pairing (derivMap vec) vec = _ at hdot
  change _ = -tube.speedAxis base i * 0 + inner ℝ (_ • tube.principalAxis base i) (tube.principalAxis base i) at hdot
  rw [real_inner_smul_left, hunit, mul_one, mul_zero, zero_add] at hdot
  exact (eq_div_iff (hs i)).2 ((mul_comm ..).trans hdot)

theorem timeTraceEntry {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hh : |height| < tube.radius) (hp : tube.principalCoordinates base curvatures)
    (hs : ∀ i, stretch (curvatures i) height ≠ 0) :
    let vec : Point (dim + 2) := (1, tube.normalSpeed base • tube.tubeRayNormal height base)
    pairing (fderiv ℝ (grad tube.distance) (tube.ray base height) vec) vec =
      -fderiv ℝ tube.normalSpeed base (1, 0) +
        ∑ i, tube.labelShift base curvatures height i * tube.speedAxis base i := by
  let velocity := fderiv ℝ (tube.rayPosition height) base
  let shift := tube.labelShift base curvatures height
  let direction : Point dim := (1, 0) - ∑ i, shift i • axis i
  have ht : direction.1 = 1 := by
    change (LinearMap.fst ℝ ℝ (Vector dim)) ((1, 0) - ∑ i, shift i • axis i) = 1
    simp only [map_sub, map_sum, map_smul, LinearMap.fst_apply, axis, smul_zero, Finset.sum_const_zero, sub_zero]
  have he (i : Fin dim) : inner ℝ (tube.principalAxis base i) (velocity (1, 0)) =
      shift i * stretch (curvatures i) height := by
    rw [tube.velocityShift hb hp height i]
    change stretch (curvatures i) height * _ - _ = _
    dsimp only [shift, labelShift]
    field_simp [hs i] <;> ring
  have hpos (i : Fin dim) : velocity (axis i) = stretch (curvatures i) height • tube.principalAxis base i :=
    (tube.principalDerivatives hb hp height i).1
  have hspatial : velocity direction = tube.normalSpeed base • tube.tubeRayNormal height base := by
    have hframe := tube.principalFrameOrthonormal hb hp height
    have hsum := (fullFrameBasis hframe).sum_repr' (velocity (1, 0))
    simp only [fullFrameBasis, OrthonormalBasis.coe_mk] at hsum
    rw [Fin.sum_univ_succ] at hsum
    conv_lhs at hsum => arg 2; rw [Fin.sum_univ_succ]
    have hr : inner ℝ (tube.rayPosition height base) (velocity (1, 0)) = 0 :=
      (real_inner_comm ..).trans (tube.rayDerivativeInner hb height (1, 0)).1
    have hn : inner ℝ (tube.tubeRayNormal height base) (velocity (1, 0)) = tube.normalSpeed base :=
      (real_inner_comm ..).trans (tube.rayDerivativeInner hb height (1, 0)).2.1
    simp only [Fin.cons_zero, Fin.cons_succ, hr, zero_smul, zero_add, hn, he] at hsum
    simp only [direction, map_sub, map_sum, map_smul, hpos, smul_smul, ← hsum, add_sub_cancel_right]
  have hspeed : fderiv ℝ tube.normalSpeed base direction = fderiv ℝ tube.normalSpeed base (1, 0) -
      ∑ i, shift i * tube.speedAxis base i := by simp [direction, speedAxis]
  have hgrad := tube.rayGradDerivative hb hh hp hs direction
  change fderiv ℝ (grad tube.distance) _ (direction.1, velocity direction) = _ at hgrad
  rw [ht, hspatial] at hgrad
  dsimp only
  rw [hgrad]
  simp only [pairing, real_inner_smul_right, (tube.rayDerivativeInner hb height direction).2.2, mul_zero,
    add_zero, mul_one, hspeed, neg_sub]
  ring

theorem traceAt_principal {curvatures : Fin dim → ℝ} (hb : base ∈ tube.patch)
    (hh : |height| < tube.radius) (hp : tube.principalCoordinates base curvatures)
    (hs : ∀ i, stretch (curvatures i) height ≠ 0) (drift : ℝ → ℝ) :
    tube.traceAt drift base height =
      (∑ i, (Real.sin height + curvatures i * Real.cos height) / stretch (curvatures i) height) +
      (fderiv ℝ tube.normalSpeed base (1, 0) - ∑ i, tube.labelShift base curvatures height i * tube.speedAxis base i) /
        (1 + tube.normalSpeed base ^ 2) + drift base.1 * tube.normalSpeed base := by
  have hgrad := (tube.eventually_grad_ray hb hh hp hs).eq_of_nhds
  obtain ⟨hrr, hnn, hrn⟩ := tube.rayFrameInner hb height
  have trace := parallelTrace_adapted tube.distance (tube.ray base height) drift (tube.normalSpeed base)
    (tube.tubeRayNormal height base) (tube.principalAxis base) hgrad hrr hnn hrn
    (fun i => (tube.rayAxisInner hb height i).1) (fun i => (tube.rayAxisInner hb height i).2) hp.1
  rw [tube.timeTraceEntry hb hh hp hs] at trace
  simp only [tube.angularTraceEntry hb hh hp hs, neg_div, Finset.sum_neg_distrib] at trace
  change parallelTrace _ _ _ = _
  rw [trace]
  change -(_ / _ + -_) + drift base.1 * _ = _
  ring

end Cartan.AngularCylinder.AngularTube
