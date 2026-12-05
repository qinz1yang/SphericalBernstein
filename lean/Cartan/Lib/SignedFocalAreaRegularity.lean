import Cartan.Lib.SignedFocalAreaModel

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace Cartan.SignedFocalAreaRegularity

open AxialFocalWeightedEuler SignedFocalAreaModel SignedFocalAreaRadial
open Folded FoldedSignedParallelCoordinates FoldedSignedAxialSlice

private theorem tangent_smooth {points : Field (Vec 3)} {pos : Parameter}
    (regular : ContDiffAt ℝ ∞ (chart points) pos) :
    ContDiffAt ℝ ∞ (axisTangent points) pos ∧ ContDiffAt ℝ ∞ (labelTangent points) pos ∧
      ContDiffAt ℝ ∞ (heightTangent points) pos := by
  have surface : ContDiffAt ℝ ∞ (fun arg : Parameter => parallelSlice points arg.1 arg.2.1 arg.2.2) pos := regular.snd
  refine ⟨?_, ?_, ?_⟩
  · apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg : Parameter => fun axis => parallelSlice points axis arg.2.1 arg.2.2)
      (input := contDiffAt_fst)
    exact surface.comp (f := fun pair : Parameter × ℝ => (pair.2, pair.1.2)) (pos, pos.1) (by fun_prop)
  · apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg : Parameter => fun label => parallelSlice points arg.1 label arg.2.2)
      (input := show ContDiffAt ℝ ∞ (fun arg : Parameter => arg.2.1) pos by fun_prop)
    exact surface.comp (f := fun pair : Parameter × ℝ => (pair.1.1, pair.2, pair.1.2.2)) (pos, pos.2.1) (by fun_prop)
  · apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg : Parameter => parallelSlice points arg.1 arg.2.1)
      (input := show ContDiffAt ℝ ∞ (fun arg : Parameter => arg.2.2) pos by fun_prop)
    exact surface.comp (f := fun pair : Parameter × ℝ => (pair.1.1, pair.1.2.1, pair.2)) (pos, pos.2.2) (by fun_prop)

private theorem nonzero {data : MovingData} {rows : BandRows} {pos : Parameter}
    (good : Good data rows pos) (slope : ℝ) :
    -labelTangent (signedAngular data rows) pos + slope • heightTangent (signedAngular data rows) pos ≠ 0 := by
  have original := FoldedBindingMeridianGram.angularColumn_ne_of_rank (-slope)
    (good.smooth.differentiableAt (by simp)) good.rank
  change labelTangent (signedAngular data rows) pos + (-slope) • heightTangent (signedAngular data rows) pos ≠ 0 at original
  simpa only [neg_add, neg_smul, neg_neg, neg_ne_zero] using neg_ne_zero.mpr original

private theorem multiplier_smooth {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (order : ℕ) {point : Plane} {height : ℝ} (good : Good data rows (input point height)) :
    ContDiffAt ℝ 2 (uncurry (multiplier data rows param order)) (point, height) := by
  have unitSmooth : ContDiff ℝ ∞ (radialMass param order) :=
    ((speed_smooth positive).inv (fun radius => (speed_pos positive radius).ne')).pow _
  exact ((unitSmooth.of_le (m := 2) (by decide)).contDiffAt.comp (f := fun arg : Plane × ℝ => arg.1.1) (point,height) (by fun_prop)).mul
    (good.gaps.comp (f := uncurry input) (point,height) ((input_smooth.of_le (m := 2) (by decide)).contDiffAt))

private theorem multiplier_pos {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (order : ℕ) {point : Plane} {height : ℝ} (good : Good data rows (input point height)) :
    0 < multiplier data rows param order point height :=
  mul_pos (pow_pos (inv_pos.mpr (speed_pos positive _)) _) good.positive

theorem density_smooth {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (order : ℕ) {point : Plane} {height : ℝ} (good : Good data rows (input point height)) (velocity : Plane) :
    ContDiffAt ℝ 2 (density data rows param order) (point, height, velocity) := by
  let points := signedAngular data rows
  let jet := (point, height, velocity)
  let pos := fun arg : Plane × ℝ × Plane => input arg.1 arg.2.1
  have projection : ContDiffAt ℝ ∞ (fun arg : Plane × ℝ × Plane => (arg.1, arg.2.1)) jet := by fun_prop
  have posSmooth : ContDiffAt ℝ ∞ pos jet := input_smooth.contDiffAt.comp jet projection
  obtain ⟨axisReg, labelReg, heightReg⟩ := tangent_smooth good.smooth
  let first := fun arg : Plane × ℝ × Plane => speed param arg.1.1 •
    (deriv compactRadius arg.1.1 • axisTangent points (pos arg) + arg.2.2.1 • heightTangent points (pos arg))
  let second := fun arg : Plane × ℝ × Plane => -labelTangent points (pos arg) + arg.2.2.2 • heightTangent points (pos arg)
  have radialProjection : ContDiffAt ℝ ∞ (fun arg : Plane × ℝ × Plane => arg.1.1) jet := by fun_prop
  have rateReg := (speed_smooth positive).contDiffAt.comp jet radialProjection
  have compactReg := (contDiff_infty_iff_deriv.mp compactRadius_smooth).2.contDiffAt.comp jet radialProjection
  have ray := heightReg.comp (f := pos) jet posSmooth
  have firstReg : ContDiffAt ℝ ∞ first jet := rateReg.smul
    ((compactReg.smul (axisReg.comp (f := pos) jet posSmooth)).add
      ((show ContDiffAt ℝ ∞ (fun arg : Plane × ℝ × Plane => arg.2.2.1) jet by fun_prop).smul ray))
  have secondReg : ContDiffAt ℝ ∞ second jet := (labelReg.comp (f := pos) jet posSmooth).neg.add
    ((show ContDiffAt ℝ ∞ (fun arg : Plane × ℝ × Plane => arg.2.2.2) jet by fun_prop).smul ray)
  have bound := real_inner_mul_inner_self_le (first jet) (second jet)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at bound
  have posGram : 0 < (1 + ‖first jet‖ ^ 2) * ‖second jet‖ ^ 2 - ⟪first jet, second jet⟫_ℝ ^ 2 := by
    have hn : second jet ≠ 0 := nonzero good velocity.2
    nlinarith only [bound, sq_pos_of_pos (norm_pos_iff.mpr hn)]
  have gramReg := ((((contDiffAt_const (c := (1 : ℝ))).add (firstReg.norm_sq ℝ)).mul (secondReg.norm_sq ℝ)).sub
    ((firstReg.inner ℝ secondReg).pow 2)).sqrt posGram.ne'
  exact ((multiplier_smooth positive order good).comp jet (projection.of_le (by decide))).mul (gramReg.of_le (by decide))

theorem mass_pos_continuous {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (order : ℕ) {point : Plane} (good : Good data rows (input point 0)) :
    0 < mass data rows param order point ∧ ContinuousAt (mass data rows param order) point := by
  have hn := nonzero good 0
  simp only [zero_smul, add_zero, neg_ne_zero] at hn
  have projection : ContinuousAt (fun arg : Plane => (arg, (0 : ℝ))) point := by fun_prop
  have tangent := (tangent_smooth good.smooth).2.1.continuousAt
  exact ⟨mul_pos (multiplier_pos positive order good) (norm_pos_iff.mpr hn),
    ((multiplier_smooth positive order good).continuousAt.comp (f := fun arg : Plane => (arg, (0 : ℝ))) projection).mul
      ((tangent.comp (f := fun arg : Plane => input arg 0)
        (input_smooth.continuous.continuousAt.comp (f := fun arg : Plane => (arg, (0 : ℝ))) projection)).norm)⟩

theorem density_convex {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (order : ℕ) {point : Plane} {height : ℝ} (good : Good data rows (input point height)) :
    ConvexOn ℝ univ (fun velocity : Plane => density data rows param order (point, height, velocity)) := by
  have convex : ConvexOn ℝ univ (gram (signedAngular data rows) param point height) :=
    FoldedSlopeGramConvex.gram_slope_convex _ _ _ _
  exact ConvexOn.smul (multiplier_pos positive order good).le convex

end Cartan.SignedFocalAreaRegularity
