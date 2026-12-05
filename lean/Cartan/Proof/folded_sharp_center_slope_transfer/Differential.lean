import Cartan.Lib.FoldedContactGram

noncomputable section

namespace Cartan.FoldedSharpMeridianTransfer

open FoldedContactGram

def meridianD {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (field : Field Space) (time label radial angular : ℝ) :=
  radial • derivAxis 0 field time label + angular • derivAxis 1 field time label

abbrev graph (points : Field (Vec 3)) (height : Field ℝ) : Field (Vec 3) :=
  fun time label => parallelSlice points time label (height time label)

private theorem ray_deriv {point normal : ℝ → Vec 3} {angle : ℝ → ℝ} {site : ℝ}
    (pointDiff : DifferentiableAt ℝ point site) (normalDiff : DifferentiableAt ℝ normal site)
    (angleDiff : DifferentiableAt ℝ angle site) :
    deriv (fun arg => Real.cos (angle arg) • point arg + Real.sin (angle arg) • normal arg) site =
      Real.cos (angle site) • deriv point site + Real.sin (angle site) • deriv normal site +
      deriv angle site • ((-Real.sin (angle site)) • point site + Real.cos (angle site) • normal site) := by
  exact (((angleDiff.hasDerivAt.cos.smul pointDiff.hasDerivAt).add
    (angleDiff.hasDerivAt.sin.smul normalDiff.hasDerivAt)).deriv).trans (by module)

theorem graph_derivative {points : Field (Vec 3)} {height : Field ℝ} {param time label : ℝ}
    (frame : Frame points param time label) (smooth : DifferentiableAt ℝ (Function.uncurry height) (time,label))
    (radial angular : ℝ) :
    meridianD (graph points height) time label radial angular =
      Real.cos (height time label) • meridianD points time label radial angular +
      Real.sin (height time label) • meridianD (sliceNormal points) time label radial angular +
      (radial * derivAxis 0 height time label + angular * derivAxis 1 height time label) •
        ray points time label (height time label) := by
  have horizontal {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space] (field : Field Space)
      (diff : DifferentiableAt ℝ (Function.uncurry field) (time,label)) :
      DifferentiableAt ℝ (fun arg => field arg label) time :=
    diff.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)
  have vertical {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space] (field : Field Space)
      (diff : DifferentiableAt ℝ (Function.uncurry field) (time,label)) : DifferentiableAt ℝ (field time) label :=
    diff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)
  have axisEq (axis : Fin 2) : derivAxis axis (graph points height) time label =
      Real.cos (height time label) • derivAxis axis points time label +
      Real.sin (height time label) • derivAxis axis (sliceNormal points) time label +
      derivAxis axis height time label • ray points time label (height time label) := by
    fin_cases axis
    · exact ray_deriv (horizontal _ frame.positionDiff) (horizontal _ frame.normalDiff) (horizontal _ smooth)
    · exact ray_deriv (vertical _ frame.positionDiff) (vertical _ frame.normalDiff) (vertical _ smooth)
  simp only [meridianD, axisEq] <;> module

end Cartan.FoldedSharpMeridianTransfer
