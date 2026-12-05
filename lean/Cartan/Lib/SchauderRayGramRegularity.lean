import Cartan.Lib.PhysicalSchauderLinearJets
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open scoped ContDiff

namespace Cartan.SchauderRayGramRegularity

open DivergenceJets PhysicalSchauderAtlas PhysicalSchauderLinearJets

theorem density_contDiffAt {dim amb : ℕ} {chart : Vec dim → Vec amb}
    {normal : Vec amb → Vec amb} {jet : Jet dim}
    (chartSmooth : ContDiffAt ℝ 3 chart jet.1)
    (normalSmooth : ContDiffAt ℝ 3 (normal ∘ chart) jet.1)
    (rank : rankAt chart normal jet.1 jet.2.1) :
    ContDiffAt ℝ 2 (density chart normal) jet := by
  let slice (arg : Jet dim) (point : Vec dim) :=
    Round.normalPoint (chart point) (normal (chart point)) arg.2.1
  let horizontal (arg : Jet dim) := fderiv ℝ (slice arg) arg.1
  let vertical (arg : Jet dim) := Round.normalDirection (chart arg.1) (normal (chart arg.1)) arg.2.1
  let tangent (arg : Jet dim) (index : Fin dim) :=
    horizontal arg (EuclideanSpace.single index 1) + arg.2.2 index • vertical arg
  have sliceSmooth : ContDiffAt ℝ 3 (Function.uncurry slice) (jet, jet.1) := by
    have height : ContDiffAt ℝ 3 (fun pair : Jet dim × Vec dim => pair.1.2.1) (jet, jet.1) :=
      contDiffAt_fst.snd.fst
    have field := normalSmooth.comp (f := (Prod.snd : Jet dim × Vec dim → Vec dim)) (jet, jet.1) contDiffAt_snd
    exact (height.cos.smul (chartSmooth.comp (jet, jet.1) contDiffAt_snd)).add (height.sin.smul field)
  have horizontalSmooth : ContDiffAt ℝ 2 horizontal jet :=
    sliceSmooth.fderiv (f := slice) contDiffAt_fst (by decide)
  have verticalSmooth : ContDiffAt ℝ 2 vertical jet := by
    have height : ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.1) jet := contDiffAt_snd.fst
    exact (height.sin.neg.smul ((chartSmooth.of_le (by decide)).comp _ contDiffAt_fst)).add
      (height.cos.smul ((normalSmooth.of_le (by decide)).comp _ contDiffAt_fst))
  have tangentSmooth (index : Fin dim) : ContDiffAt ℝ 2 (fun arg => tangent arg index) jet := by
    have coord : ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.2 index) jet :=
      (EuclideanSpace.proj index : Vec dim →L[ℝ] ℝ).contDiff.contDiffAt.comp jet contDiffAt_snd.snd
    exact (horizontalSmooth.clm_apply contDiffAt_const).add (coord.smul verticalSmooth)
  have detSmooth : ContDiffAt ℝ 2 (fun arg => (Matrix.gram ℝ (tangent arg)).det) jet :=
    Angular.contDiffAt_coordinateDet fun row col => (tangentSmooth row).inner ℝ (tangentSmooth col)
  let axes (index : Fin dim) : Vec dim × ℝ := (EuclideanSpace.single index 1, jet.2.2 index)
  have independent : LinearIndependent ℝ axes :=
    LinearIndependent.of_comp (LinearMap.fst ℝ (Vec dim) ℝ) EuclideanSpace.orthonormal_single.linearIndependent
  let push : Vec dim × ℝ →ₗ[ℝ] Vec amb :=
    (horizontal jet).toLinearMap.comp (LinearMap.fst ℝ (Vec dim) ℝ) +
      (LinearMap.snd ℝ (Vec dim) ℝ).smulRight (vertical jet)
  have tilted : LinearIndependent ℝ (tangent jet) :=
    independent.map' push (LinearMap.ker_eq_bot.mpr rank)
  exact detSmooth.sqrt (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr tilted)

end Cartan.SchauderRayGramRegularity
