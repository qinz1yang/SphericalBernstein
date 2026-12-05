import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Cartan.PhysicalDistanceCurveJets

private theorem along_curve {dim : ℕ} {point normal : ℝ → Vec 4} {param : ℝ}
    (pointDiff : DifferentiableAt ℝ point param) (normalDiff : DifferentiableAt ℝ normal param)
    {heights : ℕ → PhysicalDistanceHomotopy.Height dim} {height : PhysicalDistanceHomotopy.Height dim}
    (smooth : ∀ index, ContDiff ℝ 2 (heights index)) (regular : ContDiff ℝ 2 height)
    (jets : ∀ pos, Tendsto (fun index => (heights index pos, fderiv ℝ (heights index) pos)) atTop
      (𝓝 (height pos, fderiv ℝ height pos))) :
    let value := fun (field : PhysicalDistanceHomotopy.Height dim) arg => field (Polar.sectionPoint dim (point arg))
    let graph := fun field arg => Round.normalPoint (point arg) (normal arg) (value field arg)
    Tendsto (fun index => deriv (value (heights index)) param) atTop (𝓝 (deriv (value height) param)) ∧
    Tendsto (fun index => deriv (graph (heights index)) param) atTop (𝓝 (deriv (graph height) param)) := by
  intro value graph
  let path := fun arg => Polar.sectionPoint dim (point arg)
  have pathDiff : DifferentiableAt ℝ path param :=
    ((Polar.contDiff_sectionPoint dim).differentiable (by decide)).differentiableAt.comp param pointDiff
  have valueDeriv (field : PhysicalDistanceHomotopy.Height dim) (reg : ContDiff ℝ 2 field) :
      HasDerivAt (value field) (fderiv ℝ field (path param) (deriv path param)) param :=
    ((reg.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt param pathDiff.hasDerivAt
  let speed := fun (jet : ℝ × (Vec (dim + 6) →L[ℝ] ℝ)) => jet.2 (deriv path param)
  let velocity := fun (jet : ℝ × (Vec (dim + 6) →L[ℝ] ℝ)) =>
    (Real.cos jet.1 • deriv point param + (-Real.sin jet.1 * speed jet) • point param) +
    (Real.sin jet.1 • deriv normal param + (Real.cos jet.1 * speed jet) • normal param)
  have graphDeriv (field : PhysicalDistanceHomotopy.Height dim) (reg : ContDiff ℝ 2 field) :
      HasDerivAt (graph field) (velocity (field (path param), fderiv ℝ field (path param))) param :=
    ((valueDeriv field reg).cos.smul pointDiff.hasDerivAt).add
      ((valueDeriv field reg).sin.smul normalDiff.hasDerivAt)
  have speedCont : Continuous speed := (continuous_eval_const (deriv path param)).comp continuous_snd
  have velocityCont : Continuous velocity := by dsimp only [velocity]; fun_prop
  constructor
  · simp only [(valueDeriv _ (smooth _)).deriv, (valueDeriv _ regular).deriv]
    exact (speedCont.tendsto _).comp (jets (path param))
  · simp only [(graphDeriv _ (smooth _)).deriv, (graphDeriv _ regular).deriv]
    exact (velocityCont.tendsto _).comp (jets (path param))

open PhysicalDistanceHomotopy

theorem section_axes {dim : ℕ} {center : PhysicalCenter} {beta label : ℝ}
    (pointDiff : DifferentiableAt ℝ (Function.uncurry (physicalPoint center)) (beta, label))
    (normalDiff : DifferentiableAt ℝ (Function.uncurry (compactNormal (physicalPoint center))) (beta, label))
    {heights : ℕ → Height dim} {height : Height dim}
    (smooth : ∀ index, ContDiff ℝ 2 (heights index)) (regular : ContDiff ℝ 2 height)
    (jets : ∀ pos, Tendsto (fun index => (heights index pos, fderiv ℝ (heights index) pos)) atTop
      (𝓝 (height pos, fderiv ℝ height pos))) (axis : Fin 2) :
    Tendsto (fun index => derivAxis axis (sectionHeight dim center (heights index)) beta label) atTop
      (𝓝 (derivAxis axis (sectionHeight dim center height) beta label)) ∧
    Tendsto (fun index => derivAxis axis (displacedSection dim center (heights index)) beta label) atTop
      (𝓝 (derivAxis axis (displacedSection dim center height) beta label)) := by
  by_cases first : axis = 0
  · simp only [derivAxis, first, ite_true]
    have line : DifferentiableAt ℝ (fun arg : ℝ => (arg, label)) beta := by fun_prop
    exact along_curve (point := fun arg => physicalPoint center arg label)
      (normal := fun arg => compactNormal (physicalPoint center) arg label)
      (pointDiff.comp (f := fun arg : ℝ => (arg, label)) beta line)
      (normalDiff.comp (f := fun arg : ℝ => (arg, label)) beta line) smooth regular jets
  · simp only [derivAxis, first, ite_false]
    have line : DifferentiableAt ℝ (fun arg : ℝ => (beta, arg)) label := by fun_prop
    exact along_curve (point := physicalPoint center beta) (normal := compactNormal (physicalPoint center) beta)
      (pointDiff.comp (f := fun arg : ℝ => (beta, arg)) label line)
      (normalDiff.comp (f := fun arg : ℝ => (beta, arg)) label line) smooth regular jets

end Cartan.PhysicalDistanceCurveJets
