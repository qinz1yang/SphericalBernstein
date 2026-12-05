import Cartan.Lib.FoldedSharpParallelRayLaws

noncomputable section

namespace Cartan.FoldedSharpTubeLevelChart

open AngularCylinder

abbrev value (points : Field (Vec 3)) (param logq label amplitude : ℝ) : ℝ :=
  tubeLevel points param ![logq, label, amplitude, 0, 0, 0]

def dualLength (points : Field (Vec 3)) (param logq label amplitude : ℝ) : ℝ :=
  let coord : Coords 6 := ![logq, label, amplitude, 0, 0, 0]
  Real.sqrt (quadratic (tubeMetric points param coord)⁻¹ (coordinateDeriv (tubeLevel points param) coord))

def regularSites (param : ℝ) (sectionMap : Field (Vec 4)) : Set (Point 6) :=
  {point | ∃ (logq label amplitude : ℝ) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
    |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) ∧ |amplitude| < 1 / 2 ^ 22 ∧
    |point.1| = stripTime param (Real.exp logq) ∧
    point.2 = FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude}

theorem gradLength_continuousAt {size : ℕ} {field : Point size → ℝ} {point : Point size}
    (regular : ContDiffAt ℝ 1 field point) : ContinuousAt (fun pos => length (grad field pos)) point := by
  have timePart := ((regular.fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := ((1, 0) : Point size)))).continuousAt
  have angularDeriv : ContDiffAt ℝ 0 (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 1) _ contDiffAt_snd (by simp)
    exact regular.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have angularPart : ContinuousAt (fun pos : Point size => gradient (fun vec => field (pos.1, vec)) pos.2) point :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.continuous.continuousAt.comp angularDeriv.continuousAt
  have radialPair : ContinuousAt (fun pos : Point size => inner ℝ pos.2 (gradient (fun vec => field (pos.1, vec)) pos.2)) point :=
    continuousAt_snd.inner angularPart
  have projected : ContinuousAt (grad field) point :=
    timePart.prodMk (angularPart.sub (radialPair.smul continuousAt_snd))
  exact Real.continuous_sqrt.continuousAt.comp
    ((projected.fst.mul projected.fst).add (projected.snd.inner projected.snd))

end Cartan.FoldedSharpTubeLevelChart
