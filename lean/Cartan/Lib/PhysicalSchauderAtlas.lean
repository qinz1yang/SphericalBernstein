import Cartan.Lib.PhysicalDistanceSchauder

noncomputable section

open scoped ContDiff BigOperators

namespace Cartan.PhysicalSchauderAtlas

abbrev ball (dim : ℕ) (radius : ℝ) := Metric.ball (0 : Vec dim) radius

structure Patch (dim amb : ℕ) (carrier : Set (Vec amb)) where
  chart : Vec dim → Vec amb
  origin : Vec amb
  project : Vec amb →L[ℝ] Vec dim
  cutoff : Vec amb → ℝ
  regular : ContDiffOn ℝ 4 chart (ball dim 3)
  image : ∃ region : Set (Vec amb), IsOpen region ∧ chart '' ball dim 3 = carrier ∩ region
  leftInverse : ∀ point ∈ ball dim 3, project (chart point - origin) = point
  cutoffRegular : ContDiff ℝ 3 cutoff
  cutoffCompact : HasCompactSupport cutoff
  cutoffInside : ∀ point ∈ tsupport cutoff, project (point - origin) ∈ ball dim 1
  recovers : ∀ point ∈ carrier, point ∈ tsupport cutoff → chart (project (point - origin)) = point

structure Atlas (dim amb : ℕ) (carrier : Set (Vec amb)) where
  count : ℕ
  patch : Fin count → Patch dim amb carrier
  partition : ∀ point ∈ carrier, ∑ index, (patch index).cutoff point = 1

def Atlas.extend {dim amb : ℕ} {carrier : Set (Vec amb)} (atlas : Atlas dim amb carrier)
    (height : Vec amb → ℝ) (point : Vec amb) : ℝ :=
  ∑ index, let patch := atlas.patch index
           patch.cutoff point * height (patch.chart (patch.project (point - patch.origin)))

variable {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)

def density (jet : DivergenceJets.Jet dim) : ℝ :=
  let height := jet.2.1
  let velocity := Round.normalDirection (chart jet.1) (normal (chart jet.1)) height
  let horizontal := fderiv ℝ (fun point => Round.normalPoint (chart point) (normal (chart point)) height) jet.1
  let tangent := fun index : Fin dim => horizontal (EuclideanSpace.single index 1) + jet.2.2 index • velocity
  Real.sqrt (Matrix.gram ℝ tangent).det

def flux (time : ℝ) (jet : DivergenceJets.Jet dim) : Vec dim :=
  let slopeTerm := fun arg : DivergenceJets.Jet dim =>
    gradient (fun slope => density chart normal (arg.1, arg.2.1, slope)) arg.2.2
  slopeTerm jet - (1 - time) • slopeTerm (jet.1, 0, 0)

def source (time : ℝ) (jet : DivergenceJets.Jet dim) : ℝ :=
  let heightTerm := fun arg : DivergenceJets.Jet dim =>
    deriv (fun height => density chart normal (arg.1, height, arg.2.2)) arg.2.1
  heightTerm jet - (1 - time) * heightTerm (jet.1, 0, 0)

def ChartEquation (time : ℝ) (graph : Vec dim → ℝ) (domain : Set (Vec dim)) : Prop :=
  ∀ point ∈ domain, DivergenceJets.divergence (flux chart normal time) graph point =
    source chart normal time (DivergenceJets.firstJet graph point)

end Cartan.PhysicalSchauderAtlas
