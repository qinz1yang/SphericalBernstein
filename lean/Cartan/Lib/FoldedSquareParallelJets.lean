import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSquareParallelJets

open FoldedSquareTube

def sourceChart (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) : ℝ × Vec 3 :=
  let point := sectionMap (Real.arcsin (Real.sqrt site.1)) site.2
  ((point 2) ^ 2, !₂[point 0, point 1, point 3])

def RegularSource (sectionMap : Field (Vec 4)) (radii : Set ℝ) : Prop :=
  ∀ radial ∈ radii, ∀ label ∈ labels,
    ContDiffAt ℝ 2 (sourceChart sectionMap) (radial, label) ∧
    deriv (fun arg => (sourceChart sectionMap (arg, label)).1) radial < 0 ∧
    (sourceChart sectionMap (radial, label)).2 ≠ 0

def InteriorRoots (sectionMap : Field (Vec 4)) (squares : Set ℝ) (left right : ℝ) : Prop :=
  ∀ square ∈ squares, ∀ label ∈ labels, ∀ᶠ site in 𝓝 (square, label),
    ∃ radial ∈ Ioo left right, (sourceChart sectionMap (radial, site.2)).1 = site.1 ∧
      ∀ other ∈ Icc (0 : ℝ) 1, (sourceChart sectionMap (other, site.2)).1 = site.1 → other = radial

def SourceJetsClose (reference sectionMap : Field (Vec 4)) (radii : Set ℝ) (tolerance : ℝ) : Prop :=
  ∀ radial ∈ radii, ∀ label ∈ labels,
    let site := (radial, label)
    let original := sourceChart reference
    let actual := sourceChart sectionMap
    ContDiffAt ℝ 2 actual site ∧ ‖actual site - original site‖ ≤ tolerance ∧
      ‖fderiv ℝ actual site - fderiv ℝ original site‖ ≤ tolerance ∧
      ‖fderiv ℝ (fderiv ℝ actual) site - fderiv ℝ (fderiv ℝ original) site‖ ≤ tolerance

def LabelJetsClose (reference points : Field (Vec 3)) (squares : Set ℝ) (tolerance : ℝ) : Prop :=
  ∀ square ∈ squares, ∀ label ∈ labels, ContDiffAt ℝ 2 (points square) label ∧
    ∀ order : ℕ, order ≤ 2 →
      ‖iteratedDeriv order (points square) label - iteratedDeriv order (reference square) label‖ ≤ tolerance

abbrev stripError (reference points : Field (Vec 3)) (square : ℝ) (pair : ℝ × ℝ) :=
  strip points square pair - strip reference square pair

structure StripJetAt (reference points : Field (Vec 3)) (square : ℝ) (pair : ℝ × ℝ)
    (tolerance : ℝ) : Prop where
  value : ‖stripError reference points square pair‖ ≤ tolerance
  labelDiff : DifferentiableAt ℝ (fun angle => parallelSlice points square angle pair.2) pair.1
  errorDiff : DifferentiableAt ℝ (stripError reference points square) pair
  errorBound : ‖fderiv ℝ (stripError reference points square) pair‖ ≤ tolerance

end Cartan.FoldedSquareParallelJets
