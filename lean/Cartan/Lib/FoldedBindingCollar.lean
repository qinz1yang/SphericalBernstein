import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedBindingCollar

open Folded

def radiusAt (param logq : ℝ) : ℝ := √(param / (param + Real.exp (2 * logq)))

def CenterTrace {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4))
    (core : Vec (dim + 6) → ℝ) : Prop :=
  ∃ cap > (0 : ℝ), ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ beta ∈ Ioo 0 cap,
    ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      let physical := dilatedSection param sectionMap
      core (meridianPoint axis (physical beta label)) = (physicalGeometry dim physical beta label).trace

def SmoothStrip {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (width : ℝ) (field : ℝ × ℝ → target) : Prop :=
  ∀ radial ∈ Icc 0 width, ∀ label ∈ Icc (0 : ℝ) (Real.pi / 6),
    ContDiffAt ℝ ∞ field (radial, label)

structure PolarFrame (param : ℝ) (sectionMap : Field (Vec 4)) where
  width : ℝ
  positive : 0 < width
  small : width < 1
  point : ℝ × ℝ → Vec 3
  normal : ℝ × ℝ → Vec 3
  point_smooth : SmoothStrip width point
  normal_smooth : SmoothStrip width normal
  limit_frame : ∀ label ∈ Icc (0 : ℝ) (Real.pi / 6),
    point (0, label) = !₂[Real.cos label, Real.sin label, 0] ∧ normal (0, label) = !₂[0, 0, 1]
  wall : ∀ radial ∈ Icc 0 width,
    sliceGap (point (radial, Real.pi / 6)) 2 = 0 ∧ sliceGap (normal (radial, Real.pi / 6)) 2 = 0
  samples : ∀ logq label : ℝ, label ∈ Ioo 0 (Real.pi / 6) → radiusAt param logq < width →
    let radial := radiusAt param logq
    let angular := point (radial, label)
    let points := sectionSlice sectionMap
    points logq label = angular ∧ sliceNormal points logq label = normal (radial, label) ∧
      dilatedSection param sectionMap (sectionBeta sectionMap logq label) label =
        !₂[radial * angular 0, radial * angular 1, √(1 - radial ^ 2), radial * angular 2]
  source_small : ∀ cap > (0 : ℝ), ∃ collar > (0 : ℝ), ∀ logq label : ℝ,
    label ∈ Ioo 0 (Real.pi / 6) → radiusAt param logq < collar →
      sectionBeta sectionMap logq label ∈ Ioo 0 cap

def CurvatureExtension (param : ℝ) (sectionMap : Field (Vec 4)) : Prop :=
  ∃ width > (0 : ℝ), ∃ curvature : Fin 4 → ℝ × ℝ → ℝ,
    (∀ index, SmoothStrip width (curvature index)) ∧
    ∀ logq label : ℝ, label ∈ Ioo 0 (Real.pi / 6) → radiusAt param logq < width → ∀ index,
      (measureSlice (sectionSlice sectionMap) param logq label).curv index =
        curvature index (radiusAt param logq, label)

def MeridianMetricBound (param : ℝ) (sectionMap : Field (Vec 4)) : Prop :=
  ∃ width > (0 : ℝ), ∃ bound > (0 : ℝ), ∀ logq label height : ℝ,
    label ∈ Ioo 0 (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 → radiusAt param logq < width →
      let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
      ∀ timePart labelPart heightPart : ℝ,
        quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹
          ![timePart, labelPart, heightPart, 0, 0, 0] ≤
            bound * (timePart ^ 2 + labelPart ^ 2 + heightPart ^ 2)

def CollarJet {dim : ℕ} (param : ℝ) (error : Vec dim → Coords 6 → ℝ) : Prop :=
  ∃ width > (0 : ℝ), ∃ bound > (0 : ℝ), ∀ axis : Vec dim, ‖axis‖ = 1 →
    ∀ logq label height : ℝ, label ∈ Ioo 0 (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 →
      radiusAt param logq < width →
      let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
      let gradient := coordinateDeriv (error axis) coord
      error axis ![logq, label, 0, 0, 0, 0] = 0 ∧ DifferentiableAt ℝ (error axis) coord ∧
        |error axis coord| ≤ bound * radiusAt param logq ∧
        (∀ index, |gradient index| ≤ bound * radiusAt param logq) ∧
        ∀ index : Fin 6, 3 ≤ index.val → gradient index = 0

end Cartan.FoldedBindingCollar
