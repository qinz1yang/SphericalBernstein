import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.BindingSolutionNormalSecants

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.BindingSpeedEstimates

open Folded SharpContinuation

def ScaledValue {Target : Type*} [NormedAddCommGroup Target]
    (weight : ℝ → ℝ) (field : Field Target) : Prop :=
  ∃ bound : ℝ, 0 ≤ bound ∧ ∀ logq, 0 ≤ logq → ∀ label ∈ labels,
    ‖field logq label‖ ≤ bound * weight logq

def ScaledDifferential {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (weight : ℝ → ℝ) (field : Field Target) : Prop :=
  ∃ bound : ℝ, 0 ≤ bound ∧ ∀ logq, 0 ≤ logq → ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
    DifferentiableAt ℝ (Function.uncurry field) (logq, label) ∧
      ∀ index : Fin 2, ‖derivAxis index field logq label‖ ≤ bound * weight logq

def SlopeComparison (param : ℝ) (sectionMap : Field (Vec 4)) : Prop :=
  ∃ bound : ℝ, 1 ≤ bound ∧ ∀ logq, 0 ≤ logq → ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
    ∀ field : Field ℝ,
      let parts := |derivAxis 0 field logq label| + |derivAxis 1 field logq label|
      let slope := Real.sqrt (slopeSq param sectionMap field logq label)
      parts ≤ bound * slope ∧ slope ≤ bound * parts

structure CenterControl (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  point : ScaledDifferential (fun _ => 1) (sectionSlice sectionMap)
  normal : ScaledDifferential (fun _ => 1) (sliceNormal (sectionSlice sectionMap))
  metric : SlopeComparison param sectionMap

def sample {dim : ℕ} (axis : Vec dim) (sectionMap : Field (Vec 4)) (height : Field ℝ) :
    Field (Vec (dim + 6)) := fun logq label =>
  Folded.meridianPoint axis (FoldedLogMeridianModel.model (parameter dim) sectionMap height logq label)

def angleColumn {dim : ℕ} (axis : Vec dim) (sectionMap : Field (Vec 4)) (height : Field ℝ) :
    Field (Vec (dim + 6)) := fun logq label =>
  deriv (fun angle : ℝ => sample axis sectionMap (fun _ _ => angle) logq label) (height logq label)

def pairing {amb : ℕ} (left right : Field (Vec amb)) : Field ℝ := fun logq label =>
  ⟪left logq label, right logq label⟫_ℝ

def LowerPairing (weight : ℝ → ℝ) (coefficient : Field ℝ) : Prop :=
  ∃ lower : ℝ, 0 < lower ∧ ∀ logq, 0 ≤ logq → ∀ label ∈ labels,
    lower * weight logq ≤ |coefficient logq label|

structure RayControl {amb : ℕ} (weight : ℝ → ℝ) (surface : Set (Vec amb)) (pole : Vec amb)
    (point column : Field (Vec amb)) : Prop where
  pole_mem : pole ∈ surface
  samples : ∀ logq label, label ∈ labels → point logq label ∈ surface
  displacement : ScaledValue weight (fun logq label => point logq label - pole)
  motion : ScaledDifferential weight point
  column_norm : ∀ logq, 0 ≤ logq → ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6), ‖column logq label‖ ≤ 1
  column_motion : ScaledDifferential weight column

end Cartan.BindingSpeedEstimates
