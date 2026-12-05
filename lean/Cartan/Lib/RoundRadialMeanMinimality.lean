import Cartan.Lib.RoundMeanVector

open Set
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundRadialMeanMinimality

theorem minimal_of_radial_mean {dim : ℕ} {surface : Set (Sphere (dim + 1))}
    (compact : IsCompact surface) (radial : ∀ point ∈ Round.inSpace surface,
      meanCurvatureT (Round.inSpace surface) point = -(dim : ℝ) • point) :
    Round.Minimal dim (Round.inSpace surface) := by
  rintro point ⟨chart, base⟩ ⟨rfl, domain, member, param⟩ normal unit
  have belongs := RoundVar.chart_mem param member
  have traced := RoundVar.meanCurvature_chart (fun _ inside => RoundVar.norm_of_mem_inSpace inside)
    (RoundVar.inSpace_isCompact compact) param member belongs unit
  rw [meanCurvature_eq_meanCurvatureT belongs, radial _ belongs, neg_smul] at traced
  have zero : Round.mean chart base normal • normal = 0 := by
    simpa only [sub_add_cancel, neg_add_cancel] using
      (congrArg (fun vector => vector + (dim : ℝ) • chart base) traced).symm
  exact (smul_eq_zero.mp zero).resolve_right (norm_ne_zero_iff.mp (unit.1.trans_ne one_ne_zero))

end Cartan.RoundRadialMeanMinimality
