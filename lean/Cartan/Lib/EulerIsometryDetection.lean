import Cartan.Lib.EulerPatchCarrierIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.EulerIsometryDetection

open PhysicalSchauderAtlas EulerPatchCarrierIntegral

theorem ae_character {amb : ℕ} {measure : Measure (Vec amb)} [IsFiniteMeasure measure]
    (move : Vec amb ≃ₗᵢ[ℝ] Vec amb) (sign : ℝ) (preserves : MeasurePreserving move measure measure)
    {field : Vec amb → ℝ} (regular : Continuous field)
    (pairing : ∀ test : Vec amb → ℝ, ContDiff ℝ 2 test →
      (∫ point, field point * (sign * test (move point)) ∂measure) = ∫ point, field point * test point ∂measure) :
    ∀ᵐ point ∂measure, field (move point) - sign * field point = 0 := by
  have transported := regular.comp move.continuous
  have signed := (continuous_const (y := sign)).mul regular
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (transported.sub signed).locallyIntegrable
  intro test smooth compact
  let back := test ∘ move.symm
  have tested := pairing back ((smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp move.symm.contDiff)
  have changeVar := preserves.integral_comp move.toHomeomorph.measurableEmbedding (fun point => field point * back point)
  rw [← changeVar] at tested
  have equal : (∫ point, test point * (sign * field point) ∂measure) =
      ∫ point, test point * field (move point) ∂measure := by
    simpa only [back, Function.comp_apply, move.symm_apply_apply, mul_comm, mul_left_comm, mul_assoc] using tested
  have first : Integrable (fun point => test point * field (move point)) measure :=
    (smooth.continuous.mul transported).integrable_of_hasCompactSupport compact.mul_right
  have second : Integrable (fun point => test point * (sign * field point)) measure :=
    (smooth.continuous.mul signed).integrable_of_hasCompactSupport compact.mul_right
  change (∫ point, test point * (field (move point) - sign * field point) ∂measure) = 0
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub first second, equal, sub_self]

theorem on_carrier {dim amb : ℕ} {carrier : Set (Vec amb)} {field : Vec amb → ℝ}
    (atlas : Atlas dim amb carrier) (continuous : Continuous field)
    (zero : ∀ᵐ point ∂(μH[(dim : ℝ)] : Measure (Vec amb)).restrict carrier, field point = 0) :
    EqOn field 0 carrier := by
  intro point inside
  obtain ⟨index, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [atlas.partition point inside]; exact one_ne_zero)
  let patch := atlas.patch index
  have support : point ∈ tsupport patch.cutoff := subset_tsupport _ nonzero
  have inChart : coord patch point ∈ domain dim :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (patch.cutoffInside _ support)
  have atSite := eq_zero_on_chart patch continuous zero inChart
  change field (patch.chart (patch.project (point - patch.origin))) = 0 at atSite
  rwa [patch.recovers point inside support] at atSite

end Cartan.EulerIsometryDetection
