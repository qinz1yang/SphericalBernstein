import Cartan.Lib.SchauderAtlasIntrinsicGeometry
import Cartan.Lib.PhysicalCenterHausdorffEnergy

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal

namespace Cartan.SchauderIntrinsicEnergyDensity

open PhysicalSchauderAtlas EuclidVar.Analysis.GeometricMeasure.Submanifold

def surfaceDensity {amb : ℕ} (carrier : Set (Vec amb)) (field : Vec amb → ℝ) (point : Vec amb) : ℝ :=
  field point ^ 2 + ‖tangentProjectionT carrier point (gradient field point)‖ ^ 2

def coordinateDensity {dim : ℕ} (field : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  field point ^ 2 + ‖gradient field point‖ ^ 2

theorem surfaceDensity_nonneg {amb : ℕ} (carrier : Set (Vec amb)) (field : Vec amb → ℝ) (point : Vec amb) :
    0 ≤ surfaceDensity carrier field point := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coordinateDensity_nonneg {dim : ℕ} (field : Vec dim → ℝ) (point : Vec dim) :
    0 ≤ coordinateDensity field point := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem surfaceDensity_continuousOn {dim amb : ℕ} {carrier : Set (Vec amb)}
    (atlas : Atlas dim amb carrier) {field : Vec amb → ℝ} (regular : ContDiff ℝ 2 field) :
    ContinuousOn (surfaceDensity carrier field) carrier := by
  have projection := (tangent_basics.2 dim amb 4 carrier (SchauderAtlasIntrinsicGeometry.atlas_submanifold atlas)).2
  have gradCont : Continuous (gradient field) := (toDual ℝ _).symm.continuous.comp (regular.continuous_fderiv (by decide))
  exact (regular.continuous.continuousOn.pow 2).add ((projection.clm_apply gradCont.continuousOn).norm.pow 2)

theorem coordinateDensity_continuousOn {dim : ℕ} {domain : Set (Vec dim)} (openDomain : IsOpen domain)
    {field : Vec dim → ℝ} (regular : ContDiffOn ℝ 2 field domain) : ContinuousOn (coordinateDensity field) domain := by
  have gradCont : ContinuousOn (gradient field) domain := (toDual ℝ _).symm.continuous.comp_continuousOn
    (regular.continuousOn_fderiv_of_isOpen openDomain (by decide))
  exact (regular.continuousOn.pow 2).add (gradCont.norm.pow 2)

theorem ballEnergy_eq_zero_trace {dim : ℕ} {field : Vec dim → ℝ}
    (regular : ContDiffOn ℝ 2 field (ball dim 3)) (zeroEnergy : PhysicalHessianEnergyCore.ballEnergy 2 field = 0) :
    EqOn field 0 (ball dim 2) := by
  have diskSub : Metric.closedBall (0 : Vec dim) 2 ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  have cont := coordinateDensity_continuousOn Metric.isOpen_ball regular
  have integrable : IntegrableOn (coordinateDensity field) (ball dim 2) :=
    ((cont.mono diskSub).integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have almost := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (coordinateDensity_nonneg field)) integrable).mp zeroEnergy
  have whole := Measure.eqOn_open_of_ae_eq almost Metric.isOpen_ball
    (cont.mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3))) continuousOn_const
  intro point inside
  have value := whole inside
  change field point ^ 2 + ‖gradient field point‖ ^ 2 = 0 at value
  change field point = 0
  nlinarith [sq_nonneg (gradient field point |> norm), sq_nonneg (field point)]

end Cartan.SchauderIntrinsicEnergyDensity
