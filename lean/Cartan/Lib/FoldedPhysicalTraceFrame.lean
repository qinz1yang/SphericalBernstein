import Cartan.Lib.FoldedMeridianCofactor

noncomputable section

open Function Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.FoldedPhysicalTraceFrame

open Folded FoldedCenterPreparation FoldedMeridianCofactor FoldedRoundSectionRegularity
open FoldedPhysicalCenterFrame FoldedSignedAxialSlice

abbrev physical (data : MovingData) (rows : BandRows) (param : ℝ) := dilatedSection param (roundSection data rows)

def sourcePoint (data : MovingData) (rows : BandRows) (point : ℝ × ℝ) :=
  (sourceBetaSigned data rows point.1 point.2, point.2)

def normalField (data : MovingData) (rows : BandRows) (param : ℝ) (point : ℝ × ℝ) :=
  compactNormal (physical data rows param) (sourcePoint data rows point).1 point.2

def meridianForm (points : Field (Vec 4)) (point : ℝ × ℝ) : SqMat 2 :=
  Matrix.of fun first second => ⟪derivAxis first (derivAxis second points) point.1 point.2, compactNormal points point.1 point.2⟫_ℝ

def meridianTrace (points : Field (Vec 4)) (point : ℝ × ℝ) :=
  ((metric points point)⁻¹ * meridianForm points point).trace

theorem frame_regular {points : Field (Vec 4)} {point : ℝ × ℝ} (smooth : ContDiffAt ℝ ∞ (uncurry points) point)
    (unit : ∀ q : ℝ × ℝ, ‖uncurry points q‖ = 1) (rank : Injective (fderiv ℝ (uncurry points) point)) :
    ContDiffAt ℝ ∞ (uncurry (compactNormal points)) point ∧ ContDiffAt ℝ ∞ (meridianTrace points) point := by
  have ⟨metricUnit, areaUnit⟩ := frame_data points point smooth unit rank
  have tangent := partial_smooth smooth
  have normal : ContDiffAt ℝ ∞ (uncurry (compactNormal points)) point :=
    direction_smooth (area_smooth smooth (tangent 0) (tangent 1)) areaUnit
  refine ⟨normal, ?_⟩
  have inverse (row col : Fin 2) : ContDiffAt ℝ ∞ (fun q => (metric points q)⁻¹ row col) point :=
    Angular.contDiffAt_coordinateInv (fun i j => (tangent i).inner ℝ (tangent j)) metricUnit row col
  unfold meridianTrace Matrix.trace Matrix.diag
  apply ContDiffAt.sum
  intro index _
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro slot _
  exact (inverse index slot).mul ((partial_smooth (tangent index) slot).inner ℝ normal)

theorem physical_unit {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (point : ℝ × ℝ) : ‖uncurry (physical data rows param) point‖ = 1 := by
  have factor := FoldedAxialRowCoordinates.factors_positive tube
    (FoldedSlice.square_mem (Real.sin point.1) (Real.neg_one_le_sin _) (Real.sin_le_one _)) point.2
  exact norm_smul_inv_norm (𝕜 := ℝ) (dilation_raw_ne_zero positive (FoldedSectionNormalization.roundSection_unit _ _ _ _ factor))

theorem sourcePoint_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {point : ℝ × ℝ} (bound : point.1 ^ 2 < 1) : ContDiffAt ℝ ∞ (sourcePoint data rows) point :=
  (sourceBetaSigned_smooth tube rows cap buffer bound point.2).prodMk contDiffAt_snd

theorem signed_frame_regular {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {point : ℝ × ℝ} (bound : point.1 ^ 2 < 1) (label : point.2 ∈ FoldedSquareTube.labels) :
    ContDiffAt ℝ ∞ (normalField data rows param) point ∧
    ContDiffAt ℝ ∞ (meridianTrace (physical data rows param) ∘ sourcePoint data rows) point := by
  have positiveSine := (sourceBetaSigned_sine tube rows cap buffer bound point.2).trans_gt
    (Real.sqrt_pos.mpr (FoldedCompactAxialInverse.source_facts buffer bound point.2).1.1)
  have smooth := physical_smooth positive tube rows cap (label := point.2) positiveSine.ne'
  have rank := FoldedPhysicalMeridianRank.physical_rank positive tube rows cap buffer bound label
  have frame := frame_regular smooth (physical_unit positive tube rows) rank
  have reparam := sourcePoint_smooth tube rows cap buffer bound
  exact ⟨frame.1.comp (f := sourcePoint data rows) point reparam, frame.2.comp point reparam⟩

end Cartan.FoldedPhysicalTraceFrame
