import Cartan.Lib.FoldedFrozenTubeGradient
import Cartan.Lib.SharpLevelMixedContraction

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RegularTubeLevelCharts

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedHessianMeridianJet FoldedParametricContactDensity FoldedInvariantTubeJetMetric
open FoldedFrozenTubeLocalChart FoldedFrozenTubeSamples FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

abbrev coefficient (param : ℝ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  tubeLevel (sectionSlice sectionMap) param (full pos)

theorem speed_chart {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {site : Site} (label : site.2 ∈ Icc (0:ℝ) wall) :
    ∃ speed slope : FoldedFrozenSliceJets.Args → ℝ, ContDiffAt ℝ 1 speed (0,site) ∧
      ContDiffAt ℝ 1 slope (0,site) ∧ ∀ᶠ arg in 𝓝 (0,site), RadialDescent (sectionAt data param arg.1) →
        let fiber := FoldedChamberHessianFiber.dataAt (points data param arg.1) param arg.2.1 arg.2.2
        speed arg = fiber.speed ∧ slope arg = fiber.gradient := by
  let origin : FoldedFrozenSliceJets.Args := (0,site)
  have desc := FoldedRadialRowSection.fitted_descent tube
  have chart := Proof.folded_square_reference_chart data param tube desc
  obtain ⟨field,smooth,agree⟩ := FoldedSixJetInverseChart.local_chart tube desc (site := site) (chamber_mem label)
  have atZero := agree.self_of_nhds (by simpa only [sectionAt,rowsAt_zero] using desc)
  rw [points_zero] at atZero
  let tangent := fun arg : FoldedFrozenSliceJets.Args => derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2
  let speed := fun arg : FoldedFrozenSliceJets.Args => (measureSlice (fiberField field arg.1) param arg.2.1 arg.2.2).speed
  let slope := fun arg : FoldedFrozenSliceJets.Args => derivAxis 1 (fiberField speed arg.1) arg.2.1 arg.2.2 / ‖tangent arg‖
  have tangentEq : tangent origin = derivAxis 1 (angularSlice data param) site.1 site.2 := (axis_germ atZero 1).self_of_nhds
  have frame : regularFrame field origin := by
    change crossVec (field origin) (tangent origin) ≠ 0
    rw [tangentEq, show field origin = angularSlice data param site.1 site.2 from atZero.self_of_nhds]
    exact cross_ne tube chart _ (chamber_mem label)
  have tangentNe : tangent origin ≠ 0 := by
    rw [tangentEq]; exact norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := site) chart (chamber_mem label))
  have ts : ContDiffAt ℝ 1 tangent origin := axis_joint (field := field) (order := 1) 1 (smooth.of_le (by decide))
  have rate : ContDiffAt ℝ 2 (fun arg : FoldedFrozenSliceJets.Args => timeRate param arg.2.1) origin := by
    unfold timeRate; fun_prop (disch := positivity)
  have ss : ContDiffAt ℝ 2 speed origin :=
    (rate.smul (axis_joint (field := field) (order := 2) 0 (smooth.of_le (by decide)))).inner ℝ
      ((normal_regular smooth frame).of_le (by decide))
  refine ⟨speed,slope,ss.of_le (by decide), (axis_joint (field := speed) (order := 1) 1 ss).div
    (ts.norm ℝ tangentNe) (norm_ne_zero_iff.mpr tangentNe),?_⟩
  filter_upwards [agree] with arg eqn radial
  have equality := (entries_germ param (eqn radial)).self_of_nhds
  exact ⟨congrFun equality 2,congrFun equality 4⟩

theorem coefficient_chart {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^22) :
    ∃ value : Joint → ℝ, ContDiffAt ℝ 1 value (0,pos) ∧ ∀ᶠ arg in 𝓝 (0,pos),
      SectionBuffer (Section data dim arg.1) → regular arg.2 → narrow arg.2 →
      value arg = coefficient (parameter dim) (Section data dim arg.1) arg.2 := by
  let param := parameter dim
  let origin : Joint := (0,pos)
  let site := (pos 0,pos 1)
  obtain ⟨_,_,shape,_,_,shapes,agree⟩ := FoldedFrozenSliceJets.slice_chart tube (site := site) label
  obtain ⟨speed,slope,speeds,slopes,reads⟩ := speed_chart (FoldedBracketingCoefficients.parameters dimension).1 tube label
    (site := site)
  obtain ⟨weight,ws,we⟩ := SharpLevelMixedContraction.smooth_prefactor
  have coord (index : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 index) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) index).contDiff.contDiffAt.comp (f := Prod.snd) origin contDiffAt_snd
  have proj : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  have zeroBuffer : SectionBuffer (Section data dim 0) := FoldedFrozenTubeGradient.section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have bound (index : Fin 4) : |shape (project origin) index| ≤ 5 := by
    let _ := label_limit label
    let line := fun z : ℝ => ((0:Parameter),pos 0,z)
    have lc : ContinuousAt line (pos 1) := by dsimp [line]; fun_prop
    apply le_of_tendsto (x := 𝓝[Ioo 0 wall] (pos 1)) (((shapes index).continuousAt.comp (f := line) lc).abs.continuousWithinAt)
    filter_upwards [lc.continuousWithinAt.tendsto agree,self_mem_nhdsWithin] with z eqn iz
    change |shape (line z) index| ≤ 5
    rw [(eqn zeroBuffer.radial).2.2 iz,points_zero]
    exact FoldedHessianGapAlgebra.curvature_entry
      (fiber := FoldedChamberHessianFiber.dataAt (angularSlice data param) param (pos 0) z) (cylinder.slice _ _ iz).1.le index
  let angle := fun arg : Joint => arg.2 2
  have cosine : (3:ℝ)/4 ≤ Real.cos (pos 2) := by
    have close := Real.abs_cos_sub_cos_le (pos 2) 0
    rw [Real.cos_zero,sub_zero] at close
    linarith only [(abs_le.mp close).1,small]
  have cosineNe : Real.cos (pos 2) ≠ 0 := by linarith
  have tanSmall : |Real.tan (pos 2)| ≤ 1/10 := by
    rw [Real.tan_eq_sin_div_cos,abs_div,abs_of_pos (by linarith : 0 < Real.cos (pos 2)),div_le_iff₀ (by linarith)]
    linarith only [Real.abs_sin_le_abs (x := pos 2),small,cosine]
  let tangent := fun arg => Real.tan (angle arg)
  have ts : ContDiffAt ℝ 1 tangent origin := by
    simp only [tangent,Real.tan_eq_sin_div_cos]; exact (coord 2).sin.div (coord 2).cos cosineNe
  let curvature := fun (index : Fin 4) arg => shape (project arg) index
  let denominator := fun (index : Fin 4) (arg : Joint) => 1 - curvature index arg * tangent arg
  have cs (index : Fin 4) : ContDiffAt ℝ 1 (curvature index) origin := (shapes index).comp (f := project) origin proj
  have ds (index : Fin 4) : ContDiffAt ℝ 1 (denominator index) origin := contDiffAt_const.sub ((cs index).mul ts)
  have nonzero (index : Fin 4) : denominator index origin ≠ 0 := by
    have limited := mul_le_mul (bound index) tanSmall (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at limited
    dsimp only [denominator,curvature,tangent,angle,origin]
    linarith only [(le_abs_self _).trans limited]
  let term := fun index (arg : Joint) => (1 + curvature index arg ^ 2) / denominator index arg
  have termReg (index : Fin 4) : ContDiffAt ℝ 1 (term index) origin :=
    (contDiffAt_const.add ((cs index).pow 2)).div (ds index) (nonzero index)
  let value := fun arg : Joint => weight (angle arg) * ((∑ index, term index arg) +
    slope (project arg) ^ 2 / ((1 + speed (project arg)^2) * denominator 0 arg))
  have sumReg : ContDiffAt ℝ 1 (fun arg => ∑ index, term index arg) origin := by
    simp only [Fin.sum_univ_four]; exact (((termReg 0).add (termReg 1)).add (termReg 2)).add (termReg 3)
  refine ⟨value, ((ws.of_le (by simp)).contDiffAt.comp origin (coord 2)).mul (sumReg.add
    (((slopes.comp origin proj).pow 2).div ((contDiffAt_const.add ((speeds.comp origin proj).pow 2)).mul (ds 0))
      (mul_ne_zero (by positivity) (nonzero 0)))),?_⟩
  filter_upwards [proj.continuousAt.tendsto agree,proj.continuousAt.tendsto reads] with arg eqn eqSpeed buffer valid short
  obtain ⟨hs,hg⟩ := eqSpeed buffer.radial
  dsimp only [value,term,denominator,curvature,tangent,angle]
  rw [we _ short,(eqn buffer.radial).2.2 valid,hs,hg]; rfl

end Cartan.RegularTubeLevelCharts
