import Cartan.Lib.FoldedParametricGapJets
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedParametricContactDensity
import Cartan.Lib.FoldedCapRowCurvatureControl
import Cartan.Lib.SquareParallelWallReflection
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedContactTraceLocality

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedFrozenSliceJets

open Folded FoldedSquareTube FoldedSixJetRowChart FoldedSixJetInverseChart FoldedHessianMeridianJet
open FoldedBarrierFittedRegularity FoldedParametricContactDensity
open FoldedBarrierRawEuler (wall)

abbrev Args := Parameter × Site
private abbrev Joint := (Parameter × ℝ) × ℝ
private def collect (arg : Joint) : Args := (arg.1.1,arg.1.2,arg.2)
private def separate (arg : Args) : Joint := ((arg.1,arg.2.1),arg.2.2)

attribute [local irreducible] Folded.roundSection Folded.fittedRows
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem wall_zeros (data : MovingData) (rows : BandRows) (time : ℝ) :
    let pts := sectionSlice (roundSection data rows)
    sliceGap (sliceNormal pts time wall) 2 = 0 ∧ sliceGap (pts time wall) 2 = 0 := by
  intro pts
  have zero (angle : ℝ) : sliceGap (parallelSlice pts time wall angle) 2 = 0 := by
    rw [FoldedInteriorAngularChart.parallel_at_logSquare]
    exact SquareParallelWallReflection.wall_gap_zero _ _ _ _ _ _ FoldedOrbitGapForms.source_wall
  exact ⟨by simpa [parallelSlice] using zero (Real.pi / 2), by simpa [parallelSlice] using zero 0⟩

private theorem gap_regular {field : Joint → Vec 3} {arg : Joint}
    (smooth : ContDiffAt ℝ 2 field arg) (index : Fin 3) : ContDiffAt ℝ 2 (fun pos => sliceGap (field pos) index) arg := by
  have slots := (contDiffAt_piLp 2).mp smooth
  fin_cases index
  · exact slots 0
  · exact (slots 0).add (contDiffAt_const.mul (slots 1))
  · exact (slots 0).sub (contDiffAt_const.mul (slots 1))

theorem slice_chart {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Site}
    (label : site.2 ∈ Icc (0:ℝ) wall) :
    ∃ (point normal : Args → Vec 3) (shape : Args → Coords 4),
      ContDiffAt ℝ 1 point (0,site) ∧ ContDiffAt ℝ 1 normal (0,site) ∧
      (∀ index, ContDiffAt ℝ 1 (fun arg => shape arg index) (0,site)) ∧
      ∀ᶠ arg in 𝓝 (0,site), RadialDescent (sectionAt data param arg.1) →
        point arg = points data param arg.1 arg.2.1 arg.2.2 ∧
        normal arg = sliceNormal (points data param arg.1) arg.2.1 arg.2.2 ∧
        (arg.2.2 ∈ Ioo 0 wall → shape arg = (measureSlice (points data param arg.1) param arg.2.1 arg.2.2).curv) := by
  let origin : Args := (0,site)
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have desc : RadialDescent (roundSection data (fittedRows data param)) := buffer.radial
  have chart := Proof.folded_square_reference_chart data param tube desc
  obtain ⟨field,fs,agree⟩ := local_chart tube desc (site := site) (chamber_mem label)
  have zd : RadialDescent (sectionAt data param 0) := by simpa only [sectionAt,rowsAt_zero] using desc
  let model := fiberField field
  let normal := fun arg : Args => sliceNormal (model arg.1) arg.2.1 arg.2.2
  let tangent := fun arg : Args => derivAxis 1 (model arg.1) arg.2.1 arg.2.2
  let acc := fun arg : Args => derivAxis 1 (fiberField tangent arg.1) arg.2.1 arg.2.2
  have zg := agree.self_of_nhds zd
  rw [points_zero] at zg
  have te : tangent origin = derivAxis 1 (angularSlice data param) site.1 site.2 := (axis_germ zg 1).self_of_nhds
  have pe : field origin = angularSlice data param site.1 site.2 := zg.self_of_nhds
  have frame : regularFrame field origin := by
    change crossVec (field origin) (tangent origin) ≠ 0
    rw [te,pe]
    exact cross_ne tube chart _ (chamber_mem label)
  have tn : tangent origin ≠ 0 := by
    rw [te]; exact norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := site) chart (chamber_mem label))
  have ts : ContDiffAt ℝ 2 tangent origin := axis_joint (field := field) (order := 2) 1 (fs.of_le (by decide))
  have acs : ContDiffAt ℝ 1 acc origin := axis_joint (field := tangent) (order := 1) 1 ts
  have ns : ContDiffAt ℝ 5 normal origin := normal_regular fs frame
  have fe : ∀ᶠ arg : Args in 𝓝 origin, RadialDescent (sectionAt data param arg.1) →
      field arg = points data param arg.1 arg.2.1 arg.2.2 ∧ normal arg = sliceNormal (points data param arg.1) arg.2.1 arg.2.2 ∧
      tangent arg = derivAxis 1 (points data param arg.1) arg.2.1 arg.2.2 ∧
      acc arg = derivAxis 1 (derivAxis 1 (points data param arg.1)) arg.2.1 arg.2.2 := by
    filter_upwards [agree] with arg same allowed
    have eq := same allowed
    exact ⟨eq.self_of_nhds,(FoldedContactTraceLocality.normal_germ eq).self_of_nhds,(axis_germ eq 1).self_of_nhds,
      (axis_germ (axis_germ eq 1) 1).self_of_nhds⟩
  let base := ((0:Parameter),site.1)
  let top := fun (index : Fin 3) (arg : Joint) => sliceGap (normal (collect arg)) index
  let bot := fun (index : Fin 3) (arg : Joint) => sliceGap (field (collect arg)) index
  have cs : ContDiffAt ℝ 2 collect (base,site.2) := by unfold collect; fun_prop
  have ss : ContDiffAt ℝ 1 separate origin := by unfold separate; fun_prop
  have line : Tendsto (fun z : ℝ => ((0:Parameter),site.1,z)) (𝓝[Ioo 0 wall] site.2) (𝓝 origin) :=
    (show ContinuousAt (fun z : ℝ => ((0:Parameter),site.1,z)) site.2 by fun_prop).continuousWithinAt
  obtain ⟨reserve,positive,bounds⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have lower (index : Fin 3) : ∀ᶠ z in 𝓝[Ioo 0 wall] site.2, reserve * sourceGap z index ≤ bot index (base,z) := by
    filter_upwards [line fe,self_mem_nhdsWithin] with z he iz
    change _ ≤ sliceGap (field ((0:Parameter),site.1,z)) index
    rw [(he zd).1]
    simpa only [points,sectionAt,rowsAt_zero,parallelSlice,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,sourceGap] using
      (bounds site.1 z 0 (chamber_mem (Ioo_subset_Icc_self iz)) (by norm_num)).2 index
  have zeros : site.2 = wall → ∀ᶠ arg : Args in 𝓝 origin, RadialDescent (sectionAt data param arg.1) →
      top 2 (separate arg |>.1,wall) = 0 ∧ bot 2 (separate arg |>.1,wall) = 0 := by
    intro atWall
    let project := fun arg : Args => (arg.1,arg.2.1,wall)
    have pc : ContinuousAt project origin := by dsimp [project]; fun_prop
    have fixed : project origin = origin := by simp [project,origin,← atWall]
    filter_upwards [pc.tendsto (fixed.symm ▸ fe)] with arg hw allowed
    obtain ⟨pointEq,normalEq,_⟩ := hw allowed
    change sliceGap (normal (project arg)) 2 = 0 ∧ sliceGap (field (project arg)) 2 = 0
    rw [pointEq,normalEq]
    exact wall_zeros data (rowsAt data param arg.1) arg.2.1
  have centerWall (last : site.2 = wall) : bot 2 (base,wall) = 0 := ((zeros last).self_of_nhds zd).2
  choose ratio regular equal using fun index => FoldedParametricGapJets.ratio_chart (base := base) index label positive
    (gap_regular ((ns.of_le (by decide)).comp (f := collect) _ cs) index)
    (gap_regular ((fs.of_le (by decide)).comp (f := collect) _ cs) index) (lower index)
    (fun last h => last ▸ centerWall h)
  let meridian := fun arg : Args => ⟪acc arg,normal arg⟫_ℝ / ‖tangent arg‖ ^ 2
  let shape : Args → Coords 4 := fun arg => Fin.cons (meridian arg) (fun index => -(ratio index (separate arg)))
  have ms : ContDiffAt ℝ 1 meridian origin := (acs.inner ℝ (ns.of_le (by decide))).div
    (((ts.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).norm ℝ tn).pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr tn))
  refine ⟨field,normal,shape,fs.of_le (by decide),ns.of_le (by decide),?_,?_⟩
  · intro index
    refine Fin.cases ms (fun idx => ((regular idx).comp (f := separate) _ ss).neg) index
  · have wallEq : ∀ᶠ arg : Args in 𝓝 origin, RadialDescent (sectionAt data param arg.1) → site.2 = wall →
        top 2 (separate arg |>.1,wall) = 0 ∧ bot 2 (separate arg |>.1,wall) = 0 := by
      by_cases h : site.2 = wall
      · exact (zeros h).mono fun _ he allowed _ => he allowed
      · exact Eventually.of_forall fun _ _ he => (h he).elim
    filter_upwards [fe,ss.continuousAt.tendsto (eventually_all.mpr equal),wallEq] with arg he ratios hw allowed
    obtain ⟨ep,en,et,ea⟩ := he allowed
    refine ⟨ep,en,fun valid => funext (fun index => ?_)⟩
    refine Fin.cases ?_ (fun idx => ?_) index
    · change ⟪acc arg,normal arg⟫_ℝ / ‖tangent arg‖^2 = _
      rw [ea,en,et]; rfl
    · change -(ratio idx (separate arg)) = _
      rw [ratios idx valid (fun last edge => last ▸ hw allowed edge)]
      change -(sliceGap (normal arg) idx / sliceGap (field arg) idx) = _
      rw [ep,en,← neg_div]; rfl

end Cartan.FoldedFrozenSliceJets
