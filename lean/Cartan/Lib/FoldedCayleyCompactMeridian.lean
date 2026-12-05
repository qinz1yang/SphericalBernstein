import Cartan.Lib.FoldedFrozenSliceJets
import Cartan.Lib.FoldedInvariantTubeJetMetric
import Cartan.Lib.FoldedTubeHeightMeridian
import Cartan.Lib.CoreSlabMeridianRates

noncomputable section

open Set Filter Topology Function Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedCayleyCompactMeridian

open Folded FoldedSquareTube FoldedCenterPreparation FoldedInvariantTubeJetMetric FoldedSixJetRowChart
open FoldedSixJetInverseChart FoldedHessianMeridianJet FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)

abbrev Joint := Parameter × Triple
abbrev ray (pts : Field (Vec 3)) (pos : Triple) := parallelSlice pts (pos 0) (pos 1) (pos 2)
abbrev vertical (pts : Field (Vec 3)) (pos : Triple) := FoldedContactGram.ray pts (pos 0) (pos 1) (pos 2)
abbrev speed (pts : Field (Vec 3)) (param : ℝ) (pos : Triple) := -(measureSlice pts param (pos 0) (pos 1)).speed
def clock (param : ℝ) (pos : Triple) (index : Fin 3) := if index = 0 then (timeRate param (pos 0))⁻¹ else 0

def metric (pts : Field (Vec 3)) (param : ℝ) (pos : Triple) : SqMat 3 :=
  gramBlock (timeRate param (pos 0)) (coordinateDeriv (ray pts) pos)

def hessian (pts : Field (Vec 3)) (param : ℝ) (pos : Triple) : SqMat 3 := Matrix.of fun row col =>
  coordinateDeriv (speed pts param) pos row * clock param pos col +
    ⟪coordinateDeriv (vertical pts) pos row, coordinateDeriv (ray pts) pos col⟫_ℝ

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem local_fields {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) :
    ∃ (position normal : Joint → Vec 3) (drift : Joint → ℝ), ContDiffAt ℝ 2 position (0,pos) ∧
      ContDiffAt ℝ 2 normal (0,pos) ∧ ContDiffAt ℝ 2 drift (0,pos) ∧
      ∀ᶠ arg : Joint in 𝓝 (0,pos), RadialDescent (sectionAt data param arg.1) →
        (fun sample => position (arg.1,sample)) =ᶠ[𝓝 arg.2] ray (points data param arg.1) ∧
        (fun sample => normal (arg.1,sample)) =ᶠ[𝓝 arg.2] vertical (points data param arg.1) ∧
        (fun sample => drift (arg.1,sample)) =ᶠ[𝓝 arg.2] speed (points data param arg.1) param := by
  let site := (pos 0,pos 1)
  let origin : Parameter × Site := (0,site)
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have chart := Proof.folded_square_reference_chart data param tube buffer.radial
  obtain ⟨field,fs,agree⟩ := local_chart tube buffer.radial (site := site) (chamber_mem label)
  have zd : RadialDescent (sectionAt data param 0) := by rw [sectionAt,rowsAt_zero]; exact buffer.radial
  have zg := agree.self_of_nhds zd
  rw [points_zero] at zg
  let centerNormal := fun arg : Parameter × Site => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2
  have perp : FoldedParametricContactDensity.regularFrame field origin := by
    change crossVec (field origin) (derivAxis 1 (fiberField field 0) site.1 site.2) ≠ 0
    rw [show field origin = _ from zg.self_of_nhds,show derivAxis 1 (fiberField field 0) site.1 site.2 = _ from (axis_germ zg 1).self_of_nhds]
    exact cross_ne tube chart _ (chamber_mem label)
  have ns : ContDiffAt ℝ 2 centerNormal origin := (FoldedParametricContactDensity.normal_regular fs perp).of_le (by decide)
  let project := fun arg : Joint => (arg.1,(arg.2 0,arg.2 1))
  have cs (idx : Fin 3) : ContDiffAt ℝ 2 (fun arg : Joint => arg.2 idx) (0,pos) := by fun_prop
  have ps : ContDiffAt ℝ 2 project (0,pos) := contDiffAt_fst.prodMk ((cs 0).prodMk (cs 1))
  have first := (fs.of_le (by decide : (2:WithTop ℕ∞) ≤ 6)).comp (f := project) (0,pos) ps
  have second := ns.comp (f := project) (0,pos) ps
  let position := fun arg : Joint => Real.cos (arg.2 2) • field (project arg) + Real.sin (arg.2 2) • centerNormal (project arg)
  let normal := fun arg : Joint => (-Real.sin (arg.2 2)) • field (project arg) + Real.cos (arg.2 2) • centerNormal (project arg)
  let vel := fun arg : Parameter × Site => derivAxis 0 (fiberField field arg.1) arg.2.1 arg.2.2
  let drift := fun arg : Joint => -⟪timeRate param (arg.2 0) • vel (project arg),centerNormal (project arg)⟫_ℝ
  have vs : ContDiffAt ℝ 2 vel origin := axis_joint (order := 2) 0 (fs.of_le (by decide))
  have rate : ContDiffAt ℝ 2 (fun arg : Joint => timeRate param (arg.2 0)) (0,pos) := by
    unfold timeRate; fun_prop (disch := positivity)
  refine ⟨position, normal, drift, ((cs 2).cos.smul first).add ((cs 2).sin.smul second),
    ((cs 2).sin.neg.smul first).add ((cs 2).cos.smul second), ((rate.smul (vs.comp (f := project) (0,pos) ps)).inner ℝ second).neg, ?_⟩
  filter_upwards [ps.continuousAt.tendsto agree] with arg hg desc
  have germ := hg desc
  have incl : ContinuousAt (fun sample : Triple => (sample 0,sample 1)) arg.2 := by fun_prop
  have facts := incl.tendsto.eventually (germ.and ((FoldedContactTraceLocality.normal_germ germ).and (axis_germ germ 0)))
  refine ⟨?_,?_,?_⟩ <;> filter_upwards [facts] with sample he
  all_goals
    change _ ∧ _ ∧ _ at he
    obtain ⟨valueEq,normalEq,rateEq⟩ := he
    change field (project (arg.1,sample)) = points data param arg.1 (sample 0) (sample 1) at valueEq
    change centerNormal (project (arg.1,sample)) = sliceNormal (points data param arg.1) (sample 0) (sample 1) at normalEq
    change vel (project (arg.1,sample)) = derivAxis 0 (points data param arg.1) (sample 0) (sample 1) at rateEq
    dsimp only [position,normal,drift]; simp only [valueEq,normalEq,rateEq] <;> rfl

theorem local_matrices {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) :
    ∃ blocks bends : Joint → SqMat 3, ContinuousAt blocks (0,pos) ∧ ContinuousAt bends (0,pos) ∧
      ∀ᶠ arg in 𝓝 (0,pos), RadialDescent (sectionAt data param arg.1) →
        blocks arg = metric (points data param arg.1) param arg.2 ∧ bends arg = hessian (points data param arg.1) param arg.2 := by
  obtain ⟨position,normal,drift,ps,ns,ds,agree⟩ := local_fields hp tube label
  let block := fun arg : Joint => gramBlock (timeRate param (arg.2 0)) (velocity position arg)
  let bend := fun arg : Joint => Matrix.of fun row col => velocity drift arg row * clock param arg.2 col + ⟪velocity normal arg row,velocity position arg col⟫_ℝ
  have rate : ContinuousAt (fun arg : Joint => (timeRate param (arg.2 0))⁻¹) (0,pos) := by unfold timeRate; fun_prop (disch := positivity)
  have velP := velocity_cont (ps.of_le (by decide : (1:WithTop ℕ∞) ≤ 2))
  have velN := velocity_cont (ns.of_le (by decide : (1:WithTop ℕ∞) ≤ 2))
  have velD := velocity_cont (ds.of_le (by decide : (1:WithTop ℕ∞) ≤ 2))
  refine ⟨block,bend,continuousAt_pi.mpr (fun row => continuousAt_pi.mpr (fun col => ?_)),
    continuousAt_pi.mpr (fun row => continuousAt_pi.mpr (fun col => ?_)),?_⟩
  · dsimp only [block,gramBlock,Matrix.of_apply]
    apply ((velP row).inner (velP col)).add
    split_ifs <;> first | exact rate.pow 2 | exact continuousAt_const
  · dsimp only [bend,Matrix.of_apply,clock]
    apply ContinuousAt.add _ ((velN row).inner (velP col))
    apply (velD row).mul
    split_ifs <;> first | exact rate | exact continuousAt_const
  · filter_upwards [agree,ps.eventually (by decide),ns.eventually (by decide),ds.eventually (by decide)] with arg good rp rn rd desc
    obtain ⟨ap,an,ad⟩ := good desc
    have ep := funext fun idx => (velocity_deriv (rp.differentiableAt (by decide)) ap idx).deriv
    have en := funext fun idx => (velocity_deriv (rn.differentiableAt (by decide)) an idx).deriv
    have ed := funext fun idx => (velocity_deriv (rd.differentiableAt (by decide)) ad idx).deriv
    change coordinateDeriv _ arg.2 = _ at ep en ed
    exact ⟨by simp only [block,metric,ep],by simp only [bend,hessian,ep,en,ed]⟩

end Cartan.FoldedCayleyCompactMeridian
