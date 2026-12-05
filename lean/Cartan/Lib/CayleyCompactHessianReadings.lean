import Cartan.Lib.CayleyBufferedMeridianRank
import Cartan.Lib.CayleyParametricMetricOneJet
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedCayleyMetricLocality

noncomputable section

open Set Filter Function Topology Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.CayleyCompactHessianReadings

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedHessianMeridianJet FoldedInvariantTubeJetMetric CayleyMeridianHessianReadout
open FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)

attribute [local irreducible] Folded.roundSection Folded.fittedRows
set_option maxRecDepth 5000

def value (pts : Field (Vec 3)) (param : ℝ) (pos : Triple) (row col : Fin 6) :=
  let metric := tubeMetric pts param
  reading (metric (full pos)) (coordinateDeriv metric (full pos)) row col

theorem value_congr {left right : Field (Vec 3)} (param : ℝ) {pos : Triple}
    (agree : uncurry left =ᶠ[𝓝 (pos 0,pos 1)] uncurry right) : value left param pos = value right param pos := by
  have eqn := FoldedCayleyMetricLocality.metric_germ (coord := full pos) param agree
  funext row col
  dsimp only [value]
  rw [eqn.self_of_nhds,FoldedVolumeRatioGermTransfer.derivative_congr eqn]

theorem close_near {moving : MovingData} {param eps : ℝ} (hp : 0 < param) (tube : BufferedTube moving param)
    (he : 0 < eps) {pos : Triple} (label : pos 1 ∈ Icc 0 wall) (small : |pos 2| ≤ 1/2^22) :
    ∀ᶠ arg : Parameter × Triple in 𝓝 (0,pos), RadialDescent (sectionAt moving param arg.1) → ∀ row col,
      |value (angularSlice moving param) param arg.2 row col - value (points moving param arg.1) param arg.2 row col| ≤ eps := by
  let site := (pos 0,pos 1)
  let origin : Parameter × Triple := (0,pos)
  let project := fun arg : Parameter × Triple => (arg.1,arg.2 0,arg.2 1)
  let lift := fun arg : Parameter × Triple => (arg.1,full arg.2)
  have pc : ContinuousAt project origin := by dsimp [project]; fun_prop
  have lc : ContinuousAt lift origin := by
    apply ContinuousAt.prodMk continuousAt_fst
    apply continuousAt_pi.mpr; intro k; fin_cases k <;> simp only [full,BindingCayleyColumns.center] <;> fun_prop
  have buf := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have zd : RadialDescent (sectionAt moving param 0) := by rw [sectionAt,rowsAt_zero]; exact buf.radial
  obtain ⟨field,fs,agree⟩ := local_chart tube buf.radial (site := site) (chamber_mem label)
  have frozen := agree.self_of_nhds zd
  rw [points_zero] at frozen
  have fr : FoldedParametricContactDensity.regularFrame field (0,site) := by
    have e : field (0,site) = angularSlice moving param site.1 site.2 := frozen.self_of_nhds
    have t : derivAxis 1 (fiberField field 0) site.1 site.2 = derivAxis 1 (angularSlice moving param) site.1 site.2 :=
      (axis_germ frozen 1).self_of_nhds
    unfold FoldedParametricContactDensity.regularFrame
    rw [e,t]
    exact cross_ne tube (Proof.folded_square_reference_chart moving param tube buf.radial) _ (chamber_mem label)
  let metric := fun arg : Parameter × Coords 6 => tubeMetric (fiberField field arg.1) param arg.2
  have hs : ContDiffAt ℝ 1 metric (lift origin) := CayleyParametricMetricOneJet.metric_joint hp fs fr
  have hj : ContinuousAt (fun arg : Parameter × Coords 6 => coordinateDeriv (tubeMetric (fiberField field arg.1) param) arg.2) (lift origin) :=
    continuousAt_pi.mpr fun idx => (CayleyParametricMetricOneJet.partial_joint (order := 0) hs idx).continuousAt
  have eqn := (FoldedCayleyMetricLocality.metric_germ (coord := full pos) param frozen).self_of_nhds
  have hu : IsUnit (block (metric (lift origin))).det := by
    change IsUnit (block (tubeMetric (fiberField field 0) param (full pos))).det
    rw [eqn]
    exact (CayleyBufferedMeridianRank.fitted_rank hp tube label (small.trans (by norm_num))).1
  let vals := fun (arg : Parameter × Triple) => value (fiberField field arg.1) param arg.2
  let freeze := fun arg : Parameter × Triple => ((0:Parameter),arg.2)
  have fc : ContinuousAt freeze origin := continuousAt_const.prodMk continuousAt_snd
  have close (row col : Fin 6) : ∀ᶠ arg in 𝓝 origin, |vals (freeze arg) row col - vals arg row col| ≤ eps := by
    have vc : ContinuousAt (fun arg => vals arg row col) origin :=
      (reading_continuous hs.continuousAt hj hu row col).comp (f := lift) lc
    have diff := ((vc.comp (f := freeze) fc).sub vc).abs
    have upper : |vals (freeze origin) row col - vals origin row col| < eps := by simpa only [show freeze origin = origin from rfl,sub_self,abs_zero] using he
    exact (diff.eventually_lt continuousAt_const upper).mono fun _ h => h.le
  have ag := pc.tendsto agree
  have allClose := eventually_all.mpr fun row => eventually_all.mpr (close row)
  filter_upwards [ag,fc.tendsto ag,allClose] with arg current ref bounds descent row col
  have currentEq := value_congr (pos := arg.2) param (current descent)
  have refGerm := ref zd
  change uncurry (fiberField field 0) =ᶠ[𝓝 (arg.2 0,arg.2 1)] uncurry (points moving param 0) at refGerm
  rw [points_zero] at refGerm
  have refEq := value_congr (pos := arg.2) param refGerm
  rw [← currentEq,← refEq]
  exact bounds row col

end Cartan.CayleyCompactHessianReadings
