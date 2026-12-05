import Cartan.Lib.PreparedCayleyAmbientReader
import Cartan.Lib.CayleyAmbientContraction
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Proof.folded_six_jet_local_readings_compact_transfer
import Cartan.Spec.folded_sharp_prepared_cayley_compact_scalar_errors

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PreparedCayleyAmbientReadings

open AngularCylinder Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedSharpDistanceCharts FoldedCayleyMatrixScalarChart CayleyFiniteCylinderJets CayleyAmbientContraction

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows heightThirdSq

def speed (param : ℝ) (sectionMap : Field (Vec 4)) (site : Coords 3) :=
  (sectionMetric param sectionMap (atSample site))⁻¹ 2 2

def thirdSize (param : ℝ) (sectionMap : Field (Vec 4)) (site : Coords 3) :=
  heightThirdSq (sectionMetric param sectionMap) (atSample site)

theorem local_scalars {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {site : Coords 3} (closed : closedSample site) :
    LocalReading data param (speed param) site ∧ LocalReading data param (thirdSize param) site := by
  obtain ⟨model,height,ms,hs,patches⟩ := PreparedCayleyAmbientReader.readouts positive tube (site 0) (site 1) (site 2)
    (closed.2.trans_lt (by norm_num))
  let origin : Parameter × Coords 3 := (0,site)
  let route := fun arg : Parameter × Coords 3 => (arg.1,atSample arg.2)
  have routeC : ContinuousAt route origin := by
    apply continuousAt_fst.prodMk
    apply continuousAt_pi.mpr
    intro idx
    fin_cases idx <;> simp [atSample,BindingMeridianBlockAlgebra.extend] <;> fun_prop
  let sample := fun arg : Parameter × Coords 3 => (arg.1,model (route arg))
  have sc : ContinuousAt sample origin := continuousAt_fst.prodMk (ms.continuousAt.comp (f := route) routeC)
  let gradSq := fun arg : Parameter × Point 6 => length (grad (fiber height arg.1) arg.2)^2
  let thirdSq := fun arg : Parameter × Point 6 => ambientSquare (fiber height arg.1) arg.2
  have gc := (gradient_regular (order := 2) hs).continuousAt
  have gradC : ContinuousAt gradSq (sample origin) := by
    change ContinuousAt (fun arg : Parameter × Point 6 => length (grad (fiber height arg.1) arg.2)^2) _
    simp only [length_sq]
    exact (Contact.cylPairMap.continuous.continuousAt.comp gc).clm_apply gc
  have thirdC : ContinuousAt thirdSq (sample origin) := by
    have projected (axis : Fin 7) : ContinuousAt (fun arg : Parameter × Point 6 => tangent arg.2 (axes axis)) (sample origin) := by
      unfold tangent; fun_prop
    exact tendsto_finsetSum _ fun idx _ => ((third_regular hs (projected idx.1) (projected idx.2.1) (projected idx.2.2)).pow 2).tendsto
  have equal : ∀ᶠ arg : Parameter × Coords 3 in 𝓝 origin, SectionBuffer (sectionAt data param arg.1) →
      FoldedFrozenJetWindow.Regular arg.2 → gradSq (sample arg) = speed param (sectionAt data param arg.1) arg.2 ∧
        thirdSq (sample arg) = thirdSize param (sectionAt data param arg.1) arg.2 := by
    filter_upwards [routeC.tendsto patches] with arg get buffer valid
    have rank := FoldedFinePrescribedVolume.buffered_metric (param := param) buffer positive.le
      (time := arg.2 0) valid.1 (valid.2.le.trans (by norm_num))
    obtain ⟨agree,patch⟩ := get buffer valid.1 rank
    have gradEq := gradient_square patch rank
    have thirdEq := third_square patch rank
    change model (route arg) = _ at agree
    dsimp only [gradSq,thirdSq,sample]
    rw [agree]
    exact ⟨gradEq,thirdEq⟩
  exact ⟨⟨_,gradC.comp sc,equal.mono fun _ hv buf reg => (hv buf reg).1⟩,
    ⟨_,thirdC.comp sc,equal.mono fun _ hv buf reg => (hv buf reg).2⟩⟩

theorem compact_errors : Cartan.Spec.folded_sharp_prepared_cayley_compact_scalar_errors := by
  intro moving dim dimension param tube window compact error positive
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  have gl := Proof.folded_six_jet_local_readings_compact_transfer moving dim dimension tube (speed param)
    (fun _ hs => (local_scalars hp tube hs).1) window compact error positive
  have tl := Proof.folded_six_jet_local_readings_compact_transfer moving dim dimension tube (thirdSize param)
    (fun _ hs => (local_scalars hp tube hs).2) window compact error positive
  obtain ⟨cutoff,cp,ready⟩ := gl.and tl
  refine ⟨cutoff,cp,?_⟩
  intro rows force prepared preparedMetric fittedMetric time label amp member interior small coord
  let site : Coords 3 := ![time,label,amp]
  have valid : FoldedFrozenJetWindow.Regular site := ⟨interior,small⟩
  have coordEq : atSample site = coord := rfl
  obtain ⟨first,last⟩ := ready rows force prepared
  dsimp only [preparedMetric,fittedMetric]
  simpa only [speed,thirdSize,sectionMetric,FoldedFittedCenterHessian.fitted_slice,coordEq,param] using
    And.intro (first site member valid) (last site member valid)

end Cartan.PreparedCayleyAmbientReadings
