import Cartan.Lib.FoldedSpliceSheetRecovery

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSignedParallelCoordinates FoldedPhysicalParallelCoordinates
open FoldedLocalTraceSplice FoldedLocalMeridianPrescription FoldedCompactChartRecovery FoldedSignedAxialSlice
open FoldedAngularReflectionLaw FoldedCompactSplicePatching FoldedSpliceSpectralActions FoldedSpliceChamberFibres
open FoldedSpliceSmoothNeighborhood FoldedSpliceSheetRecovery FoldedSignedTraceQuotient FoldedClosedAngularGaps

private theorem spliceAnnulus_compact {param scale : ℝ} (hp : 0 < param) (hs : 0 < scale) :
    ∃ radius : ℝ, radius < 1 ∧ ∀ i : AnnulusTest param scale, testParam i ∈ positiveDomain radius := by
  let upper := param / scale ^ 2
  have hu : 0 < upper := div_pos hp (sq_pos_of_pos hs)
  have small : upper / (1 + upper) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨√(upper / (1 + upper)), (Real.sqrt_lt' zero_lt_one).mpr (by simpa using small), ?_⟩
  intro i
  let e := Real.exp (2 * i.val.1)
  have he : 0 < e := Real.exp_pos _
  have hden : 0 < param + e := add_pos hp he
  have htest : scale < √(param / (param + e)) := i.property.2.2
  have squared := (sq_lt_sq₀ hs.le (Real.sqrt_nonneg _)).mpr htest
  rw [Real.sq_sqrt (div_pos hp hden).le] at squared
  have prod := (lt_div_iff₀ hden).mp squared
  have argument : e ≤ upper := (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith only [prod, mul_nonneg (sq_nonneg scale) hp.le])
  have quotient : e / (1 + e) ≤ upper / (1 + upper) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [argument])
  exact ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt quotient⟩, ⟨i.property.1.1.le,i.property.1.2.le⟩, abs_le.mp i.property.2.1.le⟩

private theorem splice_local_trace {data : MovingData} {param scale : ℝ} (hp : 0 < param) (hs : 0 < scale)
    (tube : BufferedTube data param) (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (dim : ℕ) : LocalTraceQuotient dim param scale (roundSection data rows) := by
  let field := packedChart data rows param
  let samples := testParam (param := param) (scale := scale)
  let values := testTrace dim (param := param) (scale := scale) (roundSection data rows)
  have sample_agreement : testSample (param := param) (scale := scale) (roundSection data rows) = field ∘ samples := by
    funext test
    simpa only [testSample, field, samples, comp_apply, testParam, packedChart] using
      (sample_packed hp data tube rows buffer test.val.1 test.val.2.1 test.val.2.2 test.property.1)
  obtain ⟨radius, small, included⟩ := spliceAnnulus_compact hp hs
  have continuousField : ContinuousOn field (positiveDomain radius) := by
    intro p member
    have good := in_domain small member
    have smooth := (signed_chart_regular tube rows cap buffer p good.bounded good.label good.height).1.self_of_nhds
    exact ((FoldedPhysicalCenterFrame.pack_smooth hp (p := chart (signedAngular data rows) p) good.bounded).comp p smooth).continuousAt.continuousWithinAt
  unfold LocalTraceQuotient
  rw [sample_agreement]
  apply patches (domain_compact radius) field continuousField samples included values
  intro base member
  have good := in_domain small member
  obtain ⟨recover,atBase,smooth,recovered⟩ := smooth_recovery hp tube cap buffer good
  let value := extendedValue data rows param dim
  have reg : SmoothNear value base := value_near hp tube rows cap buffer good.bounded member.2.1 good.height dim
  have toBase : Tendsto recover (𝓝 (field base)) (𝓝 base) := by
    simpa only [atBase] using smooth.self_of_nhds.continuousAt.tendsto
  refine ⟨value ∘ recover,?_,?_⟩
  · filter_upwards [smooth,toBase.eventually reg] with x hr hv
    exact hv.comp x hr
  · intro g other ho collide
    obtain ⟨a,s,w,which,sign,moved⟩ := incident_word hp tube cap buffer g good (in_domain small ho) member.2.1 collide
    have cont : Continuous (word a s w) := (optional_continuous w .wall).comp ((optional_continuous s .seam).comp (optional_continuous a .axial))
    have toFoot : Tendsto (word a s w) (𝓝 other) (𝓝 base) := by
      simpa only [which] using (cont.continuousAt (x := other)).tendsto
    filter_upwards [toFoot.eventually recovered] with q left i hi
    subst q
    have ⟨_,axBound,_⟩ := test_bounds i
    have ⟨bound,axisNZ,off⟩ := word_regular i a s w
    change value (recover (shift g (field (samples i)))) = _
    calc
      _ = value (recover (field (word a s w (samples i)))) := congrArg (value ∘ recover) (moved (samples i) axBound).symm
      _ = value (word a s w (samples i)) := congrArg value left
      _ = regularValue data rows param dim (word a s w (samples i)) := value_agrees hp tube rows cap buffer dim bound axisNZ off
      _ = (if s then -1 else 1) * regularValue data rows param dim (samples i) := word_value hp tube cap buffer dim a s w axBound
      _ = unitSign g.2 * values i := congrArg₂ (· * ·) sign (tested_value hp tube rows cap buffer dim i)

theorem cartan_folded_angular_force_splice : Cartan.Spec.cartan_folded_angular_force_splice := by
  apply packet_of_localTrace
  intro data dim dimension param tube rows cap buffer scale scaleBounds
  have lower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have positive : 0 < param := div_pos (by norm_num) (by linarith)
  exact splice_local_trace positive scaleBounds.1 tube rows cap buffer dim

end Cartan.Proof
