import Cartan.Spec.folded_gate_smooth_limit_height
import Cartan.Lib.FoldedGateWindowHeightJets
import Cartan.Lib.FoldedGatePhysicalJetLimit

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedGateImages FoldedGateSheetLimits
  FoldedGateHeightSubsequence FoldedGateLimitReadout FoldedSheetJetConvergence

set_option maxHeartbeats 1600000

attribute [local irreducible] roundSection sectionSlice physicalAngularGraph graphRange

theorem folded_gate_smooth_limit_height : Cartan.Spec.folded_gate_smooth_limit_height := by
  intro moving dim rows force tolerance dimension param sectionMap tube _ ready buffer states limit members timeLimit sheets map embedding image
  classical
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have regular := fun band => (cap band).1
  have forceSmooth : ContDiff ℝ ∞ force := ready.2.2.2.2.1
  choose maps heights solutions gates ranges using members
  obtain ⟨subseq, height, increasing, continuousHeight, signed, size, ⟨radial, lip, representation⟩, boxes⟩ :=
    FoldedGateHeightSubsequence.extract hp tube cap buffer solutions gates
  let seq := heights ∘ subseq
  let surfaces : ℕ → Surface dim := fun index => (states (subseq index)).2
  have smoothSheets : SmoothSheetLimit surfaces limit.2 := FoldedGateWindowHeightJets.subsequence sheets increasing
  have images (index : ℕ) : (surfaces index : Set (Sphere (dim + 5))) = graphRange dim sectionMap (seq index) :=
    (ranges (subseq index)).symm.trans (solutions (subseq index)).image
  have limitImage := FoldedGateHeightRanges.graphRange_limit hp tube regular buffer boxes images smoothSheets.1
  obtain ⟨read, transverse⟩ := transverse_readout hp tube cap buffer size lip representation
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have valid {label : ℝ} (inside : label ∈ Ioo 0 (Real.pi / 6)) : label ∈ labels :=
    ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have jets (site : Plane) (inside : site.2 ∈ Ioo 0 (Real.pi / 6)) :
      Jets (fun index => uncurry (seq index)) (uncurry height) (fun _ => site) site := by
    have hood : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site := (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, inside⟩
    obtain ⟨readLip, vanishes, along⟩ := transverse axis unit site (valid inside)
    apply FoldedGateWindowHeightJets.recover (path := place param sectionMap axis) (read := read)
      (fun amount => place_smooth hp tube regular buffer unit inside amount) (continuousHeight.continuousAt)
      (fun index => (solutions (subseq index)).smoothHeight.contDiffAt hood) (boxes.pointwise site.1 (valid inside)) smoothSheets _ _ readLip _ along
    · rw [limitImage]
      filter_upwards [hood] with other mem using incidence hp tube regular buffer unit height (valid mem.2)
    · intro index
      rw [images index]
      filter_upwards [hood] with other mem using incidence hp tube regular buffer unit (seq index) (valid mem.2)
    · rwa [limitImage]
  have smoothHeight : ChamberSmooth height := fun site inside => (jets site inside.2).smooth.contDiffWithinAt
  have sizeWide (time label : ℝ) (hl : label ∈ labels) := (size time label hl).trans (by norm_num : (1/2^23 : ℝ) ≤ 1/2^18)
  refine ⟨height, ⟨embedding, image.trans limitImage, continuousHeight.continuousOn, smoothHeight, signed, ?_⟩, size, ?_⟩
  · intro beta label inside direction unitDirection
    let source := (beta, label)
    let physical := physicalAngularGraph param sectionMap
    have physicalJets := FoldedGatePhysicalJetLimit.sample_jets hp tube regular buffer (source := source) inside
      (jets (FoldedEndpointGraphChart.coordinates sectionMap source) inside.2)
    have geom := FoldedEndpointPrincipalMeridian.regular hp tube regular buffer smoothHeight sizeWide
    obtain ⟨_, _, rank, axial, gaps⟩ := geom beta label inside
    have normalUnit : ‖compactNormal (physical height) beta label‖ = 1 := by
      obtain ⟨hs, inj⟩ := FoldedEndpointPrincipalMeridian.immersed_graph hp tube regular buffer smoothHeight sizeWide (site := source) inside
      apply (FoldedEndpointMeridianTrace.orthonormal_jets _ (site := source) inside hs inj _).1
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show source ∈ Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo 0 (Real.pi/6) from inside)]
        with other mem using (geom other.1 other.2 mem).2.1
    have traceLimit := FoldedGatePhysicalJetLimit.trace_limit dim physicalJets rank normalUnit axial gaps
    have time : Tendsto (fun index => ((states (subseq index)).1 : ℝ)) atTop (𝓝 (limit.1 : ℝ)) :=
      (continuous_subtype_val.tendsto _).comp (timeLimit.comp increasing.tendsto_atTop)
    have sampled := (forceSmooth.continuous.comp (PhysicalGraphPlacement.meridian direction unitDirection).continuous).continuousAt.tendsto.comp physicalJets.values
    apply tendsto_nhds_unique traceLimit
    exact ((tendsto_const_nhds.sub time).mul sampled).congr (fun index => ((solutions (subseq index)).trace beta label inside direction unitDirection).symm)
  · intro time label inside
    let site := (time, label)
    have atSite := jets site inside
    have first := FoldedGatePhysicalJetLimit.coordinate_first atSite 0
    have second := FoldedGatePhysicalJetLimit.coordinate_first atSite 1
    let slice := measureSlice (sectionSlice sectionMap) param time label
    let evaluate := fun pair : ℝ × ℝ => Real.sqrt (((timeRate param time * pair.1 - slice.drift * pair.2) ^ 2) /
      (1 + slice.speed ^ 2) + pair.2 ^ 2 / slice.length ^ 2)
    have cont : Continuous evaluate := by dsimp only [evaluate]; fun_prop
    exact le_of_tendsto ((cont.tendsto _).comp (first.prodMk_nhds second)) (.of_forall fun index => (gates (subseq index)).2 time label inside)

end Cartan.Proof
