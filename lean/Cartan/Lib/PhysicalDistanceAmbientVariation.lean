import Cartan.Lib.PhysicalDistanceGateLimit
import Cartan.Spec.cartan_physical_distance_gated_area_functional

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceAmbientVariation

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceSectionJet PhysicalDistanceJetVariation
  PhysicalDistanceJetBounds PhysicalDistanceGateLimit PhysicalDistanceJetFields

private def clip (value : ℝ) := max (-(1 / 1024 : ℝ)) (min (1 / 1024) value)

private theorem clip_bound (value : ℝ) : |clip value| ≤ 1 / 1024 :=
  abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private theorem clip_eq {value : ℝ} (bound : |value| ≤ 1 / 1024) : clip value = value := by
  rw [clip, min_eq_right (abs_le.mp bound).2, max_eq_right (abs_le.mp bound).1]

private theorem realizeJet {dim : ℕ} (point : Vec (dim + 6)) (value : ℝ) (linear : Vec (dim + 6) →L[ℝ] ℝ) :
    ∃ (height : Height dim) (regular : ContDiff ℝ 2 height), ofHeight height regular point = (value, linear) := by
  let height := fun loc => value + linear (loc - point)
  have regular : ContDiff ℝ 2 height := contDiff_const.add (linear.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨height, regular, ?_⟩
  have deriv : HasFDerivAt height linear point := by
    simpa [height, Function.comp_def] using ((linear.hasFDerivAt.comp point ((hasFDerivAt_id point).sub_const point)).const_add value)
  exact Prod.ext (by simp [ofHeight, height]) deriv.fderiv

private theorem regular_extension {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center) :
    ∃ extension : JetField (dim + 6) × (ℝ × ℝ) → State, Continuous extension ∧
      (∀ field pair, pair ∈ chamber → areaVector (extension (field, pair)) ≠ 0) ∧
      ∀ (height : Height dim) (regular : ContDiff ℝ 2 height), insideTube dim center height →
        ∀ pair ∈ chamber, extension (ofHeight height regular, pair) = stateAt dim center height pair := by
  obtain ⟨base, baseCont, baseEq⟩ := state_extension (height := (0 : Height dim)) tube contDiff_const
  obtain ⟨pos, posReg, posEq⟩ := PhysicalSectionRealization.section_extension tube
  let sample := Polar.sectionPoint dim ∘ pos
  have sampleReg : ContDiff ℝ 2 sample := ((Polar.contDiff_sectionPoint dim).of_le (by decide)).comp (posReg.of_le (by decide))
  let pulled := fun arg : JetField (dim + 6) × (ℝ × ℝ) => pullJet (arg.1 (sample arg.2)) (fderiv ℝ sample arg.2)
  have continuousField : Continuous (fun arg : JetField (dim + 6) × (ℝ × ℝ) => arg.1 (sample arg.2)) := by fun_prop
  have pullCont : Continuous pulled := (continuous_pullJet (dim + 6)).comp
    (continuousField.prodMk ((sampleReg.continuous_fderiv (by decide)).comp continuous_snd))
  let extension := fun arg : JetField (dim + 6) × (ℝ × ℝ) => ((base arg.2).1, clip (pulled arg).1, (pulled arg).2)
  have clipCont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have agree (height : Height dim) (regular : ContDiff ℝ 2 height) (pair : ℝ × ℝ) (member : pair ∈ chamber) :
      pulled (ofHeight height regular, pair) = heightJet dim center height pair := by
    have germ : height ∘ sample =ᶠ[𝓝 pair] Function.uncurry (sectionHeight dim center height) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with coord inside
      have box := PhysicalChamberOrbitSigns.mem_box inside
      exact congrArg (fun pt => height (Polar.sectionPoint dim pt)) (posEq coord.1 box.1 coord.2 box.2)
    exact (pullJet_ofHeight regular (sampleReg.differentiable (by decide) pair)).trans <| Prod.ext germ.eq_of_nhds
      (funext fun index => congrArg (fun linear : (ℝ × ℝ) →L[ℝ] ℝ => linear (PhysicalChamberJets.axis index)) germ.fderiv_eq)
  have sameFrame (pair : ℝ × ℝ) (member : pair ∈ chamber) : (base pair).1 = frameAt center pair :=
    congrArg (fun state : State => state.1) (baseEq member).symm
  refine ⟨extension, (baseCont.fst.comp continuous_snd).prodMk ((clipCont.comp pullCont.fst).prodMk pullCont.snd), ?_, ?_⟩
  · intro field pair member
    let raw := field (sample pair)
    obtain ⟨height, reg, atPoint⟩ := realizeJet (dim := dim) (sample pair) (clip raw.1) raw.2
    have matchJet : heightJet dim center height pair = (clip raw.1, (pulled (field, pair)).2) := by
      rw [← agree height reg pair member]
      change pullJet (ofHeight height reg (sample pair)) _ = _
      rw [atPoint]
      rfl
    have matchState : extension (field, pair) = stateAt dim center height pair :=
      Prod.ext (sameFrame pair member) matchJet.symm
    rw [matchState]
    apply nonzero_at_slab_height tube bounds reg member
    change |(heightJet dim center height pair).1| ≤ _
    rw [matchJet]
    exact clip_bound _
  · intro height regular inside pair member
    refine Prod.ext (sameFrame pair member) ?_
    change (clip (pulled (ofHeight height regular, pair)).1, (pulled (ofHeight height regular, pair)).2) = _
    have valueBound : |(heightJet dim center height pair).1| ≤ 1 / 1024 := inside pair member
    rw [agree height regular pair member, clip_eq valueBound]
    rfl

theorem gated_area_functional : Cartan.Spec.cartan_physical_distance_gated_area_functional := by
  intro dim center normal dimension tube bounds test signed
  have : NeZero dim := ⟨by omega⟩
  obtain ⟨extension, continuousExt, regular, agrees⟩ := regular_extension tube bounds
  let direct := testDirection dim center test
  obtain ⟨meas, bound, bounded⟩ := state_measurable_bounded tube signed.regular
  have measurableDir : AEMeasurable direct chamberMeasure := aemeasurable_const.prodMk meas.snd
  have aeMem : ∀ᵐ pair ∂chamberMeasure, pair ∈ chamber := ae_restrict_mem PhysicalTrialQuadrature.chamber_measurable
  have boundDir : ∀ᵐ pair ∂chamberMeasure, ‖direct pair‖ ≤ bound := aeMem.mono fun pair member =>
    (show ‖direct pair‖ ≤ ‖stateAt dim center test pair‖ by simp [direct, testDirection, stateAt, Prod.norm_def]).trans (bounded pair member)
  let functional := fun field => calibration dim * ∫ pair in chamber, fderiv ℝ (density dim) (extension (field, pair)) (direct pair)
  refine ⟨functional, continuous_iff_seqContinuous.mpr ?_, ?_⟩
  · intro sequence field convergence
    let box := Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6)
    have comp : IsCompact ((insert field (range sequence)) ×ˢ box) := convergence.isCompact_insert_range.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨radius, estimate⟩ := comp.bddAbove_image continuousExt.norm.continuousOn
    have size (index : ℕ) : ∀ᵐ pair ∂chamberMeasure, ‖extension (sequence index, pair)‖ ≤ radius :=
      aeMem.mono fun pair member => estimate ⟨(sequence index, pair), ⟨mem_insert_of_mem _ (mem_range_self _),
        ⟨Ioo_subset_Icc_self member.1, Ioo_subset_Icc_self member.2⟩⟩, rfl⟩
    have tend := BoundedFirstVariationLimit.tendsto_integral_fderiv (density_locallyLipschitz dim)
      (fun index => (continuousExt.comp ((continuous_const (y := sequence index)).prodMk continuous_id)).aemeasurable)
      measurableDir (.of_forall size) boundDir (.of_forall fun pair => (continuousExt.tendsto _).comp
        (convergence.prodMk_nhds (tendsto_const_nhds (x := pair))))
      (aeMem.mono fun pair member => density_contDiffAt dim (regular field pair member))
    exact tendsto_const_nhds.mul tend
  · intro height reg gate
    have inside := inside_of_height_bound tube gate.1
    apply (graphArea_variation tube bounds reg.regular signed.regular inside).congr_deriv
    unfold functional pairing
    congr 1
    exact integral_congr_ae (aeMem.mono fun pair member => congrArg (fun state => fderiv ℝ (density dim) state (direct pair))
      (agrees height reg.regular inside pair member).symm)

end Cartan.PhysicalDistanceAmbientVariation
