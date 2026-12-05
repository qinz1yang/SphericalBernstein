import Cartan.Lib.PhysicalDistanceSectionJet
import Cartan.Lib.PhysicalTrialQuadrature

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceJetBounds

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceSectionJet PhysicalSectionRealization

abbrev chamberMeasure : Measure (ℝ × ℝ) := volume.restrict chamber

instance : IsFiniteMeasure chamberMeasure := by
  rw [show chamberMeasure = PhysicalTrialQuadrature.rectangle from PhysicalTrialQuadrature.rectangle_eq.symm]
  infer_instance

theorem sample_mem {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    Polar.sectionPoint dim (physicalPoint center pair.1 pair.2) ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
  obtain ⟨parametrize, _, covers, realizes, _⟩ := tube.parametrization
  have box := PhysicalChamberOrbitSigns.mem_box member
  refine ⟨parametrize (sourceFoot dim pair), covers ▸ mem_range_self _, ?_⟩
  exact (realizes pair.1 box.1 pair.2 box.2 1 (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim pair) rfl).trans
    ((action_identity _).trans (meridian_eq_section ..))

private theorem jet_extension {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field extension : ℝ × ℝ → Target} (smooth : ContDiff ℝ 1 extension) (agrees : EqOn field extension chamber) :
    Continuous (jetAt extension) ∧ EqOn (jetAt field) (jetAt extension) chamber := by
  constructor
  · exact smooth.continuous.prodMk (continuous_pi fun index => (smooth.continuous_fderiv (by decide)).clm_apply continuous_const)
  · intro pair member
    have germ := agrees.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds member)
    exact Prod.ext (agrees member) (funext fun index => congrArg (fun linear : (ℝ × ℝ) →L[ℝ] Target =>
      linear (PhysicalChamberJets.axis index)) germ.fderiv_eq)

theorem state_extension {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height) :
    ∃ extension : ℝ × ℝ → State, Continuous extension ∧ EqOn (stateAt dim center height) extension chamber := by
  obtain ⟨pos, posReg, posEq⟩ := section_extension tube
  obtain ⟨nor, norReg, norEq⟩ := PhysicalDistanceVariationExtension.normal_extension tube
  have posAgrees : EqOn (Function.uncurry (physicalPoint center)) pos chamber := by
    intro pair member
    have box := PhysicalChamberOrbitSigns.mem_box member
    exact (posEq pair.1 box.1 pair.2 box.2).symm
  let scalar := height ∘ Polar.sectionPoint dim ∘ pos
  have scalarReg : ContDiff ℝ 1 scalar := (regular.of_le (by decide)).comp
    (((Polar.contDiff_sectionPoint dim).of_le (by decide)).comp (posReg.of_le (by decide)))
  obtain ⟨posCont, hp⟩ := jet_extension (posReg.of_le (by decide)) posAgrees
  obtain ⟨norCont, hn⟩ := jet_extension (field := Function.uncurry (compactNormal (physicalPoint center)))
    (norReg.of_le (by decide)) (fun pair member => (norEq pair member).symm)
  obtain ⟨scalarCont, hs⟩ := jet_extension (field := Function.uncurry (sectionHeight dim center height)) scalarReg
    (fun pair member => congrArg (fun val => height (Polar.sectionPoint dim val)) (posAgrees member))
  refine ⟨fun pair => ((jetAt pos pair, jetAt nor pair), jetAt scalar pair), (posCont.prodMk norCont).prodMk scalarCont, ?_⟩
  intro pair member
  exact Prod.ext (Prod.ext (hp member) (hn member)) (hs member)

theorem state_measurable_bounded {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height) :
    AEMeasurable (stateAt dim center height) chamberMeasure ∧
    ∃ bound, ∀ pair ∈ chamber, ‖stateAt dim center height pair‖ ≤ bound := by
  obtain ⟨extension, cont, agrees⟩ := state_extension tube regular
  have aeEq : stateAt dim center height =ᵐ[chamberMeasure] extension :=
    (ae_restrict_mem (μ := volume) PhysicalTrialQuadrature.chamber_measurable).mono fun _ member => agrees member
  refine ⟨cont.aemeasurable.congr aeEq.symm, ?_⟩
  obtain ⟨bound, hb⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6))).bddAbove_image cont.norm.continuousOn
  exact ⟨bound, fun pair member => (congrArg norm (agrees member)).trans_le
    (hb ⟨pair, ⟨Ioo_subset_Icc_self member.1, Ioo_subset_Icc_self member.2⟩, rfl⟩)⟩

end Cartan.PhysicalDistanceJetBounds
