import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

open Set Function Filter Topology

namespace Cartan.FoldedSheetJetRestriction

open Folded SharpContinuation FoldedBindingCollar FoldedShortAngularCover

def AgreesOn (param : ℝ) (zone : Set ℝ) (angle localHeight : Field ℝ) :=
  EqOn (uncurry angle) (uncurry localHeight) ((radiusAt param ⁻¹' zone) ×ˢ labels)

theorem presentation_of_local_sheets {dim : ℕ} {sectionMap : Field (Vec 4)}
    {surface : Set (Sphere (dim + 5))} {angle : Field ℝ}
    (radiusContinuous : Continuous (radiusAt (parameter dim)))
    (image : graphRange dim sectionMap angle = surface)
    (cover : ∀ radial : ℝ, ∃ (zone : Set ℝ) (localHeight : Field ℝ), IsOpen zone ∧ radial ∈ zone ∧
      SheetOn dim sectionMap surface zone localHeight ∧ AgreesOn (parameter dim) zone angle localHeight) :
    Presentation dim sectionMap surface angle := by
  have validLabel : Ioo (0 : ℝ) (Real.pi / 6) ⊆ labels := by
    rintro label ⟨lo, hi⟩
    exact ⟨by linarith [Real.pi_pos], hi.le⟩
  refine ⟨image, ?_, ?_, ?_, ?_, ?_⟩
  · intro site valid
    obtain ⟨zone, localHeight, opened, inside, sheet, agree⟩ := cover (radiusAt (parameter dim) site.1)
    have localContinuous := sheet.continuousHeight.congr agree
    let hood := (radiusAt (parameter dim) ∘ Prod.fst : ℝ × ℝ → ℝ) ⁻¹' zone
    have near : hood ∈ 𝓝 site := (opened.preimage (radiusContinuous.comp continuous_fst)).mem_nhds inside
    apply (continuousWithinAt_inter near).mp
    exact (localContinuous site ⟨inside, valid.2⟩).mono (fun _ member => ⟨member.2, member.1.2⟩)
  · intro site valid
    obtain ⟨zone, localHeight, opened, inside, sheet, agree⟩ := cover (radiusAt (parameter dim) site.1)
    have eqHeight := EqOn.mono (f₁ := uncurry angle) (f₂ := uncurry localHeight) (prod_mono Subset.rfl validLabel) agree
    have atSite := (sheet.smoothHeight.congr eqHeight) site ⟨inside, valid.2⟩
    exact (atSite.contDiffAt (((opened.preimage radiusContinuous).prod isOpen_Ioo).mem_nhds
      ⟨inside, valid.2⟩)).contDiffWithinAt
  · intro time label valid
    obtain ⟨zone, localHeight, _, inside, sheet, agree⟩ := cover (radiusAt (parameter dim) time)
    have negValid : -label ∈ labels := ⟨neg_le_neg valid.2, by
      change -label ≤ Real.pi / 6
      linarith [show -(Real.pi / 6) ≤ label from valid.1]⟩
    exact (agree (x := (time,-label)) ⟨inside, negValid⟩).trans
      ((sheet.odd time label inside valid).trans (congrArg Neg.neg (agree (x := (time,label)) ⟨inside, valid⟩)).symm)
  · intro time label valid
    obtain ⟨zone, localHeight, _, inside, sheet, agree⟩ := cover (radiusAt (parameter dim) time)
    have same : angle time label = localHeight time label := agree (x := (time,label)) ⟨inside, valid⟩
    rw [same]
    exact sheet.size time label inside valid
  · intro time label valid
    obtain ⟨zone, localHeight, opened, inside, sheet, agree⟩ := cover (radiusAt (parameter dim) time)
    have near : (radiusAt (parameter dim) ⁻¹' zone) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 (time,label) :=
      ((opened.preimage radiusContinuous).prod isOpen_Ioo).mem_nhds ⟨inside, valid⟩
    have germ : uncurry angle =ᶠ[𝓝 (time,label)] uncurry localHeight :=
      Filter.mem_of_superset near fun site member => agree ⟨member.1, validLabel member.2⟩
    have same (index : Fin 2) : derivAxis index angle time label = derivAxis index localHeight time label :=
      (FoldedHessianMeridianJet.axis_germ germ index).eq_of_nhds
    simpa only [slopeSq, same] using sheet.slope time label inside valid

end Cartan.FoldedSheetJetRestriction
