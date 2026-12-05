import Cartan.Spec.cartan_folded_angular_force_splice
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedLocalMeridianPrescription

noncomputable section

open Set

namespace Cartan.FoldedLocalTraceSplice

open Folded FoldedCenterPreparation FoldedAngularSpliceAssembly FoldedForceRadialCutoff
open FoldedLocalMeridianPrescription FoldedBufferedVolumeRatio

def AnnulusTest (param scale : ℝ) := {pos : ℝ × ℝ × ℝ // pos.2.1 ∈ Ioo (0 : ℝ) (Real.pi / 6) ∧
  |pos.2.2| < 1 / 2 ^ 20 ∧ scale < √(param / (param + Real.exp (2 * pos.1)))}

def testSample {param scale : ℝ} (sectionMap : Field (Vec 4)) (test : AnnulusTest param scale) : Vec 4 :=
  sample param sectionMap test.val.1 test.val.2.1 test.val.2.2

def testTrace (dim : ℕ) {param scale : ℝ} (sectionMap : Field (Vec 4)) (test : AnnulusTest param scale) :=
  trace dim param sectionMap test.val.1 test.val.2.1 / ratio param sectionMap test.val.1 test.val.2.1 test.val.2.2

def LocalTraceQuotient (dim : ℕ) (param scale : ℝ) (sectionMap : Field (Vec 4)) : Prop :=
  LocalValues (orbitPosition (testSample (param := param) (scale := scale) sectionMap))
    (orbitValue (testTrace dim sectionMap))

theorem splice_of_localTrace {dim : ℕ} (hdim : 1 ≤ dim) (data : MovingData) {param scale : ℝ}
    (paramPos : 0 < param) (scalePos : 0 < scale) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (germs : LocalTraceQuotient dim param scale (roundSection data rows))
    (core : Vec (dim + 6) → ℝ) (coreSigned : SignedForce dim core) :
    ∃ force, SignedForce dim force ∧ EqualTubeGerms (volumeError param (roundSection data rows) force)
      (bindingError param scale (roundSection data rows) core) := by
  obtain ⟨outer, signed, values⟩ := signed_from_local_values hdim _ _ germs
  refine ⟨blend scale core outer, blend_signed scalePos coreSigned signed, blend_germs scalePos (roundSection data rows)
    (fun time _ inLabel => FoldedSpliceRadius.center_radius data paramPos tube rows buffer time (Ioo_subset_Icc_self inLabel))
    core outer ?_⟩
  intro axis unitAxis time label height inside heightBound radial
  let test : AnnulusTest param scale := ⟨(time, label, height), inside, heightBound, radial⟩
  have value := values axis unitAxis test
  let sectionMap := roundSection data rows
  change outer (meridianPoint axis (sample param sectionMap time label height)) =
    trace dim param sectionMap time label / ratio param sectionMap time label height at value
  rw [value, mul_comm]
  exact div_mul_cancel₀ _ (ratio_positive data tube rows cap buffer time label height inside
    (heightBound.le.trans (by norm_num))).ne'

theorem packet_of_localTrace (localTrace : ∀ (data : MovingData) (dim : ℕ), 8 ≤ dim →
    let param := 3 / ((dim : ℝ) - 1)
    BufferedTube data param → ∀ rows : BandRows, SmoothCapRows (fittedRows data param) rows →
    SectionBuffer (roundSection data rows) → ∀ scale ∈ Ioo (0 : ℝ) 1,
    LocalTraceQuotient dim param scale (roundSection data rows)) : Spec.cartan_folded_angular_force_splice := by
  intro data dim hdim param tube rows cap sectionMap buffer scale scalePos core coreSigned
  have dimBound : (8 : ℝ) ≤ dim := by exact_mod_cast hdim
  have paramPos : 0 < param := div_pos (by norm_num) (by linarith)
  by_cases small : scale < 1
  · exact splice_of_localTrace (by omega) data paramPos scalePos tube rows cap buffer
      (localTrace data dim hdim tube rows cap buffer scale ⟨scalePos, small⟩) core coreSigned
  · exact splice_large_scale paramPos (le_of_not_gt small) sectionMap core coreSigned

end Cartan.FoldedLocalTraceSplice
