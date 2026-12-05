import Cartan.Spec.folded_sharp_center_regular_trace_profile
import Cartan.Proof.folded_sharp_center_regular_trace_profile.Smooth
import Cartan.Proof.folded_sharp_center_regular_trace_profile.Lift
import Cartan.Proof.folded_sharp_center_regular_trace_profile.Symmetry

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCenterPreparation AngularCylinder FoldedSharpLevelCoordinates FoldedCoreSlab

theorem folded_sharp_center_regular_trace_profile : Cartan.Spec.folded_sharp_center_regular_trace_profile := by
  intro moving dim dimension
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer profile
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size + 1 by omega)))
    have smoothRows : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (cap band).1
    constructor
    · rintro ⟨logq, label⟩ member
      exact ((SharpRegularCenterProfile.smooth_at (size + 1) positive tube cap buffer logq label member.2).differentiableAt
        (by simp)).differentiableWithinAt
    · intro height graph pres field values logq label inside offset small reflected rotation time clock
      have signedLabel : label ∈ FoldedSignedTraceRegularFrame.interior := ⟨by linarith [inside.1, Real.pi_pos], inside.2⟩
      have turnedLabel : -label ∈ FoldedSignedTraceRegularFrame.interior := ⟨by linarith [inside.2], by linarith [inside.1, Real.pi_pos]⟩
      have carried (arg angle : ℝ) (valid : arg ∈ FoldedSignedTraceRegularFrame.interior) (bound : |angle| < 1 / 2 ^ 22) :
          |field (time, orbitRay sectionMap rotation logq arg angle)| =
            |parallelTrace (radialDrift param) graph.distance (ray param sectionMap logq arg 0 rotation)| :=
        congrArg abs ((values logq arg (Ioo_subset_Icc_self valid) angle bound rotation time clock).trans
          (SharpRegularCenterSymmetry.time_eq positive tube smoothRows buffer pres logq arg valid rotation time clock))
      have physical (turn : FoldedBindingDisk.Rotation) :
          |parallelTrace (radialDrift param) graph.distance (ray param sectionMap logq label 0 turn)| = |profile logq label| :=
        SharpRegularCenterLift.positive_center (by omega) param rfl positive tube smoothRows buffer pres logq label inside turn
      cases reflected with
      | false => exact (carried label offset signedLabel small).trans (physical rotation)
      | true =>
        obtain ⟨other, mirror⟩ := SharpRegularCenterSymmetry.reflected_zero positive pres logq label
          (Ioo_subset_Icc_self signedLabel) rotation
        exact (carried (-label) (-offset) turnedLabel (by simpa using small)).trans (mirror.trans (physical other))

end Cartan.Proof
