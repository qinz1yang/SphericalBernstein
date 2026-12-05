import Cartan.Spec.folded_gate_angular_speed_axial_bound
import Cartan.Lib.FoldedAxialSpeedCompactBound
import Cartan.Lib.FoldedDoubledSpeedQuotient
import Cartan.Lib.SlabDistanceRays
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Proof.folded_closed_gate_lipschitz_orbit_height
import Cartan.Proof.folded_embedded_orbit_height_smooth

noncomputable section

open Function Set
open scoped ContDiff

namespace Cartan.Proof

open SharpContinuation AngularCylinder FoldedDoubledRayAtlas FoldedDoubledSpeedQuotient

theorem folded_gate_angular_speed_axial_bound : Cartan.Spec.folded_gate_angular_speed_axial_bound := by
  intro moving dim large param tube rows cap sectionMap buffer force time map height solution gate
    normal surface speed smoothSpeed _ angular _ represents
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters large).1
  obtain ⟨ray, forward⟩ := folded_doubled_forward_orbit_rays moving param positive tube rows cap buffer
  obtain ⟨coords⟩ := folded_doubled_inverse_ray_coordinates moving param positive tube rows cap buffer ray forward
  obtain ⟨lift, values, lip⟩ := folded_closed_gate_lipschitz_orbit_height moving dim large tube rows cap buffer
    force time time.property map height solution gate
  have regular := folded_embedded_orbit_height_smooth moving dim large tube rows cap buffer ray forward coords
    force time time.property map height solution gate lift values lip
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  let base := fun site : ℝ × ℝ => (Real.arsinh (site.1 / √param), sourceDirection 1 site.2)
  have directionSmooth : ContDiff ℝ ∞ (sourceDirection 1) := SlabDistanceRays.direction_smooth
  have baseSmooth : ContDiff ℝ ∞ base :=
    ((contDiff_fst.div_const (√param)).arsinh).prodMk (directionSmooth.comp contDiff_snd)
  let physical : Field ℝ := fun radius label => quotient axis ray lift normal speed (base (radius,label))
  apply FoldedAxialSpeedCompactBound.jetBound_of_radius_lift positive tube cap buffer (lift := physical)
  · apply contDiff_iff_contDiffAt.mpr
    intro site
    have nonzero : base site ∈ puncturedBase := FoldedDoubledRaySamples.source_ne_zero 1 site.2
    exact (quotient_smooth positive tube buffer forward coords solution gate values lip regular unit surface
      smoothSpeed nonzero).comp site baseSmooth.contDiffAt
  · intro logq label valid
    have nonzero : parameter dim ≠ 0 := positive.ne'
    simpa only [physical, base, param, FoldedLevelRayCalculus.clock, stripTime, if_neg nonzero] using
      quotient_reads positive tube buffer forward coords solution gate values lip unit surface represents logq label valid

end Cartan.Proof
