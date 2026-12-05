import Cartan.Spec.folded_short_graph_meridian_ray_orientation
import Cartan.Spec.regular_meridian_foot_incidence_preconnected
import Cartan.Spec.regular_meridian_ray_pairing_continuous
import Cartan.Spec.regular_meridian_tube_ray_transverse
import Cartan.Spec.folded_buffered_anchor_height_stability
import Cartan.Spec.folded_meridian_ray_local_anchor_sign
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Proof.round_normal_graph_tube_and_operator

namespace Cartan.Glue

open Set Folded SharpContinuation FoldedGateNormalChart FoldedShortAngularCover
open FoldedEndpointOrbits FoldedMeridianRayIncidence

theorem folded_short_graph_meridian_ray_orientation :
    Cartan.Spec.regular_meridian_foot_incidence_preconnected →
    Cartan.Spec.regular_meridian_ray_pairing_continuous →
    Cartan.Spec.regular_meridian_tube_ray_transverse →
    Cartan.Spec.folded_buffered_anchor_height_stability →
    Cartan.Spec.folded_meridian_ray_local_anchor_sign →
    Cartan.Spec.folded_short_graph_meridian_ray_orientation := by
  intro connected continuity transverse stabilize localSign moving dim large param tube rows caps
    sectionMap buffer base height normal original hypersurface aligned
  obtain ⟨width, widthPos, coordinates, _, _⟩ := Proof.round_normal_graph_tube_and_operator
    (dim + 4) (by omega) base normal hypersurface.closed hypersurface.unit
  obtain ⟨tolerance, tolerancePos, firstRad, firstPos, anchorSign⟩ := localSign moving dim large tube
    rows caps buffer base height normal original hypersurface aligned
  obtain ⟨valueRad, valuePos, anchorClose⟩ := stabilize moving dim large tube rows caps buffer base
    height normal original hypersurface tolerance tolerancePos
  let radius := min width (min valueRad firstRad)
  refine ⟨radius, lt_min widthPos (lt_min valuePos firstPos), ?_⟩
  intro offset angle smooth small presented
  have size (foot) (member : foot ∈ Round.inSpace base) : |offset foot| < radius := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using small 0 (by decide) foot member
  have bounds : radius ≤ min valueRad firstRad := min_le_right ..
  have short (foot) (member : foot ∈ Round.inSpace base) : |offset foot| < width :=
    (size foot member).trans_le (min_le_left ..)
  have close := anchorClose offset angle
    (fun foot member => (size foot member).trans_le (bounds.trans (min_le_left ..))) presented
  obtain ⟨anchor, anchorMem, _, anchorPos⟩ := anchorSign offset angle smooth
    (small.mono (by decide) (bounds.trans (min_le_right ..))) presented close
  let meridian := physicalAngularGraph param sectionMap angle
  have paramPos : 0 < param := by
    have dimReal : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr dimReal)
  have regular : RegularMeridian meridian := FoldedEndpointPrincipalMeridian.regular paramPos tube
    (fun band => (caps band).1) buffer presented.smoothHeight
    (fun time label valid => (presented.jet.1 time label valid).trans (by norm_num))
  have samples : positiveSamples dim meridian ⊆ Round.graph base normal offset := by
    rw [← presented.image]
    rintro point ⟨beta, label, inside, orbit⟩
    have valid : label ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
    exact subset_closure ⟨beta, inside.1, label, valid, orbit⟩
  have domain := connected dim (by omega) meridian base normal offset width regular coordinates short samples
  have continuousPair := continuity dim meridian base normal offset regular hypersurface.closed
    hypersurface.unit smooth.continuous
  have nonzero := transverse dim (by omega) meridian base normal offset width regular hypersurface.closed
    hypersurface.unit coordinates smooth short samples
  intro beta label inside axis unit foot onBase hit
  let target : SiteWithFoot dim := ((beta, label), axis, foot)
  have targetMem : target ∈ incidence meridian base normal offset := ⟨inside, unit, onBase, hit⟩
  change 0 < pairing meridian normal offset target
  by_contra notPositive
  have zeroMem : (0 : ℝ) ∈ pairing meridian normal offset '' incidence meridian base normal offset :=
    domain.intermediate_value targetMem anchorMem continuousPair ⟨le_of_not_gt notPositive, anchorPos.le⟩
  obtain ⟨zeroSite, zeroSiteMem, vanishes⟩ := zeroMem
  exact nonzero zeroSite zeroSiteMem vanishes

end Cartan.Glue
