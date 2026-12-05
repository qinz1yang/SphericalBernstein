import Cartan.Spec.folded_signed_test_graph_realization
import Cartan.Spec.folded_buffered_ray_order_injection
import Cartan.Spec.folded_buffered_ray_inverse_chart
import Cartan.Spec.folded_test_meridian_cutoff_translation
import Cartan.Spec.folded_principal_meridian_motion_lift
import Cartan.Spec.folded_log_radius_presents_angular_graph
import Cartan.Spec.folded_continuous_image_of_orbit_sample_closure
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.RoundPatchLocalRetraction

open Set
open scoped ContDiff

namespace Cartan.Glue

open Folded SharpContinuation FoldedChamberAreaPath

set_option maxHeartbeats 1600000 in
theorem folded_signed_test_graph_realization :
    Cartan.Spec.folded_buffered_ray_order_injection →
    Cartan.Spec.folded_buffered_ray_inverse_chart →
    Cartan.Spec.folded_test_meridian_cutoff_translation →
    Cartan.Spec.folded_principal_meridian_motion_lift →
    Cartan.Spec.folded_log_radius_presents_angular_graph →
    Cartan.Spec.folded_continuous_image_of_orbit_sample_closure →
    Cartan.Spec.folded_signed_test_graph_realization := by
  intro order inverse translate lift present closeImage moving dim large
  dsimp only
  intro tube rows caps buffer height _ _ odd size test
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let surface := graphRange dim sectionMap height
  let target := fun amp => graphRange dim sectionMap (oddLine height test amp)
  have positive : 0 < param := by
    have dimOne : 1 < (dim : ℝ) := by exact_mod_cast (by omega : 1 < dim)
    exact div_pos (by norm_num) (sub_pos.mpr dimOne)
  have regular (band) : ContDiff ℝ ∞ (rows band) := (caps band).1
  obtain ⟨injective, principal, ordered⟩ := order moving param positive tube rows regular buffer
  obtain ⟨raySmooth, imageOpen, read, leftInv, readSmooth⟩ :=
    inverse moving param positive tube rows regular buffer injective
  obtain ⟨motion, motionSmooth, motionZero, ⟨carrier, compactCarrier, insideCarrier, fixedCarrier⟩,
    moveRay⟩ := translate (FoldedTestMeridian.ray param (roundSection moving rows)) injective principal
      raySmooth imageOpen read leftInv readSmooth test
  obtain ⟨family, smooth, zero, ⟨support, compactSupport, bandSupport, fixed⟩, place⟩ :=
    lift dim motion motionSmooth motionZero carrier compactCarrier insideCarrier fixedCarrier
  have raw (amp : ℝ) : (fun point => family (amp, point)) '' Round.inSpace surface =
      Round.inSpace (target amp) := by
    apply closeImage dim (physicalAngularGraph param (roundSection moving rows) height)
      (physicalAngularGraph param (roundSection moving rows) (oddLine height test amp)) (fun point => family (amp, point))
      (smooth.continuous.comp (continuous_const.prodMk continuous_id))
    intro beta betaMem label labelMem
    obtain ⟨logq, axial, sample⟩ := present moving param positive tube rows regular buffer beta betaMem label labelMem
    obtain ⟨baseEq, baseUnit⟩ := sample height
    obtain ⟨targetEq, targetUnit⟩ := sample (oddLine height test amp)
    refine ⟨baseUnit, targetUnit, ?_⟩
    intro axis unit rotation
    have bound := size logq label labelMem
    have innerOuter : (1 / 2 ^ 23 : ℝ) ≤ 1 / 2 ^ 18 := by norm_num
    have inTube : ((logq, label), height logq label) ∈ FoldedTestMeridian.closedTube :=
      ⟨⟨Set.mem_univ _, labelMem⟩, abs_le.mp (bound.trans innerOuter)⟩
    rw [baseEq, targetEq, place amp axial _ (ordered _ inTube) axis unit rotation,
      moveRay logq label labelMem _ bound amp] <;> rfl
  have images (amp : ℝ) : Polar.variedSurface surface family amp = target amp := by
    ext point
    change point.val ∈ (fun vec => family (amp, vec)) '' Round.inSpace surface ↔ _
    rw [raw amp]
    constructor
    · rintro ⟨other, member, same⟩
      exact (Subtype.ext same : other = point) ▸ member
    · intro member
      exact ⟨point, member, rfl⟩
  have unitOn {points : Set (Sphere (dim + 5))} {point : Vec (dim + 6)}
      (member : point ∈ Round.inSpace points) : ‖point‖ = 1 := by
    obtain ⟨other, _, rfl⟩ := member
    exact mem_sphere_zero_iff_norm.mp other.property
  have compactSurface : IsCompact surface := isClosed_closure.isCompact
  have compactSpaceImage : IsCompact (Round.inSpace surface) := compactSurface.image continuous_subtype_val
  refine ⟨family, ⟨fun point _ => zero point, ?_, Round.inSpace surface ∩ support,
    compactSpaceImage.inter_right compactSupport.isClosed, fun point hp => ⟨hp.1, bandSupport hp.2⟩,
    1, zero_lt_one, ?_⟩, Filter.Eventually.of_forall images⟩
  · intro point patch atPoint
    have chartAt := atPoint.smoothAt.comp (f := @Prod.snd ℝ (Vec (dim + 4)))
      ((0 : ℝ), patch.base) contDiffAt_snd
    exact smooth.contDiffAt.comp ((0 : ℝ), patch.base) (contDiffAt_fst.prodMk chartAt)
  · intro amp _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro point member
      apply unitOn (points := target amp)
      rw [← raw amp]
      exact ⟨point, member, rfl⟩
    · intro point member
      exact fixed amp point (unitOn member.1) (fun hs => member.2 ⟨member.1, hs⟩)
    · rw [images amp]
      exact FoldedEndpointOrbitClosure.invariant_closure dim _
    · rw [images amp]
      apply FoldedEndpointOrbitClosure.reflection_closure dim _
      apply FoldedEndpointSignedGraph.graph_reflect moving rows param
      intro logq label valid
      simp only [oddLine, odd logq label valid, neg_neg]
      ring

end Cartan.Glue
