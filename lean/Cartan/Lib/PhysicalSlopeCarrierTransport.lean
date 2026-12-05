import Cartan.Lib.PhysicalOffsetGlobalShape
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Proof.cartan_folded_base_source_coverage

noncomputable section

open Set Manifold
open scoped Manifold ContDiff NNReal

namespace Cartan.PhysicalSlopeCarrierTransport

open PhysicalChamberOrbitChords PhysicalSectionRealization PhysicalSignedTube PhysicalDistanceHomotopy
open PhysicalTubeTransfer

private theorem canonical_position {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {parametrize : Parametrization dim}
    (samples : Samples (physicalPoint center) (fun foot => (parametrize foot).val))
    {site : ℝ × ℝ} (member : site ∈ box) :
    (parametrize (sourceFoot dim site)).val = Polar.sectionPoint dim (physicalPoint center site.1 site.2) := by
  simpa only [action_identity, meridian_eq_section] using
    samples site.1 member.1 site.2 member.2 1 (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim site) rfl

theorem section_height_odd {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : AmbientField dim}
    (tube : SignedTube dim center normal) {height : Height dim} (signed : SignedC2 dim center height)
    {site : ℝ × ℝ} (member : site ∈ box) :
    sectionHeight dim center height site.1 (-site.2) = -sectionHeight dim center height site.1 site.2 := by
  obtain ⟨parametrize, _, image, samples, _⟩ := tube.parametrization
  have onSurface {pair : ℝ × ℝ} (inside : pair ∈ box) :
      Polar.sectionPoint dim (physicalPoint center pair.1 pair.2) ∈ Round.inSpace (surface dim center) :=
    ⟨_, image ▸ mem_range_self _, canonical_position samples inside⟩
  have mirrored : (site.1, -site.2) ∈ box :=
    ⟨member.1, ⟨by linarith [member.2.2], by linarith [member.2.1]⟩⟩
  obtain ⟨rot, eqRot⟩ := FoldedReflectionBinding.reflected_meridian (sectionAxis dim) (physicalPoint center site.1 site.2)
  rw [← PhysicalOffsetGlobalShape.physical_point_neg, meridian_eq_section, meridian_eq_section] at eqRot
  have reflected := signed.reflected _ (onSurface member)
  rw [eqRot, signed.rotated rot 1 _ (onSurface mirrored)] at reflected
  exact reflected

private theorem sample_height {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {parametrize : Parametrization dim}
    (image : range parametrize = surface dim center)
    (samples : Samples (physicalPoint center) (fun foot => (parametrize foot).val))
    {height : Height dim} (signed : SignedC2 dim center height) {site : ℝ × ℝ} (member : site ∈ box)
    (rot : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (foot : Sphere (dim + 4))
    (rep : foot.val = sourceSample rot axis site.1 site.2) :
    height (parametrize foot).val = sectionHeight dim center height site.1 site.2 := by
  let point := physicalPoint center site.1 site.2
  have onSurface : Polar.sectionPoint dim point ∈ Round.inSpace (surface dim center) :=
    ⟨_, image ▸ mem_range_self _, canonical_position samples member⟩
  obtain ⟨orthogonal, axis_eq⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis ((sectionAxis_unit dim).trans unit.symm)
  have move := FoldedOrbitSymmetries.act_meridian rot orthogonal (sectionAxis dim) point
  rw [axis_eq, meridian_eq_section] at move
  change height ((fun base => (parametrize base).val) foot) = _
  rw [samples site.1 member.1 site.2 member.2 rot axis unit foot rep, ← move]
  exact signed.rotated rot orthogonal _ onSurface

theorem section_to_carrier {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : AmbientField dim}
    (tube : SignedTube dim center normal) {cap : ℝ} (nonnegative : 0 ≤ cap) :
    ∃ constant : ℝ≥0, ∀ height : Height dim, SignedC2 dim center height →
      (∀ first ∈ box, ∀ second ∈ box,
        dist (sectionHeight dim center height first.1 first.2) (sectionHeight dim center height second.1 second.2) ≤
          cap * dist (reference first) (reference second)) →
      LipschitzOnWith constant height (Round.inSpace (surface dim center)) := by
  obtain ⟨parametrize, embedding, image, samples, _⟩ := tube.parametrization
  obtain ⟨lower, _, pos, _, compare⟩ := CompactSphereChordComparison.embedding_chords embedding
  refine ⟨⟨cap / lower, div_nonneg nonnegative pos.le⟩, ?_⟩
  intro height signed control
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨first, hfirst, rfl⟩ _ ⟨second, hsecond, rfl⟩
  rw [← image] at hfirst hsecond
  obtain ⟨left, rfl⟩ := hfirst
  obtain ⟨right, rfl⟩ := hsecond
  obtain ⟨beta, hb, label, hl, rot, axis, unit, rep⟩ := Proof.cartan_folded_base_source_coverage dim (NeZero.pos dim) left
  obtain ⟨beta', hb', label', hl', rot', axis', unit', rep'⟩ := Proof.cartan_folded_base_source_coverage dim (NeZero.pos dim) right
  have inside : (beta, label) ∈ box := ⟨hb, hl⟩
  have inside' : (beta', label') ∈ box := ⟨hb', hl'⟩
  have refLe := FoldedChamberChordCoordinates.reference_chord_le rot rot' unit unit' inside inside'
  change left.val = source rot axis (reference (beta, label)) at rep
  change right.val = source rot' axis' (reference (beta', label')) at rep'
  rw [← rep, ← rep'] at refLe
  rw [sample_height image samples signed inside rot unit left rep,
    sample_height image samples signed inside' rot' unit' right rep']
  have arc := (control _ inside _ inside').trans (mul_le_mul_of_nonneg_left refLe nonnegative)
  have chord := (compare left right).1
  change lower * dist left.val right.val ≤ dist (parametrize left).val (parametrize right).val at chord
  change _ ≤ cap / lower * dist (parametrize left).val (parametrize right).val
  convert arc.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).2 ((mul_comm _ _).trans_le chord)) nonnegative) using 1 <;> ring

end Cartan.PhysicalSlopeCarrierTransport
