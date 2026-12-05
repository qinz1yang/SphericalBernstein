import Cartan.Lib.PhysicalOffsetChordDifferential
import Cartan.Lib.PhysicalOffsetMeridianOperator
import Cartan.Lib.PhysicalOffsetOrbitComparison
import Cartan.Lib.PhysicalOffsetSampleCoordinates

noncomputable section

open Set Metric Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalOffsetRegularChords

open PhysicalOffsetMeridianFrame PhysicalOffsetMeridianOperator PhysicalOffsetSectionPotential
  PhysicalOffsetOrbitComparison PhysicalOffsetSampleCoordinates PhysicalOffsetChordDifferential
  PhysicalTubeTransfer PhysicalChamberJets PhysicalChamberForms PhysicalChamberOrbitChords
  PhysicalChamberOrbitSigns FoldedChamberChordCoordinates

variable {dim : ℕ} {center : PhysicalCenter} {parametrize : Parametrization dim} {normal : AmbientField dim}

def controlled (parametrize : Parametrization dim) (normal : AmbientField dim) : Set (Sphere (dim + 4)) :=
  {foot | ∀ᶠ other in 𝓝 foot, dist (normal (parametrize other).val) (normal (parametrize foot).val) ≤
    67 * dist (parametrize other).val (parametrize foot).val}

theorem meridian_chords [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber) :
    let pos := Function.uncurry (physicalPoint center)
    let nor := Function.uncurry (compactNormal (physicalPoint center))
    ∀ᶠ next in 𝓝 site, dist (nor next) (nor site) ≤ 67 * dist (pos next) (pos site) := by
  obtain ⟨smooth, normalSmooth⟩ := section_jet_regularity frame member
  have diff := smooth.differentiableAt (by norm_num)
  apply eventual_chord_of_differential (normalSmooth.differentiableAt (by norm_num)) diff _
    (meridian_derivative_bound frame dimension bounds member)
  apply (injective_iff_map_eq_zero _).mpr
  intro vel vanish
  let cols := fun axis => derivAxis axis (physicalPoint center) site.1 site.2
  have indep : LinearIndependent ℝ cols := Matrix.linearIndependent_of_posDef_gram
    (metric_posDef (sample_units frame member).2 dim)
  have zero : ∑ idx, (![vel.1, vel.2] : Coords 2) idx • cols idx = 0 := by
    rw [coordinate_decomposition] at vanish
    simpa [cols, Fin.sum_univ_two, axis_eq_fderiv diff] using vanish
  have coords := Fintype.linearIndependent_iff.mp indep _ zero
  exact Prod.ext (coords 0) (coords 1)

theorem positive_sample_control [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber)
    (rot : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) : sampleFoot rot unit site ∈ controlled parametrize normal := by
  let pos := Function.uncurry (physicalPoint center)
  let nor := Function.uncurry (compactNormal (physicalPoint center))
  obtain ⟨smooth, smoothN⟩ := section_jet_regularity frame member
  obtain ⟨simple, axial, gap, axialBound⟩ := orbit_data frame dimension bounds member
  have branches := eventual_comparison (points := pos) (normals := nor) smooth.continuousAt smoothN.continuousAt
    simple axial gap axialBound (meridian_chords frame dimension bounds member)
  have inside : ∀ᶠ next in 𝓝 site, next ∈ chamber := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds member
  obtain ⟨radius, radiusPos, close⟩ := Metric.mem_nhds_iff.mp (inside.and branches)
  have signedMember : site ∈ FoldedLiftChords.chamber := ⟨⟨member.1.1, member.1.2.le⟩, (mem_box member).2⟩
  obtain ⟨small, smallPos, parameter⟩ := parameter_neighborhood signedMember radiusPos
  change ∀ᶠ other in 𝓝 (sampleFoot rot unit site), _
  filter_upwards [Metric.ball_mem_nhds (sampleFoot rot unit site) smallPos] with other near
  obtain ⟨next, nextBox, otherRot, otherAxis, otherUnit, rfl⟩ := sampled_everywhere (NeZero.pos dim) other
  have refClose := reference_chord_le otherRot rot otherUnit unit nextBox (mem_box member)
  have closeSites := (parameter next nextBox (refClose.trans_lt near)).2
  obtain ⟨nextInside, bound⟩ := close closeSites
  rw [sampled_normal frame otherRot otherUnit nextInside, sampled_normal frame rot unit member,
    sampled_position frame otherRot otherUnit nextBox, sampled_position frame rot unit (mem_box member)]
  change dist (placed otherRot otherAxis (nor next)) (placed rot axis (nor site)) ≤
    67 * dist (placed otherRot otherAxis (pos next)) (placed rot axis (pos site))
  simpa only [dist_comm (placed rot axis _) (placed otherRot otherAxis _)] using
    placed_comparison rot otherRot unit otherUnit bound

end Cartan.PhysicalOffsetRegularChords
