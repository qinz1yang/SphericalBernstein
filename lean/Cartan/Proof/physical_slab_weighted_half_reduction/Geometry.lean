import Cartan.Lib.PhysicalSlabPrincipalOrbitImage
import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Proof.physical_short_positive_orbit_identification

open Set MeasureTheory Manifold
open scoped Manifold

namespace Cartan.WeightedSlabHalves

open PhysicalChordGauge PhysicalDistanceHomotopy PhysicalGraphChamberProfile PhysicalSignedTube
open FoldedEndpointOrbits PhysicalSourceChamberHalves SignedTubeGraphImageMass

theorem halves {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    {height : Height dim} (allowed : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal)
    (signed : SignedC2 dim center height) (short : PhysicalSchauderVariation.inTube dim center height) :
    let meridian := displacedSection dim center height
    let front := Round.inSpace (positiveSamples dim meridian)
    let back := reflection dim '' front
    let graph := graphSet dim center normal height
    front ⊆ graph ∧ back ⊆ graph ∧ MeasurableSet front ∧ MeasurableSet back ∧ Disjoint front back ∧
      principalSet dim meridian = front ∪ back := by
  have positive : 0 < dim := by omega
  haveI : NeZero dim := ⟨positive.ne'⟩
  obtain ⟨base, embedded, covers, samples, normalSmooth, tubeInj, _⟩ := tube.parametrization
  let plot := displacement normal height ∘ base
  let part := fun back => plot '' half dim back
  have onGraph (source : Sphere (dim + 4)) : plot source ∈ graphSet dim center normal height := by
    rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
    exact ⟨_, ⟨base source, covers ▸ mem_range_self source, rfl⟩, rfl⟩
  have contained (back : Bool) : part back ⊆ graphSet dim center normal height := by
    rintro _ ⟨source, _, rfl⟩
    exact onGraph source
  have smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 1 plot :=
    plot_smooth embedded normalSmooth signed
  have injective : Function.Injective plot := plot_injective covers tubeInj short
  have measurable (back : Bool) : MeasurableSet (part back) :=
    (smooth.continuous.isClosedEmbedding injective).measurableEmbedding.measurableSet_image.mpr
      (half_open dim back).measurableSet
  have separate : Disjoint (part false) (part true) :=
    (half_disjoint dim).image injective.injOn (subset_univ _) (subset_univ _)
  have baseFront : base '' half dim false = positiveSamples dim (physicalPoint center) :=
    image_half positive samples false
  have identification := (Proof.physical_short_positive_orbit_identification dim center normal allowed tube
    height signed short).1
  have frontEq : Round.inSpace (positiveSamples dim (displacedSection dim center height)) = part false := by
    rw [← identification, ← baseFront]
    ext target
    constructor
    · rintro ⟨point, ⟨_, ⟨_, ⟨source, inside, rfl⟩, rfl⟩, equal⟩, rfl⟩
      exact ⟨source, inside, equal⟩
    · rintro ⟨source, inside, rfl⟩
      obtain ⟨point, _, equal⟩ := onGraph source
      exact ⟨point, ⟨_, ⟨base source, ⟨source, inside, rfl⟩, rfl⟩, equal.symm⟩, equal⟩
  have exchange : sigma '' (base '' half dim false) = base '' half dim true := by
    rw [image_half positive samples false, image_half positive samples true, reflected_half]
  have mirror : reflection dim '' part false = part true := by
    change reflection dim '' ((displacement normal height ∘ base) '' half dim false) =
      (displacement normal height ∘ base) '' half dim true
    rw [image_comp, image_comp, ← exchange]
    simp only [image_image]
    apply image_congr
    intro source _
    exact displacement_reflected tube signed (covers ▸ mem_range_self source)
  dsimp only
  rw [frontEq, mirror]
  refine ⟨contained false, contained true, measurable false, measurable true, separate, ?_⟩
  rw [PhysicalSlabPrincipalOrbitImage.principal_image tube signed covers samples, image_union]

theorem profile_reflection {dim : ℕ} {meridian : Field (Vec 4)} {weight : Vec (dim + 6) → ℝ}
    {profile : Field ℝ} (reads : HasProfile dim meridian weight profile) {point : Vec (dim + 6)}
    (member : point ∈ principalSet dim meridian) : weight (reflection dim point) = weight point := by
  obtain ⟨beta, label, inside, orbit⟩ := member
  apply (reads beta label inside _ _).trans (reads beta label inside point orbit).symm
  obtain ⟨rotation, orthogonal, direct | reflected⟩ := orbit
  · exact ⟨rotation, orthogonal, Or.inr (congrArg (reflection dim) direct)⟩
  · exact ⟨rotation, orthogonal, Or.inl ((congrArg (reflection dim) reflected).trans
      (RoundReflectionNormalSign.vector_involutive dim _))⟩

end Cartan.WeightedSlabHalves
