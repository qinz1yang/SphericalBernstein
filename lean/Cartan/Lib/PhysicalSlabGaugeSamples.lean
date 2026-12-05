import Cartan.Lib.PhysicalGraphChamberProfile
import Cartan.Lib.PhysicalAreaChamberJets
import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.FoldedEndpointOrbitTangents

noncomputable section

open Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalSlabGaugeSamples

open PhysicalDistanceHomotopy PhysicalSignedTube PhysicalChordGauge PhysicalSectionRealization
open EuclidVar.Analysis.GeometricMeasure.Submanifold

abbrev baseSet (dim : ℕ) (center : PhysicalCenter) := Round.inSpace (surface dim center)

abbrev plot {dim : ℕ} (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim)
    (base : Vec (dim + 6)) := Round.normalPoint base (normal base) (height base)

abbrev velocity {dim : ℕ} (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim)
    (base : Vec (dim + 6)) := Round.normalDirection base (normal base) (height base)

abbrev place (dim : ℕ) [NeZero dim] := PhysicalGraphPlacement.meridian (sectionAxis dim) (sectionAxis_unit dim)

theorem place_eq (dim : ℕ) [NeZero dim] (sample : Vec 4) : place dim sample = Polar.sectionPoint dim sample :=
  meridian_eq_section dim sample

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}

theorem plot_mem (tube : SignedTube dim center normal) {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    plot normal height base ∈ graphSet dim center normal height := by
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
  exact mem_image_of_mem _ member

theorem energy_plot (tube : SignedTube dim center normal)
    (short : ∀ base ∈ baseSet dim center, |height base| < 1 / 1024)
    {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    energy dim center normal height (plot normal height base) =
      ‖tangentProjectionT (graphSet dim center normal height) (plot normal height base) (velocity normal height base)‖ ^ 2 +
      (160 * height base) ^ 2 := by
  unfold energy plot
  rw [(PhysicalGraphChamberProfile.graph_injOn tube short).leftInvOn_invFunOn member]

theorem rotation_data (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ)
    {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    let motion := Polar.actLinearIsometry rotation orthogonal
    motion base ∈ baseSet dim center ∧ plot normal height (motion base) = motion (plot normal height base) ∧
    velocity normal height (motion base) = motion (velocity normal height base) ∧ height (motion base) = height base := by
  let motion := Polar.actLinearIsometry rotation orthogonal
  have normEq : normal (motion base) = motion (normal base) := tube.rotatedNormal _ _ _ member
  have heightEq : height (motion base) = height base := signed.rotated _ _ _ member
  refine ⟨(tube.invariantImage rotation orthogonal).subset (mem_image_of_mem _ member), ?_, ?_, heightEq⟩
  · change plot normal height (motion base) = motion (plot normal height base)
    simp only [plot, Round.normalPoint, heightEq, normEq, map_add, map_smul]
  · change velocity normal height (motion base) = motion (velocity normal height base)
    simp only [velocity, Round.normalDirection, heightEq, normEq, map_add, map_smul]

theorem reflection_data (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    let motion := reflection dim
    motion base ∈ baseSet dim center ∧ plot normal height (motion base) = motion (plot normal height base) ∧
    velocity normal height (motion base) = -motion (velocity normal height base) ∧ height (motion base) = -height base := by
  have normEq := tube.reflectedNormal _ member
  have heightEq := signed.reflected _ member
  refine ⟨?_, ?_, ?_, heightEq⟩
  · obtain ⟨foot, hfoot, rfl⟩ := member
    exact ⟨sigma foot, tube.reflectedImage.subset (mem_image_of_mem _ hfoot), rfl⟩
  · simp [plot, Round.normalPoint, normEq, heightEq]
  · simp [velocity, Round.normalDirection, normEq, heightEq, add_comm]

theorem graph_maps {motion : Vec (dim + 6) →ₗᵢ[ℝ] Vec (dim + 6)} (tube : SignedTube dim center normal)
    (baseMaps : ∀ base ∈ baseSet dim center, motion base ∈ baseSet dim center ∧
      plot normal height (motion base) = motion (plot normal height base)) :
    MapsTo motion (graphSet dim center normal height) (graphSet dim center normal height) := by
  intro target member
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube] at member
  obtain ⟨base, hbase, rfl⟩ := member
  rw [← (baseMaps base hbase).2]
  exact plot_mem tube (baseMaps base hbase).1

theorem rotation_maps (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
    MapsTo (Polar.actLinearIsometry rotation orthogonal) (graphSet dim center normal height) (graphSet dim center normal height) :=
  graph_maps tube fun _ member => ⟨(rotation_data tube signed rotation orthogonal member).1,
    (rotation_data tube signed rotation orthogonal member).2.1⟩

theorem reflection_maps (tube : SignedTube dim center normal) (signed : SignedC2 dim center height) :
    MapsTo (reflection dim).toLinearIsometry (graphSet dim center normal height) (graphSet dim center normal height) :=
  graph_maps tube fun _ member => ⟨(reflection_data tube signed member).1, (reflection_data tube signed member).2.1⟩

variable [NeZero dim]

theorem section_data (tube : SignedTube dim center normal) {beta label : ℝ} (inside : interior beta label)
    (height : Height dim) :
    let point := physicalPoint center beta label
    let base := place dim point
    let ray := Round.normalDirection point (compactNormal (physicalPoint center) beta label) (sectionHeight dim center height beta label)
    base ∈ baseSet dim center ∧ plot normal height base = place dim (displacedSection dim center height beta label) ∧
      velocity normal height base = place dim ray ∧ height base = sectionHeight dim center height beta label := by
  let point := physicalPoint center beta label
  let normalVec := compactNormal (physicalPoint center) beta label
  have normalEq : normal (place dim point) = place dim normalVec := tube.sectionNormal _ _ inside _ (sectionAxis_unit dim)
  have heightEq : height (place dim point) = sectionHeight dim center height beta label := congrArg height (place_eq dim point)
  refine ⟨?_, ?_, ?_, heightEq⟩
  · rw [place_eq]
    exact PhysicalAreaChamberJets.section_member tube ⟨(beta, label), inside⟩
  · change Round.normalPoint (place dim point) (normal (place dim point)) (height (place dim point)) =
      place dim (Round.normalPoint point normalVec _)
    simp only [Round.normalPoint, map_add, map_smul, normalEq, heightEq]
  · change Round.normalDirection (place dim point) (normal (place dim point)) (height (place dim point)) =
      place dim (Round.normalDirection point normalVec _)
    simp only [Round.normalDirection, map_add, map_smul, normalEq, heightEq]

theorem contains_orbit (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {beta label : ℝ} (inside : interior beta label) : FoldedEndpointOrbitTangents.ContainsOrbit
    (graphSet dim center normal height) (displacedSection dim center height beta label) := by
  obtain ⟨member, eqn, _⟩ := section_data tube inside height
  have onGraph := eqn ▸ plot_mem (height := height) tube member
  intro vector unit rotation
  obtain ⟨orthogonal, same⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) vector ((sectionAxis_unit dim).trans unit.symm)
  have moved := rotation_maps tube signed rotation orthogonal onGraph
  change act rotation orthogonal (Folded.meridianPoint _ _) ∈ _ at moved
  rwa [FoldedOrbitSymmetries.act_meridian, same] at moved

theorem ray_pairing (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {beta label : ℝ} (inside : interior beta label) (index : Fin 2) :
    let ray := Round.normalDirection (physicalPoint center beta label) (compactNormal (physicalPoint center) beta label)
      (sectionHeight dim center height beta label)
    ⟪derivAxis index (displacedSection dim center height) beta label, ray⟫_ℝ =
      derivAxis index (sectionHeight dim center height) beta label := by
  let site : ℝ × ℝ := (beta, label)
  let points := physicalPoint center
  let normals := compactNormal points
  let offset := sectionHeight dim center height beta label
  let ray := Round.normalDirection (points beta label) (normals beta label) offset
  have frame := PhysicalSectionRayDifferential.rayFrame_at tube (site := site) inside
  change PhysicalSectionRayDifferential.RayFrame (points beta label) (normals beta label)
    (fun slot => derivAxis slot points beta label) (fun slot => derivAxis slot normals beta label) _ at frame
  have reverse := (real_inner_comm (points beta label) (normals beta label)).trans frame.perpendicular
  have unit : ⟪ray, ray⟫_ℝ = 1 := by
    simp only [ray, Round.normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, reverse, frame.perpendicular]
    simp only [real_inner_self_eq_norm_sq, frame.point_unit, frame.normal_unit]
    nlinarith only [Real.sin_sq_add_cos_sq offset]
  change ⟪_, ray⟫_ℝ = _
  have rate := PhysicalSectionRayDifferential.displaced_rate tube (site := site) inside ⟨height, signed⟩ index
  change derivAxis index (displacedSection dim center height) beta label = _ at rate
  rw [rate]
  change ⟪Real.cos offset • derivAxis index points beta label + Real.sin offset • derivAxis index normals beta label +
    _ • ray, ray⟫_ℝ = _
  simp only [inner_add_left, real_inner_smul_left, unit, mul_one]
  simp only [ray, Round.normalDirection, inner_add_right, real_inner_smul_right, frame.vel_point, frame.vel_normal,
    frame.rate_point, frame.rate_normal, mul_zero, add_zero, zero_add]
  rfl

end Cartan.PhysicalSlabGaugeSamples
