import Cartan.Spec.physical_slab_graph_energy_profile
import Cartan.Proof.physical_short_displaced_meridian_regular
import Cartan.Lib.PhysicalSlabGaugeSamples
import Cartan.Lib.PrincipalOrbitGaugeProjection

noncomputable section

open Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.Proof

open PhysicalChordGauge PhysicalSignedTube PhysicalDistanceHomotopy PhysicalSlabGaugeSamples
open EuclidVar.Analysis.GeometricMeasure.Submanifold

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}

private theorem rotated_plot_energy (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (short : ∀ base ∈ baseSet dim center, |height base| < 1 / 1024)
    (charts : ClosedCharts (halfDim dim) (graphSet dim center normal height))
    (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ)
    {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    let motion := Polar.actLinearIsometry rotation orthogonal
    energy dim center normal height (motion (plot normal height base)) = energy dim center normal height (plot normal height base) := by
  let motion := Polar.actLinearIsometry rotation orthogonal
  obtain ⟨moved, plotEq, rayEq, heightEq⟩ := rotation_data tube signed rotation orthogonal member
  dsimp only
  rw [← plotEq, energy_plot tube short moved, energy_plot tube short member, plotEq, rayEq, heightEq,
    SlabGaugeTangentGeometry.projection_map charts.2 (Polar.actLinearIsometry rotation orthogonal)
      (rotation_maps tube signed rotation orthogonal) (plot_mem tube member),
    LinearIsometry.norm_map]

private theorem reflected_plot_energy (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (short : ∀ base ∈ baseSet dim center, |height base| < 1 / 1024)
    (charts : ClosedCharts (halfDim dim) (graphSet dim center normal height))
    {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    energy dim center normal height (reflection dim (plot normal height base)) = energy dim center normal height (plot normal height base) := by
  obtain ⟨moved, plotEq, rayEq, heightEq⟩ := reflection_data tube signed member
  rw [← plotEq, energy_plot tube short moved, energy_plot tube short member, plotEq, rayEq, heightEq, map_neg, norm_neg]
  have projected := SlabGaugeTangentGeometry.projection_map charts.2 (reflection dim).toLinearIsometry
    (reflection_maps tube signed) (plot_mem (height := height) tube member) (velocity normal height base)
  change tangentProjectionT _ (reflection dim _) (reflection dim _) = reflection dim _ at projected
  rw [projected, LinearIsometryEquiv.norm_map]
  ring

set_option maxRecDepth 4096 in
theorem physical_slab_graph_energy_profile : Cartan.Spec.physical_slab_graph_energy_profile := by
  intro dim center normal height row tube bounds signed short charts
  obtain ⟨size, rfl⟩ : ∃ size, dim = size + 1 := ⟨dim - 1, by omega⟩
  let dim := size + 1
  let field := displacedSection dim center height
  let graph := graphSet dim center normal height
  have dimension : 2 * halfDim dim = size + 1 + 4 := by unfold halfDim dim; omega
  have chart : IsEuclideanSubmanifold (E := Vec (size + 1 + 4)) 2 graph := by
    have hh : IsEuclideanSubmanifold (E := Vec (2 * halfDim dim)) 2 graph := charts.2
    rwa [dimension] at hh
  have regular := physical_short_displaced_meridian_regular dim center normal row tube bounds height signed short
  intro beta label inside target orbit
  let base := place dim (physicalPoint center beta label)
  let ray := Round.normalDirection (physicalPoint center beta label) (compactNormal (physicalPoint center) beta label)
    (sectionHeight dim center height beta label)
  let slope : Coords 2 := fun slot => derivAxis slot (sectionHeight dim center height) beta label
  obtain ⟨member, plotEq, rayEq, heightEq⟩ := section_data tube inside height
  have projection := PrincipalOrbitGaugeProjection.section_projection size field graph chart regular
    (fun _ _ good => contains_orbit tube signed good) (site := (beta, label)) inside ray slope (ray_pairing tube signed inside)
  have canonical : energy dim center normal height (plot normal height base) = distanceSquare dim center height beta label := by
    rw [energy_plot tube short member]
    change ‖tangentProjectionT graph (plot normal height base) (velocity normal height base)‖ ^ 2 + (160 * height base) ^ 2 = _
    change plot normal height base = place dim (field beta label) at plotEq
    change velocity normal height base = place dim ray at rayEq
    change height base = sectionHeight dim center height beta label at heightEq
    rw [plotEq, rayEq, heightEq]
    exact congrArg (fun part => part + (160 * sectionHeight dim center height beta label) ^ 2) projection
  obtain ⟨rotation, orthogonal, which⟩ := orbit
  let motion := Polar.actLinearIsometry rotation orthogonal
  have moved := rotated_plot_energy tube signed short charts rotation orthogonal member
  have graphEq : motion (plot normal height base) = motion (Polar.sectionPoint dim (field beta label)) :=
    congrArg motion (plotEq.trans (place_eq dim _))
  rcases which with positive | reflected
  · change target = motion (Polar.sectionPoint dim (field beta label)) at positive
    rw [positive, ← graphEq]
    exact moved.trans canonical
  · change target = reflection dim (motion (Polar.sectionPoint dim (field beta label))) at reflected
    obtain ⟨otherMember, otherPlot, _⟩ := rotation_data tube signed rotation orthogonal member
    change plot normal height (motion base) = motion (plot normal height base) at otherPlot
    rw [reflected, ← graphEq, ← otherPlot]
    rw [reflected_plot_energy (base := motion base) tube signed short charts otherMember, otherPlot]
    exact moved.trans canonical

end Cartan.Proof
