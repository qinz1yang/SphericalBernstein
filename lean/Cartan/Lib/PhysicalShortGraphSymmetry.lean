import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Metric

namespace Cartan.PhysicalShortGraphSymmetry

open Round PhysicalSignedTube

theorem graph_vectors {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : SignedTube dim center normal) (height : Vec (dim + 6) → ℝ) :
    inSpace (graph (surface dim center) normal height) =
      (fun point => normalPoint point (normal point) (height point)) '' inSpace (surface dim center) := by
  ext target
  constructor
  · rintro ⟨point, member, rfl⟩
    exact member
  · rintro ⟨point, member, rfl⟩
    obtain ⟨unit, perp⟩ := tube.unit point member
    obtain ⟨foot, hfoot, rfl⟩ := member
    refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint
      (mem_sphere_zero_iff_norm.mp foot.property) unit perp _)⟩, ?_, rfl⟩
    exact ⟨foot.val, ⟨foot, hfoot, rfl⟩, rfl⟩

theorem invariant_graph {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    {height : Vec (dim + 6) → ℝ} (tube : SignedTube dim center normal)
    (short : ShortSignedHeight dim center height) : invariant (graph (surface dim center) normal height) := by
  intro rotation orthogonal
  let move := Polar.actLinearIsometry rotation orthogonal
  let plot := fun point => normalPoint point (normal point) (height point)
  let domain := inSpace (surface dim center)
  have base : move '' domain = domain := tube.invariantImage rotation orthogonal
  have commute (point) (member : point ∈ domain) : move (plot point) = plot (move point) := by
    have hn : normal (move point) = move (normal point) := tube.rotatedNormal _ _ _ member
    have hh : height (move point) = height point := short.2.2.1 _ _ _ member
    simp only [plot, normalPoint, map_add, map_smul, hn, hh]
  change move '' inSpace (graph (surface dim center) normal height) = inSpace _
  rw [graph_vectors tube height]
  change move '' (plot '' domain) = plot '' domain
  calc
    _ = (plot ∘ move) '' domain := by rw [image_image]; exact image_congr commute
    _ = _ := by rw [image_comp, base]

end Cartan.PhysicalShortGraphSymmetry
