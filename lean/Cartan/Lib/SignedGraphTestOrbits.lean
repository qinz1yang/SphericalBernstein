import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.PhysicalShortGraphSymmetry

noncomputable section

open Set MeasureTheory

namespace Cartan.SignedGraphTestOrbits

open PhysicalDistanceHomotopy PhysicalSignedTube PhysicalSchauderVariation Round

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {height : Height dim}

theorem area_of_image_isometry {first second : Set (Sphere (dim + 5))}
    {move : Vec (dim + 6) → Vec (dim + 6)} (iso : Isometry move)
    (images : move '' inSpace first = inSpace second) : area first = area second := by
  have pos : 0 ≤ (dim : ℝ) + 4 := by positivity
  unfold area
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl pos) first,
    ← isometry_subtype_coe.hausdorffMeasure_image (Or.inl pos) second]
  change μH[(dim : ℝ) + 4] (inSpace first) = μH[(dim : ℝ) + 4] (inSpace second)
  rw [← images, iso.hausdorffMeasure_image (Or.inl pos)]

theorem area_transport (tube : SignedTube dim center normal)
    (move : Vec (dim + 6) →ₗᵢ[ℝ] Vec (dim + 6)) (first second : Height dim)
    (base : move '' inSpace (surface dim center) = inSpace (surface dim center))
    (ray : ∀ point ∈ inSpace (surface dim center),
      move (normalPoint point (normal point) (first point)) =
        normalPoint (move point) (normal (move point)) (second (move point))) :
    area (graph (surface dim center) normal first) = area (graph (surface dim center) normal second) := by
  apply area_of_image_isometry move.isometry
  rw [PhysicalShortGraphSymmetry.graph_vectors tube, PhysicalShortGraphSymmetry.graph_vectors tube, image_image]
  calc
    _ = ((fun point => normalPoint point (normal point) (second point)) ∘ move) '' inSpace (surface dim center) :=
      image_congr ray
    _ = _ := by rw [image_comp, base]

theorem rotated_firstArea (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (test : Height dim) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
    fullFirstArea dim center normal height (test ∘ act rotation orthogonal) =
      fullFirstArea dim center normal height test := by
  unfold fullFirstArea
  congr 1
  funext step
  congr 2
  apply area_transport tube (Polar.actLinearIsometry rotation orthogonal) _ _ (tube.invariantImage _ _)
  intro point member
  let move := Polar.actLinearIsometry rotation orthogonal
  have hn : normal (move point) = move (normal point) := tube.rotatedNormal _ _ _ member
  have hh : height (move point) = height point := signed.rotated _ _ _ member
  change move (normalPoint point (normal point) (height point + step * test (move point))) =
    normalPoint (move point) (normal (move point)) (height (move point) + step * test (move point))
  simp only [normalPoint, map_add, map_smul, hn, hh]

theorem reflected_firstArea (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    (test : Height dim) : fullFirstArea dim center normal height (fun point => -test (reflection dim point)) =
      fullFirstArea dim center normal height test := by
  let move := reflection dim
  have base : move '' inSpace (surface dim center) = inSpace (surface dim center) := by
    calc
      _ = Subtype.val '' (sigma '' surface dim center) := by simp only [inSpace, image_image]; rfl
      _ = _ := by rw [tube.reflectedImage]; rfl
  unfold fullFirstArea
  congr 1
  funext step
  congr 2
  apply area_transport tube move.toLinearIsometry _ _ base
  intro point member
  have hn : normal (move point) = -move (normal point) := tube.reflectedNormal _ member
  have hh : height (move point) = -height point := signed.reflected _ member
  change move (normalPoint point (normal point) (height point + step * -test (move point))) =
    normalPoint (move point) (normal (move point)) (height (move point) + step * test (move point))
  rw [hn, hh, show -height point + step * test (move point) = -(height point + step * -test (move point)) by ring]
  simp only [normalPoint, map_add, map_smul, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg]

end Cartan.SignedGraphTestOrbits
