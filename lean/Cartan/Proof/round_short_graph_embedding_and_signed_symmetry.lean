import Cartan.Spec.round_short_graph_embedding_and_signed_symmetry
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.RoundPatchLocalRetraction

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open Round FoldedGateNormalChart

private theorem reflected_iff_vectors {dim : ℕ} (surface : Set (Sphere (dim + 5))) :
    sigma '' surface = surface ↔ reflection dim '' inSpace surface = inSpace surface := by
  have commutes : inSpace (sigma '' surface) = reflection dim '' inSpace surface := by
    simp only [inSpace, image_image]
    rfl
  constructor
  · intro fixed
    rw [← commutes, fixed]
  · intro fixed
    exact Subtype.val_injective.image_injective (commutes.trans fixed)

theorem round_short_graph_embedding_and_signed_symmetry :
    Cartan.Spec.round_short_graph_embedding_and_signed_symmetry := by
  intro dim map normal embedded surface width tube ambient offset smooth short
  let base := range map
  let domain := inSpace base
  let graphSet := graph base normal offset
  let ray := fun (point : Vec (dim + 6)) (angle : ℝ) => normalPoint point (normal point) angle
  let plot := fun point => ray point (offset point)
  obtain ⟨deform, onBase, graphImage⟩ := ambient offset
    (fun _ patch atPatch => smooth.contDiffAt.comp patch.base atPatch.smoothAt) short
  refine ⟨⟨deform ∘ map, ⟨embedded.isImmersion.comp_diffeomorph deform,
    deform.toHomeomorph.isEmbedding.comp embedded.isEmbedding⟩, (range_comp _ _).trans graphImage⟩, ?_⟩
  have vectors : inSpace graphSet = plot '' domain := by
    apply Subset.antisymm
    · rintro _ ⟨target, member, rfl⟩
      exact member
    · rintro _ ⟨_, ⟨point, member, rfl⟩, rfl⟩
      exact ⟨deform point, graphImage.subset (mem_image_of_mem deform member), onBase point member⟩
  obtain ⟨_, foot, distance, _, _, readback⟩ := tube
  have angle_at {point : Vec (dim + 6)} (member : point ∈ domain) {angle : ℝ}
      (small : |angle| < width) (onGraph : ray point angle ∈ inSpace graphSet) : offset point = angle := by
    obtain ⟨target, ⟨other, otherMember, graphEq⟩, rayEq⟩ := onGraph
    have given := readback point member angle small target rayEq
    have actual := readback other otherMember (offset other) (short other otherMember) target graphEq.symm
    exact (congrArg offset (given.1.symm.trans actual.1)).trans (actual.2.symm.trans given.2)
  have transport (move : Vec (dim + 6) → Vec (dim + 6)) (angleMap : ℝ → ℝ)
      (baseFixed : move '' domain = domain)
      (stillShort : ∀ point ∈ domain, |angleMap (offset point)| < width)
      (movesRay : ∀ point ∈ domain, move (plot point) = ray (move point) (angleMap (offset point))) :
      (∀ point ∈ domain, offset (move point) = angleMap (offset point)) ↔
        move '' inSpace graphSet = inSpace graphSet := by
    constructor
    · intro signed
      rw [vectors]
      calc
        _ = (plot ∘ move) '' domain := by
          rw [image_image]
          exact image_congr fun point member => (movesRay point member).trans
            (congrArg (ray (move point)) (signed point member).symm)
        _ = _ := by rw [image_comp, baseFixed]
    · intro fixed point member
      apply angle_at (baseFixed.subset (mem_image_of_mem move member)) (stillShort point member)
      rw [← movesRay point member]
      exact fixed.subset (mem_image_of_mem move (vectors.symm.subset (mem_image_of_mem plot member)))
  have rotated (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :=
    transport (act rotation orthogonal) id (surface.invariantImage rotation orthogonal) short (by
      intro point member
      let move := Polar.actLinearIsometry rotation orthogonal
      change move (normalPoint point (normal point) (offset point)) =
        normalPoint (move point) (normal (move point)) (offset point)
      have normalEq : normal (move point) = move (normal point) := surface.rotated _ _ point member
      simp only [normalPoint, map_add, map_smul, normalEq])
  have reflected := transport (reflection dim) Neg.neg ((reflected_iff_vectors base).mp surface.reflectedImage)
    (fun point member => by simpa only [abs_neg] using short point member) (by
      intro point member
      change reflection dim (normalPoint point (normal point) (offset point)) =
        normalPoint (reflection dim point) (normal (reflection dim point)) (-(offset point))
      rw [surface.reflected point member]
      simp only [normalPoint, map_add, map_smul, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg])
  constructor
  · intro signed
    exact ⟨fun rotation orthogonal => (rotated rotation orthogonal).mp (signed.1 rotation orthogonal),
      (reflected_iff_vectors graphSet).mpr (reflected.mp signed.2)⟩
  · rintro ⟨invariantImage, reflectedImage⟩
    exact ⟨fun rotation orthogonal => (rotated rotation orthogonal).mpr (invariantImage rotation orthogonal),
      reflected.mpr ((reflected_iff_vectors graphSet).mp reflectedImage)⟩

end Cartan.Proof
