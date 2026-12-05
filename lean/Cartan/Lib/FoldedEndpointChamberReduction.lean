import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.FoldedEndpointDenseTrace
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.RoundIsometricPatchTrace

noncomputable section

open Set Filter Topology Matrix

namespace Cartan.FoldedEndpointChamberReduction

open Round Folded SharpContinuation FoldedEndpointOrbitClosure RoundIsometricPatchTrace

private def motion {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) : Vec (dim+6) ≃ₗᵢ[ℝ] Vec (dim+6) :=
  LinearIsometryEquiv.ofSurjective (Polar.actLinearIsometry rotation orthogonal) fun point =>
    ⟨act rotation⁻¹ orthogonal⁻¹ point, by change act _ _ (act _ _ _) = _
                                           rw [Polar.act_act, mul_inv_cancel, mul_inv_cancel, FoldedOrbitSymmetries.act_identity]⟩

private theorem reflection_image {dim : ℕ} {surface : Set (Sphere (dim+5))}
    (preserved : sigma '' surface = surface) : reflection dim '' inSpace surface = inSpace surface := by
  calc
    _ = (Subtype.val : Sphere (dim+5) → _) '' (sigma '' surface) := by rw [inSpace, image_image, image_image]; rfl
    _ = _ := by rw [preserved]; rfl

theorem zero_on_orbit {dim : ℕ} [NeZero dim] {surface : Set (Sphere (dim+5))}
    (symmetry : invariant surface) {sample : Vec 4}
    (tested : ZeroAt (dim+4) (inSpace surface) (meridianPoint (PhysicalSectionRealization.sectionAxis dim) sample))
    {point : Sphere (dim+5)} (member : point ∈ meridianOrbit dim sample) : ZeroAt (dim+4) (inSpace surface) point.val := by
  obtain ⟨axis, unit, rotation, same⟩ := member
  obtain ⟨orthogonal, effect⟩ := Polar.exists_axial_orthogonal (PhysicalSectionRealization.sectionAxis dim) axis
    ((PhysicalSectionRealization.sectionAxis_unit dim).trans unit.symm)
  have test := zeroAt_image (motion rotation orthogonal) tested
  change ZeroAt _ (act rotation orthogonal '' inSpace surface) (act rotation orthogonal (meridianPoint _ sample)) at test
  have preserves : act rotation orthogonal '' inSpace surface = inSpace surface := symmetry rotation orthogonal
  rwa [preserves, FoldedOrbitSymmetries.act_meridian, effect, ← same] at test

private def signedLabels : Set ℝ := Ioo (0 : ℝ) (Real.pi/6) ∪ Ioo (-(Real.pi/6)) 0

private theorem labels_in_closure : labels ⊆ closure signedLabels := by
  rw [signedLabels, closure_union, closure_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) ≠ Real.pi / 6),
    closure_Ioo (by linarith [Real.pi_pos] : -(Real.pi/6) ≠ (0:ℝ))]
  intro label valid
  rcases le_total 0 label with pos | neg
  · exact Or.inl ⟨pos, valid.2⟩
  · exact Or.inr ⟨valid.1, neg⟩

private theorem sign_subset : signedLabels ⊆ labels := by
  rintro label (pos | neg)
  · exact ⟨by linarith [pos.1, Real.pi_pos], pos.2.le⟩
  · exact ⟨neg.1.le, by linarith [neg.2, Real.pi_pos]⟩

private def signedOrbits (dim : ℕ) (physical : Field (Vec 4)) : Set (Vec (dim+6)) :=
  {point | ∃ beta ∈ Ioo (0 : ℝ) (Real.pi/2), ∃ label ∈ signedLabels,
    ∃ axis : Vec dim, ∃ unit : ‖axis‖ = 1, ∃ rotation : specialOrthogonalGroup (Fin 3) ℝ,
      point = PhysicalGraphPlacement.place rotation axis unit (physical beta label)}

theorem minimal_of_positive_meridian {dim : ℕ} [NeZero dim] (physical : Field (Vec 4))
    (unit : ∀ beta ∈ Ioo (0 : ℝ) (Real.pi/2), ∀ label ∈ labels, ‖physical beta label‖ = 1)
    (cont : ∀ beta ∈ Ioo (0 : ℝ) (Real.pi/2), ContinuousOn (physical beta) labels)
    (signed : ∀ beta label, label ∈ labels → physical beta (-label) = FoldedLabelReflection.mirror (physical beta label))
    (tested : ∀ beta label, interior beta label → ZeroAt (dim+4) (inSpace (closure (samples dim physical)))
      (meridianPoint (PhysicalSectionRealization.sectionAxis dim) (physical beta label))) :
    Round.Minimal (dim+4) (inSpace (closure (samples dim physical))) := by
  let surface := closure (samples dim physical)
  let regular := signedOrbits dim physical
  have sphereMem {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) (hl : label ∈ labels)
      (axis : Vec dim) (ha : ‖axis‖ = 1) (rotation : specialOrthogonalGroup (Fin 3) ℝ) :
      PhysicalGraphPlacement.place rotation axis ha (physical beta label) ∈ Metric.sphere (0 : Vec (dim+6)) 1 :=
    mem_sphere_zero_iff_norm.mpr (((PhysicalGraphPlacement.place rotation axis ha).norm_map _).trans (unit beta hb label hl))
  have inside : regular ⊆ inSpace surface := by
    rintro point ⟨beta, hb, label, hl, axis, ha, rotation, rfl⟩
    exact ⟨⟨_, sphereMem hb (sign_subset hl) axis ha rotation⟩, subset_closure
      (show _ ∈ samples _ _ from ⟨beta,hb,label,sign_subset hl,axis,ha,rotation,rfl⟩),rfl⟩
  have dense : inSpace surface ⊆ closure regular := by
    rintro _ ⟨point, member, rfl⟩
    apply closure_minimal (s := (Subtype.val : Sphere (dim+5) → _) '' samples dim physical) _ isClosed_closure
      (mem_closure_image continuous_subtype_val.continuousAt member)
    rintro _ ⟨other, ⟨beta,hb,label,hl,axis,ha,rotation,same⟩,rfl⟩
    let curve := PhysicalGraphPlacement.place rotation axis ha ∘ physical beta
    have localCont : ContinuousWithinAt curve signedLabels label :=
      (((PhysicalGraphPlacement.place rotation axis ha).continuous.continuousAt.comp_continuousWithinAt (cont beta hb label hl))).mono sign_subset
    change other.val ∈ closure regular
    rw [same]
    exact closure_mono (show curve '' signedLabels ⊆ regular by
      rintro _ ⟨arg,hm,rfl⟩; exact ⟨beta,hb,arg,hm,axis,ha,rotation,rfl⟩)
      (localCont.mem_closure_image (labels_in_closure hl))
  apply FoldedEndpointDenseTrace.minimal_of_dense_tests inside dense
  rintro point ⟨beta,hb,label,hl,axis,ha,rotation,rfl⟩
  let placed := PhysicalGraphPlacement.place rotation axis ha
  have posTest {angle : ℝ} (pos : angle ∈ Ioo (0 : ℝ) (Real.pi/6)) (rot : specialOrthogonalGroup (Fin 3) ℝ) :
      ZeroAt (dim+4) (inSpace surface) (PhysicalGraphPlacement.place rot axis ha (physical beta angle)) := by
    let target : Sphere (dim+5) := ⟨_, sphereMem hb (sign_subset (Or.inl pos)) axis ha rot⟩
    exact zero_on_orbit (point := target) (invariant_closure dim physical) (tested beta angle ⟨hb,pos⟩) ⟨axis,ha,rot,rfl⟩
  rcases hl with pos | neg
  · exact posTest pos rotation
  · have pos : -label ∈ Ioo (0 : ℝ) (Real.pi/6) := ⟨by linarith [neg.2], by linarith [neg.1]⟩
    obtain ⟨reorder, eqn⟩ := FoldedReflectionBinding.reflected_meridian axis (physical beta label)
    have same : reflection dim (placed (physical beta label)) = PhysicalGraphPlacement.place (rotation * reorder) axis ha (physical beta (-label)) := by
      change reflection dim (act rotation 1 (meridianPoint axis (physical beta label))) =
        act (rotation * reorder) 1 (meridianPoint axis (physical beta (-label)))
      rw [Polar.reflection_act, eqn, Polar.act_act, one_mul, signed beta label (sign_subset (Or.inr neg))]
    have twice := zeroAt_image (reflection dim) (posTest pos (rotation*reorder))
    rw [reflection_image (reflection_closure dim physical signed), ← same] at twice
    have invol := Polar.sigma_involutive dim
      ⟨_, sphereMem hb (sign_subset (Or.inr neg)) axis ha rotation⟩
    have returns : reflection dim (reflection dim (placed (physical beta label))) = placed (physical beta label) :=
      congrArg Subtype.val invol
    rw [returns] at twice
    exact twice

end Cartan.FoldedEndpointChamberReduction
