import Cartan.Lib.FiniteMeridianCurveTrace
import Cartan.Lib.FoldedEndpointPhysicalTrace

noncomputable section

open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.SphericalMinimalCurveFrame

open Round Folded FoldedEndpointOrbitTangents FoldedEndpointPrincipalFrame FoldedEndpointMeridianTrace

def HasFrame (dim : ℕ) (surface : Set (Vec (dim+2))) (point : Vec (dim+2)) : Prop :=
  ∃ (normal : Vec (dim+2)) (speed bend : Fin dim → Vec (dim+2)),
    ‖normal‖ = 1 ∧ inner ℝ point normal = 0 ∧ Orthonormal ℝ speed ∧
    (∀ index, SurfaceCurveJet surface point (speed index) (bend index)) ∧
    (∀ index, inner ℝ (speed index) normal = 0) ∧ (∑ index, inner ℝ (bend index) normal) = 0

private theorem move_jet {small large : ℕ} (linear : Vec small →L[ℝ] Vec large) {source : Set (Vec small)}
    {target : Set (Vec large)} (maps : MapsTo linear source target) {point speed bend : Vec small}
    (jet : SurfaceCurveJet source point speed bend) : SurfaceCurveJet target (linear point) (linear speed) (linear bend) := by
  obtain ⟨curve,hc,contained⟩ := jet
  exact ⟨_,hc.map linear,contained.mono fun _ hm => maps hm⟩

theorem transport {dim : ℕ} {first second : Set (Vec (dim+2))} {point : Vec (dim+2)}
    (motion : Vec (dim+2) →ₗᵢ[ℝ] Vec (dim+2)) (maps : MapsTo motion first second)
    (frame : HasFrame dim first point) : HasFrame dim second (motion point) := by
  obtain ⟨normal, speed, bend, unit, radial, orth, jets, tangent, trace⟩ := frame
  refine ⟨motion normal, motion ∘ speed, motion ∘ bend, (motion.norm_map _).trans unit,
    (motion.inner_map_map ..).trans radial, ⟨fun index => (motion.norm_map _).trans (orth.1 index),
      fun _ _ unequal => (motion.inner_map_map ..).trans (orth.2 unequal)⟩, fun index => move_jet motion.toContinuousLinearMap maps (jets index),
    fun index => (motion.inner_map_map ..).trans (tangent index), ?_⟩
  simpa only [Function.comp_apply, LinearIsometry.inner_map_map] using trace

theorem zero_at {dim : ℕ} {surface : Set (Vec (dim+2))} {point : Vec (dim+2)}
    (sphere : ∀ value ∈ surface, ‖value‖ = 1) (frame : HasFrame dim surface point) :
    RoundIsometricPatchTrace.ZeroAt dim surface point := by
  obtain ⟨normal, speed, bend, unit, radial, orth, jets, perpendicular, total⟩ := frame
  intro patch atPoint testedNormal testedAt
  have h := atPoint.trace_curve_frame jets (Fintype.card_fin dim) orth normal perpendicular
  have zero := h.2.trans total
  have tested : NormalAt patch normal := ⟨unit, atPoint.1 ▸ radial, fun index => h.1 (axis index)⟩
  rcases RoundPatchNormalLine.unit_unique sphere atPoint tested testedAt with same | same
  · rwa [same]
  · rw [same, ← neg_one_smul ℝ, mean_smul_normal, zero, mul_zero]

theorem meridian_frame (size : ℕ) (physical : Field (Vec 4)) (surface : Set (Sphere (size+1+5)))
    (contains : ∀ arg : ℝ × ℝ, interior arg.1 arg.2 → ContainsOrbit (inSpace surface) (uncurry physical arg))
    {site : ℝ × ℝ} (chamber : interior site.1 site.2) (smooth : ContDiffAt ℝ 2 (uncurry physical) site)
    (rank : Injective (fderiv ℝ (uncurry physical) site)) (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1)
    (positive : 0 < physical site.1 site.2 2) (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index)
    (zeroTrace : (physicalGeometry (size+1) physical site.1 site.2).trace = 0) :
    HasFrame (size+1+4) (inSpace surface)
      (meridianPoint (axis (0 : Fin (size+1))) (physical site.1 site.2)) := by
  let vector := axis (0 : Fin (size+1))
  let sample := physical site.1 site.2
  let normal := compactNormal physical site.1 site.2
  have vectorUnit : ‖vector‖ = 1 := by simp [vector,axis]
  let place := PhysicalGraphPlacement.meridian vector vectorUnit
  have onOrbit := contains site chamber
  obtain ⟨normalUnit,perp,vel,acc,orth,jets,orthNormal,merTrace⟩ := FiniteMeridianCurveTrace.orthonormal_curves physical chamber smooth rank unit
  let frame : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (vel index))
    (Sum.elim (rotationTangent (size+1)) (fun index => axialVector (axis index.succ)))
  let bend : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (acc index))
    (Sum.elim (rotationBend (size+1) sample) (fun _ => axialVector (-(sample 2)⁻¹ • vector)))
  have maps : MapsTo place (positiveImage physical) (inSpace surface) := by
    rintro _ ⟨arg,inside,rfl⟩
    change meridianPoint vector (uncurry physical arg) ∈ inSpace surface
    simpa only [FoldedOrbitSymmetries.act_identity] using contains arg inside vector vectorUnit 1
  have curves (index) : SurfaceCurveJet (inSpace surface) (place sample) (frame index) (bend index) := by
    rcases index with mer | (rot | axial)
    · exact move_jet place.toContinuousLinearMap maps (jets mer)
    · have distinct : FoldedEndpointRotationArcs.difference rot (Polar.eigenvalues sample) ≠ 0 := by
        intro zero
        have ratio := FoldedEndpointRotationArcs.gap_ratio rot sample sample
        rw [zero,zero_div,div_self (gaps rot).ne'] at ratio
        norm_num at ratio
      exact rotation_curve vector rot distinct onOrbit vectorUnit
    · have unitFiber : ‖axis axial.succ‖ = 1 := by simp [axis]
      exact axial_curve vectorUnit unitFiber (successor_orthogonal axial) positive onOrbit
  have tested (index) : ⟪frame index, place normal⟫_ℝ = 0 := by
    rcases index with mer | (rot | axial)
    · exact (place.inner_map_map ..).trans (orthNormal mer)
    · exact rotation_meridian vector rot normal
    · exact axial_meridian _ _ (successor_orthogonal axial) normal
  have total : ∑ index, ⟪bend index, place normal⟫_ℝ = 0 := by
    simp only [bend,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,LinearIsometry.inner_map_map]
    change (∑ i, ⟪acc i,normal⟫_ℝ) + ((∑ i : Fin 3, ⟪rotationBend _ sample i,meridianPoint vector normal⟫_ℝ) +
      ∑ _ : Fin size, ⟪axialVector (-(sample 2)⁻¹ • vector),meridianPoint vector normal⟫_ℝ) = 0
    simp only [rotation_pair,axial_pair _ vectorUnit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [merTrace,← add_assoc]
    change shapeTrace physical site + (∑ i : Fin 3, -(gap normal.ofLp i / gap sample.ofLp i)) +
      (size : ℝ) * (-normal 2 / sample 2) = 0
    exact zeroTrace
  let order : Fin (size+1+4) ≃ (Fin 2 ⊕ (Fin 3 ⊕ Fin size)) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨place normal, frame ∘ order, bend ∘ order, (place.norm_map _).trans normalUnit, (place.inner_map_map ..).trans perp,
    (placed_orthonormal orth).comp order order.injective, fun index => curves (order index), fun index => tested (order index), ?_⟩
  exact (Equiv.sum_comp order (fun index => inner ℝ (bend index) (place normal))).trans total

end Cartan.SphericalMinimalCurveFrame
