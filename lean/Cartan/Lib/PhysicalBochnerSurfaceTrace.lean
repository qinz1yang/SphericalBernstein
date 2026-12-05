import Cartan.Lib.PhysicalBochnerTubeDifferential
import Cartan.Lib.SlabGaugeTangentGeometry
import Cartan.Proof.physical_slab_graph_closed_charts

noncomputable section

open Set Filter InnerProductSpace Manifold
open scoped InnerProductSpace ContDiff Manifold

namespace Cartan.PhysicalBochnerSurfaceTrace

open EuclidVar.Analysis.GeometricMeasure.Submanifold PhysicalBochnerTubeDifferential
open Round PhysicalDistanceBochnerForms PhysicalChordGauge

abbrev centerSet (dim : ℕ) (center : PhysicalCenter) := inSpace (PhysicalSignedTube.surface dim center)

theorem center_charts {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (row : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal) :
    IsEuclideanSubmanifold (E := Vec (dim + 4)) 2 (centerSet dim center) := by
  have charts := Proof.physical_slab_graph_closed_charts dim center normal (fun _ => 0) row tube
    contDiff_const (fun _ _ => by norm_num)
  have graphEq : graphSet dim center normal (fun _ => 0) = centerSet dim center := by
    unfold graphSet graph
    simp [normalPoint, inSpace, Set.preimage_image_eq _ Subtype.val_injective]
  have size : 2 * halfDim dim = dim + 4 := by rcases row with rfl | rfl <;> decide
  have result := charts.2
  rwa [graphEq, size] at result

theorem center_unit {dim : ℕ} {center : PhysicalCenter} {base : Vec (dim + 6)}
    (member : base ∈ centerSet dim center) : ‖base‖ = 1 := by
  obtain ⟨point, _, rfl⟩ := member
  exact mem_sphere_zero_iff_norm.mp point.property

theorem radial_perp {amb : ℕ} {surface : Set (Vec amb)} {point velocity : Vec amb}
    (unit : ∀ base ∈ surface, ‖base‖ = 1) (tangent : velocity ∈ tangentSpaceT surface point) :
    ⟪point, velocity⟫_ℝ = 0 := by
  have eqn := tangent_derivatives_agree (hasStrictFDerivAt_norm_sq point).hasFDerivAt
    (hasFDerivAt_const (1 : ℝ) point) (surface := surface) (by intro base hb; simp [unit base hb]) tangent
  simpa using eqn

theorem sphere_charts (dim : ℕ) :
    IsEuclideanSubmanifold (E := Vec dim) 2 (Metric.sphere (0 : Vec (dim + 1)) 1) := by
  let : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨finrank_euclideanSpace_fin⟩
  simpa only [Subtype.range_coe] using CompactSphereImmersionCharts.range_submanifold
    (plot := (Subtype.val : Sphere dim → Vec (dim + 1))) contMDiff_coe_sphere Subtype.val_injective
    (fun point => mfderiv_coe_sphere_injective point)

theorem sphere_tangent {dim : ℕ} {point : Vec (dim + 1)} (unit : ‖point‖ = 1) :
    tangentSpaceT (Metric.sphere 0 1) point = (ℝ ∙ point)ᗮ := by
  let : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨finrank_euclideanSpace_fin⟩
  have member := mem_sphere_zero_iff_norm.mpr unit
  apply Submodule.eq_of_le_of_finrank_le
  · intro vec hv
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (radial_perp (fun _ hm => mem_sphere_zero_iff_norm.mp hm) hv)
  · rw [SlabGaugeTangentGeometry.tangent_finrank (sphere_charts dim) member,
      Submodule.finrank_orthogonal_span_singleton (n := dim) (𝕜 := ℝ) (norm_ne_zero_iff.mp (unit ▸ one_ne_zero))]

theorem sphere_mean_pair {dim : ℕ} {point field : Vec (dim + 1)} (unit : ‖point‖ = 1)
    (perp : ⟪point, field⟫_ℝ = 0) : ⟪field, meanCurvatureT (Metric.sphere 0 1) point⟫_ℝ = 0 := by
  have member := mem_sphere_zero_iff_norm.mpr unit
  have tan : field ∈ tangentSpaceT (Metric.sphere 0 1) point := by
    rw [sphere_tangent unit]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr perp
  rw [meanCurvatureT, inner_sum]
  apply Finset.sum_eq_zero
  intro index _
  have hf : tangentFrameT (Metric.sphere 0 1) point index ∈ tangentSpaceT (Metric.sphere 0 1) point :=
    Subtype.coe_prop _
  exact (real_inner_comm ..).trans (((second_fundamental_form_coreT _ _ _ (sphere_charts dim)).1
    point member _ hf _ hf).2 _ tan)

theorem subspace_basis {amb : ℕ} {index : Type*} [Fintype index] {subspace : Submodule ℝ (Vec amb)}
    {frame : index → Vec amb} (orth : Orthonormal ℝ frame) (tangent : ∀ slot, frame slot ∈ subspace)
    (size : Fintype.card index = Module.finrank ℝ subspace) :
    ∃ basis : OrthonormalBasis index ℝ subspace, ∀ slot, (basis slot : Vec amb) = frame slot := by
  classical
  let vectors : index → subspace := fun slot => ⟨_, tangent slot⟩
  have family : Orthonormal ℝ vectors := orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp orth)
  let basis := OrthonormalBasis.mk family (ge_of_eq (family.linearIndependent.span_eq_top_of_card_eq_finrank' size))
  exact ⟨basis, fun slot => by simp [basis, vectors]⟩

theorem frame_trace {amb : ℕ} {index : Type*} [Fintype index] {surface : Set (Vec amb)} {point : Vec amb}
    {frame : index → Vec amb} (orth : Orthonormal ℝ frame) (tangent : ∀ slot, frame slot ∈ tangentSpaceT surface point)
    (size : Fintype.card index = Module.finrank ℝ (tangentSpaceT surface point)) (rate : Vec amb →L[ℝ] Vec amb) :
    (∑ slot, ⟪tangentFrameT surface point slot, rate (tangentFrameT surface point slot)⟫_ℝ) =
      ∑ slot, ⟪frame slot, rate (frame slot)⟫_ℝ := by
  let space := tangentSpaceT surface point
  let op := (space.orthogonalProjectionOnto.toLinearMap.comp rate.toLinearMap).comp space.subtype
  obtain ⟨basis, eqn⟩ := subspace_basis orth tangent size
  have same := (LinearMap.trace_eq_sum_inner op (stdOrthonormalBasis ℝ space)).symm.trans
    (LinearMap.trace_eq_sum_inner op basis)
  simpa [op, tangentFrameT, space, eqn] using same

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {distance : Vec (dim + 6) → ℝ}

theorem center_normal_perp (coord : TubeCoordinate dim center normal distance) {base velocity : Vec (dim + 6)}
    (member : base ∈ centerSet dim center) (tangent : velocity ∈ tangentSpaceT (centerSet dim center) base) :
    ⟪normal base, velocity⟫_ℝ = 0 := by
  rw [← (center_read coord member).2, inner_gradient_left]
  exact tangent_derivatives_agree ((coord.1.differentiable (by decide) base).hasFDerivAt)
    (hasFDerivAt_const (0 : ℝ) base) (fun _ hm => (center_read coord hm).1) tangent

theorem center_trace_formula (row : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)} (member : base ∈ centerSet dim center) :
    centerTrace dim center normal base =
      -∑ slot, let vector := tangentFrameT (centerSet dim center) base slot
               ⟪vector, fderiv ℝ (gradient distance) base vector⟫_ℝ := by
  have shape := (second_fundamental_form_coreT _ _ _ (center_charts row tube)).2.2 (gradient distance) base member
    ((gradient_regular coord.1).differentiable (by decide) base) (fun point hp vel hv => by
      rw [(center_read coord hp).2]; exact center_normal_perp coord hp hv)
  unfold centerTrace meanCurvatureT
  rw [sum_inner, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro slot _
  let vector := tangentFrameT (centerSet dim center) base slot
  have hv : vector ∈ tangentSpaceT (centerSet dim center) base := Subtype.coe_prop _
  have entry := shape vector hv vector hv
  rw [(center_read coord member).2] at entry
  change ⟪secondFundamentalFormT (centerSet dim center) base vector vector, normal base⟫_ℝ = _
  rw [real_inner_comm]
  linarith only [entry]

end Cartan.PhysicalBochnerSurfaceTrace
