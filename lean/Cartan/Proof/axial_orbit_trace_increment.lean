import Cartan.Spec.axial_orbit_trace_increment
import Cartan.Lib.AxialOrbitMeridianSlice
import Cartan.Lib.AxialOrbitCircleCurvature
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Round Axial AxialTraceCharts Cylinder AxialOrbitMeridianSlice AxialOrbitCircleCurvature

theorem axial_orbit_trace_increment : Cartan.Spec.axial_orbit_trace_increment := by
  classical
  intro fiberDim dimGe surface point source sourceAt heightPos direction fiber fiberAt
  let scale := parameter (fiberDim + 1)
  let product := productPatch scale source fiber
  let meridian := meridianPatch scale source direction
  let position := liftPoint scale point direction
  let target := inSpace (lift (fiberDim + 1) surface)
  change product.At target position → ∀ normal, _
  intro productAt normal
  let lifted := liftNormal scale normal direction
  change NormalAt meridian lifted → NormalAt product lifted ∧
    mean product.chart product.base lifted = mean meridian.chart meridian.base lifted - _
  intro normalAt
  have meridianBase : meridian.chart meridian.base = position :=
    congrArg (fun pos => liftPoint scale pos direction) sourceAt.1
  obtain ⟨smooth, injective, locally⟩ := slice_data fiberAt.1 productAt
  obtain ⟨coords, ortho⟩ := exists_orthonormal_chart_frame injective
  let velocity := fun index => fderiv ℝ meridian.chart meridian.base (coords index)
  let acceleration := fun index => fderiv ℝ (fderiv ℝ meridian.chart) meridian.base (coords index) (coords index)
  have meridianJet (index) : SurfaceCurveJet target position (velocity index) (acceleration index) := by
    rw [← meridianBase]
    exact straight_jet smooth locally (coords index)
  have unit : ‖direction‖ = 1 := mem_sphere_zero_iff_norm.mp (fiberAt.1 ▸ fiberAt.locally_mem.self_of_nhds)
  have member : point ∈ inSpace surface := sourceAt.1 ▸ sourceAt.locally_mem.self_of_nhds
  obtain ⟨orbit, orbitOrtho, orbitPerp⟩ : ∃ orbit : Fin fiberDim → Space (fiberDim + 1),
      Orthonormal ℝ orbit ∧ ∀ index, ⟪orbit index, direction⟫_ℝ = 0 :=
    fiber_orthonormal_frame (by omega) unit
  let orbitSpeed := fun index => join (orbit index) (0 : Space 6)
  let orbitAccel := join ((radius scale (axial point))⁻¹ • -direction) (0 : Space 6)
  have orbitJet (index) : SurfaceCurveJet target position (orbitSpeed index) orbitAccel :=
    circle_jet dimGe member heightPos unit (orbitOrtho.1 index) (orbitPerp index)
  let frame : Fin 5 ⊕ Fin fiberDim → Space ((fiberDim + 1) + 6) := Sum.elim velocity orbitSpeed
  let bends : Fin 5 ⊕ Fin fiberDim → Space ((fiberDim + 1) + 6) := Sum.elim acceleration (fun _ => orbitAccel)
  have cross (row col) : ⟪orbitSpeed row, velocity col⟫_ℝ = 0 :=
    angular_perp scale source (orbitPerp row) smooth (coords col)
  have orthonormal : Orthonormal ℝ frame := by
    apply orthonormal_iff_ite.mpr
    rintro (row | row) (col | col)
    · simpa only [frame, Sum.elim_inl, Sum.inl.injEq] using orthonormal_iff_ite.mp ortho row col
    · simpa [frame] using inner_eq_zero_symm.mpr (cross col row)
    · simpa [frame] using cross row col
    · simpa [frame, orbitSpeed, join_inner] using orthonormal_iff_ite.mp orbitOrtho row col
  have jets (index) : SurfaceCurveJet target position (frame index) (bends index) := by
    cases index with
    | inl index => exact meridianJet index
    | inr index => exact orbitJet index
  have perpendicular (index) : ⟪frame index, lifted⟫_ℝ = 0 := by
    cases index with
    | inl index => exact tangent_orthogonal_to_normal normalAt (coords index)
    | inr index => simp [frame, orbitSpeed, lifted, liftNormal, real_inner_smul_right, join_inner, orbitPerp]
  have card : Fintype.card (Fin 5 ⊕ Fin fiberDim) = fiberDim + 5 := by simp [Nat.add_comm]
  obtain ⟨annihilates, trace⟩ := productAt.trace_curve_frame jets card orthonormal lifted perpendicular
  refine ⟨⟨normalAt.1, productAt.1.trans meridianBase.symm ▸ normalAt.2.1, fun index => annihilates (axis index)⟩, ?_⟩
  rw [trace, Fintype.sum_sum_type]
  change (∑ index, ⟪acceleration index, lifted⟫_ℝ) + (∑ _ : Fin fiberDim, ⟪orbitAccel, lifted⟫_ℝ) = _
  have meridianTrace := mean_eq_sum_hessian_frame smooth lifted coords (Fintype.card_fin 5) ortho
  change mean meridian.chart meridian.base lifted = ∑ index, ⟪acceleration index, lifted⟫_ℝ at meridianTrace
  rw [← meridianTrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    summed_pairing dimGe heightPos normal unit, sub_eq_add_neg]

end Cartan.Proof
