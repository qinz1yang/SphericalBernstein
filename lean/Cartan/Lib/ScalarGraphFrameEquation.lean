import Cartan.Lib.EuclideanScalarGraphCoordinates
import Cartan.Lib.SphericalConeCurveFrames
import Cartan.Lib.ConformalMinimalGraphRegularity

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.ScalarGraphFrameEquation

open Round EuclideanScalarGraphCoordinates SphericalConeCurveFrames EuclideanGraphSlopeEnergy

variable {dim : ℕ}

private theorem extend_orthonormal {vec : Vec (dim+1)} {frame : Fin dim → Vec (dim+1)}
    (normOne : ‖vec‖ = 1) (orth : Orthonormal ℝ frame) (perp : ∀ slot, inner ℝ (frame slot) vec = 0) :
    Orthonormal ℝ (Fin.cons (α := fun _ : Fin (dim+1) => Vec (dim+1)) vec frame) := by
  apply orthonormal_iff_ite.mpr; intro row col
  refine Fin.cases ?_ (fun first => ?_) row <;> refine Fin.cases ?_ (fun last => ?_) col
  · simp [normOne]
  · simp [Ne.symm (Fin.succ_ne_zero last)]; rw [real_inner_comm]; exact perp last
  · simp [perp]
  · simpa using orthonormal_iff_ite.mp orth first last

private theorem frame_basis {ambient : ℕ} {frame : Fin ambient → Vec ambient} (orth : Orthonormal ℝ frame) :
    ∃ basis : OrthonormalBasis (Fin ambient) ℝ (Vec ambient), ⇑basis = frame := by
  have spans := orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Vec])
  exact ⟨OrthonormalBasis.mk orth spans.ge, OrthonormalBasis.coe_mk ..⟩

private theorem normal_pairing {normal other : Vec (dim+1)} {frame bends : Fin dim → Vec (dim+1)}
    (normOne : ‖normal‖ = 1) (orth : Orthonormal ℝ frame) (perp : ∀ slot, inner ℝ (frame slot) normal = 0)
    (orthOther : ∀ slot, inner ℝ (frame slot) other = 0) (zero : (∑ slot, inner ℝ (bends slot) normal) = 0) :
    (∑ slot, inner ℝ (bends slot) other) = 0 := by
  obtain ⟨basis, same⟩ := frame_basis (extend_orthonormal normOne orth perp)
  have formula := basis.sum_repr other
  simp only [OrthonormalBasis.repr_apply_apply, same, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, orthOther, zero_smul,
    Finset.sum_const_zero, add_zero] at formula
  conv_lhs => rhs; intro slot; rw [← formula, real_inner_smul_right]
  rw [← Finset.mul_sum, zero, mul_zero]

private theorem trace_frame {ambient : ℕ} {frame : Fin ambient → Vec ambient} (orth : Orthonormal ℝ frame)
    (form : Vec ambient →L[ℝ] Vec ambient →L[ℝ] ℝ) :
    (∑ index, form (frame index) (frame index)) = ∑ index, form (axis index) (axis index) := by
  obtain ⟨basis, same⟩ := frame_basis orth
  let linear := ((toDual ℝ (Vec ambient)).symm.toLinearEquiv.toLinearMap).comp form.toLinearMap
  have traceAt (pos : Vec ambient) : inner ℝ pos (linear pos) = form pos pos := by
    rw [real_inner_comm]; exact (toDual ℝ (Vec ambient)).apply_symm_apply (form pos) ▸ rfl
  have first := LinearMap.trace_eq_sum_inner linear basis
  have second := LinearMap.trace_eq_sum_inner linear (EuclideanSpace.basisFun (Fin ambient) ℝ)
  simpa only [traceAt, same, EuclideanSpace.basisFun_apply, axis] using first.symm.trans second

theorem flux_divergence {graph : Vec dim → ℝ} {base : Vec dim} (reg : ContDiffAt ℝ 2 graph base) :
    DivergenceJets.fieldDivergence (flux ∘ gradient graph) base = (factor (gradient graph base))⁻¹ *
      ((∑ slot, fderiv ℝ (fderiv ℝ graph) base (axis slot) (axis slot)) -
        (factor (gradient graph base))⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ graph) base (gradient graph base) (gradient graph base)) := by
  let slope := gradient graph base
  let hessian := fderiv ℝ (fderiv ℝ graph) base
  let size := (factor slope)⁻¹
  have dReg := (reg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have gradDer := ((toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp base dReg.hasFDerivAt)
  have deriv : HasFDerivAt (gradient graph) _ base := gradDer
  have paired (vec dir : Vec dim) : inner ℝ (fderiv ℝ (gradient graph) base vec) dir = hessian vec dir := by
    rw [deriv.fderiv]; exact (show (toDual ℝ (Vec dim)) ((toDual ℝ (Vec dim)).symm (hessian vec)) dir = hessian vec dir by simp)
  have coord (vec : Vec dim) (slot : Fin dim) : inner ℝ vec (axis slot) = vec slot := by simp [axis, EuclideanSpace.inner_single_right]
  have term (slot : Fin dim) : (fderiv ℝ (flux ∘ gradient graph) base (axis slot)) slot =
      size * hessian (axis slot) (axis slot) - size ^ 3 * hessian (axis slot) slope * slope slot := by
    rw [fderiv_comp _ (flux_smooth.differentiable (by simp) _) deriv.differentiableAt, ContinuousLinearMap.comp_apply, flux_deriv]
    change size * (fderiv ℝ (gradient graph) base (axis slot)) slot - (size ^ 3 * inner ℝ slope (fderiv ℝ (gradient graph) base (axis slot))) * slope slot = _
    rw [← coord (fderiv ℝ (gradient graph) base (axis slot)) slot, paired,
      real_inner_comm (fderiv ℝ (gradient graph) base (axis slot)) slope, paired]
  have expand : hessian slope slope = ∑ slot, slope slot * hessian (axis slot) slope := by
    conv_lhs => arg 1; rw [← sum_coord_axis slope]
    simp [map_sum, ContinuousLinearMap.sum_apply]
  change (∑ slot, (fderiv ℝ (flux ∘ gradient graph) base (axis slot)) slot) = size * (_ - size ^ 2 * hessian slope slope)
  simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum, expand]
  simp only [mul_assoc, ← Finset.mul_sum, mul_comm (hessian _ slope) (slope _)]
  ring

theorem point_equation {surface : Set (Vec (dim+1))} {point : Vec (dim+1)} (frame : FlatFrame dim surface point)
    (index : Fin (dim+1)) {graph : Vec dim → ℝ} (reg : ContDiffAt ℝ 2 graph (drop index point))
    (lies : ∀ᶠ value in 𝓝[surface] point, value index = graph (drop index value)) :
    DivergenceJets.fieldDivergence (flux ∘ gradient graph) (drop index point) = 0 := by
  let base := drop index point
  let slope := gradient graph base
  let size := factor slope
  let hessian := fderiv ℝ (fderiv ℝ graph) base
  let raw := insert index (-slope) 1
  have pairing (vec : Vec (dim+1)) : inner ℝ vec raw = vec index - fderiv ℝ graph base (drop index vec) := by
    rw [inner_drop index]; simp [raw, slope, real_inner_comm (gradient graph base), inner_gradient_left, sub_eq_add_neg]
  have rawSize : ‖raw‖ = size := by
    have sq := inner_drop index raw raw
    simp only [raw, insert_at, drop_insert, one_mul, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at sq
    exact (sq_eq_sq₀ (norm_nonneg _) (factor_pos slope).le).mp (sq.trans (factor_sq slope).symm)
  obtain ⟨normal, speed, bend, unit, orth, jets, tangent, total⟩ := frame
  have along (slot) : inner ℝ (speed slot) raw = 0 ∧ inner ℝ (bend slot) raw = hessian (drop index (speed slot)) (drop index (speed slot)) := by
    obtain ⟨curve, path, member⟩ := jets slot
    have tend : Tendsto curve (𝓝 0) (𝓝[surface] point) := tendsto_nhdsWithin_iff.mpr ⟨path.at_zero ▸ path.velocity.continuousAt, member⟩
    have projected := path.map (EuclideanSpace.proj index (𝕜 := ℝ))
    have computed := FiniteSurfaceCurveTrace.comp_curve (path.map (drop index)) reg
    have same : CurveJet (fun step => curve step index) _ _ _ := computed.congr (tend.eventually lies)
    have speedEq := same.velocity.unique projected.velocity
    have accelEq := same.acceleration.unique projected.acceleration
    rw [pairing, pairing]; exact ⟨sub_eq_zero.mpr speedEq.symm, sub_eq_iff_eq_add.mpr accelEq.symm⟩
  have cancel := normal_pairing unit orth tangent (fun slot => (along slot).1) total
  let vertical := size⁻¹ • raw
  have sizePos := factor_pos slope
  have verticalUnit : ‖vertical‖ = 1 := by rw [show vertical = _ from rfl, norm_smul, rawSize, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr sizePos), inv_mul_cancel₀ sizePos.ne']
  have full := extend_orthonormal verticalUnit orth (fun slot => by change inner ℝ (speed slot) (size⁻¹ • raw) = 0; rw [real_inner_smul_right, (along slot).1, mul_zero])
  let form := ((ContinuousLinearMap.compL ℝ (Vec (dim+1)) (Vec dim) ℝ).flip (drop index)).comp (hessian.comp (drop index))
  have trace := trace_frame full form
  let directions := Fin.cons (α := fun _ : Fin (dim+1) => Vec (dim+1)) vertical speed
  change (∑ slot, hessian (drop index (directions slot)) (drop index (directions slot))) =
    ∑ slot, hessian (drop index (axis slot)) (drop index (axis slot)) at trace
  dsimp only [directions] at trace
  rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove (fun slot => hessian (drop index (axis slot)) (drop index (axis slot))) index] at trace
  simp only [Fin.cons_zero, Fin.cons_succ, drop_vertical, map_zero, _root_.zero_apply, zero_add, drop_horizontal, ← (along _).2,
    cancel, add_zero] at trace
  change hessian (drop index (size⁻¹ • insert index (-slope) 1)) (drop index (size⁻¹ • insert index (-slope) 1)) = _ at trace
  simp only [map_smul, drop_insert, map_neg, _root_.smul_apply, _root_.neg_apply, neg_neg, smul_eq_mul] at trace
  rw [flux_divergence reg]
  change size⁻¹ * ((∑ slot, hessian (axis slot) (axis slot)) - size⁻¹ ^ 2 * hessian slope slope) = 0
  rw [← trace]; ring

end Cartan.ScalarGraphFrameEquation
