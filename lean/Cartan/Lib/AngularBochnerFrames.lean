import Cartan.Lib.CylinderOrthogonalTrace
import Cartan.Lib.AngularRegularLevelCurves
import Cartan.Lib.AngularSlopeBochner

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

structure Regular (graph : LevelGraph size) (point : Point size) : Prop where
  mem : point ∈ graph.carrier
  pos : graph.positivePairing point

abbrev normal (graph : LevelGraph size) := unitNormal graph.defining

def radial (point : Point size) : Point size := (0, point.2)

abbrev extend (graph : LevelGraph size) (vec : Point size) (point : Point size) :=
  levelProjection graph.defining point vec

structure Tangent (graph : LevelGraph size) (point vec : Point size) : Prop where
  cyl : IsCylTangent point vec
  orth : pairing vec (normal graph point) = 0

theorem Regular.length_pos (reg : Regular graph point) : 0 < length (grad graph.defining point) :=
  pairing_pos_regular reg.pos

theorem Regular.normal_unit (reg : Regular graph point) : pairing (normal graph point) (normal graph point) = 1 :=
  normal_length_one reg.length_pos

theorem Regular.extension (reg : Regular graph point) (vec : Point size) : Tangent graph point (extend graph vec point) :=
  let hyp := regularLevel_projection_tangent reg.mem.2.1 reg.length_pos.ne' vec
  ⟨hyp.1, hyp.2⟩

theorem Tangent.fixed {vec : Point size} (hv : Tangent graph point vec) : extend graph vec point = vec := by
  simp only [extend, levelProjection, tangent_fixed hv.cyl, hv.orth, zero_smul, sub_zero]

theorem Tangent.pair_proj {vec : Point size} (hv : Tangent graph point vec) (other : Point size) :
    pairing (extend graph other point) vec = pairing other vec := by
  simp [extend, levelProjection, dot_comm (normal graph point) vec, hv.orth, pairing_tangent hv.cyl]

theorem dot_radial (base vec : Point size) : pairing (radial base) vec = inner ℝ base.2 vec.2 := by
  simp [radial, pairing]

theorem Tangent.pair_radial {vec : Point size} (hv : Tangent graph point vec) : pairing (radial point) vec = 0 :=
  (dot_radial _ _).trans hv.cyl

theorem tangent_decomp (base vec : Point size) : tangent base vec = vec - pairing (radial base) vec • radial base := by
  ext1 <;> simp [pairing, radial, tangent]

theorem extend_eq (reg : Regular graph point) (vec : Point size) : extend graph vec point =
    vec - pairing (radial point) vec • radial point - pairing vec (normal graph point) • normal graph point := by
  change tangent point vec - pairing (tangent point vec) (normal graph point) • normal graph point = _
  rw [pairing_tangent (normal_mem reg.mem.2.1 _), tangent_decomp]

theorem extend_normal (reg : Regular graph point) : extend graph (normal graph point) point = 0 := by
  simp [extend, levelProjection, tangent_fixed (normal_mem reg.mem.2.1 _), reg.normal_unit]

theorem extend_radial (reg : Regular graph point) : extend graph (radial point) point = 0 := by
  simp [extend, levelProjection, radial, tangent, reg.mem.2.1, pairing]

def projCL (graph : LevelGraph size) (point : Point size) : Point size →L[ℝ] Point size :=
  cylTangentMap point - ((dotLinear (normal graph point)).comp (cylTangentMap point)).smulRight (normal graph point)

theorem projCL_apply (graph : LevelGraph size) (point vec : Point size) :
    projCL graph point vec = extend graph vec point := by
  change tangent point vec - pairing _ (tangent point vec) • _ = _
  rw [dot_comm]; rfl

abbrev frame (graph : LevelGraph size) (point : Point size) (index : Option (Fin size)) :=
  extend graph (cylinderBasis index) point

theorem frame_sum_dot_sq (reg : Regular graph point) {vec : Point size} (hv : Tangent graph point vec) :
    ∑ index, pairing vec (frame graph point index) ^ 2 = length vec ^ 2 := by
  have h := congrArg (projCL graph point) (frame_expansion hv.cyl)
  simp only [map_sum, map_smul, projCL_apply, hv.fixed] at h
  have fix (index : Option (Fin size)) : extend graph (cylinderFrame point index) point = frame graph point index := by
    simp only [frame, extend, levelProjection, cylinderFrame, tangent_fixed (tangent_mem reg.mem.2.1 _)]
  simp_rw [fix] at h
  simp only [cylinderFrame, pairing_tangent hv.cyl] at h
  have hs := congrArg (dotLinear vec) h
  rw [length_sq]
  have coeff (index : Option (Fin size)) : pairing vec (frame graph point index) = pairing (cylinderBasis index) vec :=
    (dot_comm _ _).trans (hv.pair_proj _)
  simpa only [map_sum, map_smul, dotLinear_apply, smul_eq_mul, pow_two, coeff] using hs

theorem trace_split (reg : Regular graph point) (form : LinearMap.BilinForm ℝ (Point size)) :
    (∑ index, form (cylinderBasis index) (cylinderBasis index)) =
      (∑ index, form (frame graph point index) (frame graph point index)) +
      form (normal graph point) (normal graph point) + form (radial point) (radial point) := by
  have first := tangentTrace_eq (point := (0 : Point size)) (normal := radial point)
    (by simp [IsCylTangent]) (by simp [pairing, radial, reg.mem.2.1]) form
  have second := tangentTrace_eq (normal_mem reg.mem.2.1 graph.defining) reg.normal_unit form
  have atZero (index : Option (Fin size)) : cylinderFrame (0 : Point size) index = cylinderBasis index := by
    simp [cylinderFrame, tangent]
  have cutRad (vec : Point size) : cutNormal (radial point) vec = tangent point vec := by
    rw [tangent_decomp, dot_comm (radial point)]; rfl
  simp only [tangentTrace, atZero, cutRad] at first
  change (∑ index, form (cylinderFrame point index) (cylinderFrame point index)) = _ at first
  change (∑ index, form (frame graph point index) (frame graph point index)) = _ at second
  linarith

theorem Tangent.deriv_congr {vec : Point size} (hv : Tangent graph point vec) (reg : Regular graph point)
    {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target] {left right : Point size → target}
    (hl : DifferentiableAt ℝ left point) (hr : DifferentiableAt ℝ right point)
    (heq : ∀ᶠ pos in 𝓝 point, pos ∈ graph.carrier → left pos = right pos) :
    fderiv ℝ left point vec = fderiv ℝ right point vec := by
  obtain ⟨curve, base, _, vel, stays⟩ := regularCylinderLevelCurve reg.mem reg.length_pos.ne' hv.cyl hv.orth
  have lt := (base.symm ▸ hl.hasFDerivAt).comp_hasDerivAt 0 vel
  have rt := (base.symm ▸ hr.hasFDerivAt).comp_hasDerivAt 0 vel
  have tends : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ vel.continuousAt
  have eqc : (left ∘ curve) =ᶠ[𝓝 0] (right ∘ curve) := by
    filter_upwards [tends.eventually heq, stays] with time h mem using h mem
  simpa only [base] using (lt.congr_of_eventuallyEq eqc.symm).unique rt

end Cartan.AngularCylinder.Bochner
