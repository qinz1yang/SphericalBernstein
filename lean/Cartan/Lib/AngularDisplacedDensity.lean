import Cartan.Lib.AngularFrameDifferential
import Cartan.Lib.AngularGraphAreaFactor
import Cartan.Lib.AngularParallelDeterminant

noncomputable section

open Set Filter Topology Matrix Cartan.Round
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Angular

variable {dim : ℕ} {pos nor : Family dim} {height : Parameter dim → ℝ} {p : Parameter dim}

private theorem dAlong_displaced (hx : DifferentiableAt ℝ pos p) (hn : DifferentiableAt ℝ nor p)
    (hh : DifferentiableAt ℝ height p) (t : ℝ) (v : Parameter dim) :
    dAlong (fun x => displaced pos nor height (t,x)) v p = Real.cos (t * height p) • dAlong pos v p +
    Real.sin (t * height p) • dAlong nor v p + (t * dAlong height v p) • normalDirection (pos p) (nor p) (t*height p) := by
  have ha := hh.const_mul t
  unfold dAlong displaced normalPoint normalDirection
  change (fderiv ℝ (((fun x => Real.cos (t * height x)) • pos) + ((fun x => Real.sin (t * height x)) • nor)) p) v = _
  rw [fderiv_add (ha.cos.smul hx) (ha.sin.smul hn), fderiv_smul ha.cos hx, fderiv_smul ha.sin hn,
    fderiv_cos ha, fderiv_sin ha, fderiv_const_mul hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]; module

private theorem reframe_parallel (frame : Fin dim → Space (dim+2)) (shape : Square dim) (angle : ℝ) (i : Fin dim) :
    reframe frame (parallelMatrix shape angle) i = Real.cos angle • frame i - Real.sin angle • reframe frame shape i := by
  classical
  have heq : (parallelMatrix shape angle).col i = Real.cos angle • (1 : Square dim).col i - Real.sin angle • shape.col i := rfl
  have hs : synth frame ((1 : Square dim).col i) = frame i := by
    simp [synth, Matrix.col, Matrix.one_apply, ite_smul]
  change synth frame ((parallelMatrix shape angle).col i) = _
  rw [heq, sub_eq_add_neg, ← neg_smul, synth_add, synth_smul, synth_smul, hs]; simp [reframe, sub_eq_add_neg]

theorem displaced_productArea (ids : MovingFrameIdentities pos nor p) (hx : DifferentiableAt ℝ pos p)
    (hn : DifferentiableAt ℝ nor p) (hh : DifferentiableAt ℝ height p) (t : ℝ) :
    let angle := t * height p
    let mat := parallelMatrix (sliceShape pos nor p) angle
    let tangent := sliceFrame pos p
    let inverse := (gram ℝ tangent)⁻¹
    let du := first (slice height p.1) p.2
    let db := first (slice (normalRate pos nor) p.1) p.2
    let cov := du ᵥ* mat⁻¹
    let transported := velocity height p - du ⬝ᵥ sliceShift pos p
    0 < mat.det → productArea (fun x => displaced pos nor height (t,x)) p =
      Real.sqrt (gram ℝ tangent).det * mat.det * Real.sqrt (1 + t^2 * (cov ⬝ᵥ (inverse *ᵥ cov)) +
        (normalRate pos nor p + t * transported + t * Real.sin angle * (cov ⬝ᵥ (inverse *ᵥ db)))^2) := by
  intro angle mat tangent inverse du db cov transported hm
  let shifted := sliceShift pos p
  let speed := normalRate pos nor p
  let moved := fun x => displaced pos nor height (t,x)
  let unit := normalDirection (pos p) (nor p) angle
  let offset := mat *ᵥ shifted - Real.sin angle • (inverse *ᵥ db)
  have hd : DifferentiableAt ℝ moved p := ((hh.const_mul t).cos.smul hx).add ((hh.const_mul t).sin.smul hn)
  have dirUnit : ‖unit‖ = 1 := by
    have hun : ⟪unit,unit⟫_ℝ = 1 := by
      simp only [unit, normalDirection, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, ids.unit_pos, ids.unit_normal, mul_one, sq_abs, neg_sq,
        ids.orthogonal, show ⟪nor p,pos p⟫_ℝ = 0 from (real_inner_comm _ _).trans ids.orthogonal]
      nlinarith [Real.sin_sq_add_cos_sq angle]
    rw [real_inner_self_eq_norm_sq] at hun; nlinarith [norm_nonneg unit]
  have dirOrth : pairings tangent unit = 0 := by
    simp only [unit, normalDirection, pairings_add, pairings_smul, tangent, ids.radial_pair, ids.normal_pair, smul_zero, add_zero]
  have spatial : sliceFrame moved p = fun i => reframe tangent mat i + (t • du) i • unit := by
    funext i; change first (slice moved p.1) p.2 i = _
    rw [first_eq_dAlong hd]
    change dAlong (fun x => displaced pos nor height (t,x)) (spaceAxis i) p = _
    rw [dAlong_displaced hx hn hh, ← first_eq_dAlong hx, ← first_eq_dAlong hn, ← first_eq_dAlong hh,
      ids.normal_first, reframe_parallel]
    change Real.cos angle • tangent i + Real.sin angle • (-reframe tangent (sliceShape pos nor p) i) + _ = _
    simp [sub_eq_add_neg, unit, du, angle]
  have temporal : velocity moved p = synth tangent offset + (speed + t * velocity height p) • unit := by
    rw [velocity_eq_dAlong hd]
    change dAlong (fun x => displaced pos nor height (t,x)) (timeAxis dim) p = _
    rw [dAlong_displaced hx hn hh, ← velocity_eq_dAlong hx, ← velocity_eq_dAlong hn, ← velocity_eq_dAlong hh,
      ids.position_rate, ids.normal_rate]
    change Real.cos angle • (synth tangent shifted + speed • nor p) +
      Real.sin angle • (-speed • pos p - synth tangent ((sliceShape pos nor p) *ᵥ shifted + inverse *ᵥ db)) +
      (t * velocity height p) • unit = synth tangent offset + (speed + t * velocity height p) • unit
    have hs : synth tangent offset = Real.cos angle • synth tangent shifted - Real.sin angle •
        synth tangent ((sliceShape pos nor p) *ᵥ shifted) - Real.sin angle • synth tangent (inverse *ᵥ db) := by
      simp only [offset, mat, parallelMatrix, add_mulVec, smul_mulVec, one_mulVec, sub_eq_add_neg, ← neg_smul,
        synth_add, synth_smul]
    rw [hs, synth_add]; dsimp only [unit, normalDirection]; module
  change frameArea (sliceFrame moved p) (velocity moved p) = _
  rw [spatial, temporal, frameArea_graph_coordinates _ _ _ _ _ _ ids.gram_pos hm dirUnit dirOrth]
  congr 2
  rw [smul_vecMul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
  change 1 + t * (t * (cov ⬝ᵥ (inverse *ᵥ cov))) + (speed + t * velocity height p - t * (cov ⬝ᵥ offset))^2 = _
  have hcov : cov ᵥ* mat = du := by simp [cov, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.ne')]
  have hc : cov ⬝ᵥ offset = du ⬝ᵥ shifted - Real.sin angle * (cov ⬝ᵥ (inverse *ᵥ db)) := by
    rw [show offset = mat *ᵥ shifted - Real.sin angle • (inverse *ᵥ db) by rfl, dotProduct_sub, dotProduct_smul,
      dotProduct_mulVec, hcov]; rfl
  rw [hc]; dsimp only [speed,transported,shifted]; ring

theorem base_productArea (ids : MovingFrameIdentities pos nor p) :
    productArea pos p = Real.sqrt (gram ℝ (sliceFrame pos p)).det * Real.sqrt (1 + normalRate pos nor p^2) := by
  change frameArea (sliceFrame pos p) (velocity pos p) = _
  rw [frameArea_decompose (isUnit_iff_ne_zero.mpr ids.gram_pos.ne') ids.position_rate
    (by rw [pairings_smul, ids.normal_pair, smul_zero]), norm_smul, ids.unit_normal, mul_one, Real.norm_eq_abs, sq_abs]

end Cartan.Angular
