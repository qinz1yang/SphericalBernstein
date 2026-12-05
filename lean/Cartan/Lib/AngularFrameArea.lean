import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Cartan.Round Matrix
open scoped InnerProductSpace Matrix BigOperators

namespace Cartan.Angular

variable {dim amb : ℕ}

def synth (frame : Fin dim → Space amb) (coords : Fin dim → ℝ) : Space amb :=
  ∑ i, coords i • frame i

def pairings (frame : Fin dim → Space amb) (vec : Space amb) := fun i => ⟪frame i, vec⟫_ℝ

def reframe (frame : Fin dim → Space amb) (change : Square dim) := fun i => synth frame (change.col i)

def coordsOf (frame : Fin dim → Space amb) (vec : Space amb) := (gram ℝ frame)⁻¹ *ᵥ pairings frame vec

def frameArea (frame : Fin dim → Space amb) (vec : Space amb) :=
  Real.sqrt (gram ℝ frame).det * Real.sqrt (1 + ‖vec - synth frame (coordsOf frame vec)‖^2)

theorem synth_add (frame : Fin dim → Space amb) (u v : Fin dim → ℝ) :
    synth frame (u+v) = synth frame u + synth frame v := by simp [synth, add_smul, Finset.sum_add_distrib]

theorem synth_smul (frame : Fin dim → Space amb) (a : ℝ) (v : Fin dim → ℝ) :
    synth frame (a • v) = a • synth frame v := by simp [synth, Finset.smul_sum, mul_smul]

theorem synth_inner (frame : Fin dim → Space amb) (u : Fin dim → ℝ) (vec : Space amb) :
    ⟪synth frame u, vec⟫_ℝ = u ⬝ᵥ pairings frame vec := by simp [synth, pairings, dotProduct, sum_inner, real_inner_smul_left]

theorem pairings_synth (frame : Fin dim → Space amb) (u : Fin dim → ℝ) :
    pairings frame (synth frame u) = gram ℝ frame *ᵥ u := by
  ext i; simp [pairings, synth, Matrix.mulVec, dotProduct, inner_sum, real_inner_smul_right, mul_comm]

theorem pairings_add (frame : Fin dim → Space amb) (u v : Space amb) :
    pairings frame (u+v) = pairings frame u + pairings frame v := funext fun _ => inner_add_right ..

theorem pairings_sub (frame : Fin dim → Space amb) (u v : Space amb) :
    pairings frame (u-v) = pairings frame u - pairings frame v := funext fun _ => inner_sub_right ..

theorem pairings_smul (frame : Fin dim → Space amb) (a : ℝ) (v : Space amb) :
    pairings frame (a • v) = a • pairings frame v := by ext; simp [pairings, real_inner_smul_right]

theorem synth_reframe (frame : Fin dim → Space amb) (change : Square dim) (v : Fin dim → ℝ) :
    synth (reframe frame change) v = synth frame (change *ᵥ v) := by
  simp only [synth, reframe, Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]; simp only [mul_comm]

theorem gram_reframe (frame : Fin dim → Space amb) (change : Square dim) :
    gram ℝ (reframe frame change) = changeᵀ * gram ℝ frame * change := by
  ext i j
  change ⟪synth frame (change.col i), synth frame (change.col j)⟫_ℝ = _
  rw [synth_inner, pairings_synth, dotProduct_mulVec]
  rfl

theorem frameArea_decompose {frame : Fin dim → Space amb} (hg : IsUnit (gram ℝ frame).det)
    {vec residual : Space amb} {coords : Fin dim → ℝ} (hv : vec = synth frame coords + residual)
    (hn : pairings frame residual = 0) : frameArea frame vec =
      Real.sqrt (gram ℝ frame).det * Real.sqrt (1 + ‖residual‖ ^ 2) := by
  simp [frameArea, coordsOf, hv, pairings_add, pairings_synth, hn, mulVec_mulVec, nonsing_inv_mul _ hg]

theorem frameArea_reframe {frame : Fin dim → Space amb} (hg : 0 < (gram ℝ frame).det)
    {change : Square dim} (hm : 0 < change.det) (vec : Space amb) (shift : Fin dim → ℝ) :
    frameArea (reframe frame change) (synth (reframe frame change) shift + vec) =
      change.det * frameArea frame vec := by
  let coords := coordsOf frame vec
  let residual := vec - synth frame coords
  have hperp : pairings frame residual = 0 := by
    simp [residual, coords, coordsOf, pairings_sub, pairings_synth, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.ne')]
  have hdet : (gram ℝ (reframe frame change)).det = change.det ^ 2 * (gram ℝ frame).det := by
    rw [gram_reframe, det_mul, det_mul, det_transpose]; ring
  rw [frameArea_decompose (isUnit_iff_ne_zero.mpr (by rw [hdet]; positivity))
    (coords := shift + change⁻¹ *ᵥ coords) (residual := residual)]
  · rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    change _ = change.det * (Real.sqrt (gram ℝ frame).det * Real.sqrt (1+‖residual‖^2)); ring
  · rw [synth_add, synth_reframe _ _ (change⁻¹ *ᵥ coords), mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm.ne'), one_mulVec]
    dsimp [residual]; abel
  · ext i; change ⟪synth frame (change.col i), residual⟫_ℝ = 0
    rw [synth_inner, hperp, dotProduct_zero]

theorem det_add_vecMulVec {size : Type*} [Fintype size] [DecidableEq size] {mat : Matrix size size ℝ}
    (hg : IsUnit mat.det) (u v : size → ℝ) :
    (mat + vecMulVec u v).det = mat.det * (1 + v ⬝ᵥ (mat⁻¹ *ᵥ u)) := by
  rw [vecMulVec_eq (ι := Unit), det_add_replicateCol_mul_replicateRow hg, det_unique (n := Unit), Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]

def tilted (frame : Fin dim → Space amb) (normal : Space amb) (slope : Fin dim → ℝ) :=
  fun i => frame i + slope i • normal

theorem synth_tilted (frame : Fin dim → Space amb) (normal : Space amb) (slope coords : Fin dim → ℝ) :
    synth (tilted frame normal slope) coords = synth frame coords + (coords ⬝ᵥ slope) • normal := by
  simp [synth, tilted, smul_add, smul_smul, Finset.sum_add_distrib, dotProduct, Finset.sum_smul]

theorem frameArea_tilted {frame : Fin dim → Space amb} {normal : Space amb}
    (hg : 0 < (gram ℝ frame).det) (hn : ‖normal‖ = 1) (ho : pairings frame normal = 0)
    (slope : Fin dim → ℝ) (speed : ℝ) :
    frameArea (tilted frame normal slope) (speed • normal) = Real.sqrt (gram ℝ frame).det *
      Real.sqrt (1 + slope ⬝ᵥ ((gram ℝ frame)⁻¹ *ᵥ slope) + speed^2) := by
  let coords := (gram ℝ frame)⁻¹ *ᵥ slope
  let grad := synth frame coords
  let energy := slope ⬝ᵥ coords
  have hi (i) : ⟪frame i, normal⟫_ℝ = 0 := congrFun ho i
  have hni (i) : ⟪normal, frame i⟫_ℝ = 0 := (real_inner_comm _ _).trans (hi i)
  have hunit : ⟪normal, normal⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq, hn]
  have hgram : gram ℝ (tilted frame normal slope) = gram ℝ frame + vecMulVec slope slope := by
    ext i j
    simp [tilted, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hi, hni, hn, vecMulVec, mul_comm]
  have hpgrad : pairings frame grad = slope := by
    simp [grad, coords, pairings_synth, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.ne')]
  have hnorm : ⟪grad, grad⟫_ℝ = energy := by
    change ⟪synth frame coords, grad⟫_ℝ = _; rw [synth_inner, hpgrad, dotProduct_comm]
  have hen : 0 ≤ energy := hnorm ▸ real_inner_self_nonneg
  have hng : ⟪grad, normal⟫_ℝ = 0 := by simp [grad, synth_inner, ho]
  have hgn : ⟪normal,grad⟫_ℝ = 0 := (real_inner_comm _ _).trans hng
  have hdet : (gram ℝ (tilted frame normal slope)).det = (gram ℝ frame).det * (1 + energy) := by
    rw [hgram, det_add_vecMulVec (isUnit_iff_ne_zero.mpr hg.ne')]
  let scale := speed / (1+energy)
  have hc : scale*(1+energy) = speed := div_mul_cancel₀ speed (by positivity)
  rw [frameArea_decompose (isUnit_iff_ne_zero.mpr (by rw [hdet]; positivity))
    (coords := scale • coords) (residual := scale • (normal-grad))]
  · have hn2 : ‖normal-grad‖^2 = 1 + energy := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hgn, hunit, hng, hnorm]; ring
    rw [hdet, Real.sqrt_mul hg.le, mul_assoc, ← Real.sqrt_mul (by positivity), norm_smul, mul_pow, hn2,
      Real.norm_eq_abs, sq_abs]
    congr 2; change (1+energy)*(1+scale^2*(1+energy)) = 1+energy+speed^2
    rw [← hc]; ring
  · rw [synth_tilted, synth_smul, smul_dotProduct, dotProduct_comm coords slope]
    change speed • normal = scale • grad + (scale * energy) • normal + scale • (normal-grad)
    rw [← hc, smul_sub, mul_add, mul_one, add_smul]; abel
  · ext i; change ⟪frame i + slope i • normal, scale • (normal-grad)⟫_ℝ = 0
    simp [real_inner_smul_right, inner_add_left, real_inner_smul_left, inner_sub_right, hi,
      show ⟪frame i,grad⟫_ℝ = slope i from congrFun hpgrad i, hgn, hn]

end Cartan.Angular
