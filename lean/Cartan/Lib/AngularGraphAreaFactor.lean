import Cartan.Lib.AngularFrameArea

noncomputable section

open Matrix Cartan.Round
open scoped InnerProductSpace Matrix

namespace Cartan.Angular

variable {dim amb : ℕ}

theorem frameArea_graph_coordinates (frame : Fin dim → Space amb) (normal : Space amb)
    (change : Square dim) (offset slopes : Fin dim → ℝ) (speed : ℝ)
    (hg : 0 < (gram ℝ frame).det) (hm : 0 < change.det) (hn : ‖normal‖ = 1)
    (ho : pairings frame normal = 0) :
    frameArea (fun i => reframe frame change i + slopes i • normal) (synth frame offset + speed • normal) =
    Real.sqrt (gram ℝ frame).det * change.det * Real.sqrt (1 +
      (slopes ᵥ* change⁻¹) ⬝ᵥ ((gram ℝ frame)⁻¹ *ᵥ (slopes ᵥ* change⁻¹)) +
      (speed - (slopes ᵥ* change⁻¹) ⬝ᵥ offset)^2) := by
  let cov := slopes ᵥ* change⁻¹
  let basis := tilted frame normal cov
  have hunit := isUnit_iff_ne_zero.mpr hm.ne'
  have hcov : cov ᵥ* change = slopes := by simp [cov, vecMul_vecMul, nonsing_inv_mul _ hunit]
  have hf : (fun i => reframe frame change i + slopes i • normal) = reframe basis change := by
    funext i
    change _ = synth (tilted frame normal cov) (change.col i)
    rw [synth_tilted, dotProduct_comm]
    exact congrArg (fun r : ℝ => reframe frame change i + r • normal) (congrFun hcov i).symm
  have ht : synth frame offset + speed • normal =
      synth (reframe basis change) (change⁻¹ *ᵥ offset) + (speed - cov ⬝ᵥ offset) • normal := by
    rw [synth_reframe, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    change _ = synth (tilted frame normal cov) offset + _
    rw [synth_tilted, dotProduct_comm offset cov, sub_smul]; abel
  have hpdef := Matrix.posDef_gram_of_linearIndependent (Matrix.linearIndependent_of_det_gram_ne_zero hg.ne')
  have hnonneg : 0 ≤ cov ⬝ᵥ ((gram ℝ frame)⁻¹ *ᵥ cov) := by
    simpa using hpdef.inv.posSemidef.dotProduct_mulVec_nonneg cov
  have hid := frameArea_tilted hg hn ho cov 0
  have hz : frameArea basis 0 = Real.sqrt (gram ℝ basis).det := by
    simp [frameArea, coordsOf, pairings, synth, Matrix.mulVec, dotProduct]
  change frameArea basis (0 • normal) = _ at hid
  rw [zero_smul, hz] at hid
  have htilt : 0 < (gram ℝ basis).det := Real.sqrt_pos.mp (by rw [hid]; positivity)
  rw [hf, ht, frameArea_reframe htilt hm, frameArea_tilted hg hn ho]
  ring

end Cartan.Angular
