import Cartan.Spec.cylinder_lift_weighted_mean
import Cartan.Lib.CylinderLiftPatchMean

open scoped InnerProductSpace

namespace Cartan.Proof

open Cartan.Round Cartan.Cylinder

theorem cylinder_lift_weighted_mean : Cartan.Spec.cylinder_lift_weighted_mean := by
  intro dim hdim _ domain equation hop hs hgrad hquot hlift
  constructor
  · intro minimal point hp patch hat
    let direction : Space dim := axis ⟨0, by omega⟩
    have hd : ‖direction‖ = 1 := by simp [direction, axis, EuclideanSpace.norm_single]
    let pos := liftAt point direction
    have hmem : pos ∈ liftedLevel dim domain equation := ⟨point, hp, direction, hd, rfl⟩
    obtain ⟨target, hphys⟩ := hlift pos hmem
    let normal := transport point direction (productGradient equation point)
    obtain ⟨hn, hpn, htn, hmean, _⟩ := lifted_patch_mean hdim hop hs hp (hgrad point hp) hd hat hphys
    have hnorm : ‖normal‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    have hunit : NormalAt target (‖normal‖⁻¹ • normal) := by
      refine ⟨?_, ?_, fun index => ?_⟩
      · simp [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hnorm]
      · rw [real_inner_smul_right, hpn, mul_zero]
      · rw [real_inner_smul_right, htn, mul_zero]
    have hzero := minimal pos target hphys _ hunit
    rw [mean_smul_normal] at hzero
    have htrace : mean target.chart target.base normal = 0 := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hnorm)
    change warp (axial point) * mean target.chart target.base normal = _ at hmean
    rw [htrace, mul_zero] at hmean
    exact sub_eq_zero.mp hmean.symm
  · intro weighted pos target hphys other hother
    have hmem : pos ∈ liftedLevel dim domain equation := hphys.1 ▸ hphys.locally_mem.self_of_nhds
    obtain ⟨point, hp, direction, hd, rfl⟩ := hmem
    obtain ⟨patch, hat⟩ := hquot point hp
    obtain ⟨_, _, _, hmean, hline⟩ := lifted_patch_mean hdim hop hs hp (hgrad point hp) hd hat hphys
    rw [weighted point hp patch hat, sub_self] at hmean
    obtain ⟨scalar, rfl⟩ := hline other hother
    rw [mean_smul_normal, (mul_eq_zero.mp hmean).resolve_left (warp_pos _).ne', mul_zero]

end Cartan.Proof
