import Cartan.Lib.FoldedLevelRayMotions
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.SlabDistanceSymmetry

open AngularCylinder FoldedLevelRayMotions EquatorMeridianStabilizer

theorem rotate_grad {field : Point 6 → ℝ} {time : ℝ} {vec : Vec 6} (rot : Rotation)
    (smooth : DifferentiableAt ℝ (fun arg => field (time,arg)) (rotate rot vec))
    (invariant : (fun arg => field (time,rotate rot arg)) =ᶠ[𝓝 vec] fun arg => field (time,arg)) :
    (grad field (time,rotate rot vec)).2 = rotate rot (grad field (time,vec)).2 := by
  let spatial := fun arg : Vec 6 => field (time,arg)
  have rate := smooth.hasFDerivAt.comp vec (rotate rot).toContinuousLinearMap.hasFDerivAt
  have eqn := (rate.congr_of_eventuallyEq invariant.symm).fderiv
  have transport : gradient spatial (rotate rot vec) = rotate rot (gradient spatial vec) := by
    apply ext_inner_right ℝ
    intro target
    have back : rotate rot (rotate rot⁻¹ target) = target := by rw [rotate_mul,mul_inv_cancel,rotate_one]
    obtain ⟨dir,rfl⟩ : ∃ dir, rotate rot dir = target := ⟨_,back⟩
    rw [LinearIsometry.inner_map_map,inner_gradient_left,inner_gradient_left]
    exact (DFunLike.congr_fun eqn dir).symm
  change gradient spatial (rotate rot vec) - ⟪rotate rot vec,gradient spatial (rotate rot vec)⟫_ℝ • rotate rot vec =
    rotate rot (gradient spatial vec - ⟪vec,gradient spatial vec⟫_ℝ • vec)
  rw [transport,LinearIsometry.inner_map_map,map_sub,map_smul]

theorem fixed_range (vec : Vec 6) (fixed : ∀ pole, rotate (turnMotion pole) vec = vec) :
    ∃ meridian : Vec 3, insert meridian = vec := by
  have zero {idx : Fin 6} {pole : Fin 3} (sign : blockSigns pole idx = -1) : vec idx = 0 := by
    have eqn := congrArg (fun arg : Vec 6 => arg idx) (fixed pole)
    rw [rotate_mask] at eqn
    change multiplier 0 pole idx * vec idx = vec idx at eqn
    rw [multiplier_zero,sign,neg_one_mul] at eqn
    linarith only [eqn]
  have two := zero (idx := 2) (pole := 0) (by norm_num [blockSigns,turnSign])
  have three := zero (idx := 3) (pole := 0) (by norm_num [blockSigns,turnSign])
  have four := zero (idx := 4) (pole := 1) (by norm_num [blockSigns,turnSign])
  refine ⟨!₂[vec 0,vec 1,vec 5],?_⟩
  ext idx
  fin_cases idx <;> first | rfl | exact two.symm | exact three.symm | exact four.symm

theorem along_unit {size : ℕ} {field : Point size → ℝ} {curve : ℝ → Vec size}
    {time site value : ℝ} {velocity : Vec size}
    (smooth : DifferentiableAt ℝ field (time,curve site)) (rate : HasDerivAt curve velocity site)
    (unit : ∀ᶠ arg in 𝓝 site, ‖curve arg‖ = 1)
    (test : HasDerivAt (fun arg => field (time,curve arg)) value site) :
    ⟪(grad field (time,curve site)).2,velocity⟫_ℝ = value := by
  have sphere : (fun arg => ⟪curve arg,curve arg⟫_ℝ) =ᶠ[𝓝 site] fun _ => (1:ℝ) := by
    filter_upwards [unit] with arg ha
    simp [ha]
  have zero := (rate.inner ℝ rate).unique ((hasDerivAt_const site (1:ℝ)).congr_of_eventuallyEq sphere)
  have orth : ⟪curve site,velocity⟫_ℝ = 0 := by linarith only [zero,real_inner_comm velocity (curve site)]
  have pair := pairing_grad_apply smooth ((0,velocity) : Point size) orth
  simp only [pairing,mul_zero,zero_add] at pair
  exact pair.trans ((smooth.hasFDerivAt.comp_hasDerivAt site ((hasDerivAt_const site time).prodMk rate)).unique test)

end Cartan.SlabDistanceSymmetry
