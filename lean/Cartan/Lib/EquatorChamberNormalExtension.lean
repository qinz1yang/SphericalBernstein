import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorDeformationFoot
import Cartan.Lib.EquatorLatitudeCompactCharts
import Cartan.Lib.RoundPatchFieldExtension

noncomputable section

open Filter Set Topology NormedSpace
open scoped ContDiff

namespace Cartan.EquatorChamberExtension

open EquatorChamber Polar Polar.Latitude Round

variable {dim : ℕ} {point : Vec (dim + 6)} {speed : Vec (dim + 6) → ℝ}

private def horizontal (dim : ℕ) : Vec (dim + 6) →L[ℝ] Vec (dim + 6) :=
  ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj (Fin.last (dim + 5))).smulRight
    (axis (Fin.last (dim + 5)))

private theorem horizontal_apply (value : Vec (dim + 6)) :
    horizontal dim value = value - value (Fin.last (dim + 5)) • axis (Fin.last (dim + 5)) := rfl

private theorem horizontal_last (value : Vec (dim + 6)) :
    horizontal dim value (Fin.last (dim + 5)) = 0 := by simp [horizontal_apply, axis]

private theorem horizontal_fix (member : point ∈ inSpace (equator dim)) : horizontal dim point = point := by
  have lastZero : point (Fin.last (dim + 5)) = 0 := (mem_base.mp member).2
  simp [horizontal_apply, lastZero]

theorem foot_eq_self (member : point ∈ inSpace (equator dim)) : equatorFoot dim point = point := by
  change normalize (horizontal dim point) = point
  rw [horizontal_fix member, normalize_eq_self_of_norm_eq_one (mem_base.mp member).1]

theorem normalExtension_eq (member : point ∈ inSpace (equator dim)) :
    normalExtension dim speed point = speed point := congrArg speed (foot_eq_self member)

theorem normalExtension_contDiffAt (smooth : SmoothAlong (dim + 4) (inSpace (equator dim)) speed)
    (member : point ∈ inSpace (equator dim)) : ContDiffAt ℝ ∞ (normalExtension dim speed) point := by
  have nonzero : horizontal dim point ≠ 0 := norm_ne_zero_iff.mp (by
    rw [horizontal_fix member, (mem_base.mp member).1]; norm_num)
  have smoothFoot : ContDiffAt ℝ ∞ (equatorFoot dim) point :=
    (normalize_smooth nonzero).comp (f := horizontal dim) point (horizontal dim).contDiff.contDiffAt
  have mapsNear : Tendsto (equatorFoot dim) (𝓝 point) (𝓝[inSpace (equator dim)] point) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [foot_eq_self member] using smoothFoot.continuousAt.tendsto, ?_⟩
    filter_upwards [(horizontal dim).continuous.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds nonzero)] with value nonzeroAt
    apply mem_base.mpr
    exact ⟨norm_normalize nonzeroAt, by
      change (‖horizontal dim value‖⁻¹ • horizontal dim value) (Fin.last (dim + 5)) = 0
      simp [horizontal_last]⟩
  obtain ⟨patch, atPoint⟩ := EquatorLatitudeArea.regular_equator dim point member
  obtain ⟨ambient, ambientSmooth, agrees⟩ :=
    PatchFieldExtension.exists_smooth_extension atPoint (smooth point patch atPoint)
  have smoothAtFoot : ContDiffAt ℝ ∞ ambient (equatorFoot dim point) := by
    rwa [foot_eq_self member]
  exact (smoothAtFoot.comp point smoothFoot).congr_of_eventuallyEq (mapsNear.eventually agrees.symm)

theorem normalExtension_fderiv_normals (smooth : SmoothAlong (dim + 4) (inSpace (equator dim)) speed)
    (member : point ∈ inSpace (equator dim)) :
    fderiv ℝ (normalExtension dim speed) point point = 0 ∧
    fderiv ℝ (normalExtension dim speed) point (axis (Fin.last (dim + 5))) = 0 := by
  let normal := axis (Fin.last (dim + 5))
  have diff := ((normalExtension_contDiffAt smooth member).differentiableAt (by simp)).hasFDerivAt
  constructor
  · have curve : HasDerivAt (fun time : ℝ => time • point) point 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const point
    have fixed : (normalExtension dim speed ∘ fun time : ℝ => time • point) =ᶠ[𝓝 1]
        fun _ => normalExtension dim speed point := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with time positive
      change speed (normalize (horizontal dim (time • point))) = speed (normalize (horizontal dim point))
      rw [map_smul, normalize_smul_of_pos positive]
    exact (diff.comp_hasDerivAt_of_eq 1 curve (one_smul ℝ point).symm).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq fixed)
  · have killed : horizontal dim normal = 0 := by simp [normal, horizontal_apply, axis]
    have curve : HasDerivAt (fun time : ℝ => point + time • normal) normal 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const normal
    have fixed : (normalExtension dim speed ∘ fun time : ℝ => point + time • normal) =ᶠ[𝓝 0]
        fun _ => normalExtension dim speed point := by
      filter_upwards with time
      change speed (normalize (horizontal dim (point + time • normal))) = speed (normalize (horizontal dim point))
      rw [map_add, map_smul, killed, smul_zero, add_zero]
    exact (diff.comp_hasDerivAt_of_eq 0 curve (by simp)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq fixed)

theorem energyDensity_continuousOn (smooth : SmoothAlong (dim + 4) (inSpace (equator dim)) speed) :
    ContinuousOn (energyDensity dim speed) (inSpace (equator dim)) := by
  have smoothExt := fun value (member : value ∈ inSpace (equator dim)) =>
    normalExtension_contDiffAt smooth member
  have speedCont : ContinuousOn speed (inSpace (equator dim)) :=
    (show ContinuousOn (normalExtension dim speed) (inSpace (equator dim)) from
      fun value member => (smoothExt value member).continuousAt.continuousWithinAt).congr
        (fun _ member => (normalExtension_eq member).symm)
  exact (show ContinuousOn (fun value => ‖fderiv ℝ (normalExtension dim speed) value‖)
    (inSpace (equator dim)) from fun value member =>
      ((smoothExt value member).continuousAt_fderiv (by simp)).norm.continuousWithinAt).pow 2 |>.sub
        (continuousOn_const.mul (speedCont.pow 2))

end Cartan.EquatorChamberExtension
