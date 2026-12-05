import Cartan.Spec.cartan_equator_meridian_dirichlet_density
import Cartan.Lib.EquatorMeridianDifferential
import Cartan.Lib.EquatorMeridianStabilizer

noncomputable section

namespace Cartan.Proof

open Round Polar EquatorChamber EquatorMeridianNormalCalculus EquatorMeridianSectionCalculus
  EquatorMeridianStabilizer EquatorMeridianDifferential

namespace MeridianDirichlet

variable {dim : ℕ} [NeZero dim] {speed : Vec (dim + 6) → ℝ}

theorem kill_flipped (hs : SignedEquatorTest dim speed) (beta angle : ℝ)
    (pole : Fin 3) (index : Fin (dim + 6)) (hflip : multiplier dim pole index = -1) :
    fderiv ℝ (normalExtension dim speed) (meridianPoint dim beta angle) (axis index) = 0 := by
  let point := meridianPoint dim beta angle
  let rot := turnMotion pole
  let orth := axialMotion dim
  have hfix : act rot orth point = point := (motion_eq_masked pole point).trans (masked_section _ _)
  have hd := DFunLike.congr_fun (differential_action hs rot orth (meridianPoint_mem dim beta angle)) (axis index)
  change fderiv ℝ (normalExtension dim speed) (act rot orth point) (act rot orth (axis index)) =
    fderiv ℝ (normalExtension dim speed) point (axis index) at hd
  rw [hfix, motion_eq_masked, masked_axis, hflip, neg_one_smul, map_neg] at hd
  change fderiv ℝ (normalExtension dim speed) point (axis index) = 0
  linarith

theorem section_norm_sq (hs : SignedEquatorTest dim speed) (beta angle : ℝ) :
    let differential := fderiv ℝ (normalExtension dim speed) (meridianPoint dim beta angle)
    ‖differential‖ ^ 2 = differential (axis (axialIndex dim)) ^ 2 +
      differential (axis (matrixIndex dim 0)) ^ 2 + differential (axis (matrixIndex dim 1)) ^ 2 := by
  intro differential
  have haxial : (∑ pos : Fin dim, differential (axis (Fin.castAdd 6 pos)) ^ 2) =
      differential (axis (axialIndex dim)) ^ 2 := by
    apply Finset.sum_eq_single (0 : Fin dim)
    · intro pos _ hn
      have hv : pos.val ≠ 0 := fun h => hn (Fin.ext (h.trans (Fin.val_zero _).symm))
      have he : differential (axis (Fin.castAdd 6 pos)) = 0 := kill_flipped hs beta angle 0 _ (by
        simp [multiplier, axialSign, hv, hn])
      simp [he]
    · simp
  have htwo : differential (axis (Fin.natAdd dim 2)) = 0 :=
    kill_flipped hs beta angle 0 _ (by norm_num [multiplier, blockSigns, turnSign])
  have hthree : differential (axis (Fin.natAdd dim 3)) = 0 :=
    kill_flipped hs beta angle 0 _ (by norm_num [multiplier, blockSigns, turnSign])
  have hfour : differential (axis (Fin.natAdd dim 4)) = 0 :=
    kill_flipped hs beta angle 1 _ (by norm_num [multiplier, blockSigns, turnSign])
  have hlast : differential (axis (Fin.natAdd dim 5)) = 0 := kill_last hs (meridianPoint_mem dim beta angle)
  rw [dual_norm_sq, Fin.sum_univ_add, haxial]
  simp [Fin.sum_univ_succ, htwo, hthree, hfour, hlast, matrixIndex, add_assoc]

theorem weighted_identity (hs : SignedEquatorTest dim speed) (beta angle : ℝ) :
    weightedProfile dim (energyDensity dim speed) beta angle = physicalDensity dim (profile dim speed) beta angle := by
  let point := meridianPoint dim beta angle
  let differential := fderiv ℝ (normalExtension dim speed) point
  let axial := differential (axis (axialIndex dim))
  let first := differential (axis (matrixIndex dim 0))
  let second := differential (axis (matrixIndex dim 1))
  have hrad : differential (meridianPoint dim beta angle) = 0 := kill_radial hs (meridianPoint_mem dim beta angle)
  rw [meridianPoint_eq] at hrad
  have hsquares := polar_squares beta angle axial first second (by
    simpa only [sectionCombination, map_add, map_smul, smul_eq_mul] using hrad)
  have hmetric : Real.sin beta ^ 2 * ‖differential‖ ^ 2 =
      Real.sin beta ^ 2 * (derivAxis 0 (profile dim speed) beta angle) ^ 2 +
      (derivAxis 1 (profile dim speed) beta angle) ^ 2 := by
    rw [show ‖differential‖ ^ 2 = axial ^ 2 + first ^ 2 + second ^ 2 from section_norm_sq hs beta angle,
      profile_beta hs, profile_angle hs]
    simpa only [sectionCombination, map_add, map_smul, smul_eq_mul, zero_mul, zero_add] using hsquares
  change angularWeight dim beta * Real.cos (3 * angle) * Real.sin beta ^ 2 *
    (‖differential‖ ^ 2 - ((dim : ℝ) + 4) * (speed point) ^ 2) =
    angularWeight dim beta * Real.cos (3 * angle) *
    (Real.sin beta ^ 2 * ((derivAxis 0 (profile dim speed) beta angle) ^ 2 - ((dim : ℝ) + 4) *
      (speed point) ^ 2) + (derivAxis 1 (profile dim speed) beta angle) ^ 2)
  linear_combination angularWeight dim beta * Real.cos (3 * angle) * hmetric

end MeridianDirichlet

theorem cartan_equator_meridian_dirichlet_density : Cartan.Spec.cartan_equator_meridian_dirichlet_density := by
  intro dim hdim speed hs
  letI : NeZero dim := ⟨by omega⟩
  exact ⟨fun rot orth _ hp => energy_action hs rot orth hp, fun _ hp => energy_reflect hs hp,
    fun beta _ angle _ => MeridianDirichlet.weighted_identity hs beta angle⟩

end Cartan.Proof
