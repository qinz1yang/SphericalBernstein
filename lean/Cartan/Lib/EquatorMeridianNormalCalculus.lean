import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorStereographicPatches
import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open Set Filter Topology NormedSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.EquatorMeridianNormalCalculus

open Round Polar Polar.Latitude EquatorChamber

variable {dim : ℕ}

def eraseLast (point : Vec (dim + 6)) :=
  point - scalar point • axis (Fin.last (dim + 5))

theorem eraseLast_eq (point : Vec (dim + 6)) : eraseLast point = lift (front point) := by
  apply Latitude.ext
  · ext index
    simp [eraseLast, front, axis, lift, appendReal]
  · simp [eraseLast, scalar, lift, appendReal, axis]

theorem normalExtension_lift (speed : Vec (dim + 6) → ℝ) (point : Vec (dim + 6)) :
    normalExtension dim speed point = speed (lift (normalize (front point))) := by
  change speed (‖eraseLast point‖⁻¹ • eraseLast point) = _
  rw [eraseLast_eq, norm_lift]
  congr 1
  apply Latitude.ext
  · ext index
    simp [front, lift, appendReal, NormedSpace.normalize]
  · simp [scalar, lift, appendReal]

theorem normalExtension_base (speed : Vec (dim + 6) → ℝ) {point : Vec (dim + 6)}
    (hp : point ∈ inSpace (equator dim)) : normalExtension dim speed point = speed point := by
  rw [normalExtension_lift, normalize_eq_self_of_norm_eq_one (norm_front hp), lift_front hp]

theorem normalExtension_smooth {speed : Vec (dim + 6) → ℝ}
    (hs : SmoothAlong (dim + 4) (inSpace (equator dim)) speed) {point : Vec (dim + 6)}
    (hp : front point ≠ 0) : ContDiffAt ℝ ∞ (normalExtension dim speed) point := by
  let unit := normalize (front point)
  obtain ⟨patch, encode, ha, hb, hc, he⟩ := stereographic_patch (dim := dim)
    ⟨unit, mem_sphere_zero_iff_norm.mpr (norm_normalize hp)⟩
  have hspeed := hs _ _ ha
  change encode unit = patch.base at hb
  rw [← hb] at hspeed
  have hmap : ContDiffAt ℝ ∞ (fun x : Vec (dim + 6) => normalize (front x)) point :=
    (normalize_smooth hp).comp point front_smooth.contDiffAt
  apply (hspeed.comp (f := fun x => encode (normalize (front x))) point (hc.comp point hmap)).congr_of_eventuallyEq
  filter_upwards [hmap.continuousAt.tendsto he, front_smooth.continuous.continuousAt.eventually_ne hp] with x hh hn
  rw [normalExtension_lift]
  exact congrArg speed (hh (norm_normalize hn)).symm

theorem extDifferentiable {speed : Vec (dim + 6) → ℝ} (hs : SignedEquatorTest dim speed)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    DifferentiableAt ℝ (normalExtension dim speed) point :=
  (normalExtension_smooth hs.1 (norm_ne_zero_iff.mp (by rw [norm_front hp]; norm_num))).differentiableAt (by simp)

theorem normalExtension_transform {speed : Vec (dim + 6) → ℝ}
    (motion : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) {sign character : ℝ}
    (hsign : sign * sign = 1) (hscalar : ∀ x, scalar (motion x) = sign * scalar x)
    (hvalue : ∀ x ∈ inSpace (equator dim), speed (motion x) = character * speed x)
    {point : Vec (dim + 6)} (hp : front point ≠ 0) :
    normalExtension dim speed (motion point) = character * normalExtension dim speed point := by
  let lastAxis : Vec (dim + 6) := axis (Fin.last (dim + 5))
  have hinner (x : Vec (dim + 6)) : ⟪lastAxis, x⟫_ℝ = scalar x := by
    simp [lastAxis, axis, EuclideanSpace.inner_single_left, scalar]
  have haxis : motion lastAxis = sign • lastAxis := by
    apply ext_inner_right ℝ
    intro vec
    obtain ⟨x, rfl⟩ := motion.surjective vec
    rw [motion.inner_map_map, real_inner_smul_left, hinner, hinner, hscalar, ← mul_assoc, hsign, one_mul]
  have hproject : eraseLast (motion point) = motion (eraseLast point) := by
    change motion point - scalar (motion point) • lastAxis = motion (point - scalar point • lastAxis)
    rw [map_sub, map_smul, haxis, hscalar, smul_smul, mul_comm sign]
  have hbase : direction (eraseLast point) ∈ inSpace (equator dim) := by
    rw [eraseLast_eq]
    apply mem_base.mpr
    constructor
    · exact norm_normalize (fun h => hp ((front_lift _).symm.trans ((congrArg front h).trans rfl)))
    · simp [direction, scalar, lift, appendReal]
  change speed (direction (eraseLast (motion point))) = character * speed (direction (eraseLast point))
  rw [hproject, direction, motion.norm_map, ← map_smul]
  exact hvalue _ hbase

def actionEquiv (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orth : Matrix.orthogonalGroup (Fin dim) ℝ) : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6) :=
  (actLinearIsometry rot orth).toLinearIsometryEquiv rfl

theorem differential_action {speed : Vec (dim + 6) → ℝ} (hs : SignedEquatorTest dim speed)
    (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orth : Matrix.orthogonalGroup (Fin dim) ℝ)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    (fderiv ℝ (normalExtension dim speed) (act rot orth point)).comp
      (actionEquiv rot orth).toContinuousLinearEquiv.toContinuousLinearMap =
    fderiv ℝ (normalExtension dim speed) point := by
  let motion := actionEquiv rot orth
  have htransform : (normalExtension dim speed ∘ motion) =ᶠ[𝓝 point] normalExtension dim speed := by
    have hn : front point ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_front hp]; norm_num)
    filter_upwards [front_smooth.continuous.continuousAt.eventually_ne hn] with x hx
    simpa using normalExtension_transform motion (sign := 1) (character := 1) (by norm_num)
      (fun y => by rw [one_mul]; exact scalar_act rot orth y)
      (fun y hy => by rw [one_mul]; exact hs.2.2.1 rot orth y hy) hx
  exact ((extDifferentiable hs (act_mem_base rot orth hp)).hasFDerivAt.comp point
    motion.toContinuousLinearEquiv.hasFDerivAt).fderiv.symm.trans htransform.fderiv_eq

theorem energy_action {speed : Vec (dim + 6) → ℝ} (hs : SignedEquatorTest dim speed)
    (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orth : Matrix.orthogonalGroup (Fin dim) ℝ)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    energyDensity dim speed (act rot orth point) = energyDensity dim speed point := by
  have hn := congrArg norm (differential_action hs rot orth hp)
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] at hn
  simp only [energyDensity, hn, hs.2.2.1 rot orth point hp]

theorem energy_reflect {speed : Vec (dim + 6) → ℝ} (hs : SignedEquatorTest dim speed)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    energyDensity dim speed (reflection dim point) = energyDensity dim speed point := by
  let motion := reflection dim
  have htransform : (normalExtension dim speed ∘ motion) =ᶠ[𝓝 point] fun x => -normalExtension dim speed x := by
    have hn : front point ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_front hp]; norm_num)
    filter_upwards [front_smooth.continuous.continuousAt.eventually_ne hn] with x hx
    simpa using normalExtension_transform motion (sign := -1) (character := -1) (by norm_num)
      (fun y => by simpa using scalar_reflect (dim := dim) y) (fun y hy => by simpa using hs.2.2.2 y hy) hx
  have hd := ((extDifferentiable hs (reflection_mem_base hp)).hasFDerivAt.comp point
    motion.toContinuousLinearEquiv.hasFDerivAt).fderiv.symm.trans htransform.fderiv_eq
  rw [fderiv_fun_neg] at hd
  have hn := congrArg norm hd
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_neg] at hn
  simp [energyDensity, hn, hs.2.2.2 _ hp]

end Cartan.EquatorMeridianNormalCalculus
