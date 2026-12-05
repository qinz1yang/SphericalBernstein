import Cartan.Lib.MeridianAngularSampling
import Cartan.Lib.MeridianFlagDifferential

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.MeridianSweepDifferential

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests MeridianAngularFiber
open MeridianAngularSampling MeridianFlagDifferential Round

local notation "quadratic" => FoldedBindingMatrix.quadratic

theorem constraints_rate {dim : ℕ} (rot : Rotation) (axis axial : Vec dim) (velocity : Vec 5) :
    fderiv ℝ (constraints dim) (angleOf axis rot) (sourceMove dim rot (axial, velocity)) =
      (2 * ⟪axis, axial⟫_ℝ, 2 * velocity 0, 3 * velocity 1) := by
  let base := angleOf axis rot
  let source := (sourceCoords dim).toContinuousLinearMap
  let firstBlock := (ContinuousLinearMap.fst ℝ _ _).comp source
  let nextBlock := (ContinuousLinearMap.snd ℝ _ _).comp source
  have length := ((firstBlock.hasFDerivAt (x := base)).inner ℝ firstBlock.hasFDerivAt).sub_const 1
  have shape := ((invariants_smooth.differentiable (by simp) (nextBlock base)).hasFDerivAt.comp base nextBlock.hasFDerivAt).sub_const (1, 0)
  have eqn : constraints dim = fun pos => (⟪firstBlock pos, firstBlock pos⟫_ℝ - 1, invariants (nextBlock pos) - (1, 0)) := by
    funext pos; simp [constraints, firstBlock, nextBlock, source]
  have rule := (length.prodMk shape).fderiv
  rw [eqn] at *
  change fderiv ℝ _ base _ = _
  rw [show fderiv ℝ (fun pos => (⟪firstBlock pos, firstBlock pos⟫_ℝ - 1, invariants (nextBlock pos) - (1, 0))) base = _ from rule]
  let vel := sourceMove dim rot (axial, velocity)
  change (⟪firstBlock base, firstBlock vel⟫_ℝ + ⟪firstBlock vel, firstBlock base⟫_ℝ, fderiv ℝ invariants (nextBlock base) (nextBlock vel)) = _
  change (⟪(sourceCoords dim (angleOf axis rot)).1, (sourceCoords dim (sourceMove dim rot _)).1⟫_ℝ +
    ⟪(sourceCoords dim (sourceMove dim rot _)).1, (sourceCoords dim (angleOf axis rot)).1⟫_ℝ,
    fderiv ℝ invariants (sourceCoords dim (angleOf axis rot)).2 (sourceCoords dim (sourceMove dim rot _)).2) = _
  rw [angleOf, ContinuousLinearEquiv.apply_symm_apply, sourceMove_blocks]
  simp only [invariants_rate, real_inner_comm axial axis, two_mul]

theorem tangent_components {dim dom : ℕ} {chart : Vec dom → Vec (dim+5)} {base : Vec dom}
    (diff : DifferentiableAt ℝ chart base) (near : ∀ᶠ pos in 𝓝 base, chart pos ∈ angles dim)
    {rot : Rotation} {axis axial : Vec dim} {velocity : Vec 5} (atBase : chart base = angleOf axis rot)
    {dir : Vec dom} (atVel : fderiv ℝ chart base dir = sourceMove dim rot (axial, velocity)) :
    ⟪axis, axial⟫_ℝ = 0 ∧ velocity 0 = 0 ∧ velocity 1 = 0 := by
  have locally : constraints dim ∘ chart =ᶠ[𝓝 base] fun _ => 0 := near.mono (fun pos hp => constraints_zero.mpr hp)
  have rule := (constraints_smooth dim |>.differentiable (by simp) (chart base)).hasFDerivAt.comp base diff.hasFDerivAt
  have zero := DFunLike.congr_fun ((locally.fderiv_eq (𝕜 := ℝ)).symm.trans rule.fderiv) dir
  rw [(hasFDerivAt_const (c := (0 : ℝ × ℝ × ℝ)) base).fderiv] at zero
  change 0 = fderiv ℝ (constraints dim) (chart base) (fderiv ℝ chart base dir) at zero
  rw [atBase, atVel, constraints_rate] at zero
  have a := congrArg Prod.fst zero
  have b := congrArg (fun vec : ℝ × ℝ × ℝ => vec.2.1) zero
  have c := congrArg (fun vec : ℝ × ℝ × ℝ => vec.2.2) zero
  exact ⟨by change 0 = 2 * _ at a; linarith, by change 0 = 2 * _ at b; linarith, by change 0 = 3 * _ at c; linarith⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem sample_rate {dim : ℕ} (rot : Rotation) (axis axial : Vec dim) (point delta : Vec 4) (velocity : Vec 5) :
    targetCoords dim (fderiv ℝ (uncurry sample) (point, angleOf axis rot) (delta, sourceMove dim rot (axial, velocity))) =
      (point 2 • axial + delta 2 • axis, action rot (diagonal (delta 0) (delta 1) +
        (point 0 • velocity + point 1 • rate velocity)), delta 3) := by
  let base := (point, angleOf axis rot)
  let vel := (delta, sourceMove dim rot (axial, velocity))
  let terms (idx : Fin 4) := (EuclideanSpace.proj idx).comp (ContinuousLinearMap.fst ℝ (Vec 4) (Vec (dim+5)))
  let blocks := (sourceCoords dim).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Vec 4) (Vec (dim+5)))
  let axisMap := (ContinuousLinearMap.fst ℝ (Vec dim) (Vec 5)).comp blocks
  let matMap := (ContinuousLinearMap.snd ℝ (Vec dim) (Vec 5)).comp blocks
  have linear := ((terms 0).hasFDerivAt (x := base)).smul matMap.hasFDerivAt
  have quad := ((terms 1).hasFDerivAt (x := base)).smul
    ((quadratic_smooth.differentiable (by simp) (matMap base)).hasFDerivAt.comp base matMap.hasFDerivAt)
  have full := (((terms 2).hasFDerivAt (x := base)).smul axisMap.hasFDerivAt).prodMk ((linear.add quad).prodMk (terms 3).hasFDerivAt)
  have placedDiff := (targetCoords dim).symm.hasFDerivAt.comp base full
  have derivative : fderiv ℝ (uncurry sample) base = _ := placedDiff.fderiv
  rw [derivative]
  change targetCoords dim ((targetCoords dim).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (point 2 • (sourceCoords dim (sourceMove dim rot (axial, velocity))).1 + delta 2 • (sourceCoords dim (angleOf axis rot)).1,
    (point 0 • (sourceCoords dim (sourceMove dim rot (axial, velocity))).2 + delta 0 • (sourceCoords dim (angleOf axis rot)).2) +
    (point 1 • fderiv ℝ quadratic (sourceCoords dim (angleOf axis rot)).2 (sourceCoords dim (sourceMove dim rot (axial, velocity))).2 +
    delta 1 • quadratic (sourceCoords dim (angleOf axis rot)).2), delta 3) = _
  rw [sourceMove_blocks, angleOf, ContinuousLinearEquiv.apply_symm_apply]
  simp only [quadratic_rotated_rate, quadratic_plane, mul_zero, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have combine : delta 0 • plane rot (1, 0) + delta 1 • plane rot (0, 1) = plane rot (delta 0, delta 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  congr 2
  rw [map_add, map_add, map_smul, map_smul, ← show plane rot (delta 0, delta 1) = action rot (diagonal (delta 0) (delta 1)) from rfl, ← combine]
  abel

end Cartan.MeridianSweepDifferential
