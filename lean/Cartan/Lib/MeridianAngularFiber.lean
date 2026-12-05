import Cartan.Lib.PhysicalFoldedBlockTests
import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.SubmersionLevelCharts

noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.MeridianAngularFiber

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests

def flags : Set (Vec 5) := invariants ⁻¹' {(1, 0)}

theorem flag_iff {matrix : Vec 5} : matrix ∈ flags ↔
    ∃ rotation : Rotation, matrix = plane rotation (1, 0) := by
  change invariants matrix = (1, 0) ↔ _
  constructor
  · intro member
    have square := congrArg Prod.fst member
    change ‖matrix‖ ^ 2 = 1 at square
    have unit : ‖frame matrix‖ = 1 := by rw [frame.norm_map]; nlinarith [norm_nonneg matrix]
    obtain ⟨label, bounds, rotation, eqn⟩ := FoldedGraphChamber.unit_presentation _ unit
    have point : matrix = plane rotation (Real.cos label, Real.sin label) := by
      change matrix = frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))
      simpa only [LinearIsometryEquiv.symm_apply_apply] using congrArg frame.symm eqn
    have calcInv := invariants_plane rotation 1 label
    simp only [one_mul, one_pow, ← point, member, Prod.mk.injEq, true_and] at calcInv
    have scaled : 3 * label = 0 := Real.strictMonoOn_sin.injOn
      (show 3 * label ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [bounds.1], by linarith [bounds.2]⟩)
      ⟨by linarith [Real.pi_pos], by positivity⟩ (by simpa using calcInv.symm)
    have zero : label = 0 := by linarith
    exact ⟨rotation, by simpa [zero] using point⟩
  · rintro ⟨rotation, rfl⟩
    simpa using invariants_plane rotation 1 0

theorem flag_differential (rotation : Rotation) :
    Surjective (fderiv ℝ invariants (plane rotation (1, 0))) := by
  let radial := fun radius : ℝ => plane rotation (radius, 0)
  let turn := fun label : ℝ => plane rotation (Real.cos label, Real.sin label)
  let derivMap := fderiv ℝ invariants (plane rotation (1, 0))
  have radialDiff : DifferentiableAt ℝ radial 1 :=
    (plane rotation).toContinuousLinearMap.differentiableAt.comp 1 (differentiableAt_id.prodMk (differentiableAt_const 0))
  have turnDiff : DifferentiableAt ℝ turn 0 :=
    (plane rotation).toContinuousLinearMap.differentiableAt.comp 0 (Real.differentiableAt_cos.prodMk Real.differentiableAt_sin)
  have radialEq : invariants ∘ radial = fun radius : ℝ => (radius ^ 2, (0 : ℝ)) := by
    funext radius
    simpa [radial, comp_def] using invariants_plane rotation radius 0
  have turnEq : invariants ∘ turn = fun label : ℝ => ((1 : ℝ), Real.sin (3 * label)) := by
    funext label
    simpa [turn, comp_def] using invariants_plane rotation 1 label
  have rdiff := (invariants_smooth.differentiable (by simp) (radial 1)).hasFDerivAt.comp_hasDerivAt 1 radialDiff.hasDerivAt
  have tdiff := (invariants_smooth.differentiable (by simp) (turn 0)).hasFDerivAt.comp_hasDerivAt 0 turnDiff.hasDerivAt
  have hr : derivMap (deriv radial 1) = (2, 0) := by
    have explicit := (hasDerivAt_pow 2 (1 : ℝ)).prodMk (hasDerivAt_const (1 : ℝ) (0 : ℝ))
    rw [radialEq] at rdiff
    simpa [derivMap, radial] using rdiff.unique explicit
  have ht : derivMap (deriv turn 0) = (0, 3) := by
    have line := (hasDerivAt_id (0 : ℝ)).const_mul 3
    have explicit := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk line.sin
    rw [turnEq] at tdiff
    simpa [derivMap, turn] using tdiff.unique explicit
  rintro ⟨horizontal, vertical⟩
  refine ⟨(horizontal / 2) • deriv radial 1 + (vertical / 3) • deriv turn 0, ?_⟩
  change derivMap _ = _
  rw [map_add, map_smul, map_smul, hr, ht]
  apply Prod.ext <;> simp

def angles (dim : ℕ) : Set (Vec (dim + 5)) :=
  (sourceCoords dim) ⁻¹' (sphere (0 : Vec dim) 1 ×ˢ flags)

theorem angles_compact (dim : ℕ) : IsCompact (angles dim) := by
  have closed : IsClosed flags := isClosed_singleton.preimage invariants_smooth.continuous
  have inside : flags ⊆ sphere (0 : Vec 5) 1 := by
    intro matrix member
    change invariants matrix = (1, 0) at member
    have square := congrArg Prod.fst member
    change ‖matrix‖ ^ 2 = 1 at square
    exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg matrix])
  have compact := (isCompact_sphere (0 : Vec 5) 1).of_isClosed_subset closed inside
  exact (sourceCoords dim).toHomeomorph.isClosedEmbedding.isCompact_preimage ((isCompact_sphere (0 : Vec dim) 1).prod compact)

def constraints (dim : ℕ) (angle : Vec (dim + 5)) : ℝ × ℝ × ℝ :=
  (‖(sourceCoords dim angle).1‖ ^ 2 - 1, invariants (sourceCoords dim angle).2 - (1, 0))

theorem constraints_smooth (dim : ℕ) : ContDiff ℝ ∞ (constraints dim) := by
  exact (((contDiff_norm_sq ℝ).comp (contDiff_fst.comp (sourceCoords dim).contDiff)).sub contDiff_const).prodMk
    ((invariants_smooth.comp (contDiff_snd.comp (sourceCoords dim).contDiff)).sub contDiff_const)

theorem constraints_zero {dim : ℕ} {angle : Vec (dim + 5)} :
    constraints dim angle = 0 ↔ angle ∈ angles dim := by
  change (_, _) = ((0 : ℝ), (0 : ℝ × ℝ)) ↔ _ ∈ sphere 0 1 ∧ invariants _ = (1, 0)
  rw [Prod.mk.injEq, mem_sphere_zero_iff_norm]
  rw [sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨unit, member⟩
    exact ⟨by nlinarith [norm_nonneg (sourceCoords dim angle).1], member⟩
  · rintro ⟨unit, member⟩
    exact ⟨by rw [unit, one_pow], member⟩

theorem angles_regular (dim : ℕ) : Round.Regular (dim + 2) (angles dim) := by
  apply Round.regular_of_submersion (F := ℝ × ℝ × ℝ) (by simp [Module.finrank_prod])
    (angles dim) univ isOpen_univ (constraints dim) (constraints_smooth dim).contDiffOn
  · intro angle member
    refine ⟨mem_univ _, constraints_zero.mpr member, LinearMap.range_eq_top.mpr ?_⟩
    let axis := (sourceCoords dim angle).1
    let matrix := (sourceCoords dim angle).2
    obtain ⟨rotation, rep⟩ := flag_iff.mp member.2
    have unit : ‖axis‖ = 1 := mem_sphere_zero_iff_norm.mp member.1
    have surj : Surjective (fderiv ℝ invariants matrix) := by rw [show matrix = _ from rep]; exact flag_differential _
    rintro ⟨distance, shape⟩
    obtain ⟨direction, image⟩ := surj shape
    let curve := fun time : ℝ => (sourceCoords dim).symm ((1 + time * distance / 2) • axis, matrix + time • direction)
    have curveAt : curve 0 = angle := by simp [curve, axis, matrix]
    have diff : DifferentiableAt ℝ curve 0 := by dsimp [curve]; fun_prop
    have combined := (constraints_smooth dim |>.differentiable (by simp) (curve 0)).hasFDerivAt.comp_hasDerivAt 0 diff.hasDerivAt
    have scalar : HasDerivAt (fun time : ℝ => 1 + time * distance / 2) (distance / 2) 0 := by
      simpa only [one_mul, id_eq] using ((((hasDerivAt_id (0 : ℝ)).mul_const distance).div_const 2).const_add 1)
    have matLine : HasDerivAt (fun time : ℝ => matrix + time • direction) direction 0 := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add matrix)
    have invLine := (invariants_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 matLine
    have eqn : constraints dim ∘ curve = fun time : ℝ =>
        ((1 + time * distance / 2) ^ 2 - 1, invariants (matrix + time • direction) - (1, 0)) := by
      funext time
      simp [constraints, curve, norm_smul, unit, Real.norm_eq_abs, sq_abs]
    have expected := ((scalar.pow 2).sub_const 1).prodMk (invLine.sub_const (1, 0))
    refine ⟨deriv curve 0, ?_⟩
    change fderiv ℝ (constraints dim) angle _ = _
    rw [eqn] at combined
    simpa [curveAt, image, show 2 * (distance / 2) = distance by ring] using combined.unique expected
  · exact fun _ _ zero => constraints_zero.mp zero

end Cartan.MeridianAngularFiber
