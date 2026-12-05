import Cartan.Lib.PhysicalFoldedBlockTests

noncomputable section

open scoped InnerProductSpace ContDiff Matrix Matrix.Norms.Frobenius

namespace Cartan.PhysicalFoldedOrbitDifferential

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests
open EquatorMeridianStabilizer (turnMotion turnSign blockSigns)

def testFunction {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (axis : Vec dim) (test : Vec 4) (pos : Vec dim × Vec 5) : ℝ :=
  let terms := coeff (invariants pos.2)
  (test 2 * terms 2) * ⟪axis,pos.1⟫_ℝ +
    (⟪diagonal (test 0) (test 1), terms 0 • pos.2 + terms 1 • FoldedBindingMatrix.quadratic pos.2⟫_ℝ + test 3 * terms 3)

theorem test_ambient {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (rotation : Rotation) (axis : Vec dim) (test : Vec 4)
    (pos : Vec dim × Vec 5) :
    ⟪placed rotation axis test, ambient dim coeff (sourceMove dim rotation pos)⟫_ℝ = testFunction coeff axis test pos := by
  rw [target_inner, placed_blocks, ambient, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply, sourceMove_blocks]
  simp only [blockMap, invariant_action, quadratic_action, ← map_smul (action rotation), ← map_add,
    LinearIsometry.inner_map_map, real_inner_smul_left, real_inner_smul_right, testFunction]
  ring

theorem test_smooth {dim : ℕ} {coeff : ℝ × ℝ → Vec 4} {axis : Vec dim} {test : Vec 4} {pos : Vec dim × Vec 5}
    (smooth : ContDiffAt ℝ ∞ coeff (invariants pos.2)) : ContDiffAt ℝ ∞ (testFunction coeff axis test) pos := by
  have hs := (contDiffAt_piLp 2).mp (smooth.comp (f := fun sample : Vec dim × Vec 5 => invariants sample.2) pos
    (invariants_smooth.comp contDiff_snd).contDiffAt)
  have hq := quadratic_smooth.comp (contDiff_snd (E := Vec dim))
  change ContDiffAt ℝ ∞ (fun pair : Vec dim × Vec 5 =>
    (test 2 * coeff (invariants pair.2) 2) * ⟪axis,pair.1⟫_ℝ +
    (⟪diagonal (test 0) (test 1), coeff (invariants pair.2) 0 • pair.2 + coeff (invariants pair.2) 1 • FoldedBindingMatrix.quadratic pair.2⟫_ℝ +
      test 3 * coeff (invariants pair.2) 3)) pos
  exact ((contDiffAt_const.mul (hs 2)).mul (contDiffAt_const.inner ℝ contDiffAt_fst)).add
    ((contDiffAt_const.inner ℝ (((hs 0).smul contDiffAt_snd).add ((hs 1).smul hq.contDiffAt))).add
      (contDiffAt_const.mul (hs 3)))

def mask (pole : Fin 3) (vec : Vec 5) : Vec 5 := WithLp.toLp 2 (fun slot => blockSigns pole slot.castSucc * vec slot)

set_option maxHeartbeats 900000 in
theorem mask_eq (pole : Fin 3) (vec : Vec 5) : action (turnMotion pole) vec = mask pole vec := by
  apply frame.injective
  change frame (frame.symm _) = _
  rw [frame.apply_symm_apply]
  apply Subtype.ext
  change Matrix.diagonal (turnSign pole) * frameMatrix vec * (Matrix.diagonal (turnSign pole))ᵀ = frameMatrix (mask pole vec)
  rw [Matrix.diagonal_transpose]
  ext row col
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases pole <;> fin_cases row <;> fin_cases col <;> norm_num [frameMatrix, mask, blockSigns, turnSign] <;> ring

theorem fixed_diagonal (pole : Fin 3) (front back : ℝ) : action (turnMotion pole) (diagonal front back) = diagonal front back := by
  rw [mask_eq]
  ext index
  fin_cases index <;> simp [diagonal, mask, blockSigns]

theorem test_turn {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (axis : Vec dim) (test : Vec 4) (pole : Fin 3) (pos : Vec dim × Vec 5) :
    testFunction coeff axis test (pos.1, action (turnMotion pole) pos.2) = testFunction coeff axis test pos := by
  simp only [testFunction, invariant_action, quadratic_action, ← map_smul (action (turnMotion pole)), ← map_add]
  rw [← fixed_diagonal pole (test 0) (test 1), LinearIsometry.inner_map_map, fixed_diagonal]

theorem derivative_invariant {dom : Type*} [NormedAddCommGroup dom] [NormedSpace ℝ dom]
    {field : dom → ℝ} {point : dom} (diff : DifferentiableAt ℝ field point) (motion : dom →L[ℝ] dom)
    (fixed : motion point = point) (same : ∀ pos, field (motion pos) = field pos) (velocity : dom) :
    fderiv ℝ field point (motion velocity) = fderiv ℝ field point velocity := by
  have smooth : DifferentiableAt ℝ field (motion point) := fixed.symm ▸ diff
  have hh := fderiv_comp point smooth motion.differentiableAt
  rw [show field ∘ motion = field from funext same, fixed, motion.fderiv] at hh
  exact (congrArg (fun op : dom →L[ℝ] ℝ => op velocity) hh).symm

def axialProject {dim : ℕ} (axis : Vec dim) : Vec dim →L[ℝ] Vec dim := (innerSL ℝ axis).smulRight axis

set_option maxHeartbeats 700000 in
theorem read_derivative {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (axis : Vec dim) (unit : ‖axis‖ = 1) (test : Vec 4)
    (axial front back : ℝ) (velocity : Vec dim × Vec 5)
    (smooth : ContDiffAt ℝ ∞ coeff (invariants (diagonal front back))) :
    let field := testFunction coeff axis test
    let grad := fderiv ℝ field (axial • axis, diagonal front back)
    grad velocity = grad (⟪axis,velocity.1⟫_ℝ • axis, diagonal (velocity.2 0) (velocity.2 1)) := by
  let field := testFunction coeff axis test
  let point : Vec dim × Vec 5 := (axial • axis, diagonal front back)
  let grad := fderiv ℝ field point
  have hd : DifferentiableAt ℝ field point := (test_smooth (test := test) (axis := axis) (pos := point) smooth).differentiableAt (by simp)
  let proj := (axialProject axis).prodMap (ContinuousLinearMap.id ℝ (Vec 5))
  have hp : proj point = point := by
    refine Prod.ext ?_ rfl
    change ⟪axis,axial • axis⟫_ℝ • axis = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, unit]; simp [point]
  have same (pos : Vec dim × Vec 5) : field (proj pos) = field pos := by
    change testFunction coeff axis test (⟪axis,pos.1⟫_ℝ • axis,pos.2) = _
    simp [field, testFunction, real_inner_smul_right, real_inner_self_eq_norm_sq, unit]
  have collapse := derivative_invariant hd proj hp same velocity
  let basis (index : Fin 5) : Vec 5 := EuclideanSpace.single index 1
  have kill (index : Fin 5) (pole : Fin 3) (negative : blockSigns pole index.castSucc = -1) : grad (0,basis index) = 0 := by
    let motion := (ContinuousLinearMap.id ℝ (Vec dim)).prodMap (action (turnMotion pole)).toContinuousLinearMap
    have fix : motion point = point := Prod.ext rfl (fixed_diagonal ..)
    have changeSign : motion (0,basis index) = -(0,basis index) := by
      apply Prod.ext (by simp [motion])
      change action (turnMotion pole) (basis index) = -basis index
      rw [mask_eq]
      ext slot
      by_cases hh : slot = index <;> simp [hh, mask, basis, negative, PiLp.single_apply]
    have hh := derivative_invariant hd motion fix (test_turn coeff axis test pole) (0,basis index)
    change grad (motion (0,basis index)) = _ at hh
    rw [changeSign, map_neg] at hh
    linarith
  have htwo := kill 2 0 (by norm_num [blockSigns, turnSign])
  have hthree := kill 3 0 (by norm_num [blockSigns, turnSign])
  have hfour := kill 4 1 (by norm_num [blockSigns, turnSign])
  let read : Vec dim × Vec 5 := (⟪axis,velocity.1⟫_ℝ • axis, diagonal (velocity.2 0) (velocity.2 1))
  have splitVel : proj velocity = read + velocity.2 2 • (0,basis 2) + velocity.2 3 • (0,basis 3) + velocity.2 4 • (0,basis 4) := by
    apply Prod.ext
    · change ⟪axis,velocity.1⟫_ℝ • axis = _
      simp [read]
    · ext index
      fin_cases index <;> simp [proj, read, diagonal, basis, PiLp.single_apply]
  change grad velocity = grad read
  rw [← collapse, splitVel, map_add, map_add, map_add, map_smul, map_smul, map_smul, htwo, hthree, hfour]
  simp [grad]

end Cartan.PhysicalFoldedOrbitDifferential
