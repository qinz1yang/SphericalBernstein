import Cartan.Lib.FoldedLevelRayMotions
import Cartan.Lib.FoldedLevelRayCalculus

noncomputable section

namespace Cartan.FoldedLevelOrbitGradient

set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Real AngularCylinder FoldedLevelAngleClosure FoldedLevelRayCalculus
open FoldedSharpLevelCoordinates FoldedLevelRayMotions EquatorMeridianStabilizer
open scoped InnerProductSpace

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

theorem rotate_potential (pres : Presentation param sectionMap height graph) {time : ℝ} (ht : time ≠ 0)
    {vec : Vec 6} (inside : (time, vec) ∈ graph.tube) (unit : ‖vec‖ = 1) (rotation : Rotation) :
    potential graph (time, rotate rotation vec) = potential graph (time, vec) := by
  obtain ⟨logq,label,amplitude,original,hl,ha,clockEq,eqn⟩ := pres.covers _ inside unit ht
  change vec = _ at eqn
  rw [eqn, rotate_orbit]
  have before := pres.on_ray logq label hl amplitude ha original time clockEq
  have after := pres.on_ray logq label hl amplitude ha (rotation * original) time clockEq
  simp only [potential, before.2.2.1, before.2.2.2, after.2.2.1, after.2.2.2]

theorem off_axis_zero (pres : Presentation param sectionMap height graph) (rotation : Rotation)
    (sample : Vec 3) {time : ℝ} (ht : time ≠ 0) (inside : (time,rotate rotation (insert sample)) ∈ graph.tube)
    (unit : ‖insert sample‖ = 1) {idx : Fin 6} {pole : Fin 3} (zero : insert sample idx = 0)
    (sign : blockSigns pole idx = -1) :
    ⟪(discrepancy graph (time,rotate rotation (insert sample))).2, rotate rotation (axis idx)⟫_ℝ = 0 := by
  let base := insert sample
  let along := axis idx
  let arc := fun arg : ℝ => cos arg • base + sin arg • along
  let path := fun arg : ℝ => (time,rotate rotation (arc arg))
  have baseEq : path 0 = (time,rotate rotation base) := by simp [path,arc]
  have ortho : ⟪base,along⟫_ℝ = 0 := by simp [base,along,axis, EuclideanSpace.inner_single_right, zero]
  have alongUnit : ‖along‖ = 1 := by simp [along,axis]
  have sphere (arg : ℝ) : ‖(path arg).2‖ = 1 := by
    change ‖rotate rotation (arc arg)‖ = 1
    rw [LinearIsometry.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    have rev : ⟪along,base⟫_ℝ = 0 := by rw [real_inner_comm]; exact ortho
    simp only [arc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, show ‖base‖ = 1 from unit, alongUnit,
      mul_one, sq_abs, rev, ortho]
    nlinarith only [Real.sin_sq_add_cos_sq arg]
  have arcRate : HasDerivAt arc along 0 := by
    apply (((Real.hasDerivAt_cos 0).smul_const base).add ((Real.hasDerivAt_sin 0).smul_const along)).congr_deriv
    simp
  have pathRate : HasDerivAt path (0,rotate rotation along) 0 :=
    (hasDerivAt_const 0 time).prodMk ((rotate rotation).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 arcRate)
  have inPath := baseEq.symm ▸ inside
  have tested := (test_curve pathRate inPath (Eventually.of_forall sphere)).deriv
  let turn := rotation * turnMotion pole * rotation⁻¹
  have turned (arg : ℝ) : rotate turn (path arg).2 = (path (-arg)).2 := by
    change rotate turn (rotate rotation (arc arg)) = rotate rotation (arc (-arg))
    rw [rotate_mul, show turn * rotation = rotation * turnMotion pole by simp [turn,mul_assoc], ← rotate_mul]
    apply congrArg (rotate rotation)
    simp [arc, base, along, turn_insert, turn_axis sign]
  have even : (fun arg => potential graph (path (-arg))) =ᶠ[𝓝 0] (fun arg => potential graph (path arg)) := by
    filter_upwards [pathRate.continuousAt.eventually_mem (graph.tube_open.mem_nhds inPath)] with arg harg
    have eqn : potential graph (time,rotate turn (path arg).2) = potential graph (path arg) :=
      rotate_potential pres ht harg (sphere arg) turn
    rwa [turned] at eqn
  have zeroDeriv := even.deriv_eq
  change deriv (fun arg => (fun arg => potential graph (path arg)) (-arg)) 0 = _ at zeroDeriv
  rw [deriv_comp_neg (f := fun arg => potential graph (path arg)), neg_zero, tested, baseEq] at zeroDeriv
  change -(_ * 0 + ⟪_,_⟫_ℝ) = _ * 0 + ⟪_,_⟫_ℝ at zeroDeriv
  simpa only [mul_zero, zero_add, neg_eq_self] using zeroDeriv

theorem angular_range (pres : Presentation param sectionMap height graph) (rotation : Rotation)
    (negative : Bool) (sample : Vec 3) {time : ℝ} (ht : time ≠ 0)
    (inside : (time,place rotation negative sample) ∈ graph.tube) (unit : ‖place rotation negative sample‖ = 1) :
    ∃ vec : Vec 3, (discrepancy graph (time,place rotation negative sample)).2 = place rotation negative vec := by
  let raw := signedMap negative sample
  let original := (discrepancy graph (time,place rotation negative sample)).2
  let pulled := rotate rotation⁻¹ original
  have recover : rotate rotation pulled = original := by simp [pulled,rotate_mul,rotate_one]
  have unit' : ‖insert raw‖ = 1 := (rotate rotation).norm_map (insert raw) ▸ unit
  have coord {idx : Fin 6} {pole : Fin 3} (hi : idx = 2 ∨ idx = 3 ∨ idx = 4)
      (sign : blockSigns pole idx = -1) : pulled idx = 0 := by
    have orth := off_axis_zero pres rotation raw ht inside unit' (insert_zero hi raw) sign
    change ⟪original,rotate rotation (axis idx)⟫_ℝ = 0 at orth
    rw [← recover, LinearIsometry.inner_map_map] at orth
    simpa [axis, EuclideanSpace.inner_single_right] using orth
  have two := coord (idx := 2) (pole := 0) (by simp) (by norm_num [blockSigns,turnSign])
  have three := coord (idx := 3) (pole := 0) (by simp) (by norm_num [blockSigns,turnSign])
  have four := coord (idx := 4) (pole := 1) (by simp) (by norm_num [blockSigns,turnSign])
  let read : Vec 3 := !₂[pulled 0,pulled 1,pulled 5]
  have restored : insert read = pulled := by
    ext index
    fin_cases index <;> first | rfl | exact two.symm | exact three.symm | exact four.symm
  have invol : signedMap negative (signedMap negative read) = read := by
    cases negative
    · rfl
    · change FoldedOrbitGapReflection.mirror (FoldedOrbitGapReflection.mirror read) = read
      ext idx
      fin_cases idx
      · rfl
      · exact neg_neg (read 1)
      · exact neg_neg (read 2)
  refine ⟨signedMap negative read,?_⟩
  change original = rotate rotation (insert (signedMap negative (signedMap negative read)))
  rw [invol,restored,recover]

end Cartan.FoldedLevelOrbitGradient
