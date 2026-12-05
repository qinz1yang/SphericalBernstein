import Cartan.Defs

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.CylinderInteriorRadialInverse

def targetLevel (logq : ℝ) : ℝ := Real.exp (2*logq) / (1 + Real.exp (2*logq))

def inverseSet (data : MovingData) (param logq label : ℝ) :=
  {radius ∈ Icc (0 : ℝ) 1 | targetSq data param radius label = targetLevel logq}

private theorem level_in (logq : ℝ) : targetLevel logq ∈ Ioo 0 1 := by
  unfold targetLevel
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

private theorem target_decreases {data : MovingData} {param label : ℝ} (branch : inverseBranch data param)
    (hLabel : label ∈ Icc 0 (Real.pi / 6)) : StrictAntiOn (fun r => targetSq data param r label) (Icc 0 1) := by
  have negative (r : ℝ) (hr : r ∈ Icc 0 1) : derivWithin (fun a => targetSq data param a label) (Icc 0 1) r < 0 :=
    lt_of_le_of_lt ((branch label hLabel).2.2 r hr) (by norm_num)
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · intro r hr; exact (differentiableWithinAt_of_derivWithin_ne_zero (negative r hr).ne).continuousWithinAt
  · intro r hr
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)]
    exact negative r (interior_subset hr)

private theorem inverseSet_eq {data : MovingData} {param logq label radius : ℝ} (branch : inverseBranch data param)
    (hLabel : label ∈ Icc 0 (Real.pi / 6)) (member : radius ∈ inverseSet data param logq label) :
    inverseSet data param logq label = {radius} := by
  ext other
  constructor
  · intro otherMem
    exact (target_decreases branch hLabel).injOn otherMem.1 member.1 (otherMem.2.trans member.2.symm)
  · rintro rfl; exact member

theorem inverse_radius {data : MovingData} {param logq label : ℝ} (branch : inverseBranch data param)
    (hLabel : label ∈ Icc 0 (Real.pi / 6)) :
    ∃ radius ∈ Ioo (0 : ℝ) 1, radius ∈ inverseSet data param logq label := by
  obtain ⟨start, finish, slopes⟩ := branch label hLabel
  have continuous : ContinuousOn (fun r => targetSq data param r label) (Icc 0 1) := fun r hr =>
    (differentiableWithinAt_of_derivWithin_ne_zero (lt_of_le_of_lt (slopes r hr) (by norm_num)).ne).continuousWithinAt
  have bounds := level_in logq
  obtain ⟨r, hr, level⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) continuous
    (show targetLevel logq ∈ Icc (targetSq data param 1 label) (targetSq data param 0 label) by
      rw [start, finish]; exact Ioo_subset_Icc_self bounds)
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hr, level⟩
  · rintro rfl; exact bounds.2.ne (level.symm.trans start)
  · rintro rfl; exact bounds.1.ne (finish.symm.trans level)

theorem sourceBeta_regular {data : MovingData} {param : ℝ} {point : ℝ × ℝ}
    (branch : inverseBranch data param) (hLabel : point.2 ∈ Ioo 0 (Real.pi / 6))
    (targetSmooth : ∀ r ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (Function.uncurry (targetSq data param)) (r, point.2)) :
    ContDiffAt ℝ 2 (Function.uncurry (sourceBeta data param)) point ∧
      Real.sin (sourceBeta data param point.1 point.2) ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have closed := Ioo_subset_Icc_self hLabel
  obtain ⟨radius, radial, member⟩ := inverse_radius (logq := point.1) branch closed
  let system := fun t : (ℝ × ℝ) × ℝ => targetSq data param t.2 t.1.2 - targetLevel t.1.1
  have levelSmooth : ContDiff ℝ 2 targetLevel := by unfold targetLevel; fun_prop (disch := intro arg; positivity)
  have coordSmooth : ContDiffAt ℝ 2 (fun t : (ℝ × ℝ) × ℝ => (t.2, t.1.2)) (point,radius) := by fun_prop
  have regTarget := (targetSmooth radius radial).comp (point, radius) coordSmooth
  have regular : ContDiffAt ℝ 2 system (point, radius) := regTarget.sub
    (levelSmooth.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_fst))
  have derivativeNeg := (branch point.2 closed).2.2 radius (Ioo_subset_Icc_self radial)
  have near : Icc (0 : ℝ) 1 ∈ 𝓝 radius := mem_of_superset (isOpen_Ioo.mem_nhds radial) Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds near] at derivativeNeg
  let slope := deriv (fun r => targetSq data param r point.2) radius
  have nz : slope ≠ 0 := (lt_of_le_of_lt derivativeNeg (by norm_num : (-1 : ℝ)/1024 < 0)).ne
  have line : HasDerivAt (fun r => system (point, r)) slope radius :=
    (differentiableAt_of_deriv_ne_zero nz).hasDerivAt.sub_const (targetLevel point.1)
  have inRadius := (regular.differentiableAt (by norm_num)).hasFDerivAt.comp radius
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) point radius)
  have invertible : (fderiv ℝ system (point, radius) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [← inRadius.fderiv]
    change (fderiv ℝ (fun r => system (point, r)) radius).IsInvertible
    rw [(line.hasFDerivAt_equiv nz).fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let solve := regular.implicitFunction (by norm_num) invertible
  have atBase : solve point = radius := regular.implicitFunction_apply_self (by norm_num) invertible
  have smooth : ContDiffAt ℝ 2 solve point := regular.contDiffAt_implicitFunction (by norm_num) invertible
  have inRad := smooth.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (atBase ▸ radial : solve point ∈ Ioo 0 1))
  have inLabel := (continuousAt_snd (p := point)).eventually_mem (isOpen_Ioo.mem_nhds hLabel)
  have graph := regular.eventually_apply_implicitFunction (by norm_num) invertible
  have selected : (fun pos : ℝ × ℝ => sInf (inverseSet data param pos.1 pos.2)) =ᶠ[𝓝 point] solve := by
    filter_upwards [inRad, inLabel, graph] with pos hr hz eqn
    change targetSq data param (solve pos) pos.2 - targetLevel pos.1 =
      targetSq data param radius point.2 - targetLevel point.1 at eqn
    have root : targetSq data param radius point.2 = targetLevel point.1 := member.2
    rw [inverseSet_eq branch (Ioo_subset_Icc_self hz)
      (show solve pos ∈ inverseSet data param pos.1 pos.2 from ⟨Ioo_subset_Icc_self hr, by linarith⟩), csInf_singleton]
  have rootSmooth := smooth.congr_of_eventuallyEq selected
  have base : sInf (inverseSet data param point.1 point.2) = radius := selected.self_of_nhds.trans atBase
  have sqrtPositive := Real.sqrt_pos.2 radial.1
  have sqrtLt : √radius < 1 := (Real.sqrt_lt' (by norm_num)).2 (by linarith [radial.2])
  have sqrtSmooth := rootSmooth.sqrt (show sInf (inverseSet data param point.1 point.2) ≠ 0 by rw [base]; exact radial.1.ne')
  constructor
  · apply Real.contDiffAt_arcsin _ _ |>.comp point sqrtSmooth
    · rw [base]; linarith
    · rw [base]; exact sqrtLt.ne
  · change Real.sin (Real.arcsin (√(sInf (inverseSet data param point.1 point.2)))) ^ 2 ∈ Ioo 0 1
    rw [base, Real.sin_arcsin (by linarith) sqrtLt.le, Real.sq_sqrt radial.1.le]
    exact radial

end Cartan.CylinderInteriorRadialInverse
