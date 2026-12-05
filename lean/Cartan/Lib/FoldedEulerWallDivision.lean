import Mathlib

noncomputable section

namespace Cartan.FoldedEulerWallDivision

open Set Filter Topology
open scoped ContDiff

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem secant_chart {fn : Base × ℝ → ℝ} {base : Base} {wall : ℝ} (smooth : ContDiffAt ℝ 1 fn (base,wall)) :
    ∃ extension : Base × ℝ → ℝ, ContinuousAt extension (base,wall) ∧
      extension (base,wall) = fderiv ℝ fn (base,wall) (0,1) ∧ ∀ pos : Base × ℝ, pos.2 ≠ wall →
        extension pos = (fn pos - fn (pos.1,wall))/(pos.2-wall) := by
  let linear := fderiv ℝ fn (base,wall)
  let limit := linear (0,1)
  let extension := fun pos : Base × ℝ => if pos.2 = wall then limit else (fn pos - fn (pos.1,wall))/(pos.2-wall)
  have center : extension (base,wall) = limit := if_pos rfl
  refine ⟨extension, ?_,center,fun _ hn => if_neg hn⟩
  apply Metric.tendsto_nhds.mpr
  intro eps positive
  have near := (smooth.hasStrictFDerivAt one_ne_zero).isLittleO.bound (half_pos positive)
  have project : ContinuousAt (fun pos : Base × ℝ => (pos,(pos.1,wall))) (base,wall) := by fun_prop
  filter_upwards [project.tendsto near] with pos small
  rw [center,Real.dist_eq]
  by_cases atWall : pos.2 = wall
  · simpa [extension,atWall] using positive
  · rw [show extension pos = _ from if_neg atWall]
    let scale := pos.2-wall
    have nz : scale ≠ 0 := sub_ne_zero.mpr atWall
    have delta : pos - (pos.1,wall) = scale • ((0,1) : Base × ℝ) := by ext <;> simp [scale]
    change ‖fn pos - fn (pos.1,wall) - linear (pos - (pos.1,wall))‖ ≤ eps/2 * ‖pos - (pos.1,wall)‖ at small
    rw [delta,map_smul,norm_smul] at small
    have normOne : ‖((0,1) : Base × ℝ)‖ = 1 := by simp [Prod.norm_def]
    rw [normOne,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,smul_eq_mul] at small
    rw [show (fn pos-fn (pos.1,wall))/(pos.2-wall)-limit = (fn pos-fn (pos.1,wall)-scale*limit)/scale by
      change (fn pos-fn (pos.1,wall))/scale-limit = _; field_simp <;> ring,abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr nz)).mpr small).trans_lt (half_lt_self positive)

theorem cosine_chart {fn : Base × ℝ → ℝ} {base : Base} {label : ℝ} (labelMem : label ∈ Icc 0 (Real.pi/6))
    (smooth : ContDiffAt ℝ 1 fn (base,label)) :
    ∃ extension : Base × ℝ → ℝ, ContinuousAt extension (base,label) ∧
      ∀ pos : Base × ℝ, pos.2 ≠ Real.pi/6 → (label = Real.pi/6 → fn (pos.1,Real.pi/6) = 0) →
        extension pos = fn pos / Real.cos (3*pos.2) := by
  by_cases atWall : label = Real.pi/6
  · subst label
    let wall := Real.pi/6
    let cosine := fun pos : Base × ℝ => Real.cos (3*pos.2)
    have cw : cosine (base,wall) = 0 := by simp [cosine,wall,show 3*(Real.pi/6) = Real.pi/2 by ring]
    obtain ⟨num,nc,_,ne⟩ := secant_chart smooth
    obtain ⟨den,dc,de,dv⟩ := secant_chart (base := base) (wall := wall) (fn := cosine) (by dsimp [cosine]; fun_prop)
    have slope : fderiv ℝ cosine (base,wall) (0,1) = -3 := by
      have along := ((show ContDiffAt ℝ 1 cosine (base,wall) by dsimp [cosine]; fun_prop).differentiableAt one_ne_zero).hasFDerivAt.comp
        wall (hasFDerivAt_prodMk_right base wall)
      have hd : HasDerivAt (fun angle : ℝ => Real.cos (3*angle)) (-3) wall := by
        simpa only [id_eq,show 3*wall = Real.pi/2 by dsimp [wall]; ring,Real.sin_pi_div_two,neg_one_mul,one_mul,mul_one] using
          ((hasDerivAt_id wall).const_mul (3:ℝ)).cos
      exact along.hasDerivAt.unique hd
    refine ⟨fun pos => num pos / den pos,nc.div dc (by rw [de,slope]; norm_num),?_⟩
    intro pos outside vanishes
    change num pos / den pos = _
    rw [ne pos outside,dv pos outside,vanishes rfl,show cosine (pos.1,wall) = 0 from cw,sub_zero,sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr outside) _ _
  · have nz : Real.cos (3*label) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [labelMem.1,Real.pi_pos],by linarith [lt_of_le_of_ne labelMem.2 atWall]⟩).ne'
    exact ⟨fun pos => fn pos / Real.cos (3*pos.2), smooth.continuousAt.div (by fun_prop) nz,fun _ _ _ => rfl⟩

end Cartan.FoldedEulerWallDivision
