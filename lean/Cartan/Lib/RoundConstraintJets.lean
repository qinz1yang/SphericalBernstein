import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.Round

theorem first_differentiableAt {dim : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {chart : Space dim → E} {base : Space dim} (smooth : ContDiffAt ℝ ∞ chart base) (idx : Fin dim) :
    DifferentiableAt ℝ (fun param => first chart param idx) base := by
  exact ((smooth.fderiv_right (m := 1) (by simp)).differentiableAt_one).clm_apply (differentiableAt_const _)

theorem derivative_of_local_constant {dim : ℕ} {field : Space dim → ℝ}
    {der : Space dim →L[ℝ] ℝ} {base : Space dim} {value : ℝ}
    (rule : HasFDerivAt field der base) (eqn : field =ᶠ[𝓝 base] fun _ => value)
    (dir : Space dim) : der dir = 0 := by
  rw [← rule.fderiv, eqn.fderiv_eq]
  simp

theorem chart_level_jets {dim amb : ℕ} {patchDomain : Set (Space dim)}
    {chart : Space dim → Space amb} {equation : Space amb → ℝ} {base : Space dim}
    (opened : IsOpen patchDomain) (mem : base ∈ patchDomain)
    (smoothChart : ContDiffOn ℝ ∞ chart patchDomain)
    (smoothEquation : ∀ param ∈ patchDomain, ContDiffAt ℝ ∞ equation (chart param))
    (level : ∀ param ∈ patchDomain, equation (chart param) = 0) :
    (∀ idx, fderiv ℝ equation (chart base) (first chart base idx) = 0) ∧
    ∀ row col, fderiv ℝ equation (chart base) (second chart base row col) +
      fderiv ℝ (fderiv ℝ equation) (chart base) (first chart base row) (first chart base col) = 0 := by
  have dx (param) (hp : param ∈ patchDomain) :=
    (smoothChart.contDiffAt (opened.mem_nhds hp)).differentiableAt (by simp)
  have tangent (param) (hp : param ∈ patchDomain) (idx) :
      fderiv ℝ equation (chart param) (first chart param idx) = 0 := by
    have rule := ((smoothEquation param hp).differentiableAt (by simp)).hasFDerivAt.comp param (dx param hp).hasFDerivAt
    exact derivative_of_local_constant rule (Filter.mem_of_superset (opened.mem_nhds hp) level) (axis idx)
  refine ⟨tangent base mem, ?_⟩
  intro row col
  have dg := ((smoothEquation base mem).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have rule := (dg.hasFDerivAt.comp base (dx base mem).hasFDerivAt).clm_apply
    (first_differentiableAt (smoothChart.contDiffAt (opened.mem_nhds mem)) col).hasFDerivAt
  exact derivative_of_local_constant rule
    (Filter.mem_of_superset (opened.mem_nhds mem) (fun param hp => tangent param hp col)) (axis row)

theorem fixed_direction_hessian {amb : ℕ} {equation : Space amb → ℝ} {point : Space amb}
    (smooth : ContDiffAt ℝ ∞ equation point) (left right : Space amb) :
    fderiv ℝ (fun base => fderiv ℝ equation base right) point left =
      fderiv ℝ (fderiv ℝ equation) point left right := by
  have dg := (smooth.fderiv_right (m := 1) (by simp)).differentiableAt_one
  rw [fderiv_clm_apply dg (differentiableAt_const right)]
  simp

theorem chart_unit_jets {dim amb size : ℕ} (blockMap : Space amb →L[ℝ] Space size)
    {patchDomain : Set (Space dim)} {chart : Space dim → Space amb} {base : Space dim}
    (opened : IsOpen patchDomain) (mem : base ∈ patchDomain)
    (smoothChart : ContDiffOn ℝ ∞ chart patchDomain)
    (unit : ∀ param ∈ patchDomain, ‖blockMap (chart param)‖ = 1) :
    (∀ idx, ⟪blockMap (first chart base idx), blockMap (chart base)⟫_ℝ = 0) ∧
    ∀ row col, ⟪blockMap (second chart base row col), blockMap (chart base)⟫_ℝ +
      ⟪blockMap (first chart base col), blockMap (first chart base row)⟫_ℝ = 0 := by
  have dx (param) (hp : param ∈ patchDomain) :=
    blockMap.hasFDerivAt.comp param ((smoothChart.contDiffAt (opened.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have tangent (param) (hp : param ∈ patchDomain) (idx) :
      ⟪blockMap (first chart param idx), blockMap (chart param)⟫_ℝ = 0 := by
    have eqn : (fun y => ⟪blockMap (chart y), blockMap (chart y)⟫_ℝ) =ᶠ[𝓝 param] fun _ => (1 : ℝ) := by
      filter_upwards [opened.mem_nhds hp] with y hy
      rw [real_inner_self_eq_norm_sq, unit y hy, one_pow]
    have obs := derivative_of_local_constant ((dx param hp).inner ℝ (dx param hp)) eqn (axis idx)
    change ⟪blockMap (chart param), blockMap (first chart param idx)⟫_ℝ +
      ⟪blockMap (first chart param idx), blockMap (chart param)⟫_ℝ = 0 at obs
    rwa [real_inner_comm (blockMap (first chart param idx)) (blockMap (chart param)), add_self_eq_zero] at obs
  refine ⟨tangent base mem, ?_⟩
  intro row col
  have dt := blockMap.hasFDerivAt.comp base (first_differentiableAt (smoothChart.contDiffAt (opened.mem_nhds mem)) col).hasFDerivAt
  have obs := derivative_of_local_constant (dt.inner ℝ (dx base mem))
    (Filter.mem_of_superset (opened.mem_nhds mem) (fun param hp => tangent param hp col)) (axis row)
  exact (add_comm _ _).trans obs

end Cartan.Round
