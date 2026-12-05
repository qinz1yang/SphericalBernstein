import Cartan.Lib.RoundConstraintJets

noncomputable section

open Filter Cartan.Round
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.PatchJets

variable {dim : ℕ} {base : Space dim} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem differentiable_near {field : E → F} {point : E} (smooth : ContDiffAt ℝ ∞ field point) :
    ∀ᶠ vec in 𝓝 point, DifferentiableAt ℝ field vec :=
  ((smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono (fun _ hs => hs.differentiableAt_one)

theorem first_congr {left right : Space dim → E} (eqNear : left =ᶠ[𝓝 base] right) (idx : Fin dim) :
    first left base idx = first right base idx := by rw [first, eqNear.fderiv_eq]; rfl

theorem second_congr {left right : Space dim → E} (eqNear : left =ᶠ[𝓝 base] right) (row col : Fin dim) :
    second left base row col = second right base row col :=
  first_congr (eqNear.eventuallyEq_nhds.mono (fun _ h => first_congr h col)) row

theorem first_linear (linear : E →L[ℝ] F) {field : Space dim → E} (smooth : DifferentiableAt ℝ field base)
    (idx : Fin dim) : first (linear ∘ field) base idx = linear (first field base idx) :=
  DFunLike.congr_fun (linear.hasFDerivAt.comp base smooth.hasFDerivAt).fderiv (axis idx)

theorem second_linear (linear : E →L[ℝ] F) {field : Space dim → E} (smooth : ContDiffAt ℝ ∞ field base)
    (row col : Fin dim) : second (linear ∘ field) base row col = linear (second field base row col) := by
  have near := differentiable_near smooth
  exact (first_congr (near.mono (fun _ h => first_linear linear h col)) row).trans
    (first_linear linear (first_differentiableAt smooth col) row)

theorem first_comp {field : Space dim → E} {outer : E → F} (hf : DifferentiableAt ℝ field base)
    (hg : DifferentiableAt ℝ outer (field base)) (idx : Fin dim) :
    first (outer ∘ field) base idx = fderiv ℝ outer (field base) (first field base idx) :=
  DFunLike.congr_fun (hg.hasFDerivAt.comp base hf.hasFDerivAt).fderiv (axis idx)

theorem second_comp {field : Space dim → E} {outer : E → F} (hf : ContDiffAt ℝ ∞ field base)
    (hg : ContDiffAt ℝ ∞ outer (field base)) (row col : Fin dim) :
    second (outer ∘ field) base row col = fderiv ℝ outer (field base) (second field base row col) +
      fderiv ℝ (fderiv ℝ outer) (field base) (first field base row) (first field base col) := by
  have nearG : ∀ᶠ coord in 𝓝 base, DifferentiableAt ℝ outer (field coord) := hf.continuousAt (differentiable_near hg)
  have near : (fun coord => first (outer ∘ field) coord col) =ᶠ[𝓝 base]
      fun coord => fderiv ℝ outer (field coord) (first field coord col) := by
    filter_upwards [differentiable_near hf, nearG] with coord hc hout
    exact first_comp hc hout col
  have dfield := (hf.differentiableAt (by simp)).hasFDerivAt
  have dgrad := ((hg.fderiv_right (m := 1) (by simp)).differentiableAt_one).hasFDerivAt
  have rule := ((dgrad.comp base dfield).clm_apply (first_differentiableAt hf col).hasFDerivAt).fderiv
  exact (first_congr near row).trans (DFunLike.congr_fun rule (axis row))

theorem first_scale {scale : Space dim → ℝ} {field : Space dim → E} (hs : DifferentiableAt ℝ scale base)
    (hf : DifferentiableAt ℝ field base) (idx : Fin dim) : first (fun coord => scale coord • field coord) base idx =
      scale base • first field base idx + first scale base idx • field base :=
  DFunLike.congr_fun (hs.hasFDerivAt.smul hf.hasFDerivAt).fderiv (axis idx)

theorem second_scale {scale : Space dim → ℝ} {field : Space dim → E} (hs : ContDiffAt ℝ ∞ scale base)
    (hf : ContDiffAt ℝ ∞ field base) (row col : Fin dim) : second (fun coord => scale coord • field coord) base row col =
      (scale base • second field base row col + first scale base row • first field base col) +
      (first scale base col • first field base row + second scale base row col • field base) := by
  have near : (fun coord => first (fun param => scale param • field param) coord col) =ᶠ[𝓝 base]
      fun coord => scale coord • first field coord col + first scale coord col • field coord := by
    filter_upwards [differentiable_near hs, differentiable_near hf] with coord hsc hvec
    exact first_scale hsc hvec col
  have leftRule := (hs.differentiableAt (by simp)).hasFDerivAt.smul (first_differentiableAt hf col).hasFDerivAt
  have rightRule := (first_differentiableAt hs col).hasFDerivAt.smul (hf.differentiableAt (by simp)).hasFDerivAt
  exact (first_congr near row).trans (DFunLike.congr_fun (leftRule.add rightRule).fderiv (axis row))

theorem second_hessian {field : Space dim → E} (smooth : ContDiffAt ℝ ∞ field base) (row col : Fin dim) :
    second field base row col = fderiv ℝ (fderiv ℝ field) base (axis row) (axis col) := by
  have dh := (smooth.fderiv_right (m := 1) (by simp)).differentiableAt_one
  unfold second first
  rw [fderiv_clm_apply dh (differentiableAt_const _)]
  simp

theorem second_add {left right : Space dim → E} (hl : ContDiffAt ℝ ∞ left base)
    (hr : ContDiffAt ℝ ∞ right base) (row col : Fin dim) :
    second (fun coord => left coord + right coord) base row col = second left base row col + second right base row col := by
  have near : (fun coord => first (fun param => left param + right param) coord col) =ᶠ[𝓝 base]
      fun coord => first left coord col + first right coord col := by
    filter_upwards [differentiable_near hl, differentiable_near hr] with coord hleft hright
    exact DFunLike.congr_fun (hleft.hasFDerivAt.add hright.hasFDerivAt).fderiv (axis col)
  exact (first_congr near row).trans (DFunLike.congr_fun ((first_differentiableAt hl col).hasFDerivAt.add
    (first_differentiableAt hr col).hasFDerivAt).fderiv (axis row))

end Cartan.PatchJets
