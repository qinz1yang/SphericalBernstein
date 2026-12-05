import Cartan.Lib.AxialStretchCoordinates
import Cartan.Lib.RoundSecondDerivativeRules

noncomputable section

open Cartan.Round Cartan.PatchJets Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.AxialStretch

variable {dim size : ℕ}

private theorem norm_first_mul {field : Space size → Space dim} {base : Space size}
    (hf : DifferentiableAt ℝ field base) (nonzero : field base ≠ 0) (idx : Fin size) :
    ‖field base‖ * first (fun coord => ‖field coord‖) base idx = ⟪field base, first field base idx⟫_ℝ := by
  have dn := (hf.norm ℝ nonzero).hasFDerivAt
  have ds := hf.hasFDerivAt.norm_sq
  have eqn := (dn.mul dn).fderiv.symm.trans (by simpa only [Pi.mul_def, pow_two] using ds.fderiv)
  have eqv := DFunLike.congr_fun eqn (axis idx)
  change ‖field base‖ * first (fun coord => ‖field coord‖) base idx + ‖field base‖ * first (fun coord => ‖field coord‖) base idx =
    (2 : ℕ) • ⟪field base, first field base idx⟫_ℝ at eqv
  rw [two_smul] at eqv
  linarith

theorem positive_norm_jets {field : Space size → Space dim} {base : Space size} {direction : Space dim}
    {radius : ℝ} (smooth : ContDiffAt ℝ ∞ field base) (pos : 0 < radius)
    (unit : ‖direction‖ = 1) (center : field base = radius • direction) :
    (∀ idx, first (fun coord => ‖field coord‖) base idx = ⟪direction, first field base idx⟫_ℝ) ∧
    ∀ row col, second (fun coord => ‖field coord‖) base row col = ⟪direction, second field base row col⟫_ℝ +
      (⟪first field base row, first field base col⟫_ℝ -
        ⟪direction, first field base row⟫_ℝ * ⟪direction, first field base col⟫_ℝ) / radius := by
  let len := fun coord => ‖field coord‖
  have hlen : len base = radius := by simp [len, center, norm_smul, Real.norm_eq_abs, unit, pos.le]
  have nz : field base ≠ 0 := norm_pos_iff.mp (show 0 < len base from hlen ▸ pos)
  have hdiff := smooth.differentiableAt (by simp)
  have hs : ContDiffAt ℝ ∞ len base := smooth.norm ℝ nz
  have firstEq (idx) : first len base idx = ⟪direction, first field base idx⟫_ℝ := by
    have obs := norm_first_mul hdiff nz idx
    change len base * _ = _ at obs
    rw [hlen, center, real_inner_smul_left] at obs
    exact mul_left_cancel₀ pos.ne' obs
  refine ⟨firstEq, ?_⟩
  intro row col
  have near : (fun coord => len coord * first len coord col) =ᶠ[𝓝 base]
      fun coord => ⟪field coord, first field coord col⟫_ℝ := by
    filter_upwards [differentiable_near smooth, smooth.continuousAt.eventually_ne nz] with coord diff nonzero
    exact norm_first_mul diff nonzero col
  have dl := (hs.differentiableAt (by simp)).hasFDerivAt.mul (first_differentiableAt hs col).hasFDerivAt
  have dr := hdiff.hasFDerivAt.inner ℝ (first_differentiableAt smooth col).hasFDerivAt
  have obs := DFunLike.congr_fun (dl.fderiv.symm.trans (near.fderiv_eq.trans dr.fderiv)) (axis row)
  change len base * second len base row col + first len base col * first len base row =
    ⟪field base, second field base row col⟫_ℝ + ⟪first field base row, first field base col⟫_ℝ at obs
  rw [hlen, firstEq, firstEq, center, real_inner_smul_left] at obs
  change second len base row col = _
  field_simp
  linarith

def orbitForm (direction : Space dim) : LinearMap.BilinForm ℝ (Space (dim + 6)) :=
  let component := (innerₗ _ direction).comp (front dim).toLinearMap
  (innerₗ (Space dim)).compl₁₂ (front dim).toLinearMap (front dim).toLinearMap - component.smulRight component

theorem orbitForm_apply (direction : Space dim) (left right : Space (dim + 6)) :
    orbitForm direction left right = ⟪front dim left, front dim right⟫_ℝ -
      ⟪direction, front dim left⟫_ℝ * ⟪direction, front dim right⟫_ℝ := rfl

def orbitRadius (scale height : ℝ) := (Cartan.Axial.dilationLength scale height)⁻¹ * (height / Real.sqrt scale)

theorem front_liftPoint (scale : ℝ) (point : Space 7) (direction : Space dim) :
    front dim (Cartan.Axial.liftPoint scale point direction) = orbitRadius scale (axial point) • direction := by
  rw [Cartan.Axial.liftPoint, map_smul, front_join, smul_smul, orbitRadius]

def axisLine (scale : ℝ) : ℝ →L[ℝ] Space 7 := (ContinuousLinearMap.id ℝ ℝ).smulRight (Real.sqrt scale • axialAxis)

private theorem collapse_decomp (scale : ℝ) (field : Space size → Space (dim + 6)) :
    collapse dim scale ∘ field = fun coord => ((includeHorizontal.comp (back dim)) ∘ field) coord +
      (axisLine scale ∘ fun param => ‖front dim (field param)‖) coord := by
  funext coord
  simp only [Function.comp_apply, collapse, axisLine, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_comm]

theorem collapse_jets {field : Space size → Space (dim + 6)} {scale radius : ℝ} {base : Space size}
    {direction : Space dim} (smooth : ContDiffAt ℝ ∞ field base) (pos : 0 < radius) (unit : ‖direction‖ = 1)
    (atBase : front dim (field base) = radius • direction) :
    ContDiffAt ℝ ∞ (collapse dim scale ∘ field) base ∧
    (∀ idx, first (collapse dim scale ∘ field) base idx = collapseLinear scale direction (first field base idx)) ∧
    ∀ row col, second (collapse dim scale ∘ field) base row col = collapseLinear scale direction (second field base row col) +
      (Real.sqrt scale / radius * orbitForm direction (first field base row) (first field base col)) • axialAxis := by
  let block := front dim ∘ field
  have blockSmooth : ContDiffAt ℝ ∞ block base := (front dim).contDiff.contDiffAt.comp base smooth
  have nz : block base ≠ 0 := by
    change front dim (field base) ≠ 0
    rw [atBase]; exact smul_ne_zero pos.ne' (norm_ne_zero_iff.mp (unit ▸ one_ne_zero))
  have normSmooth := blockSmooth.norm ℝ nz
  have horiz := (includeHorizontal.comp (back dim)).contDiff.contDiffAt.comp base smooth
  have vert := (axisLine scale).contDiff.contDiffAt.comp base normSmooth
  have jets := positive_norm_jets blockSmooth pos unit atBase
  rw [collapse_decomp]
  refine ⟨horiz.add vert, ?_, ?_⟩
  · intro idx
    trans first ((includeHorizontal.comp (back dim)) ∘ field) base idx + first (axisLine scale ∘ fun coord => ‖block coord‖) base idx
    · exact DFunLike.congr_fun ((horiz.differentiableAt (by simp)).hasFDerivAt.add
        (vert.differentiableAt (by simp)).hasFDerivAt).fderiv (axis idx)
    rw [first_linear _ (smooth.differentiableAt (by simp)), first_linear _ (normSmooth.differentiableAt (by simp)), jets.1,
      show first block base idx = _ from first_linear (front dim) (smooth.differentiableAt (by simp)) idx, collapseLinear_apply]
    simp [axisLine, smul_smul, mul_comm]
  · intro row col
    trans second ((includeHorizontal.comp (back dim)) ∘ field) base row col +
      second (axisLine scale ∘ fun coord => ‖block coord‖) base row col
    · exact second_add horiz vert row col
    rw [second_linear _ smooth, second_linear _ normSmooth, jets.2, show second block base row col = _ from second_linear (front dim) smooth row col,
      show first block base row = _ from first_linear (front dim) (smooth.differentiableAt (by simp)) row,
      show first block base col = _ from first_linear (front dim) (smooth.differentiableAt (by simp)) col,
      collapseLinear_apply, orbitForm_apply]
    simp only [axisLine, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      smul_smul, add_assoc, ← add_smul]
    congr 2
    ring

end Cartan.AxialStretch
