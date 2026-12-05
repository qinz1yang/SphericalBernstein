import Cartan.Lib.RoundMeanOrthonormalTrace
import Cartan.Lib.RoundNormalAreaCoordinates
import Cartan.Lib.NormalGraphJacobi
import Cartan.Lib.RoundSecondDerivativeRules
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.NormalGraphTraceTransport

open Round

variable {dim amb : ℕ} {base : Vec dim}

def oriented (chart : Vec dim → Vec amb) (base : Vec dim) (ray : Vec amb) : ℝ :=
  let perpendicular := ray - tangentPart chart base ray
  mean chart base (‖perpendicular‖⁻¹ • perpendicular)

theorem oriented_germ {left right : Vec dim → Vec amb} (same : left =ᶠ[𝓝 base] right) (ray : Vec amb) :
    oriented left base ray = oriented right base ray := by
  have firsts := funext (PatchJets.first_congr same)
  have seconds := funext fun row => funext (PatchJets.second_congr same row)
  have forms (vec : Vec amb) : secondForm left base vec = secondForm right base vec := by
    ext row col
    simp only [secondForm, seconds]
  simp only [oriented, mean, shape, forms, NormalTube.metric_congr firsts, NormalTube.tangentPart_congr firsts]

private theorem tangent_in_range (chart : Vec dim → Vec amb) (base : Vec dim) (ray : Vec amb) :
    tangentPart chart base ray ∈ LinearMap.range (fderiv ℝ chart base).toLinearMap := by
  apply Submodule.sum_mem
  intro index _
  exact Submodule.smul_mem _ _ ⟨axis index, rfl⟩

private theorem perpendicular {chart : Vec dim → Vec amb} (rank : Function.Injective (fderiv ℝ chart base))
    (ray : Vec amb) (direction : Vec dim) :
    ⟪fderiv ℝ chart base direction, ray - tangentPart chart base ray⟫_ℝ = 0 := by
  have det := isUnit_iff_ne_zero.mpr (Angular.metric_det_pos rank).ne'
  rw [← derivative_frame_expansion (fderiv ℝ chart base) direction, sum_inner]
  apply Finset.sum_eq_zero
  intro index _
  change ⟪direction index • first chart base index, ray - tangentPart chart base ray⟫_ℝ = 0
  rw [real_inner_smul_left, inner_sub_right, ← real_inner_comm (first chart base index) (tangentPart chart base ray),
    NormalTube.inner_tangentPart_first chart base det ray index]
  ring

private theorem projection_eq {left right : Vec dim → Vec amb} {source target : Vec dim}
    (rankLeft : Function.Injective (fderiv ℝ left source)) (rankRight : Function.Injective (fderiv ℝ right target))
    (ranges : LinearMap.range (fderiv ℝ left source).toLinearMap = LinearMap.range (fderiv ℝ right target).toLinearMap)
    (ray : Vec amb) : tangentPart left source ray = tangentPart right target ray := by
  let diff := tangentPart left source ray - tangentPart right target ray
  have member : diff ∈ LinearMap.range (fderiv ℝ left source).toLinearMap :=
    Submodule.sub_mem _ (tangent_in_range ..) (ranges.symm ▸ tangent_in_range ..)
  have member' : diff ∈ LinearMap.range (fderiv ℝ right target).toLinearMap := ranges ▸ member
  obtain ⟨vel, leftEq⟩ := member
  obtain ⟨speed, rightEq⟩ := member'
  have lhs := perpendicular rankLeft ray vel
  have rhs := perpendicular rankRight ray speed
  change fderiv ℝ left source vel = diff at leftEq
  change fderiv ℝ right target speed = diff at rightEq
  rw [leftEq, inner_sub_right] at lhs
  rw [rightEq, inner_sub_right] at rhs
  suffices diff = 0 from sub_eq_zero.mp this
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪diff, tangentPart left source ray - tangentPart right target ray⟫_ℝ = 0
  rw [inner_sub_right]
  linarith

theorem mean_frame_two {chart : Vec dim → Vec amb} (reg : ContDiffAt ℝ 2 chart base) (normal : Vec amb)
    (frame : Fin dim → Vec dim) (orth : Orthonormal ℝ (fun index => fderiv ℝ chart base (frame index))) :
    mean chart base normal = ∑ index, ⟪fderiv ℝ (fderiv ℝ chart) base (frame index) (frame index), normal⟫_ℝ := by
  classical
  let tangent := fderiv ℝ chart base
  let coords : Square dim := fun row col => frame col row
  have metricEq : coordsᵀ * metric chart base * coords = 1 := by
    have eq := form_matrix_in_frame frame ((innerSL ℝ).bilinearComp tangent tangent)
    change (fun row col => ⟪tangent (frame row), tangent (frame col)⟫_ℝ : Square dim) = _ at eq
    exact eq.symm.trans (Matrix.ext fun row col => (orthonormal_iff_ite.mp orth row col).trans Matrix.one_apply.symm)
  have reverse := (Matrix.mul_eq_one_comm_of_card_eq (Fin dim) (Fin dim) ℝ rfl).mp metricEq
  have inverse : (metric chart base)⁻¹ = coords * coordsᵀ := Matrix.inv_eq_left_inv (by simpa [Matrix.mul_assoc] using reverse)
  let form := ((innerSL ℝ normal).postcomp (Vec dim)).comp (fderiv ℝ (fderiv ℝ chart) base)
  have entries : Matrix.of (fun row col => form (axis row) (axis col)) = secondForm chart base normal := by
    ext row col
    rw [secondForm, NormalTube.second_eq_fderiv2 reg]
    exact real_inner_comm _ normal
  rw [mean, shape, inverse, ← Matrix.trace_mul_cycle coordsᵀ (secondForm chart base normal) coords]
  have matrixEq := form_matrix_in_frame frame form
  rw [entries] at matrixEq
  rw [← matrixEq]
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ normal

private theorem hessian_comp {chart : Vec dim → Vec amb} {coord : Vec dim → Vec dim}
    (regular : ContDiffAt ℝ 2 chart (coord base)) (changeReg : ContDiffAt ℝ 2 coord base)
    (vel : Vec dim) : fderiv ℝ (fderiv ℝ (chart ∘ coord)) base vel vel =
      fderiv ℝ chart (coord base) (fderiv ℝ (fderiv ℝ coord) base vel vel) +
      fderiv ℝ (fderiv ℝ chart) (coord base) (fderiv ℝ coord base vel) (fderiv ℝ coord base vel) := by
  have diff := fun {size : ℕ} {loc : Vec size} {target : Type} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {field : Vec size → target} (reg : ContDiffAt ℝ 2 field loc) => (reg.of_le (show (1:ℕ∞ω) ≤ 2 by decide)).eventually (by simp)
  have near : fderiv ℝ (chart ∘ coord) =ᶠ[𝓝 base] fun x => (fderiv ℝ chart (coord x)).comp (fderiv ℝ coord x) := by
    filter_upwards [diff changeReg, changeReg.continuousAt (diff regular)] with x hx hy
    exact fderiv_comp x hy.differentiableAt_one hx.differentiableAt_one
  have dc := ((regular.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt).comp base
    (changeReg.differentiableAt (by decide)).hasFDerivAt
  have dt := (changeReg.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt
  exact congrArg (fun op : Vec dim →L[ℝ] Vec dim →L[ℝ] Vec amb => op vel vel)
    (near.fderiv_eq.trans (dc.clm_comp dt).fderiv)

theorem oriented_reparam {chart : Vec dim → Vec amb} {coord : Vec dim → Vec dim}
    (regular : ContDiffAt ℝ 2 chart (coord base)) (changeReg : ContDiffAt ℝ 2 coord base)
    (rank : Function.Injective (fderiv ℝ chart (coord base)))
    (changeRank : Function.Injective (fderiv ℝ coord base)) (ray : Vec amb) :
    oriented (chart ∘ coord) base ray = oriented chart (coord base) ray := by
  let deriv := fderiv ℝ coord base
  have onto : Function.Surjective deriv := (LinearMap.injective_iff_surjective (f := deriv.toLinearMap)).mp changeRank
  have compEq := fderiv_comp base (regular.differentiableAt (by decide)) (changeReg.differentiableAt (by decide))
  have compRank : Function.Injective (fderiv ℝ (chart ∘ coord) base) := compEq ▸ rank.comp changeRank
  have ranges : LinearMap.range (fderiv ℝ (chart ∘ coord) base).toLinearMap =
      LinearMap.range (fderiv ℝ chart (coord base)).toLinearMap := by
    rw [compEq]
    ext vec
    exact ⟨fun ⟨v, eq⟩ => ⟨deriv v, eq⟩, fun ⟨v, eq⟩ => (onto v).elim fun w hw =>
      ⟨w, (congrArg (fderiv ℝ chart (coord base)) hw).trans eq⟩⟩
  let perp := ray - tangentPart chart (coord base) ray
  let normal := ‖perp‖⁻¹ • perp
  have annihilate (v : Vec dim) : ⟪fderiv ℝ chart (coord base) v, normal⟫_ℝ = 0 := by
    simp only [normal, perp, real_inner_smul_right, perpendicular rank, mul_zero]
  unfold oriented
  rw [projection_eq compRank rank ranges]
  obtain ⟨frame, orth⟩ := exists_orthonormal_chart_frame compRank
  have orth' : Orthonormal ℝ (fun index => fderiv ℝ chart (coord base) (deriv (frame index))) := by
    rw [compEq] at orth
    exact orth
  rw [mean_frame_two (regular.comp base changeReg) normal frame orth,
    mean_frame_two regular normal (deriv ∘ frame) orth']
  apply Finset.sum_congr rfl
  intro index _
  rw [hessian_comp regular changeReg, inner_add_left, annihilate, zero_add]
  rfl

end Cartan.NormalGraphTraceTransport
