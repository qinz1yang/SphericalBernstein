import Cartan.Lib.BindingDiskDensityDifferentials
import Cartan.Lib.DefiningFunctionMeanTrace

noncomputable section

open Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskEulerTrace

open BindingDiskGraphAlgebra BindingDiskDensityDifferentials BindingGateMatrixDisk Round

private def model (dim : ℕ) (height : Vec 5 → ℝ) (matrix : Vec 5) :=
  (volumeWeight dim matrix (height matrix) / √(lengthSq matrix (height matrix) (gradient height matrix))) •
    tilt matrix (height matrix) (gradient height matrix)

private theorem component_derivative {dim : ℕ} (large : 3 ≤ dim) {height : Vec 5 → ℝ} {matrix : Vec 5}
    (reg : ContDiffAt ℝ ∞ height matrix) (inside : 0 < radiusSq matrix (height matrix))
    (index : Fin 5) (direction : Vec 5) :
    let value := height matrix
    let slope := gradient height matrix
    let tangent := tilt matrix value slope
    let bend := fderiv ℝ (gradient height) matrix direction
    fderiv ℝ (fun x => (model dim height x) index) matrix direction =
      volumeWeight dim matrix value / √(lengthSq matrix value slope) *
      (bend index - ⟪matrix, bend⟫_ℝ * matrix index + radialPair matrix value slope * direction index -
        tangent index * ⟪tangent, bend⟫_ℝ / lengthSq matrix value slope -
        ((dim - 2 : ℕ) : ℝ) / radiusSq matrix value * tangent index * ⟪matrix + value • slope, direction⟫_ℝ) := by
  dsimp only
  let value := height matrix
  let slope := gradient height matrix
  let bend := fderiv ℝ (gradient height) matrix direction
  let pair := radialPair matrix value slope
  let tangent := tilt matrix value slope
  let len := √(lengthSq matrix value slope)
  let weight := volumeWeight dim matrix value
  let front := radiusSq matrix value
  have pos := lengthSq_pos inside slope
  have lenPos : 0 < len := Real.sqrt_pos.mpr pos
  have gradSmooth := smooth_gradient reg
  have diff : DifferentiableAt ℝ (fun x => (model dim height x) index) matrix := by
    change DifferentiableAt ℝ ((EuclideanSpace.proj index) ∘ model dim height) matrix
    apply (EuclideanSpace.proj (𝕜 := ℝ) index).differentiableAt.comp matrix
    unfold model volumeWeight lengthSq tilt radialPair
    have hr : 1 - ‖matrix‖ ^ 2 - height matrix ^ 2 ≠ 0 := inside.ne'
    have hl : 1 + ‖gradient height matrix‖ ^ 2 - (height matrix - ⟪matrix, gradient height matrix⟫_ℝ) ^ 2 ≠ 0 := pos.ne'
    have hn : √(1 + ‖gradient height matrix‖ ^ 2 - (height matrix - ⟪matrix, gradient height matrix⟫_ℝ) ^ 2) ≠ 0 := lenPos.ne'
    have hdiff := reg.differentiableAt (by simp)
    have gdiff := gradSmooth.differentiableAt (by simp)
    have n1 : DifferentiableAt ℝ (fun pos : Vec 5 => ‖pos‖ ^ 2) matrix := differentiableAt_id.norm_sq ℝ
    have n2 := gdiff.norm_sq ℝ
    have ip : DifferentiableAt ℝ (fun p => ⟪p, gradient height p⟫_ℝ) matrix := differentiableAt_id.inner ℝ gdiff
    fun_prop (disch := assumption)
  let line := fun t : ℝ => matrix + t • direction
  have origin : line 0 = matrix := by simp [line]
  have hm : HasDerivAt line direction 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add matrix
  have hv : HasDerivAt (height ∘ line) ⟪slope, direction⟫_ℝ 0 := by
    rw [inner_gradient_left]
    have deriv := (reg.differentiableAt (by simp)).hasFDerivAt
    rw [← origin] at deriv
    simpa only [origin] using deriv.comp_hasDerivAt 0 hm
  have hs : HasDerivAt (gradient height ∘ line) bend 0 := by
    have deriv := (gradSmooth.differentiableAt (by simp)).hasFDerivAt
    rw [← origin] at deriv
    exact (by simpa only [origin, bend] using deriv.comp_hasDerivAt 0 hm)
  have atLine : 0 < radiusSq (line 0) ((height ∘ line) 0) := by simpa [origin] using inside
  have dw := weight_derivative large hm hv atLine
  have dl := length_derivative hm hv hs atLine
  have da := hv.sub (hm.inner ℝ hs)
  have dt := hs.add (da.smul hm)
  have di := (EuclideanSpace.proj (𝕜 := ℝ) index).hasFDerivAt.comp_hasDerivAt 0 dt
  have calcDer := (dw.div dl (by simpa only [Function.comp_apply, origin] using lenPos.ne')).mul di
  have eqn := (diff.hasFDerivAt.hasLineDerivAt direction).unique (show HasDerivAt
    (fun t => model dim height (line t) index) _ 0 from calcDer)
  rw [eqn]
  have project (vec : Vec 5) : EuclideanSpace.proj index vec = vec index := rfl
  simp only [Function.comp_apply, origin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.div_apply,
    project, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change _ = weight / len * (bend index - ⟪matrix, bend⟫_ℝ * matrix index + pair * direction index -
    tangent index * ⟪tangent, bend⟫_ℝ / lengthSq matrix value slope -
    ((dim - 2 : ℕ) : ℝ) / front * tangent index * ⟪matrix + value • slope, direction⟫_ℝ)
  have comm : ⟪direction, slope⟫_ℝ = ⟪slope, direction⟫_ℝ := real_inner_comm _ _
  have lenSq : lengthSq matrix value slope = len ^ 2 := (Real.sq_sqrt pos.le).symm
  change (-(↑(dim - 2) : ℝ) * weight / front * (⟪matrix, direction⟫_ℝ + value * ⟪slope, direction⟫_ℝ) * len -
    weight * ((⟪slope, bend⟫_ℝ - pair * (⟪slope, direction⟫_ℝ - (⟪matrix, bend⟫_ℝ + ⟪direction, slope⟫_ℝ))) / len)) /
    len ^ 2 * tangent index + weight / len *
    (bend index + (pair * direction index + (⟪slope, direction⟫_ℝ - (⟪matrix, bend⟫_ℝ + ⟪direction, slope⟫_ℝ)) * matrix index)) = _
  rw [comm, lenSq]
  simp only [tangent, tilt, pair, inner_add_left, real_inner_smul_left]
  field_simp [lenPos.ne', inside.ne', show front ≠ 0 from inside.ne']
  <;> ring

theorem residual {dim : ℕ} (large : 3 ≤ dim) {height : Vec 5 → ℝ} {matrix : Vec 5}
    (reg : ContDiffAt ℝ ∞ height matrix) (inside : 0 < radiusSq matrix (height matrix)) :
    DivergenceJets.divergence (flux dim) height matrix -
      deriv (fun v => areaDensity dim matrix v (gradient height matrix)) (height matrix) =
    volumeWeight dim matrix (height matrix) * BindingDiskGraphAlgebra.graphTrace dim matrix
      (height matrix) (gradient height matrix) (fderiv ℝ (gradient height) matrix) := by
  let value := height matrix
  let slope := gradient height matrix
  let tangent := tilt matrix value slope
  let bend := fderiv ℝ (gradient height) matrix
  let front := radiusSq matrix value
  let len := √(lengthSq matrix value slope)
  let weight := volumeWeight dim matrix value
  let pair := radialPair matrix value slope
  let radial := matrix + value • slope
  have radCont : ContinuousAt (fun pos => radiusSq pos (height pos)) matrix :=
    (continuousAt_const.sub (continuousAt_id.norm.pow 2)).sub (reg.continuousAt.pow 2)
  have near : ∀ᶠ pos in 𝓝 matrix, 0 < radiusSq pos (height pos) := radCont.tendsto (Ioi_mem_nhds inside)
  have germ (index : Fin 5) : (fun pos => flux dim (DivergenceJets.firstJet height pos) index) =ᶠ[𝓝 matrix]
      fun pos => model dim height pos index := near.mono fun pos hp =>
    congrArg (fun vec : Vec 5 => vec index) (flux_formula dim pos (height pos) (gradient height pos) hp)
  have sum_coord (vec : Vec 5) (form : Vec 5 →L[ℝ] ℝ) : ∑ index, vec index * form (axis index) = form vec := by
    simpa [axis, EuclideanSpace.inner_single_right] using sum_inner_axis_mul form vec
  have sumB := sum_coord matrix ((innerSL ℝ matrix).comp bend)
  have sumT := sum_coord tangent ((innerSL ℝ tangent).comp bend)
  have sumR := sum_coord tangent (innerSL ℝ radial)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at sumB sumT sumR
  have derivEq := component_derivative large reg inside
  unfold DivergenceJets.divergence
  simp_rw [(germ _).fderiv_eq]
  rw [value_formula large _ _ _ inside]
  change (∑ index, fderiv ℝ (fun x => model dim height x index) matrix (axis index)) - _ = _
  simp_rw [derivEq]
  change (∑ index : Fin 5, weight / len * (bend (axis index) index - ⟪matrix, bend (axis index)⟫_ℝ * matrix index +
    pair * (axis index) index - tangent index * ⟪tangent, bend (axis index)⟫_ℝ / lengthSq matrix value slope -
    ((dim - 2 : ℕ) : ℝ) / front * tangent index * ⟪radial, axis index⟫_ℝ)) -
    (-((dim - 2 : ℕ) : ℝ) * weight / front * value * len - weight * pair / len) = _
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc (((dim - 2 : ℕ) : ℝ) / front), ← Finset.sum_div, ← Finset.mul_sum,
    mul_comm (⟪matrix, _⟫_ℝ) (matrix _), sumB, sumT, sumR]
  have diag (index : Fin 5) : axis index index = 1 := by simp [axis, EuclideanSpace.single_apply]
  simp only [diag, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have traceEq (index : Fin 5) : ⟪bend (axis index), axis index⟫_ℝ = bend (axis index) index := by
    simp [axis, EuclideanSpace.inner_single_right]
  have lenPos : 0 < len := Real.sqrt_pos.mpr (lengthSq_pos inside slope)
  have lenSq : len ^ 2 = lengthSq matrix value slope := Real.sq_sqrt (lengthSq_pos inside slope).le
  have cancel : value * len ^ 2 - ⟪radial, tangent⟫_ℝ = pair * front := lenSq ▸ weight_cancellation matrix value slope
  have dimEq : ((dim - 2 : ℕ) : ℝ) = (dim : ℝ) - 2 := Nat.cast_sub (by omega)
  simp only [BindingDiskGraphAlgebra.graphTrace, ← traceEq, real_inner_comm (bend matrix) matrix,
    real_inner_comm (bend tangent) tangent]
  change _ = weight * (((∑ index : Fin 5, ⟪bend (axis index), axis index⟫_ℝ) -
    ⟪bend matrix, matrix⟫_ℝ - ⟪bend tangent, tangent⟫_ℝ / lengthSq matrix value slope +
    (dim + 4 : ℝ) * pair) / len)
  rw [dimEq, ← lenSq, show ⟪radial, tangent⟫_ℝ = value * len ^ 2 - pair * front by linarith only [cancel]]
  have fne : front ≠ 0 := inside.ne'
  field_simp [lenPos.ne', fne]
  <;> ring

end Cartan.BindingDiskEulerTrace
