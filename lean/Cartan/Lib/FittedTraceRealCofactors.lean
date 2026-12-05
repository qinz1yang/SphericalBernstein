import Cartan.Lib.FittedTraceCofactorFrame
import Cartan.Lib.FittedTraceSourceCoordinates
import Cartan.Lib.MovingCofactorRealSlice

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.FittedTraceRealCofactors

open FittedTraceCofactorFrame FoldedMeridianCofactor

def axisScale (radius : ℝ) (axis : Fin 2) := if axis = 0 then 1 else radius

def tangent (points : Field (Vec 4)) (beta label : ℝ) (axis : Fin 2) :=
  (axisScale (Real.sin beta) axis)⁻¹ • derivAxis axis points beta label

def secondJet (points : Field (Vec 4)) (beta label : ℝ) (first second : Fin 2) :=
  ((axisScale (Real.sin beta) first)⁻¹ * (axisScale (Real.sin beta) second)⁻¹) •
    derivAxis first (derivAxis second points) beta label

def coneNormal (points : Field (Vec 4)) (beta label : ℝ) :=
  areaNormal (points beta label) (tangent points beta label 0) (tangent points beta label 1)

def contraction (param : ℝ) (point normal : Vec 4) (velocity : Fin 2 → Vec 4) (jets : Fin 2 → Fin 2 → Vec 4) :=
  ∑ first, ∑ second, minorWeight param point velocity first second * ⟪normal,jets first second⟫_ℝ

def defect (param : ℝ) (points : Field (Vec 4)) (beta label : ℝ) :=
  let point := points beta label
  let normal := coneNormal points beta label
  (contraction param point normal (tangent points beta label) (secondJet points beta label) / weightedNormalSq param normal -
    (∑ index, gap normal.ofLp index / gap point.ofLp index) - 3 * normal 2 / point 2) / ‖normal‖

private def embedVec : Vec 4 →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun slot => Complex.ofRealCLM.comp (EuclideanSpace.proj slot)

private def retractVec : (Fin 4 → ℂ) →L[ℝ] Vec 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun slot => Complex.reCLM.comp (ContinuousLinearMap.proj slot))

private theorem embed_deriv (field : ℝ → Vec 4) (arg : ℝ) :
    deriv (fun value => embedVec (field value)) arg = embedVec (deriv field arg) := by
  by_cases ht : DifferentiableAt ℝ field arg
  · exact (embedVec.hasFDerivAt.comp_hasDerivAt arg ht.hasDerivAt).deriv
  · have hn : ¬ DifferentiableAt ℝ (fun value => embedVec (field value)) arg :=
      fun h => ht (retractVec.differentiableAt.comp arg h)
    rw [deriv_zero_of_not_differentiableAt ht, deriv_zero_of_not_differentiableAt hn, map_zero]

private theorem embed_axis (field : Field (Vec 4)) (axis : Fin 2) (beta label : ℝ) :
    derivAxis axis (fun radial angular => embedVec (field radial angular)) beta label =
      embedVec (derivAxis axis field beta label) := by
  by_cases eq : axis = 0 <;> simp only [derivAxis, eq, ↓reduceIte] <;> apply embed_deriv

private theorem embed_axis_fun (field : Field (Vec 4)) (axis : Fin 2) :
    derivAxis axis (fun radial angular => embedVec (field radial angular)) =
      fun radial angular => embedVec (derivAxis axis field radial angular) := funext₂ (embed_axis field axis)

private theorem ray_eq (data : MovingData) (param : ℝ) : rawRay data.base data.seed data.profile param =
    fun beta label => embedVec (compactPoint data param beta label) := by
  funext beta label slot
  change _ = (((rawRay data.base data.seed data.profile param beta label slot).re : ℝ) : ℂ)
  apply Complex.ext
  · rfl
  · exact Complex.conj_eq_iff_im.mp (MovingCofactorRealSlice.ray_real data param beta label slot)

private def cols (base : Vec 4) (vel : Fin 2 → Vec 4) := ![embedVec base, embedVec (vel 0), embedVec (vel 1)]

private theorem cols_eq (points : Field (Vec 4)) (beta label : ℝ) :
    rawColumns (fun radial angular => embedVec (points radial angular)) beta label =
      cols (points beta label) (tangent points beta label) := by
  funext row slot
  fin_cases row
  · rfl
  · change derivAxis 0 (fun radial angular => embedVec (points radial angular)) beta label slot = embedVec ((1 : ℝ)⁻¹ • derivAxis 0 points beta label) slot
    rw [embed_axis, inv_one, one_smul]
  · change derivAxis 1 (fun radial angular => embedVec (points radial angular)) beta label slot / (Real.sin beta : ℂ) = _
    rw [embed_axis]
    change ((derivAxis 1 points beta label slot : ℝ) : ℂ) / (Real.sin beta : ℂ) =
      (((Real.sin beta)⁻¹ * derivAxis 1 points beta label slot : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem ext_cast (base : Vec 4) (vel : Fin 2 → Vec 4) (slot : Fin 4) : exteriorNormal (cols base vel) slot =
    ((areaNormal base (vel 0) (vel 1) slot : ℝ) : ℂ) := by
  let realCols := ![base.ofLp, (vel 0).ofLp, (vel 1).ofLp]
  have eqn (row : Fin 3) (index : Fin 4) : cols base vel row index = ((realCols row index : ℝ) : ℂ) := by
    fin_cases row <;> rfl
  change exteriorNormal (cols base vel) slot = ((exteriorNormal realCols slot : ℝ) : ℂ)
  simp [exteriorNormal, Matrix.det_fin_three, eqn]

private theorem minor_cast (param : ℝ) (base : Vec 4) (vel : Fin 2 → Vec 4) (first second : Fin 2) :
    weightedCofactor (cols base vel) param first second = (minorWeight param base vel first second : ℂ) := by
  have zero (axis : Fin 2) : axis.succ.succAbove 0 = 0 := by fin_cases axis <;> decide
  have rest (axis : Fin 2) (slot : Fin 4) : cols base vel (axis.succ.succAbove 1) slot =
      ((vel (opposite axis) slot : ℝ) : ℂ) := by fin_cases axis <;> rfl
  have baseEq (slot : Fin 4) : cols base vel 0 slot = (base slot : ℂ) := rfl
  simp only [weightedCofactor, zero, rest, baseEq, minorWeight, wedgePair, wedgeEntry]
  push_cast
  simp only [apply_ite, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub]

private theorem gap_cast (vec : Vec 4) (index : Fin 3) : gap (embedVec vec) index = ((gap vec.ofLp index : ℝ) : ℂ) := by
  fin_cases index <;> simp [gap, embedVec, Complex.ofRealHom_eq_coe]

private theorem unstrip {oddFactor axial strip height weight norm contractionTerm : ℝ}
    (point normal : Fin 3 → ℝ) (ho : oddFactor ≠ 0) (ha : axial ≠ 0) (hs : strip ≠ 0) (hh : height ≠ 0)
    (hw : weight ≠ 0) (hn : norm ≠ 0) (hg : ∀ index, point index ≠ 0) (axNormal : ℝ) :
    let cubic := (∏ index, point index) / strip
    let orbit := (∑ index, normal index * ∏ other ∈ Finset.univ.erase index, point other) / strip
    oddFactor * (((height / axial * (cubic * contractionTerm - weight * orbit) -
      3 * cubic * weight * axNormal / axial) / oddFactor) / (height / axial * norm * weight * cubic)) =
    (contractionTerm / weight - (∑ index, normal index / point index) - 3 * axNormal / height) / norm := by
  have prodNZ : (∏ index, point index) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun index _ => hg index)
  have ratio : (∑ index, normal index * ∏ other ∈ Finset.univ.erase index, point other) =
      (∑ index, normal index / point index) * (∏ index, point index) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro index _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ index)]
    field_simp [hg index]
  dsimp only
  rw [ratio]
  field_simp
  <;> ring

theorem stripped_eq {data : MovingData} {param beta label : ℝ} (tube : Folded.BufferedTube data param)
    (inside : interior beta label) (weightNZ : weightedNormalSq param (coneNormal (compactPoint data param) beta label) ≠ 0)
    (normNZ : ‖coneNormal (compactPoint data param) beta label‖ ≠ 0) :
    √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) * strippedTrace data param (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2) =
      defect param (compactPoint data param) beta label := by
  let points := compactPoint data param
  let point := points beta label
  let vel := tangent points beta label
  let normal := coneNormal points beta label
  let weight := weightedNormalSq param normal
  let contr := contraction param point normal vel (secondJet points beta label)
  let radius := Real.sin beta
  let oddFactor := radius * Real.sin (3 * label)
  let strip := radius ^ 3 * Real.cos (3 * label)
  let cubic := (∏ index, gap point.ofLp index) / strip
  let orbit := (∑ index, gap normal.ofLp index * ∏ other ∈ Finset.univ.erase index, gap point.ofLp other) / strip
  let axial := Real.cos beta
  let divider := point 2 / axial * ‖normal‖ * weight * cubic
  let num := (point 2 / axial * (cubic * contr - weight * orbit) - 3 * cubic * weight * normal 2 / axial) / oddFactor
  have hb := FittedTraceSourceCoordinates.sine_data inside.1
  have angle : 3 * label ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [inside.2.1],by linarith [inside.2.2]⟩
  have hz := FittedTraceSourceCoordinates.sine_data angle
  have lab : Real.arcsin (√(Real.sin (3 * label) ^ 2)) / 3 = label := by rw [hz.2.2]; ring
  have jac : (∑ slot : Fin 4, normal slot ^ 2) = ‖normal‖ ^ 2 := by
    rw [Fin.sum_univ_four,FoldedSlice.norm4_sq]
  have nc (slot : Fin 4) : exteriorNormal (cols point vel) slot = (normal slot : ℂ) := ext_cast point vel slot
  have nfun : exteriorNormal (cols point vel) = embedVec normal := funext nc
  have wcast : (∑ slot : Fin 4, (if slot = 2 then (param : ℂ) else 1) * exteriorNormal (cols point vel) slot ^ 2) = (weight : ℂ) := by
    simp only [nc, weight, weightedNormalSq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, apply_ite, Complex.ofReal_one]
  have jcast : (∑ slot : Fin 4, exteriorNormal (cols point vel) slot ^ 2) = ((‖normal‖ ^ 2 : ℝ) : ℂ) := by
    rw [← jac]; simp [nc]
  have scaleCast (axis : Fin 2) : (if axis = 0 then 1 else (radius : ℂ)) = (axisScale radius axis : ℂ) := by
    split <;> simp [axisScale, *]
  have dot (vec : Vec 4) : (∑ slot : Fin 4, (normal slot : ℂ) * embedVec vec slot) = (⟪normal,vec⟫_ℝ : ℂ) := by
    simp [Fin.sum_univ_four, FoldedSlice.inner4, embedVec]
  have cc : (∑ first : Fin 2, ∑ second : Fin 2, weightedCofactor (cols point vel) param first second *
      (∑ slot : Fin 4, exteriorNormal (cols point vel) slot * embedVec (derivAxis first (derivAxis second points) beta label) slot) /
      (if first = 0 then 1 else (radius : ℂ)) / (if second = 0 then 1 else (radius : ℂ))) = (contr : ℂ) := by
    simp only [nc, dot, minor_cast, scaleCast, contr, contraction, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro first _
    apply Finset.sum_congr rfl; intro second _
    simp [secondJet, real_inner_smul_right, radius, div_eq_mul_inv]; ring
  have fields : strippedTrace data param (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2) = num / divider := by
    simp only [strippedTrace, cofactorFields, hb.2.2, lab, ray_eq, cols_eq, embed_axis_fun]
    rw [cc, wcast, jcast]
    rw [nfun]
    simp only [gap_cast, show ∀ (vec : Vec 4) slot, embedVec vec slot = (vec slot : ℂ) from fun _ _ => rfl,
      ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have os : √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) = oddFactor := by
    rw [← mul_pow, Real.sqrt_sq (mul_pos hb.1 hz.1).le]
  rw [fields, os]
  have hp := FittedTraceSourceCoordinates.point_data tube inside
  exact unstrip _ _ (mul_pos hb.1 hz.1).ne' (Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1.1,Real.pi_pos],inside.1.2⟩).ne'
    (mul_pos (pow_pos hb.1 3) (Real.cos_pos_of_mem_Ioo ⟨by linarith [angle.1, Real.pi_pos], angle.2⟩)).ne'
    hp.1.ne' weightNZ normNZ hp.2 _

end Cartan.FittedTraceRealCofactors
