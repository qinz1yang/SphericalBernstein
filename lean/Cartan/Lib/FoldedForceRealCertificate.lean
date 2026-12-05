import Cartan.Lib.FoldedForceJetCalculus
import Cartan.Lib.MovingCofactorRealSlice

noncomputable section

namespace Cartan.FoldedForceRealCertificate

open Function Set FoldedForceRayAlgebra FoldedForceJetCalculus FoldedMeridianCofactor
open scoped InnerProductSpace ComplexConjugate

def complexify : Vec 4 →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun idx => Complex.ofRealCLM.comp (EuclideanSpace.proj idx)

theorem complexify_apply (point : Vec 4) (slot : Fin 4) : complexify point slot = (point slot : ℂ) := rfl

theorem real_ray (data : MovingData) (param : ℝ) : rawRay data.base data.seed data.profile param =
    fun beta label => complexify (compactPoint data param beta label) := by
  funext beta label idx
  apply Complex.ext
  · rfl
  · exact Complex.conj_eq_iff_im.mp (MovingCofactorRealSlice.ray_real data param beta label idx)

def realCols (jet : Jet) (radius : ℝ) : Fin 3 → Vec 4 := ![jet.point,jet.tangent 0,scaled jet radius 1]

theorem raw_cols {data : MovingData} {param beta label : ℝ}
    (reg : ContDiffAt ℝ 2 (uncurry (compactPoint data param)) (beta,label)) :
    rawColumns (rawRay data.base data.seed data.profile param) beta label = fun row =>
      complexify (realCols (jetAt (compactPoint data param) beta label) (Real.sin beta) row) := by
  rw [real_ray]
  funext row idx
  fin_cases row
  · rfl
  · exact congrFun (axis_map complexify (reg.differentiableAt (by decide)) 0) idx
  · change derivAxis 1 (fun beta label => complexify (compactPoint data param beta label)) beta label idx /
      (Real.sin beta : ℂ) = _
    rw [axis_map complexify (site := (beta,label)) (reg.differentiableAt (by decide))]
    change (_ : ℂ) / _ = (((divisor (Real.sin beta) 1)⁻¹ * derivAxis 1 (compactPoint data param) beta label idx : ℝ) : ℂ)
    simp [complexify, divisor, div_eq_inv_mul]

theorem cast_exterior (jet : Jet) (radius : ℝ) : exteriorNormal (fun row => complexify (realCols jet radius row)) =
    complexify (blade jet radius) := by
  funext idx
  change (-1 : ℂ) ^ _ * (Matrix.of (fun row col : Fin 3 => ((realCols jet radius row (idx.succAbove col) : ℝ) : ℂ))).det =
    ((exteriorNormal (fun row => (realCols jet radius row).ofLp) idx : ℝ) : ℂ)
  simp [exteriorNormal, Matrix.det_fin_three]

theorem cast_gap (vec : Vec 4) (idx : Fin 3) : gap (complexify vec) idx = (gap vec.ofLp idx : ℝ) := by
  fin_cases idx <;> simp [complexify, gap, Complex.ofRealHom_eq_coe]

theorem cast_coefficient (jet : Jet) (param radius : ℝ) (first second : Fin 2) :
    weightedCofactor (fun row => complexify (realCols jet radius row)) param first second =
    (coefficient jet param radius first second : ℝ) := by
  let cols := fun row => complexify (realCols jet radius row)
  have minor (idx : Fin 2) (row col : Fin 4) :
      cols (idx.succ.succAbove 0) row * cols (idx.succ.succAbove 1) col -
      cols (idx.succ.succAbove 0) col * cols (idx.succ.succAbove 1) row =
      (wedge jet.point (scaled jet radius (other idx)) row col : ℝ) := by
    fin_cases idx <;> simp [cols, realCols, complexify, other, scaled, divisor, wedge, Fin.succAbove,
      PiLp.smul_apply, jetAt]
  simp only [weightedCofactor, ← show (fun row => complexify (realCols jet radius row)) = cols from rfl,
    coefficient, wedgePair, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, apply_ite, Complex.ofReal_zero]
  simp only [← minor, cols]

theorem prod_gap_identity (point normal : Vec 4) (hg : ∀ idx, gap point.ofLp idx ≠ 0) :
    (∑ idx : Fin 3, gap normal.ofLp idx * ∏ other ∈ Finset.univ.erase idx, gap point.ofLp other) =
    (∑ idx : Fin 3, gap normal.ofLp idx / gap point.ofLp idx) * ∏ idx : Fin 3, gap point.ofLp idx := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro idx _
  rw [← Finset.mul_prod_erase Finset.univ (fun other => gap point.ofLp other) (Finset.mem_univ idx)]
  field_simp [hg idx]

set_option maxHeartbeats 3000000 in
theorem certificate_eq {data : MovingData} {param beta label : ℝ}
    (inside : interior beta label) (reg : ContDiffAt ℝ 2 (uncurry (compactPoint data param)) (beta,label))
    (axial : compactPoint data param beta label 2 ≠ 0)
    (gaps : ∀ idx, gap (compactPoint data param beta label).ofLp idx ≠ 0)
    (weight : mass param (blade (jetAt (compactPoint data param) beta label) (Real.sin beta)) ≠ 0) :
    √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) *
      strippedTrace data param (Real.sin beta ^ 2) (Real.sin (3*label) ^ 2) =
    rayTrace (jetAt (compactPoint data param) beta label) param (Real.sin beta) := by
  let radius := Real.sin beta
  let sine := Real.sin (3*label)
  let cosine := Real.cos beta
  let strip := radius^3 * Real.cos (3*label)
  let jet := jetAt (compactPoint data param) beta label
  let normal := blade jet radius
  let prodGap := ∏ idx : Fin 3, gap jet.point.ofLp idx
  let ratios := ∑ idx : Fin 3, gap normal.ofLp idx / gap jet.point.ofLp idx
  have br := inside.1
  have lr := inside.2
  have hr : 0 < radius := Real.sin_pos_of_pos_of_lt_pi br.1 (by linarith [br.2, Real.pi_pos])
  have hs : 0 < sine := Real.sin_pos_of_pos_of_lt_pi (by linarith [lr.1]) (by linarith [lr.2, Real.pi_pos])
  have hc : 0 < cosine := Real.cos_pos_of_mem_Ioo ⟨by linarith [br.1, Real.pi_pos],br.2⟩
  have ht : 0 < strip := mul_pos (pow_pos hr _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [lr.1, Real.pi_pos],by linarith [lr.2]⟩)
  have hg : prodGap ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ => gaps idx
  have betaEq : Real.arcsin (√(radius^2)) = beta := by rw [Real.sqrt_sq hr.le]; exact Real.arcsin_sin (by linarith [br.1,Real.pi_pos]) br.2.le
  have labelEq : Real.arcsin (√(sine^2)) / 3 = label := by
    rw [Real.sqrt_sq hs.le, Real.arcsin_sin (by linarith [lr.1,Real.pi_pos] : -(Real.pi/2) ≤ 3*label) (by linarith [lr.2])]; ring
  let cols := fun row => complexify (realCols jet radius row)
  have cEq : rawColumns (rawRay data.base data.seed data.profile param) beta label = cols := raw_cols reg
  have nEq : exteriorNormal cols = complexify normal := cast_exterior jet radius
  have pEq : rawRay data.base data.seed data.profile param beta label = complexify jet.point := congrFun (congrFun (real_ray data param) beta) label
  have secEq (idx jdx : Fin 2) : derivAxis idx (derivAxis jdx (rawRay data.base data.seed data.profile param)) beta label = complexify (jet.second idx jdx) := by
    rw [real_ray]; exact axes_map complexify reg idx jdx
  have massEq : (∑ slot : Fin 4, (if slot = 2 then (param : ℂ) else 1) * complexify normal slot ^ 2) =
      (mass param normal : ℝ) := by simp [mass, complexify, apply_ite]
  have jacEq : (∑ slot : Fin 4, complexify normal slot ^ 2) = ((‖normal‖^2 : ℝ) : ℂ) := by
    simp [FoldedSlice.norm4_sq, complexify, Fin.sum_univ_four]
  have orbitEq : (∑ idx : Fin 3, gap (complexify normal) idx * ∏ other ∈ Finset.univ.erase idx, gap (complexify jet.point) other) =
      ((ratios * prodGap : ℝ) : ℂ) := by
    rw [show ratios * prodGap = _ from (prod_gap_identity jet.point normal gaps).symm]
    simp [cast_gap]
  have prodEq : (∏ idx : Fin 3, gap (complexify jet.point) idx) = (prodGap : ℂ) := by simp [prodGap, cast_gap]
  have innerEq (idx jdx : Fin 2) : (∑ slot : Fin 4, complexify normal slot * complexify (jet.second idx jdx) slot) =
      (⟪normal,jet.second idx jdx⟫_ℝ : ℝ) := by simp [complexify, FoldedSlice.inner4, Fin.sum_univ_four]
  have contrEq : (∑ first : Fin 2, ∑ second : Fin 2,
      weightedCofactor cols param first second * (∑ slot : Fin 4, complexify normal slot * complexify (jet.second first second) slot) /
        (if first = 0 then 1 else (radius : ℂ)) / (if second = 0 then 1 else (radius : ℂ))) = (contraction jet param radius : ℝ) := by
    simp [cols, cast_coefficient, innerEq, contraction, divisor, apply_ite, normal]
  change √(radius^2 * sine^2) * ((cofactorFields data param (radius^2) (sine^2)).numerator.re /
    (cofactorFields data param (radius^2) (sine^2)).divider) = _
  simp only [cofactorFields, betaEq, labelEq, cEq, nEq, pEq, secEq, massEq, jacEq, orbitEq, prodEq]
  change √(radius^2 * sine^2) * (((complexify jet.point 2 / (cosine : ℂ) *
    ((prodGap : ℂ) / (strip : ℂ) * _ - (mass param normal : ℝ) * (((ratios * prodGap : ℝ) : ℂ) / (strip : ℂ))) -
    3 * ((prodGap : ℂ) / (strip : ℂ)) * (mass param normal : ℝ) * complexify normal 2 / (cosine : ℂ)) / ((radius*sine : ℝ) : ℂ)).re /
    ((complexify jet.point 2 / (cosine : ℂ)).re * √((‖normal‖^2 : ℝ) : ℂ).re * ((mass param normal : ℝ) : ℂ).re * ((prodGap : ℂ) / (strip : ℂ)).re)) = _
  rw [contrEq, show √(radius^2*sine^2) = radius*sine by rw [← mul_pow, Real.sqrt_sq (mul_pos hr hs).le]]
  change _ * (((((jet.point 2 : ℝ) : ℂ) / _ * _ - _ * ((normal 2 : ℝ) : ℂ) / _) / _).re / _) = _
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re, complexify_apply, Real.sqrt_sq (norm_nonneg _)]
  change _ = (contraction jet param radius / mass param normal - ratios - 3 * normal 2 / jet.point 2) / ‖normal‖
  have hax : jet.point 2 ≠ 0 := axial
  have hm : mass param normal ≠ 0 := weight
  field_simp [hax, hm, hg, hr.ne', hs.ne', hc.ne', ht.ne'] <;> ring

end Cartan.FoldedForceRealCertificate
