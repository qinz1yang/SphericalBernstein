import Cartan.Lib.FittedCofactorEnergyCoordinates
import Cartan.Lib.FittedTraceDilationLaw

noncomputable section

open Real Set Function
open scoped InnerProductSpace

namespace Cartan.FittedCofactorEnergyDensity

open FittedCofactorEnergyCoordinates FittedTraceCofactorFrame FittedTraceSourceCoordinates
open FittedTraceRealCofactors

private def embed : Vec 4 →L[ℝ] (Fin 4 → ℂ) := ContinuousLinearMap.pi fun slot => Complex.ofRealCLM.comp (EuclideanSpace.proj slot)

private theorem real_columns {data : MovingData} {param beta label : ℝ} (tube : Folded.BufferedTube data param)
    (inside : interior beta label) :
    let compact := compactPoint data param
    let columns : Fin 3 → Vec 4 := ![compact beta label,tangent compact beta label 0,tangent compact beta label 1]
    rawColumns (rawRay data.base data.seed data.profile param) beta label = fun row => embed (columns row) := by
  let compact := compactPoint data param
  have rawEq : rawRay data.base data.seed data.profile param = fun x z => embed (compact x z) := by
    funext x z slot
    apply Complex.ext
    · rfl
    · exact Complex.conj_eq_iff_im.mp (MovingCofactorRealSlice.ray_real data param x z slot)
  rw [rawEq]
  have reg := (regular tube inside).differentiableAt (by decide)
  have radial := reg.comp (f := fun x => (x,label)) beta (differentiableAt_id.prodMk (differentiableAt_const _))
  have angular := reg.comp (f := fun z => (beta,z)) label ((differentiableAt_const _).prodMk differentiableAt_id)
  have dx := (embed.hasFDerivAt.comp_hasDerivAt beta radial.hasDerivAt).deriv
  have dz := (embed.hasFDerivAt.comp_hasDerivAt label angular.hasDerivAt).deriv
  change derivAxis 0 (fun x z => embed (compact x z)) beta label = embed (derivAxis 0 compact beta label) at dx
  change derivAxis 1 (fun x z => embed (compact x z)) beta label = embed (derivAxis 1 compact beta label) at dz
  funext row slot
  fin_cases row
  · rfl
  · change derivAxis 0 (fun x z => embed (compact x z)) beta label slot = embed ((1:ℝ)⁻¹ • derivAxis 0 compact beta label) slot
    rw [dx,inv_one,one_smul]
  · change derivAxis 1 (fun x z => embed (compact x z)) beta label slot / (sin beta : ℂ) =
        (((sin beta)⁻¹ * derivAxis 1 compact beta label slot : ℝ):ℂ)
    rw [dz,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]; rfl

theorem scalar_factors {data : MovingData} {param beta label : ℝ} (tube : Folded.BufferedTube data param)
    (inside : interior beta label) :
    let point := compactPoint data param beta label
    let normal := coneNormal (compactPoint data param) beta label
    let radius := sin beta
    let axial := point 2 / cos beta
    let cubic := (∏ index, gap point.ofLp index) / (radius^3 * cos (3*label))
    let weighted := weightedNormalSq param normal
    let coef := cofactorFields data param (radius^2) (sin (3*label)^2)
    coef.divider = axial * ‖normal‖ * weighted * cubic ∧
      coef.multiplier = √((1-point 2^2)/(radius^2 * axial^2)) / (√(cubic/axial^3) * weighted^(5/4:ℝ)) := by
  let compact := compactPoint data param
  let point := compact beta label
  let normal := coneNormal compact beta label
  let ray := rawRay data.base data.seed data.profile param
  let col := rawColumns ray beta label
  let radius := sin beta
  let axial := point 2 / cos beta
  let cubic := (∏ index, gap point.ofLp index) / (radius^3 * cos (3*label))
  let weighted := weightedNormalSq param normal
  have lab := (sine_data (angle := 3*label) ⟨by linarith [inside.2.1],by linarith [inside.2.2]⟩).2.2
  have back : arcsin (√(sin (3*label)^2)) / 3 = label := by rw [lab]; ring
  have nc (slot : Fin 4) : exteriorNormal col slot = (normal slot : ℂ) := by
    let cols : Fin 3 → Vec 4 := ![point,tangent compact beta label 0,tangent compact beta label 1]
    have entry (row : Fin 3) (idx : Fin 4) : col row idx = ((cols row idx : ℝ) : ℂ) :=
      congrFun (congrFun (real_columns tube inside) row) idx
    change exteriorNormal col slot = ((exteriorNormal ![point.ofLp,(tangent compact beta label 0).ofLp,(tangent compact beta label 1).ofLp] slot : ℝ) : ℂ)
    have realEntry (row : Fin 3) (idx : Fin 4) : cols row idx = ![point.ofLp,(tangent compact beta label 0).ofLp,(tangent compact beta label 1).ofLp] row idx := by fin_cases row <;> rfl
    simp [exteriorNormal,Matrix.det_fin_three,entry,realEntry]
  have weightedEq : (∑ slot : Fin 4, (if slot = 2 then (param : ℂ) else 1) * exteriorNormal col slot ^ 2) = (weighted : ℂ) := by
    simp only [nc,weighted,weightedNormalSq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,apply_ite,Complex.ofReal_one]
  have jacEq : (∑ slot : Fin 4, exteriorNormal col slot^2) = ((‖normal‖^2:ℝ):ℂ) := by
    simp only [nc,FoldedSlice.norm4_sq,Fin.sum_univ_four,Complex.ofReal_add,Complex.ofReal_pow]
  have pt (slot : Fin 4) : ray beta label slot = (point slot : ℂ) := by
    apply Complex.ext
    · rfl
    · exact Complex.conj_eq_iff_im.mp (MovingCofactorRealSlice.ray_real data param beta label slot)
  have gapEq (idx : Fin 3) : gap (ray beta label) idx = ((gap point.ofLp idx : ℝ) : ℂ) := by
    fin_cases idx <;> simp [gap,pt,Complex.ofRealHom_eq_coe]
  have horiz : point 0^2 + point 1^2 + point 3^2 = 1-point 2^2 := by
    have eqn := FoldedSlice.norm4_sq point
    rw [show ‖point‖ = 1 from unit tube beta label,one_pow] at eqn
    linarith
  dsimp only
  simp only [cofactorFields,(sine_data inside.1).2.2,back]
  simp only [← show ray = rawRay data.base data.seed data.profile param from rfl,
    ← show col = rawColumns ray beta label from rfl]
  rw [weightedEq,jacEq]
  simp only [gapEq,pt,← Complex.ofReal_prod,← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_pow,
    Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _),horiz]
  exact ⟨rfl,rfl⟩

private theorem cancel_majorant {radius axial sine cosine wallCos gaps length weighted horiz num : ℝ}
    (hr : 0 < radius) (ha : 0 < axial) (hs : 0 < sine) (hc : 0 < cosine) (hwc : 0 < wallCos)
    (hg : 0 < gaps) (hj : 0 < length) (hw : 0 < weighted) (hh : 0 ≤ horiz) (unit : 1-radius^2 = cosine^2) :
    let factor := axial/cosine
    let cubic := gaps/(radius^3*wallCos)
    let divider := factor * length * weighted * cubic
    let multiplier := √(horiz/(radius^2*factor^2)) / (√(cubic/factor^3) * weighted^(5/4:ℝ))
    (2*radius*cosine) * (6*sine*wallCos) * (etaDensity (radius^2) (sine^2) * (multiplier*num)^2) =
      24*radius*gaps*length^2/√weighted * horiz * axial^3 * (radius*sine*(num/divider))^2 := by
  intro factor cubic divider multiplier
  have fp : 0 < factor := div_pos ha hc
  have cp : 0 < cubic := div_pos hg (mul_pos (pow_pos hr _) hwc)
  have root := Real.sqrt_pos.mpr hw
  have power : (weighted^(5/4:ℝ))^2 = weighted^2 * √weighted := by
    rw [← Real.rpow_mul_natCast hw.le,Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_add hw]; norm_num
  have eta : etaDensity (radius^2) (sine^2) = 2 * radius^6 * (radius*sine) * cosine^2 := by
    rw [etaDensity,← mul_pow,Real.sqrt_sq (mul_pos hr hs).le,unit]; ring
  rw [eta]
  dsimp only [multiplier]
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (div_nonneg hh (by positivity)),Real.sq_sqrt (div_pos cp (pow_pos fp _)).le,power]
  dsimp only [divider,cubic,factor]
  field_simp [hr.ne',ha.ne',hs.ne',hc.ne',hwc.ne',hg.ne',hj.ne',hw.ne',root.ne']
  ring

theorem source_majorant_eq {data : MovingData} {param beta label : ℝ} (tube : Folded.BufferedTube data param)
    (inside : interior beta label) (hw : 0 < weightedNormalSq param (coneNormal (compactPoint data param) beta label))
    (hn : ‖coneNormal (compactPoint data param) beta label‖ ≠ 0) :
    let pt := compactPoint data param beta label
    let normal := coneNormal (compactPoint data param) beta label
    sourceMajorant data param beta label = 24 * sin beta * (∏ idx, gap pt.ofLp idx) * ‖normal‖^2 /
      √(weightedNormalSq param normal) * (1-pt 2^2) * pt 2^3 * (defect param (compactPoint data param) beta label)^2 := by
  let pt := compactPoint data param beta label
  let normal := coneNormal (compactPoint data param) beta label
  let radius := sin beta
  let sine := sin (3*label)
  let coef := cofactorFields data param (radius^2) (sine^2)
  have hb := sine_data inside.1
  have phase : 3*label ∈ Ioo (0:ℝ) (π/2) := ⟨by linarith [inside.2.1],by linarith [inside.2.2]⟩
  have hs := (sine_data phase).1
  have cp : 0 < cos beta := cos_pos_of_mem_Ioo ⟨by linarith [inside.1.1,pi_pos], inside.1.2⟩
  have wp : 0 < cos (3*label) := cos_pos_of_mem_Ioo ⟨by linarith [phase.1,pi_pos],phase.2⟩
  have hp := point_data tube inside
  obtain ⟨time,recover⟩ := FittedTraceSourceCoordinates.recover tube inside
  have gapPos (index : Fin 3) : 0 < gap pt.ofLp index := by
    have pos := (tube.regular time label 0 inside.2 (by norm_num)).1.2.2.1 index
    have eqn : sliceGap (angularSlice data param time label) index = ‖FoldedSlice.nonaxial pt‖⁻¹ * gap pt.ofLp index := by
      simp only [angularSlice,recover]
      fin_cases index <;> simp [FoldedSlice.nonaxial,pt,direction,gap,sliceGap,PiLp.smul_apply] <;> ring
    change 0 < sliceGap (angularSlice data param time label) index at pos
    rw [eqn] at pos
    exact pos_of_mul_pos_right pos (inv_nonneg.mpr (norm_nonneg _))
  have horiz : 0 ≤ 1-pt 2^2 := by
    have h := FoldedSlice.norm4_sq pt
    rw [show ‖pt‖ = 1 from unit tube beta label,one_pow] at h
    nlinarith only [h,sq_nonneg (pt 0),sq_nonneg (pt 1),sq_nonneg (pt 3)]
  obtain ⟨divider,multiplier⟩ := scalar_factors tube inside
  have value := stripped_eq tube inside hw.ne' hn
  rw [← mul_pow,Real.sqrt_sq (mul_pos hb.1 hs).le] at value
  change radius*sine*(coef.numerator.re/coef.divider) = _ at value
  dsimp only
  rw [← value]
  change (2*1*sin (1*beta)*cos (1*beta)) * (2*3*sine*cos (3*label)) *
    (etaDensity (sin (1*beta)^2) (sine^2) * ((cofactorFields data param (sin (1*beta)^2) (sine^2)).multiplier *
      (cofactorFields data param (sin (1*beta)^2) (sine^2)).numerator.re)^2) = _
  norm_num only [mul_one,one_mul,show (2:ℝ)*3=6 by norm_num]
  change (2*radius*cos beta) * (6*sine*cos (3*label)) * (etaDensity (radius^2) (sine^2) * (coef.multiplier*coef.numerator.re)^2) = _
  rw [show coef.multiplier = _ from multiplier,show coef.divider = _ from divider]
  exact cancel_majorant hb.1 hp.1 hs cp wp (Finset.prod_pos fun idx _ => gapPos idx) (lt_of_le_of_ne (norm_nonneg _) hn.symm)
    hw horiz (by linarith only [Real.sin_sq_add_cos_sq beta])

end Cartan.FittedCofactorEnergyDensity
