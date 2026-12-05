import Cartan.Lib.FittedCofactorEnergyDensity
import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.AxialLinkWeightPowers
import Cartan.Proof.compact_weight_sharp_envelope

noncomputable section

open Real Set MeasureTheory
open scoped InnerProductSpace

namespace Cartan.FittedPhysicalEnergyBudget

open Folded SharpContinuation FittedTraceDilationLaw FittedTraceDilationJets FittedTraceRealCofactors
open FittedTraceCofactorFrame FittedTraceSphericalFrame FittedTraceSourceCoordinates FittedCofactorEnergyCoordinates

def sourceLoad (dim : ℕ) (sectionMap : Field (Vec 4)) (beta label : ℝ) :=
  3 / (√(parameter dim))^5 * (physicalGeometry dim (dilatedSection (parameter dim) sectionMap) beta label).density *
    (FoldedBindingSourceLoad.density dim sectionMap beta label)^2

theorem meridian_density (dim : ℕ) {field : Field (Vec 4)} {beta label : ℝ} (positive : 0 < sin beta)
    (unit : ‖field beta label‖ = 1) (perp : ∀ index, ⟪field beta label,tangent field beta label index⟫_ℝ = 0) :
    (physicalGeometry dim field beta label).density = sin beta * ‖coneNormal field beta label‖ *
      (∏ index, gap (field beta label).ofLp index) * (field beta label 2)^(dim-1) := by
  let vel := tangent field beta label
  have left : derivAxis 0 field beta label = vel 0 := by simp [vel,tangent,axisScale]
  have right : derivAxis 1 field beta label = sin beta • vel 1 := by
    simp [vel,tangent,axisScale,smul_smul,positive.ne']
  have detEq : (physicalGeometry dim field beta label).metric.det = (sin beta * ‖coneNormal field beta label‖)^2 := by
    rw [mul_pow,show ‖coneNormal field beta label‖^2 = _ from area_det (field beta label) vel unit perp]
    rw [physicalGeometry,Matrix.det_fin_two]
    simp only [Matrix.of_apply,left,right,real_inner_smul_left,real_inner_smul_right]
    ring
  change √((physicalGeometry dim field beta label).metric.det) * _ * _ = _
  rw [detEq,sqrt_sq (mul_nonneg positive.le (norm_nonneg _))]

private theorem radial_envelope {dim : ℕ} (dimension : 8 ≤ dim) {height length : ℝ} (hy : height ∈ Ioc (0:ℝ) 1)
    (eqLen : length = Axial.dilationLength (parameter dim) height) :
    let scale := √(parameter dim)
    (height / (scale * length))^(dim-1) / (scale^5 * length^3) ≤ 8 * height^3 * (length^3*scale) := by
  let param := parameter dim
  let scale := √param
  have ⟨pos,small⟩ := AxialLinkJacobian.physical_scale_bounds (dim := dim) (by omega)
  change 0 < param at pos
  change param ≤ 1 at small
  have hs : 0 < scale := sqrt_pos.mpr pos
  have hl : 0 < length := eqLen ▸ (AxialLinkJacobian.length_data pos small height).1
  have identity := AxialLinkJacobian.weight_from_fiber_power (dim := dim) (by omega) hy.1 0
  have zeroNormal : Axial.normalLength param 0 = 1 := by simp [Axial.normalLength]
  have power : param^(5/2:ℝ) = scale^5 := by
    rw [show scale = param^(1/2:ℝ) from Real.sqrt_eq_rpow _,← Real.rpow_mul_natCast pos.le]; norm_num
  change (height / (scale * Axial.dilationLength param height))^(dim-1) *
    (Axial.normalLength param 0 / (scale * Axial.dilationLength param height ^ 6)) = param ^ (5/2:ℝ) * Axial.compactWeight param height 0 at identity
  rw [← eqLen,zeroNormal,power] at identity
  obtain ⟨sharp,envelope⟩ := Proof.compact_weight_sharp_envelope
  have w := envelope param ⟨pos.le,small⟩ height 0 ⟨hy.1.le,hy.2⟩ (by nlinarith only [hy.2,hy.1.le,mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)])
  rw [zeroNormal] at w
  have bound := w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sharp.le (by norm_num)) (pow_nonneg hy.1.le 3))
  have eq : (height / (scale * length))^(dim-1) / (scale^5 * length^3) =
      Axial.compactWeight param height 0 * (length^3 * scale) := by
    field_simp [hs.ne',hl.ne'] at identity ⊢
    linear_combination identity
  change _ / (scale^5 * length^3) ≤ _
  rw [eq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right bound (mul_nonneg (pow_nonneg hl.le _) hs.le)

theorem source_le {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube data (parameter dim))
    {beta label : ℝ} (inside : interior beta label) :
    sourceLoad dim (roundSection data (fittedRows data (parameter dim))) beta label ≤ sourceMajorant data (parameter dim) beta label := by
  let param := parameter dim
  let scale := √param
  let compact := compactPoint data param
  let physical := dilatedSection param compact
  let pt := compact beta label
  let base := physical beta label
  let length := ‖FoldedMeridianUndilation.stretch scale⁻¹ pt‖
  let normal := coneNormal compact beta label
  let spherical := coneNormal physical beta label
  let num := traceNumerator dim base spherical (tangent physical beta label) (secondJet physical beta label)
  let gaps := ∏ idx, gap pt.ofLp idx
  have hp : 0 < param := (AxialLinkJacobian.physical_scale_bounds (dim := dim) (by omega)).1
  have hs : 0 < scale := sqrt_pos.mpr hp
  have dimReal : 1 < (dim:ℝ) := by exact_mod_cast (show 1 < dim by omega)
  have dimScale : (dim-1:ℕ) * scale^2 = (3:ℝ) := by
    rw [show scale^2 = param from Real.sq_sqrt hp.le,Nat.cast_sub (by omega : 1 ≤ dim),Nat.cast_one]
    dsimp [param,parameter]; field_simp [(sub_pos.mpr dimReal).ne']
  have hr := (sine_data inside.1).1
  have sourceUnit := FittedTraceSourceCoordinates.unit tube
  obtain ⟨hl,sphereUnit,perp,frame⟩ := physical_frame hp (points := compact) sourceUnit (site := (beta,label)) (regular tube inside) hr.ne'
  change 0 < length at hl
  have fitted : roundSection data (fittedRows data param) = compact := funext₂ (FittedSquareLevels.fitted_compact data param)
  change sourceLoad dim (roundSection data (fittedRows data param)) beta label ≤ _
  rw [fitted]
  have mer := meridian_density dim hr sphereUnit perp
  change (physicalGeometry dim physical beta label).density = sin beta * ‖spherical‖ * (∏ index, gap base.ofLp index) * base 2 ^ (dim-1) at mer
  by_cases noNormal : spherical = 0
  · change 3 / scale^5 * (physicalGeometry dim physical beta label).density * _ ≤ _
    rw [mer,noNormal,norm_zero,mul_zero,zero_mul,zero_mul,mul_zero,zero_mul]
    have labelPos : 0 < squareRate 3 label := rate_positive (by norm_num) (by norm_num; exact inside.2)
    have betaPos : 0 < squareRate 1 beta := rate_positive (by norm_num) (by simpa using inside.1)
    unfold sourceMajorant squareDensity etaDensity
    have z : 0 ≤ 1-squareCoord 1 beta := by simpa [squareCoord] using sub_nonneg.mpr (sin_sq_le_one beta)
    have rad : 0 ≤ squareCoord 1 beta := sq_nonneg _
    positivity
  have sn := norm_ne_zero_iff.mpr noNormal
  have ns : normal = length^3 • dualStretch scale spherical := gauge_normal frame
  have wSq : weightedNormalSq param normal = length^6 * scale^2 * ‖spherical‖^2 := by
    rw [← show scale^2 = param from Real.sq_sqrt hp.le,ns,weighted_dual_sq]
  have wPos : 0 < weightedNormalSq param normal := by rw [wSq]; positivity
  have root : √(weightedNormalSq param normal) = length^3 * scale * ‖spherical‖ := by
    rw [wSq,show length^6 * scale^2 * ‖spherical‖^2 = (length^3*scale*‖spherical‖)^2 by ring,sqrt_sq (by positivity)]
  have cn : ‖normal‖ ≠ 0 := (normal_factor hs hl sn ns).2.1
  have gauge := gauge_defect (dim := dim) frame hs hl dimScale sphereUnit perp sn
  rw [show scale^2 = param from Real.sq_sqrt hp.le] at gauge
  have coeff : defect param compact beta label = length^2 * scale * num / ‖normal‖ := congrArg (· / ‖normal‖) gauge
  have trace : (physicalGeometry dim physical beta label).trace = num / ‖spherical‖ := physical_trace dim hr sphereUnit perp sn
  have radius := radius_eq frame hl (sourceUnit beta label) sphereUnit
  change √(1-pt 2^2) = length * √(1-base 2^2) at radius
  have hbase : 0 ≤ 1-base 2^2 := by
    have sph := FoldedSlice.norm4_sq base
    rw [show ‖base‖ = 1 from sphereUnit,one_pow] at sph
    nlinarith only [sph,sq_nonneg (base 0),sq_nonneg (base 1),sq_nonneg (base 3)]
  have compactNorm : ‖pt‖ = 1 := sourceUnit beta label
  have hpt : pt 2 ∈ Ioc (0:ℝ) 1 := ⟨(point_data tube inside).1,(le_abs_self _).trans ((PiLp.norm_apply_le pt 2).trans_eq compactNorm)⟩
  have gapRel (index) : gap pt.ofLp index = length * gap base.ofLp index := by
    change gap (compact beta label).ofLp index = _
    rw [frame.position,gap_scale,gap_stretch]
  have gEq : (∏ index, gap base.ofLp index) = gaps / length^3 := by
    have h : gaps = ∏ index : Fin 3, length * gap base.ofLp index := Finset.prod_congr rfl fun idx _ => gapRel idx
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    field_simp [hl.ne']; linarith only [h]
  have axial : base 2 = pt 2 / (scale*length) := by
    have eq := congrArg (fun vec : Vec 4 => vec 2) frame.position
    change pt 2 = length * (scale * base 2) at eq
    field_simp [hs.ne',hl.ne']; linarith only [eq]
  have lenEq : length = Axial.dilationLength param (pt 2) := by
    refine (sq_eq_sq₀ hl.le (sqrt_nonneg _)).mp ?_
    have bounds := AxialLinkJacobian.physical_scale_bounds (dim := dim) (by omega)
    change length^2 = Axial.dilationLength param (pt 2)^2
    rw [(AxialLinkJacobian.length_data hp bounds.2 _).2]
    have norm := FoldedSlice.norm4_sq pt
    rw [compactNorm,one_pow] at norm
    change ‖FoldedMeridianUndilation.stretch scale⁻¹ pt‖^2 = _
    rw [FoldedSlice.norm4_sq]
    simp only [FoldedMeridianUndilation.stretch,Matrix.cons_val,mul_pow,inv_pow,show scale^2 = param from Real.sq_sqrt hp.le]
    linarith only [norm]
  have gapNonneg : 0 ≤ gaps := by
    obtain ⟨time,recovers⟩ := FittedTraceSourceCoordinates.recover tube inside
    change sourceBeta data param time label = beta at recovers
    apply Finset.prod_nonneg
    intro idx _
    have h := (tube.regular time label 0 inside.2 (by norm_num)).1.2.2.1 idx
    have eq : sliceGap (angularSlice data param time label) idx = ‖FoldedSlice.nonaxial pt‖⁻¹ * gap pt.ofLp idx := by
      simp only [angularSlice,recovers]
      fin_cases idx <;> simp [FoldedSlice.nonaxial,pt,compact,direction,gap,sliceGap,PiLp.smul_apply] <;> ring
    change 0 < sliceGap (angularSlice data param time label) idx at h
    rw [eq] at h
    exact (pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg _))).le
  let common := 3 * sin beta * gaps * ((√(1-base 2^2)*num)^2) / ‖spherical‖
  have commonNonneg : 0 ≤ common := div_nonneg (mul_nonneg (mul_nonneg (by positivity) gapNonneg) (sq_nonneg _)) (norm_nonneg _)
  have rootSq : (1-pt 2^2) = (length * √(1-base 2^2))^2 := by
    have u := FoldedSlice.norm4_sq pt
    rw [compactNorm,one_pow] at u
    rw [← radius,Real.sq_sqrt]; nlinarith only [u,sq_nonneg (pt 0),sq_nonneg (pt 1),sq_nonneg (pt 3)]
  have budget := FittedCofactorEnergyDensity.source_majorant_eq tube inside wPos cn
  change sourceMajorant data param beta label = 24 * sin beta * gaps * ‖normal‖^2 / √(weightedNormalSq param normal) *
    (1-pt 2^2) * pt 2^3 * (defect param compact beta label)^2 at budget
  calc sourceLoad dim compact beta label = common * ((pt 2 / (scale * length))^(dim-1) / (scale^5 * length^3)) := by
        change 3 / scale^5 * (physicalGeometry dim physical beta label).density * (√(1-base 2^2) * (physicalGeometry dim physical beta label).trace)^2 = _
        rw [mer,gEq,trace,← axial]; dsimp only [common]; field_simp [sn,hl.ne',hs.ne'] <;> ring
    _ ≤ common * (8 * pt 2^3 * (length^3 * scale)) := mul_le_mul_of_nonneg_left (radial_envelope dimension hpt lenEq) commonNonneg
    _ = sourceMajorant data param beta label := by
        rw [budget,root,rootSq,coeff]; dsimp only [common]; field_simp [sn,cn,hl.ne',hs.ne']; ring

theorem integrated_source_le {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube data (parameter dim)) :
    (∫⁻ beta in Ioo (0:ℝ) (π/2), ∫⁻ label in Ioo (0:ℝ) (π/6),
      ENNReal.ofReal (sourceLoad dim (roundSection data (fittedRows data (parameter dim))) beta label)) ≤ forcingEnergy data (parameter dim) := by
  rw [energy_source]
  apply setLIntegral_mono' measurableSet_Ioo
  intro beta hb
  apply setLIntegral_mono' measurableSet_Ioo
  exact fun label hl => ENNReal.ofReal_le_ofReal (source_le dimension tube ⟨hb,hl⟩)

end Cartan.FittedPhysicalEnergyBudget
