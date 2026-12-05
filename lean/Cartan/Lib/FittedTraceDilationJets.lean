import Cartan.Lib.FittedTraceRealCofactors
import Cartan.Lib.FoldedCofactorSpatialCalculus

noncomputable section

open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.FittedTraceDilationJets

open FoldedMeridianUndilation FittedTraceRealCofactors FittedTraceCofactorFrame FoldedMeridianCofactor

local notation "axStretch" => FoldedMeridianUndilation.stretch

def stretchMap (scale : ℝ) : Vec 4 →L[ℝ] Vec 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, scale • EuclideanSpace.proj 2, EuclideanSpace.proj 3])

theorem stretchMap_apply (scale : ℝ) (point : Vec 4) : stretchMap scale point = axStretch scale point := by
  ext slot; fin_cases slot <;> rfl

private def along (axis : Fin 2) (site : ℝ × ℝ) (arg : ℝ) :=
  if axis = 0 then (arg,site.2) else (site.1,arg)

private def atAxis (axis : Fin 2) (site : ℝ × ℝ) := if axis = 0 then site.1 else site.2

private theorem at_site (axis : Fin 2) (site : ℝ × ℝ) : along axis site (atAxis axis site) = site := by
  by_cases h : axis = 0 <;> simp [along,atAxis,h]

private theorem along_smooth (axis : Fin 2) (site : ℝ × ℝ) : ContDiff ℝ 2 (along axis site) := by
  unfold along
  by_cases h : axis = 0 <;> simp only [h, ↓reduceIte] <;> fun_prop

private theorem axis_deriv {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : Field Target) (axis : Fin 2) (site : ℝ × ℝ) :
    deriv (uncurry field ∘ along axis site) (atAxis axis site) = derivAxis axis field site.1 site.2 := by
  by_cases h : axis = 0 <;> simp [along,atAxis,derivAxis,h,comp_def,uncurry_def]

private theorem along_has {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Field Target} {site : ℝ × ℝ} (reg : DifferentiableAt ℝ (uncurry field) site) (axis : Fin 2) :
    HasDerivAt (uncurry field ∘ along axis site) (derivAxis axis field site.1 site.2) (atAxis axis site) := by
  rw [← axis_deriv]
  apply DifferentiableAt.hasDerivAt
  apply DifferentiableAt.comp _ (by rwa [at_site] : DifferentiableAt ℝ (uncurry field) _)
  exact (along_smooth axis site).differentiable (by decide) _

private theorem first_mul {factor : Field ℝ} {field : Field (Vec 4)} {site : ℝ × ℝ}
    (factorReg : DifferentiableAt ℝ (uncurry factor) site) (fieldReg : DifferentiableAt ℝ (uncurry field) site)
    (axis : Fin 2) : derivAxis axis (fun beta label => factor beta label • field beta label) site.1 site.2 =
      derivAxis axis factor site.1 site.2 • field site.1 site.2 + factor site.1 site.2 • derivAxis axis field site.1 site.2 := by
  have eqn := ((along_has factorReg axis).smul (along_has fieldReg axis)).deriv
  simp only [comp_apply, at_site, uncurry_apply_pair] at eqn
  exact (axis_deriv _ axis site).symm.trans (eqn.trans (by dsimp [uncurry]; abel))

private theorem product_jets {factor : Field ℝ} {field : Field (Vec 4)} {site : ℝ × ℝ}
    (factorReg : ContDiffAt ℝ 2 (uncurry factor) site) (fieldReg : ContDiffAt ℝ 2 (uncurry field) site)
    (first second : Fin 2) :
    let mixed := fun (vec : Field (Vec 4)) => derivAxis first (derivAxis second vec) site.1 site.2
    mixed (fun beta label => factor beta label • field beta label) =
      derivAxis first (derivAxis second factor) site.1 site.2 • field site.1 site.2 +
      derivAxis second factor site.1 site.2 • derivAxis first field site.1 site.2 +
      derivAxis first factor site.1 site.2 • derivAxis second field site.1 site.2 + factor site.1 site.2 • mixed field := by
  have alongCont := ((along_smooth first site).continuous.continuousAt (x := atAxis first site)).tendsto
  rw [at_site] at alongCont
  let sumField : Field (Vec 4) := fun beta label => derivAxis second factor beta label • field beta label +
    factor beta label • derivAxis second field beta label
  have germ : (uncurry (derivAxis second (fun beta label => factor beta label • field beta label)) ∘ along first site) =ᶠ[𝓝 (atAxis first site)]
      (uncurry sumField ∘ along first site) := by
    filter_upwards [alongCont.eventually (factorReg.eventually (by decide)),
      alongCont.eventually (fieldReg.eventually (by decide))] with arg fa fi
    exact first_mul (fa.differentiableAt (by decide)) (fi.differentiableAt (by decide)) second
  have fac := along_has (factorReg.differentiableAt (by decide)) first
  have fld := along_has (fieldReg.differentiableAt (by decide)) first
  have df := along_has (field := derivAxis second factor)
    ((FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second factorReg).differentiableAt (by decide)) first
  have dv := along_has (field := derivAxis second field)
    ((FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second fieldReg).differentiableAt (by decide)) first
  have eqn := ((df.smul fld).add (fac.smul dv)).deriv
  simp only [comp_apply, at_site, uncurry_apply_pair] at eqn
  dsimp only
  rw [← axis_deriv _ first site, germ.deriv_eq]
  exact eqn.trans (by dsimp [uncurry]; abel)

private theorem stretch_deriv {field : Field (Vec 4)} {site : ℝ × ℝ} (reg : DifferentiableAt ℝ (uncurry field) site)
    (scale : ℝ) (axis : Fin 2) : derivAxis axis (fun beta label => stretchMap scale (field beta label)) site.1 site.2 =
      stretchMap scale (derivAxis axis field site.1 site.2) := by
  rw [← axis_deriv _ axis site]
  exact ((stretchMap scale).hasFDerivAt.comp_hasDerivAt _ (along_has reg axis)).deriv

private theorem stretch_second {field : Field (Vec 4)} {site : ℝ × ℝ} (reg : ContDiffAt ℝ 2 (uncurry field) site)
    (scale : ℝ) (first second : Fin 2) : derivAxis first (derivAxis second (fun beta label => stretchMap scale (field beta label))) site.1 site.2 =
      stretchMap scale (derivAxis first (derivAxis second field) site.1 site.2) := by
  have alongCont := ((along_smooth first site).continuous.continuousAt (x := atAxis first site)).tendsto
  rw [at_site] at alongCont
  have germ : (uncurry (derivAxis second (fun beta label => stretchMap scale (field beta label))) ∘ along first site) =ᶠ[𝓝 (atAxis first site)]
      (uncurry (fun beta label => stretchMap scale (derivAxis second field beta label)) ∘ along first site) := by
    filter_upwards [alongCont.eventually (reg.eventually (by decide))] with arg h
    exact stretch_deriv (h.differentiableAt (by decide)) scale second
  rw [← axis_deriv _ first site, germ.deriv_eq, axis_deriv]
  exact stretch_deriv (field := derivAxis second field) ((FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second reg).differentiableAt (by decide)) scale first

structure Gauge (scale length : ℝ) (point base : Vec 4) (vel tan : Fin 2 → Vec 4)
    (jets accel : Fin 2 → Fin 2 → Vec 4) : Prop where
  position : point = length • axStretch scale base
  velocity : ∀ axis, ∃ rate : ℝ, vel axis = rate • axStretch scale base + length • axStretch scale (tan axis)
  second : ∀ first second, ∃ mixed left right : ℝ, jets first second =
    mixed • axStretch scale base + left • axStretch scale (tan first) + right • axStretch scale (tan second) +
      length • axStretch scale (accel first second)

theorem gauge_of_product {factor : Field ℝ} {field : Field (Vec 4)} {site : ℝ × ℝ}
    (factorReg : ContDiffAt ℝ 2 (uncurry factor) site) (fieldReg : ContDiffAt ℝ 2 (uncurry field) site)
    (scale : ℝ) (radius : Real.sin site.1 ≠ 0) :
    let compact := fun beta label => factor beta label • stretchMap scale (field beta label)
    Gauge scale (factor site.1 site.2) (compact site.1 site.2) (field site.1 site.2)
      (tangent compact site.1 site.2) (tangent field site.1 site.2) (secondJet compact site.1 site.2) (secondJet field site.1 site.2) := by
  let back : Field (Vec 4) := fun beta label => stretchMap scale (field beta label)
  have smooth : ContDiffAt ℝ 2 (uncurry back) site := (stretchMap scale).contDiff.contDiffAt.comp site fieldReg
  have firstEq (axis : Fin 2) := first_mul (factorReg.differentiableAt (by decide)) (smooth.differentiableAt (by decide)) axis
  have secondEq (first second : Fin 2) := product_jets factorReg smooth first second
  have changeFirst (axis : Fin 2) : derivAxis axis back site.1 site.2 = stretchMap scale (derivAxis axis field site.1 site.2) :=
    stretch_deriv (fieldReg.differentiableAt (by decide)) scale axis
  have changeSecond (first second : Fin 2) : derivAxis first (derivAxis second back) site.1 site.2 =
      stretchMap scale (derivAxis first (derivAxis second field) site.1 site.2) := stretch_second fieldReg scale first second
  unfold secondJet tangent
  constructor
  · exact congrArg (factor site.1 site.2 • ·) (stretchMap_apply _ _)
  · intro axis
    refine ⟨(axisScale (Real.sin site.1) axis)⁻¹ * derivAxis axis factor site.1 site.2, ?_⟩
    rw [firstEq, changeFirst]
    simp only [← stretchMap_apply, map_smul, smul_add, smul_smul, back]
    rw [mul_comm _ (factor _ _)]
  · intro first second
    let sf := (axisScale (Real.sin site.1) first)⁻¹
    let ss := (axisScale (Real.sin site.1) second)⁻¹
    refine ⟨(sf * ss) * derivAxis first (derivAxis second factor) site.1 site.2,
      ss * derivAxis second factor site.1 site.2, sf * derivAxis first factor site.1 site.2, ?_⟩
    dsimp only at secondEq
    rw [secondEq, changeFirst, changeFirst, changeSecond]
    simp only [← stretchMap_apply, map_smul, smul_add, smul_smul, sf, ss, back]
    ring_nf

theorem physical_frame {param : ℝ} (positive : 0 < param) {points : Field (Vec 4)}
    (unit : ∀ beta label, ‖points beta label‖ = 1) {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 2 (uncurry points) site) (radius : Real.sin site.1 ≠ 0) :
    let physical := Folded.dilatedSection param points
    let length := ‖axStretch (√param)⁻¹ (points site.1 site.2)‖
    0 < length ∧ ‖physical site.1 site.2‖ = 1 ∧
      (∀ axis, ⟪physical site.1 site.2, tangent physical site.1 site.2 axis⟫_ℝ = 0) ∧
      Gauge (√param) length (points site.1 site.2) (physical site.1 site.2)
        (tangent points site.1 site.2) (tangent physical site.1 site.2)
        (secondJet points site.1 site.2) (secondJet physical site.1 site.2) := by
  let raw : Field (Vec 4) := fun beta label => stretchMap (√param)⁻¹ (points beta label)
  let length : Field ℝ := fun beta label => ‖raw beta label‖
  let physical := Folded.dilatedSection param points
  have nz (beta label : ℝ) : raw beta label ≠ 0 := by
    simpa only [raw,stretchMap_apply] using stretch_ne_zero positive (unit beta label)
  have eqn (beta label : ℝ) : physical beta label = (length beta label)⁻¹ • raw beta label := by
    rw [show physical beta label = FoldedMeridianUndilation.physical param (points beta label) from physical_eq ..]
    simp only [FoldedMeridianUndilation.physical, direction, length, raw, stretchMap_apply]
  have smoothRaw : ContDiffAt ℝ 2 (uncurry raw) site := (stretchMap _).contDiff.contDiffAt.comp site reg
  have smoothLength : ContDiffAt ℝ 2 (uncurry length) site := smoothRaw.norm ℝ (nz _ _)
  have smoothQ : ContDiffAt ℝ 2 (uncurry physical) site := by
    simp only [uncurry_def, eqn]
    exact (smoothLength.inv (norm_ne_zero_iff.mpr (nz _ _))).smul smoothRaw
  have recon : points = (fun beta label => length beta label • stretchMap (√param) (physical beta label)) := by
    funext beta label
    rw [eqn, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz _ _)), one_smul]
    simp only [raw, stretchMap_apply, undo_stretch positive]
  have gauge := gauge_of_product smoothLength smoothQ (√param) radius
  dsimp only at gauge
  rw [← recon] at gauge
  have here := congrFun (congrFun recon site.1) site.2
  rw [← here] at gauge
  have u (beta label : ℝ) : ‖physical beta label‖ = 1 := by rw [eqn]; exact norm_smul_inv_norm (𝕜 := ℝ) (nz _ _)
  refine ⟨by simpa only [← stretchMap_apply] using (norm_pos_iff.mpr (nz _ _)), u _ _, ?_, ?_⟩
  · intro axis
    have hc := along_has (smoothQ.differentiableAt (by decide)) axis
    have innerD := (hc.inner ℝ hc).deriv
    have identity : (fun arg => inner ℝ ((uncurry physical ∘ along axis site) arg) ((uncurry physical ∘ along axis site) arg)) = fun _ => (1 : ℝ) :=
      funext fun arg => by rw [real_inner_self_eq_norm_sq]; exact (congrArg (· ^ 2) (u _ _)).trans (one_pow 2)
    rw [identity, deriv_const] at innerD
    simp only [comp_apply, at_site, uncurry_def] at innerD
    rw [real_inner_comm (physical _ _) (derivAxis _ _ _ _)] at innerD
    change ⟪physical site.1 site.2,tangent physical site.1 site.2 axis⟫_ℝ = 0
    rw [tangent, real_inner_smul_right, show ⟪physical site.1 site.2, derivAxis axis physical site.1 site.2⟫_ℝ = 0 by linarith only [innerD], mul_zero]
  · simpa only [length,raw,stretchMap_apply] using gauge

end Cartan.FittedTraceDilationJets
