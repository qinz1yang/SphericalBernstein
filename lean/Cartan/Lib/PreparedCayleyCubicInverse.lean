import Cartan.Lib.PreparedCayleyCubicCoefficients
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Cartan.PreparedCayleyCubicInverse

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedCubicMeridianFrame
open FoldedCubicLevelInverse FoldedSquareInverse PreparedCayleyCubicCoefficients
open FoldedMatrixCoefficients hiding Plane

private theorem angle_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {site : Space} {rad : Space → ℝ} (hs : ContDiffAt ℝ 6 rad site) (inside : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 6 (fun arg => angleOf (rad arg)) site :=
  (Real.contDiffAt_arcsin (by linarith [sqrt_nonneg (rad site)] : √(rad site) ≠ -1)
    (by nlinarith [sq_sqrt inside.1.le,inside.2] : √(rad site) ≠ 1)).comp (f := fun arg => √(rad arg)) site (hs.sqrt inside.1.ne')

private theorem coefficient_inputs {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {site : Space} {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rad val : Space → ℝ} {change : Space → Parameter} (rs : ContDiffAt ℝ 6 rad site)
    (vs : ContDiffAt ℝ 6 val site) (cs : ContDiffAt ℝ 6 change site) (inside : rad site ∈ Ioo (0 : ℝ) 1)
    (valid : val site ∈ Icc (-1 : ℝ) 1) :
    let pos := fun arg => inputs (rad arg,val arg)
    let rows := fun arg => rowsAt data param (change arg)
    ContDiffAt ℝ 6 (fun arg => radialCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => transverseCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => axialCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => heightCoeff data (rows arg) (pos arg)) site := by
  intro pos rows
  have hsin : sin (angleOf (rad site)) ^ 2 = rad site := SquareRadialSelector.sin_beta_sq (Ioo_subset_Icc_self inside)
  apply coefficients data param ((angle_regular rs inside).sin.prodMk vs) cs
  · simpa only [radial,inputs,hsin] using inside
  · exact (FoldedSlice.square_mem _ valid.1 valid.2).2
  · obtain ⟨label, hl, same⟩ := exists_phase valid
    rw [show (sin (angleOf (rad site)), val site) = FoldedMatrixMeridianFormula.parameters (angleOf (rad site)) label from Prod.ext rfl same.symm]
    exact FoldedMatrixMeridianFormula.normalSq_positive data tube hl

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem root_model {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Plane} (member : site ∈ strip) :
    ∃ branch : Joint → ℝ, ContDiffAt ℝ 6 branch (0,site) ∧
      branch (0,site) ∈ Ioo (0 : ℝ) 1 ∧ ∀ᶠ arg in 𝓝 (0,site),
        SectionBuffer (sectionAt data param arg.1) → arg.2 ∈ strip →
        branch arg = inverse data (rowsAt data param arg.1) arg.2 := by
  let original := fittedRows data param
  let radialRoot := inverse data original site
  let origin : Joint := (0,site)
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  obtain ⟨inside,value⟩ := inverse_facts buffer member
  change radialRoot ∈ Ioo (0 : ℝ) 1 at inside
  let residual := fun arg : Joint × ℝ => axial data (rowsAt data param arg.1.1) (arg.2,arg.1.2.2) - logSquare arg.1.2.1
  have coeff := coefficient_inputs (site := (origin,radialRoot)) tube (rad := Prod.snd) (val := fun arg => arg.1.2.2)
    (change := fun arg => arg.1.1) (by fun_prop) (by fun_prop) (by fun_prop) inside member.2
  have smooth : ContDiffAt ℝ 6 residual (origin,radialRoot) := by
    apply ((angle_regular contDiffAt_snd inside).cos.mul coeff.2.2.1).pow 2 |>.sub
    unfold logSquare FoldedSlice.targetLevel
    fun_prop (disch := positivity)
  let linear := fderiv ℝ residual (origin,radialRoot) ∘L ContinuousLinearMap.inr ℝ Joint ℝ
  have partialDeriv : HasFDerivAt (fun rad => residual (origin,rad)) linear radialRoot :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radialRoot (hasFDerivAt_prodMk_right origin radialRoot)
  obtain ⟨label, valid, same⟩ := exists_phase member.2
  have along : (fun rad => residual (origin,rad)) = fun rad => axialSquare (roundSection data original) label rad - logSquare site.1 := by
    funext rad
    simp only [residual,origin,rowsAt_zero,axial_eq,same,original]
  have descent := (buffer.radial label valid).2.2.2 radialRoot (Ioo_subset_Icc_self inside)
  change derivWithin (axialSquare (roundSection data original) label) (Icc 0 1) radialRoot < 0 at descent
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds inside.1 inside.2)] at descent
  have nonzero : deriv (fun rad => residual (origin,rad)) radialRoot ≠ 0 := by rw [along,deriv_sub_const]; exact descent.ne
  have inv : linear.IsInvertible := ⟨_, (partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv nonzero).unique partialDeriv⟩
  have order : (6 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction order inv
  have bs : ContDiffAt ℝ 6 branch origin := smooth.contDiffAt_implicitFunction order inv
  have atBase : branch origin = radialRoot := smooth.implicitFunction_apply_self order inv
  have atZero : residual (origin,radialRoot) = 0 := by
    change axial data (rowsAt data param 0) (radialRoot,site.2) - logSquare site.1 = 0
    rw [rowsAt_zero]; exact sub_eq_zero.mpr value
  refine ⟨branch,bs,atBase.symm ▸ inside,?_⟩
  filter_upwards [bs.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (atBase.symm ▸ inside)),
    smooth.eventually_apply_implicitFunction order inv] with arg inner equation allowed inStrip
  obtain ⟨theta, ht, heq⟩ := exists_phase inStrip.2
  have level : axial data (rowsAt data param arg.1) (branch arg,arg.2.2) = logSquare arg.2.1 :=
    sub_eq_zero.mp (equation.trans atZero)
  have rootEq := inf_square_eq allowed ht (Ioo_subset_Icc_self (logSquare_mem arg.2.1))
    (Ioo_subset_Icc_self inner) ((axial_eq data _ theta _).trans (heq.symm ▸ level))
  calc
    branch arg = FoldedSmoothSquareInverse.sourceAt (sectionAt data param arg.1) (logSquare arg.2.1,theta) := rootEq.symm
    _ = inverse data (rowsAt data param arg.1) arg.2 := by rw [← inverse_eq,heq]

theorem center_model {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Plane} (member : site ∈ strip) :
    ∃ center : Joint → Vec 3, ContDiffAt ℝ 6 center (0,site) ∧ ∀ᶠ arg in 𝓝 (0,site),
      SectionBuffer (sectionAt data param arg.1) → ∀ label, phase label = arg.2.2 →
      place label (center arg) = FoldedSixJetInverseChart.points data param arg.1 arg.2.1 label := by
  obtain ⟨branch,bs,inside,agrees⟩ := root_model tube member
  let origin : Joint := (0,site)
  let rawModel := fun arg : Joint =>
    let rows := rowsAt data param arg.1
    let pos := inputs (branch arg,arg.2.2)
    (!₂[radialCoeff data rows pos,transverseCoeff data rows pos,heightCoeff data rows pos] : Vec 3)
  have coeff := coefficient_inputs tube (val := fun arg : Joint => arg.2.2) (change := Prod.fst) bs
    (by fun_prop) (by fun_prop) inside member.2
  have rawS : ContDiffAt ℝ 6 rawModel origin := by
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index
    · exact coeff.1
    · exact coeff.2.1
    · exact coeff.2.2.2
  have rawEq : ∀ᶠ arg : Joint in 𝓝 origin, SectionBuffer (sectionAt data param arg.1) →
      ∀ label, phase label = arg.2.2 → direction (place label (rawModel arg)) =
        FoldedSixJetInverseChart.points data param arg.1 arg.2.1 label := by
    filter_upwards [agrees] with arg near allowed label same
    have inner : arg.2 ∈ strip := ⟨trivial, same ▸ (phase_mem arg.2.1 label).2⟩
    change _ = sectionSlice (roundSection data (rowsAt data param arg.1)) arg.2.1 label
    rw [slice_eq,same]
    dsimp only [rawModel,raw]
    rw [near allowed inner]
  obtain ⟨label,hl,he⟩ := exists_phase member.2
  have zeroBuffer : SectionBuffer (sectionAt data param 0) := by
    simpa only [sectionAt,rowsAt_zero] using FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have unit : direction (place label (rawModel origin)) = angularSlice data param site.1 label :=
    (rawEq.self_of_nhds zeroBuffer label he).trans (congrFun (congrFun (FoldedSixJetInverseChart.points_zero data param) site.1) label)
  have norm : ‖direction (place label (rawModel origin))‖ = 1 := by
    exact (congrArg norm unit).trans (FoldedHessianMeridianCharts.fitted_unit data tube (site.1,label))
  have positive := positive_of_direction norm
  rw [he] at positive
  have entries := (contDiffAt_piLp 2).mp rawS
  have square : ContDiffAt ℝ 6 (fun arg : Joint => lengthSq arg.2.2 (rawModel arg)) origin :=
    (((entries 0).pow 2).add ((contDiffAt_const.sub ((contDiffAt_snd.comp origin contDiffAt_snd).pow 2)).mul ((entries 1).pow 2))).add ((entries 2).pow 2)
  refine ⟨fun arg => normalize arg.2.2 (rawModel arg), ((square.sqrt positive.ne').inv (sqrt_pos.mpr positive).ne').smul rawS, ?_⟩
  filter_upwards [rawEq] with arg near allowed label same
  rw [← same,place_normalize]; exact near allowed label same

end Cartan.PreparedCayleyCubicInverse
