import Cartan.Lib.FoldedAngularSourceMassChange
import Cartan.Lib.FoldedContactTestIntegral
import Cartan.Lib.FoldedSourceEnergyIntegral
import Cartan.Lib.FoldedCenterEnergyLoad

noncomputable section

open Set Filter Function Topology MeasureTheory Real
open scoped ContDiff

namespace Cartan.FoldedSourceToAngularLoad

open Folded SharpContinuation FoldedCenterPreparation FoldedPrescribedVolumePairing FoldedCenterEnergyLoad
open FoldedAngularSourceMassChange FittedPhysicalEnergyBudget FoldedGatedEnergyIntegrability FoldedLogMeridianModel

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

private def major (param : ℝ) (field : Field (Vec 4)) (site : ℝ × ℝ) :=
  mass param field site * (contactTrace (sectionSlice field) param 0 site.1 site.2)^2

private theorem load_data {param : ℝ} {field : Field (Vec 4)} (hp : 0 < param) (buffer : SectionBuffer field)
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice field))
    (jet : FoldedContactWeakVariation.Regular (sectionSlice field) param 0) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    ContinuousAt (fun pos => load param field pos ^ 2) site ∧ ContinuousAt (major param field) site ∧
    load param field site ^ 2 ≤ major param field site := by
  let points := sectionSlice field
  let numerator := fun pos : ℝ × ℝ => derivAxis 0 (curry (FoldedContactWeakVariation.timeFlux points param 0)) pos.1 pos.2 +
    derivAxis 1 (curry (FoldedContactWeakVariation.angularFlux points param 0)) pos.1 pos.2 - FoldedContactWeakVariation.direct points param 0 pos
  let den := fun pos : ℝ × ℝ => timeWeight param pos.1 / timeRate param pos.1 * cos (3*pos.2) * (measureSlice points param pos.1 pos.2).jac
  let sl := measureSlice points param site.1 site.2
  let trace := fun pos : ℝ × ℝ => contactTrace points param 0 pos.1 pos.2
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have timeReg : ContDiffAt ℝ 1 (uncurry (curry (FoldedContactWeakVariation.timeFlux points param 0))) site := jet.time.contDiffAt hood
  have labelReg : ContDiffAt ℝ 1 (uncurry (curry (FoldedContactWeakVariation.angularFlux points param 0))) site := jet.angle.contDiffAt hood
  have cn : ContinuousAt numerator site := (((CylinderInteriorPartialJets.axis_regular (order := 0) 0 timeReg).continuousAt).add
    (CylinderInteriorPartialJets.axis_regular (order := 0) 1 labelReg).continuousAt).sub (jet.direct.continuousAt hood)
  have labelInside : site.2 ∈ Ioo (0:ℝ) (π/6) := inside.2
  have cosine := cos_pos_of_mem_Ioo (x := 3*site.2) ⟨by linarith [labelInside.1,pi_pos],by linarith [labelInside.2]⟩
  have radial := (CylinderTailWeight.mass_continuous hp.le).continuousAt.comp (continuousAt_fst (p := site))
  have radialPos : 0 < timeWeight param site.1 / timeRate param site.1 := div_pos (CylinderTailWeight.weight_pos hp.le _) (FoldedLogMeridianWeights.rate_pos hp _)
  have slices := FoldedContactTestIntegral.continuous_slice hp.le regular inside
  have jpos := FoldedBufferedEnergyMass.jac_positive buffer param site.1 labelInside
  have cd : ContinuousAt den site := (radial.mul (by fun_prop)).mul slices.jac
  have ct : ContinuousAt trace site := cn.div cd (mul_pos (mul_pos radialPos cosine) jpos).ne'
  have cs : ContinuousAt (sliceMass param field) site := (radial.mul (by fun_prop)).mul slices.jac
  have cm : ContinuousAt (mass param field) site := cs.mul (continuousAt_const.add (slices.speed.pow 2)).sqrt
  have sp : 0 < sliceMass param field site := mul_pos (mul_pos radialPos (mul_pos (by norm_num) cosine)) jpos
  have ratio : 1 ≤ √(1+sl.speed^2) := by rw [Real.one_le_sqrt]; linarith only [sq_nonneg sl.speed]
  have massLe : sliceMass param field site ≤ mass param field site := le_mul_of_one_le_right sp.le ratio
  have mp := sp.trans_le massLe
  refine ⟨((cs.mul ct).div cm.sqrt (Real.sqrt_pos.mpr mp).ne' |>.pow 2),cm.mul (ct.pow 2),?_⟩
  change (sliceMass param field site * trace site / √(mass param field site))^2 ≤ mass param field site * trace site^2
  rw [div_pow,mul_pow,Real.sq_sqrt mp.le,div_le_iff₀ mp]
  exact (mul_le_mul_of_nonneg_right ((sq_le_sq₀ sp.le mp.le).mpr massLe) (sq_nonneg (trace site))).trans_eq (by ring)

private theorem source_eq {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection moving rows))) {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    let param := parameter dim
    let field := roundSection moving rows
    let key := clock field
    sourceLoad dim field site.1 site.2 = |deriv (fun beta => key (beta,site.2)) site.1| * major param field (key site,site.2) := by
  let param := parameter dim
  let field := roundSection moving rows
  let key := clock field
  let dest := (key site,site.2)
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1,pi_pos],inside.2.2.le⟩
  have back : sectionBeta field (key site) site.2 = site.1 := FoldedSeedMeridian.recover_beta buffer inside.1 valid
  have geom := physical_change dimension tube caps buffer inside
  have massEq := center_mass dimension tube caps buffer regular (site := dest) inside.2
  have trace := center_trace_square dimension tube caps buffer (site := dest) inside.2
  change (contactTrace (sectionSlice field) param 0 dest.1 dest.2)^2 = (FoldedBindingSourceLoad.density dim field (sectionBeta field (key site) site.2) site.2)^2 at trace
  rw [back] at trace
  change 3 / (√param)^5 * (physicalGeometry dim (dilatedSection param field) site.1 site.2).density *
    (FoldedBindingSourceLoad.density dim field site.1 site.2)^2 = _
  change (physicalGeometry dim (dilatedSection param field) site.1 site.2).density =
    |deriv (fun beta => key (beta,site.2)) site.1| * (physicalGeometry dim (model param field 0) dest.1 dest.2).density at geom
  change 3 / (√param)^5 * (physicalGeometry dim (model param field 0) dest.1 dest.2).density = mass param field dest at massEq
  rw [geom,← trace]
  change _ = _ * (mass param field dest * _)
  rw [← massEq]; ring

theorem of_source_budget {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (reg : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection moving rows)))
    (bound : FoldedSourceEnergyIntegral.integral dim (roundSection moving rows) ≤ ENNReal.ofReal ((1/2^52:ℝ)^2)) :
    IntegratedLoad (parameter dim) (roundSection moving rows) := by
  let param := parameter dim
  let field := roundSection moving rows
  let key := clock field
  let source := fun site : ℝ × ℝ => sourceLoad dim field site.1 site.2
  let heightSet := Ioo (0:ℝ) (π/2)
  let angles := Ioo (0:ℝ) (π/6)
  let squared := fun site => load param field site ^ 2
  let converted := major param field
  let sourceMeasure := ((volume : Measure ℝ).restrict heightSet).prod ((volume : Measure ℝ).restrict angles)
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  have jet := FoldedPreparedContactCalculus.prepared_regular (height := 0) hp tube caps buffer contDiffOn_const (by intros; norm_num)
  have data (site : ℝ × ℝ) (hs : site ∈ chamber) := load_data hp buffer reg jet hs
  have cm : ContinuousOn converted chamber := fun site hs => (data site hs).2.1.continuousWithinAt
  have csq : ContinuousOn squared chamber := fun site hs => (data site hs).1.continuousWithinAt
  have sm : AEStronglyMeasurable squared stripMeasure := by
    rw [FoldedGatedEnergyIntegrability.stripMeasure_eq]; exact csq.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
  have am : AEMeasurable (fun site => ENNReal.ofReal (converted site)) stripMeasure := by
    rw [FoldedGatedEnergyIntegrability.stripMeasure_eq]; exact (ENNReal.continuous_ofReal.comp_continuousOn cm).aemeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
  have sourceEq (site : ℝ × ℝ) (inside : site ∈ heightSet ×ˢ angles) := source_eq dimension tube caps buffer reg inside
  have sk (site : ℝ × ℝ) (inside : site ∈ heightSet ×ˢ angles) : ContDiffAt ℝ ∞ key site := clock_smooth hp tube (fun band => (caps band).1) buffer inside
  have sc : ContinuousOn source (heightSet ×ˢ angles) := by
    intro site inside
    let dest := fun pos : ℝ × ℝ => (key pos,pos.2)
    have kc := sk site inside
    have c1 : ContinuousAt (fun pos : ℝ × ℝ => deriv (fun beta => key (beta,pos.2)) pos.1) site :=
      (CylinderInteriorPartialJets.axis_regular (field := curry key) (order := 0) 0 (kc.of_le (by simp))).continuousAt
    have c2 := (data (dest site) ⟨trivial,inside.2⟩).2.1.comp (kc.continuousAt.prodMk continuousAt_snd)
    have near := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
    exact (c1.abs.mul c2).continuousWithinAt.congr (fun p h => sourceEq p h) (sourceEq site inside)
  have sam : AEMeasurable (fun site => ENNReal.ofReal (source site)) sourceMeasure := by
    change AEMeasurable _ (((volume : Measure ℝ).restrict heightSet).prod ((volume : Measure ℝ).restrict angles))
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (ENNReal.continuous_ofReal.comp_continuousOn sc).aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have substitution (label : ℝ) (inLabel : label ∈ angles) :
      (∫⁻ time : ℝ, ENNReal.ofReal (converted (time,label))) = ∫⁻ beta in heightSet, ENNReal.ofReal (source (beta,label)) := by
    have valid : label ∈ labels := ⟨by linarith [inLabel.1,pi_pos],inLabel.2.le⟩
    let clockAt := fun beta => key (beta,label)
    have left (beta) (hb : beta ∈ heightSet) : sectionBeta field (clockAt beta) label = beta := FoldedSeedMeridian.recover_beta buffer hb valid
    have onto : clockAt '' heightSet = univ := by
      apply eq_univ_of_forall
      intro time
      obtain ⟨inside,pos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
      exact ⟨_,inside,FoldedLogMeridianModel.log_of_level pos level⟩
    have inj : InjOn clockAt heightSet := fun x hx y hy eq => (left x hx).symm.trans ((congrArg (fun time => sectionBeta field time label) eq).trans (left y hy))
    have derivative (beta) (hb : beta ∈ heightSet) : HasDerivWithinAt clockAt (deriv clockAt beta) heightSet beta :=
      (((sk (beta,label) ⟨hb,inLabel⟩).differentiableAt (by simp)).comp (f := fun x => (x,label)) beta (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt.hasDerivWithinAt
    have swap := lintegral_image_eq_lintegral_abs_deriv_mul (s := heightSet) measurableSet_Ioo derivative inj (fun time => ENNReal.ofReal (converted (time,label)))
    rw [onto,setLIntegral_univ] at swap
    refine swap.trans (setLIntegral_congr_fun measurableSet_Ioo (fun beta hb => ?_))
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact congrArg ENNReal.ofReal (sourceEq (beta,label) ⟨hb,inLabel⟩).symm
  have cap : (∫⁻ site, ENNReal.ofReal (squared site) ∂stripMeasure) ≤ ENNReal.ofReal ((1/2^52:ℝ)^2) := by
    refine le_trans ?_ bound
    calc
      _ ≤ ∫⁻ site, ENNReal.ofReal (converted site) ∂stripMeasure := lintegral_mono_ae (ae_interior.mono fun site hs => ENNReal.ofReal_le_ofReal (data site ⟨trivial,hs⟩).2.2)
      _ = ∫⁻ label in angles, ∫⁻ time : ℝ, ENNReal.ofReal (converted (time,label)) := lintegral_prod_symm _ am
      _ = ∫⁻ label in angles, ∫⁻ beta in heightSet, ENNReal.ofReal (source (beta,label)) := setLIntegral_congr_fun measurableSet_Ioo substitution
      _ = FoldedSourceEnergyIntegral.integral dim field := (lintegral_lintegral_swap (f := fun beta label => ENNReal.ofReal (source (beta,label))) sam).symm
  have nonneg : 0 ≤ᵐ[stripMeasure] squared := Eventually.of_forall fun _ => sq_nonneg _
  refine ⟨⟨sm,(hasFiniteIntegral_iff_ofReal nonneg).mpr (cap.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  change (∫ site, squared site ∂stripMeasure) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae nonneg sm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top cap).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))

end Cartan.FoldedSourceToAngularLoad
