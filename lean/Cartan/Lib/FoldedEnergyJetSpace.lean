import Cartan.Lib.FoldedPreparedContactCalculus
import Cartan.Lib.FoldedRadialEnergyCutoff
import Cartan.Lib.ChartSquaredLpCompletion

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.FoldedEnergyJetSpace

open Folded SharpContinuation FoldedEnergyTesting FoldedContactWeakVariation FoldedCenterPreparation
open FoldedPrescribedVolumePairing FoldedGatedEnergyIntegrability

abbrev Site := ℝ × ℝ
abbrev Hilbert := Lp (Vec 3) 2 stripMeasure

def sliceAt (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) :=
  measureSlice (sectionSlice sectionMap) param site.1 site.2

def encode (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (jet : Jet) : Vec 3 :=
  let slice := sliceAt param sectionMap site
  √(mass param sectionMap site) • !₂[jet.1, (timeRate param site.1 * jet.2.1 - slice.drift * jet.2.2) / √(1 + slice.speed ^ 2),
    jet.2.2 / slice.length]

def encoded (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ) (site : Site) :=
  encode param sectionMap site (jetAt field site)

theorem jet_regular {field : Field ℝ} {site : Site} (smooth : ChamberSmooth field) (inside : site ∈ chamber) :
    ContDiffAt ℝ ∞ (jetAt field) site := by
  have reg := (smooth site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)
  exact reg.prodMk ((FoldedRoundSectionRegularity.partial_smooth reg 0).prodMk (FoldedRoundSectionRegularity.partial_smooth reg 1))

theorem jet_smul (coeff : ℝ) (field : Field ℝ) (site : Site) : jetAt (coeff • field) site = coeff • jetAt field site := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact deriv_const_smul_field (x := site.1) coeff (fun val => field val site.2)
  · exact deriv_const_smul_field (x := site.2) coeff (field site.1)

theorem jet_zero (site : Site) : jetAt 0 site = 0 := by
  simpa only [zero_smul] using jet_smul 0 (0 : Field ℝ) site

theorem jet_add {first second : Field ℝ} {site : Site}
    (hf : DifferentiableAt ℝ (uncurry first) site) (hs : DifferentiableAt ℝ (uncurry second) site) :
    jetAt (first + second) site = jetAt first site + jetAt second site := by
  have left := FoldedRadialEnergyCutoff.axis_hasDerivAt hf
  have right := FoldedRadialEnergyCutoff.axis_hasDerivAt hs
  exact Prod.ext rfl (Prod.ext (left.1.add right.1).deriv (left.2.add right.2).deriv)

theorem jet_sub {first second : Field ℝ} {site : Site}
    (hf : DifferentiableAt ℝ (uncurry first) site) (hs : DifferentiableAt ℝ (uncurry second) site) :
    jetAt (first - second) site = jetAt first site - jetAt second site := by
  have left := FoldedRadialEnergyCutoff.axis_hasDerivAt hf
  have right := FoldedRadialEnergyCutoff.axis_hasDerivAt hs
  exact Prod.ext rfl (Prod.ext (left.1.sub right.1).deriv (left.2.sub right.2).deriv)

theorem jet_test_zero {test : chamberTests} {site : Site} (outside : site ∉ tsupport test.val) :
    jetAt (testField test) site = 0 := by
  have same := notMem_tsupport_iff_eventuallyEq.mp outside
  have dx := (CylinderChamberDensity.radial_hasDerivAt test site.1 site.2).deriv
  have dz := (CylinderChamberDensity.angular_hasDerivAt test site.1 site.2).deriv
  change (test.val site, deriv (fun arg => test.val (arg,site.2)) site.1, deriv (fun arg => test.val (site.1,arg)) site.2) = 0
  rw [dx, dz, same.eq_of_nhds]
  simp [CylinderChamberDensity.radialD, CylinderChamberDensity.angularD, same.fderiv_eq]

theorem encode_add (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (first second : Jet) :
    encode param sectionMap site (first + second) = encode param sectionMap site first + encode param sectionMap site second := by
  ext index
  fin_cases index <;> simp [encode] <;> ring

theorem encode_smul (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (coeff : ℝ) (value : Jet) :
    encode param sectionMap site (coeff • value) = coeff • encode param sectionMap site value := by
  ext index
  fin_cases index <;> simp [encode] <;> ring

theorem encode_sub (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (first second : Jet) :
    encode param sectionMap site (first - second) = encode param sectionMap site first - encode param sectionMap site second := by
  rw [sub_eq_add_neg first second, ← neg_one_smul ℝ second, encode_add, encode_smul, neg_one_smul, sub_eq_add_neg]

theorem encode_zero (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) : encode param sectionMap site 0 = 0 := by
  simpa only [zero_smul] using encode_smul param sectionMap site 0 (0 : Jet)

def decode (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (value : Vec 3) : Jet :=
  let slice := sliceAt param sectionMap site
  let weight := √(mass param sectionMap site)
  (value 0 / weight, (√(1 + slice.speed ^ 2) * value 1 + slice.drift * slice.length * value 2) /
    (timeRate param site.1 * weight), slice.length * value 2 / weight)

structure Frame (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  positive : 0 < param
  massPos : ∀ site ∈ chamber, 0 < mass param sectionMap site
  lengthPos : ∀ site ∈ chamber, 0 < (sliceAt param sectionMap site).length
  massCont : ContinuousOn (mass param sectionMap) chamber
  lengthCont : ContinuousOn (fun site => (sliceAt param sectionMap site).length) chamber
  speedCont : ContinuousOn (fun site => (sliceAt param sectionMap site).speed) chamber
  driftCont : ContinuousOn (fun site => (sliceAt param sectionMap site).drift) chamber

private theorem density_one (param : ℝ) (sectionMap : Field (Vec 4)) : energyDensity param sectionMap 1 = mass param sectionMap := by
  funext site; simp [energyDensity, slopeSq, derivAxis]

private theorem frame_of_jets {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param) (buffer : SectionBuffer sectionMap)
    (massContinuous : ContinuousOn (mass param sectionMap) chamber)
    (reg : ∀ {site : Site}, site ∈ chamber → ContDiffAt ℝ ∞ (uncurry (sectionSlice sectionMap)) site)
    (normalReg : ∀ {site : Site}, site ∈ chamber → ContDiffAt ℝ ∞ (uncurry (sliceNormal (sectionSlice sectionMap))) site) : Frame param sectionMap := by
  let points := sectionSlice sectionMap
  have lengthPos {site : Site} (inside : site ∈ chamber) : 0 < (sliceAt param sectionMap site).length := norm_pos_iff.mpr
    (FoldedInteriorAngularChart.tangent_nonzero buffer site.1 site.2 ⟨by linarith [inside.2.1, Real.pi_pos],inside.2.2.le⟩)
  have tangent {site : Site} (inside : site ∈ chamber) := (FoldedRoundSectionRegularity.partial_smooth (reg inside) 1).continuousAt
  have velocity {site : Site} (inside : site ∈ chamber) := ((CylinderTailWeight.rate_continuous param).comp continuous_fst).continuousAt.smul
    (FoldedRoundSectionRegularity.partial_smooth (reg inside) 0).continuousAt
  refine ⟨positive, ?_, fun _ h => lengthPos h, massContinuous, fun _ h => (tangent h).norm.continuousWithinAt,
    fun _ h => ((velocity h).inner (normalReg h).continuousAt).continuousWithinAt, ?_⟩
  · intro site inside
    have cosine := Real.cos_pos_of_mem_Ioo (x := 3 * site.2) ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
    exact mul_pos (mul_pos (mul_pos (div_pos (CylinderTailWeight.weight_pos positive.le _) (zero_lt_one.trans_le
      (CylinderTailWeight.rate_ge_one positive.le _))) (mul_pos (by norm_num) cosine))
      (FoldedBufferedEnergyMass.jac_positive buffer _ _ inside.2)) (Real.sqrt_pos.mpr (by positivity))
  · intro site inside
    exact (((velocity inside).inner (tangent inside)).div ((tangent inside).norm.pow 2) (pow_ne_zero 2 (lengthPos inside).ne')).continuousWithinAt

theorem preparedFrame {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) : Frame param (roundSection moving rows) := by
  have valid {site : Site} (inside : site ∈ chamber) : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos],inside.2.2.le⟩
  apply frame_of_jets positive buffer
  · rw [← density_one]; exact density_continuousOn positive.le tube (fun band => (caps band).1) buffer (show ChamberSmooth (1 : Field ℝ) from contDiffOn_const)
  · intro site inside; exact FoldedInteriorAngularChart.slice_smooth moving tube rows caps buffer site.1 site.2 inside.2
  · intro site inside; exact (FoldedEndpointAngularFrame.log_normal tube (fun band => (caps band).1) buffer site.1 (valid inside)).1

theorem decode_encode {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) {site : Site}
    (inside : site ∈ chamber) (value : Jet) : decode param sectionMap site (encode param sectionMap site value) = value := by
  have root := (Real.sqrt_pos.mpr (frame.massPos site inside)).ne'
  have ratio : √(1 + (sliceAt param sectionMap site).speed ^ 2) ≠ 0 := by positivity
  have length := (frame.lengthPos site inside).ne'
  have rate := (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one frame.positive.le site.1)).ne'
  ext <;> simp [decode, encode] <;> (field_simp [root, ratio, length, rate]; try ring)

theorem encode_joint {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) {site : Site}
    (inside : site ∈ chamber) (value : Jet) : ContinuousAt (uncurry (encode param sectionMap)) (site,value) := by
  have near := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have lift {f : Site → ℝ} (cont : ContinuousOn f chamber) : ContinuousAt (fun arg : Site × Jet => f arg.1) (site,value) :=
    (cont.continuousAt near).comp continuousAt_fst
  apply (lift frame.massCont).sqrt.smul
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro index
  fin_cases index
  · exact continuousAt_fst.comp continuousAt_snd
  · apply ContinuousAt.div _ (((continuousAt_const (y := (1 : ℝ))).add ((lift frame.speedCont).pow 2)).sqrt) (show √(1 + (sliceAt param sectionMap site).speed ^ 2) ≠ 0 by positivity)
    exact ((((CylinderTailWeight.rate_continuous param).comp (continuous_fst.comp continuous_fst)).continuousAt).mul (by fun_prop)).sub
      ((lift frame.driftCont).mul (by fun_prop))
  · exact (show ContinuousAt (fun arg : Site × Jet => arg.2.2.2) (site,value) by fun_prop).div (lift frame.lengthCont) (frame.lengthPos site inside).ne'

theorem decode_joint {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) {site : Site}
    (inside : site ∈ chamber) (value : Vec 3) : ContinuousAt (uncurry (decode param sectionMap)) (site,value) := by
  have near := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have lift {f : Site → ℝ} (cont : ContinuousOn f chamber) : ContinuousAt (fun arg : Site × Vec 3 => f arg.1) (site,value) :=
    (cont.continuousAt near).comp continuousAt_fst
  have coord (index : Fin 3) : ContinuousAt (fun arg : Site × Vec 3 => arg.2 index) (site,value) :=
    (PiLp.continuous_apply 2 _ index).continuousAt.comp continuousAt_snd
  have weight := (lift frame.massCont).sqrt
  have pos := (Real.sqrt_pos.mpr (frame.massPos site inside)).ne'
  have rate := (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one frame.positive.le site.1)).ne'
  have numerator := ((((continuousAt_const (y := (1 : ℝ))).add ((lift frame.speedCont).pow 2)).sqrt.mul (coord 1)).add
    (((lift frame.driftCont).mul (lift frame.lengthCont)).mul (coord 2)))
  have timeCont := ((CylinderTailWeight.rate_continuous param).comp (continuous_fst.comp continuous_fst)).continuousAt (x := (site,value))
  exact ((coord 0).div weight pos).prodMk ((numerator.div (timeCont.mul weight) (mul_ne_zero rate pos)).prodMk
    (((lift frame.lengthCont).mul (coord 2)).div weight pos))

theorem norm_sq_encoded {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) (field : Field ℝ)
    {site : Site} (inside : site ∈ chamber) : ‖encoded param sectionMap field site‖ ^ 2 = energyDensity param sectionMap field site := by
  let slice := sliceAt param sectionMap site
  rw [encoded, encode, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (frame.massPos site inside).le]
  apply congrArg (fun val => mass param sectionMap site * val)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [jetAt, Matrix.cons_val, Real.norm_eq_abs, sq_abs, div_pow, slopeSq, sliceAt]
  rw [Real.sq_sqrt (by positivity), add_assoc]

theorem encoded_memLp {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) {field : Field ℝ}
    (smooth : ChamberSmooth field) (finite : Integrable (energyDensity param sectionMap field) stripMeasure) :
    MemLp (encoded param sectionMap field) 2 stripMeasure := by
  have cont : ContinuousOn (encoded param sectionMap field) chamber := fun site inside =>
    (ContinuousAt.comp (g := uncurry (encode param sectionMap)) (f := fun arg : Site => (arg,jetAt field arg))
      (encode_joint frame inside (jetAt field site)) (continuousAt_id.prodMk (jet_regular smooth inside).continuousAt)).continuousWithinAt
  apply (memLp_two_iff_integrable_sq_norm (stripMeasure_eq ▸ cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo))).2
  exact finite.congr (ae_interior.mono fun site inside => (norm_sq_encoded frame field ⟨mem_univ _,inside⟩).symm)

theorem energyNorm_eq_norm {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap) {field : Field ℝ}
    (member : MemLp (encoded param sectionMap field) 2 stripMeasure) :
    energyNorm param sectionMap field = ‖member.toLp _‖ := by
  have eq : (fun site => ‖encoded param sectionMap field site‖ ^ 2) =ᵐ[stripMeasure] energyDensity param sectionMap field :=
    ae_interior.mono fun _ inside => norm_sq_encoded frame field ⟨mem_univ _,inside⟩
  have finite' : Integrable (fun site => ‖encoded param sectionMap field site‖ ^ 2) stripMeasure :=
    (memLp_two_iff_integrable_sq_norm member.aestronglyMeasurable).mp member
  rw [energyNorm, energySq_eq_integral (finite'.congr eq), ← integral_congr_ae eq]
  have normEq : ‖member.toLp _‖ ^ 2 = ∫ site, ‖encoded param sectionMap field site‖ ^ 2 ∂stripMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [member.coeFn_toLp] with site equal
    rw [real_inner_self_eq_norm_sq, equal]
  rw [← normEq, Real.sqrt_sq (norm_nonneg _)]

end Cartan.FoldedEnergyJetSpace
