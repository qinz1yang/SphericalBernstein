import Cartan.Lib.FoldedContactWeakVariation
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedPreparedContactCalculus

open Folded SharpContinuation FoldedCenterPreparation FoldedContactWeakVariation
open FoldedGatedEnergyIntegrability FoldedPrescribedVolumePairing

variable {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]

private theorem parallel_reg {points : Field (Vec 3)} {site : Dom} {time label height : Dom → ℝ}
    (ps : ContDiffAt ℝ ∞ (uncurry points) (time site,label site))
    (ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time site,label site))
    (ts : ContDiffAt ℝ ∞ time site) (ls : ContDiffAt ℝ ∞ label site) (hs : ContDiffAt ℝ ∞ height site) :
    ContDiffAt ℝ ∞ (fun arg => parallelSlice points (time arg) (label arg) (height arg)) site :=
  (hs.cos.smul (ps.comp site (ts.prodMk ls))).add (hs.sin.smul (ns.comp site (ts.prodMk ls)))

private theorem gap_reg {site : Dom} {field : Dom → Vec 3} (regular : ContDiffAt ℝ ∞ field site) (index : Fin 3) :
    ContDiffAt ℝ ∞ (fun arg => sliceGap (field arg) index) site := by
  have coord := (contDiffAt_piLp 2).mp regular
  fin_cases index
  · exact coord 0
  · exact (coord 0).add (contDiffAt_const.mul (coord 1))
  · exact (coord 0).sub (contDiffAt_const.mul (coord 1))

private theorem gram_positive (velocity tangent : Vec 3) (immersed : tangent ≠ 0) :
    0 < (1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2 := by
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm velocity tangent) 2
  rw [sq_abs, mul_pow] at cs
  nlinarith only [cs, sq_pos_of_pos (norm_pos_iff.mpr immersed)]

theorem density_reg {sectionMap : Field (Vec 4)} {param : ℝ} (positive : 0 < param) (buffer : SectionBuffer sectionMap)
    {site : Dom} {time label height radial angular : Dom → ℝ} (ts : ContDiffAt ℝ ∞ time site)
    (ls : ContDiffAt ℝ ∞ label site) (hs : ContDiffAt ℝ ∞ height site)
    (rs : ContDiffAt ℝ ∞ radial site) (as : ContDiffAt ℝ ∞ angular site)
    (ps : ContDiffAt ℝ ∞ (uncurry (sectionSlice sectionMap)) (time site,label site))
    (inside : label site ∈ Ioo (0 : ℝ) (Real.pi / 6)) (short : |height site| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (fun arg => contactDensity (sectionSlice sectionMap) param (time arg) (label arg)
      (height arg) (radial arg) (angular arg)) site := by
  let points := sectionSlice sectionMap
  have frame := FoldedVolumeAngularFrame.angular_frame buffer (time site) inside short
  have atZero := FoldedVolumeAngularFrame.angular_frame buffer (time site) inside (height := 0) (by norm_num)
  have ns := FoldedEndpointAngularFrame.normal_smooth ps (by
    simpa only [FoldedTubeDualCoordinate.heightVelocity, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul,
      one_smul, zero_add] using atZero.2.2.1)
  let ray := fun arg => deriv (parallelSlice points (time arg) (label arg)) (height arg)
  let timeVector := fun arg => deriv (fun value => parallelSlice points value (label arg) (height arg)) (time arg)
  let angleVector := fun arg => deriv (fun value => parallelSlice points (time arg) value (height arg)) (label arg)
  have rayReg : ContDiffAt ℝ ∞ ray site := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg amp => parallelSlice points (time arg) (label arg) amp) _ hs
    exact parallel_reg ps ns (ts.comp _ contDiffAt_fst) (ls.comp _ contDiffAt_fst) contDiffAt_snd
  have timeReg : ContDiffAt ℝ ∞ timeVector site := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => parallelSlice points val (label arg) (height arg)) _ ts
    exact parallel_reg ps ns contDiffAt_snd (ls.comp _ contDiffAt_fst) (hs.comp _ contDiffAt_fst)
  have angleReg : ContDiffAt ℝ ∞ angleVector site := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => parallelSlice points (time arg) val (height arg)) _ ls
    exact parallel_reg ps ns (ts.comp _ contDiffAt_fst) contDiffAt_snd (hs.comp _ contDiffAt_fst)
  have rateReg : ContDiffAt ℝ ∞ (fun arg => timeRate param (time arg)) site := by
    unfold timeRate; fun_prop (disch := positivity)
  have weightReg : ContDiffAt ℝ ∞ (fun arg => timeWeight param (time arg)) site := by
    unfold timeWeight
    simp only [ite_eq_right_iff.mpr (fun impossible => (positive.ne' impossible).elim)]
    fun_prop (disch := positivity)
  let velocity := fun arg => timeRate param (time arg) • (timeVector arg + radial arg • ray arg)
  let tangent := fun arg => angleVector arg + angular arg • ray arg
  have velocityReg : ContDiffAt ℝ ∞ velocity site := rateReg.smul (timeReg.add (rs.smul rayReg))
  have tangentReg : ContDiffAt ℝ ∞ tangent site := angleReg.add (as.smul rayReg)
  have perpendicular : ⟪angleVector site, ray site⟫_ℝ = 0 := by
    dsimp only [ray]
    rw [(FoldedTubeDualCoordinate.height_derivative ..).deriv]
    exact frame.2.2.2
  have tangentNe : tangent site ≠ 0 := by
    intro vanish
    have eq := congrArg (fun vec : Vec 3 => ⟪angleVector site,vec⟫_ℝ) vanish
    simp only [tangent, inner_add_right, real_inner_smul_right, perpendicular, mul_zero, add_zero,
      inner_zero_right, real_inner_self_eq_norm_sq] at eq
    exact (sq_pos_of_pos (norm_pos_iff.mpr frame.2.1)).ne' eq
  have root := (((contDiffAt_const.add (velocityReg.norm_sq (𝕜 := ℝ))).mul (tangentReg.norm_sq (𝕜 := ℝ))).sub ((velocityReg.inner ℝ tangentReg).pow 2)).sqrt
    (gram_positive (velocity site) (tangent site) tangentNe).ne'
  have parallel := parallel_reg ps ns ts ls hs
  have gaps : ContDiffAt ℝ ∞ (fun arg => ∏ index : Fin 3, sliceGap (parallelSlice points (time arg) (label arg) (height arg)) index) site := by
    simp only [Fin.prod_univ_three]; exact ((gap_reg parallel 0).mul (gap_reg parallel 1)).mul (gap_reg parallel 2)
  exact ((weightReg.div rateReg (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one positive.le _)).ne').mul root).mul gaps

theorem prepared_joint {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {site : ℝ × ℝ} (inside : site ∈ chamber)
    {jet : Jet} (short : |jet.1| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (uncurry (density (sectionSlice (roundSection moving rows)) param)) (site,jet) := by
  have ps := FoldedInteriorAngularChart.slice_smooth moving tube rows caps buffer site.1 site.2 inside.2
  exact density_reg (site := (site,jet)) positive buffer
    (time := fun arg => arg.1.1) (label := fun arg => arg.1.2) (height := fun arg => arg.2.1)
    (radial := fun arg => arg.2.2.1) (angular := fun arg => arg.2.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ps inside.2 short

private theorem regular_of_joint {points : Field (Vec 3)} {param : ℝ} {height : Field ℝ} (smooth : ChamberSmooth height)
    (joint : ∀ site ∈ chamber, ContDiffAt ℝ ∞ (uncurry (density points param)) (site, jetAt height site)) :
    Regular points param height := by
  have domain : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  have jets {site : ℝ × ℝ} (inside : site ∈ chamber) : ContDiffAt ℝ ∞ (jetAt height) site := by
    have reg := (smooth site inside).contDiffAt (domain.mem_nhds inside)
    exact reg.prodMk ((FoldedRoundSectionRegularity.partial_smooth reg 0).prodMk (FoldedRoundSectionRegularity.partial_smooth reg 1))
  constructor
  · intro site inside
    have restrict := (joint site inside).comp (jetAt height site) (contDiffAt_const.prodMk contDiffAt_id)
    exact restrict.differentiableAt (by simp)
  · intro site inside
    have smoothJet := jets inside
    apply ContinuousAt.continuousWithinAt
    apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun pos arg => density points param pos (arg,(jetAt height pos).2)) _ smoothJet.fst
    exact ContDiffAt.comp (g := uncurry (density points param)) (f := fun arg : (ℝ × ℝ) × ℝ => (arg.1,(arg.2,(jetAt height arg.1).2)))
      _ (joint site inside) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ((smoothJet.comp (site,(jetAt height site).1) contDiffAt_fst).snd)))
  · intro site inside
    have smoothJet := jets inside
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun pos arg => density points param pos ((jetAt height pos).1,arg,(jetAt height pos).2.2)) _ smoothJet.snd.fst
    exact ContDiffAt.comp (g := uncurry (density points param))
      (f := fun arg : (ℝ × ℝ) × ℝ => (arg.1,(jetAt height arg.1).1,arg.2,(jetAt height arg.1).2.2)) _ (joint site inside)
      (by
        have pull : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => jetAt height arg.1) (site,(jetAt height site).2.1) :=
          ContDiffAt.comp (g := jetAt height) (f := Prod.fst) (site,(jetAt height site).2.1) smoothJet contDiffAt_fst
        exact contDiffAt_fst.prodMk (pull.fst.prodMk (contDiffAt_snd.prodMk pull.snd.snd)))
  · intro site inside
    have smoothJet := jets inside
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun pos arg => density points param pos ((jetAt height pos).1,(jetAt height pos).2.1,arg)) _ smoothJet.snd.snd
    exact ContDiffAt.comp (g := uncurry (density points param))
      (f := fun arg : (ℝ × ℝ) × ℝ => (arg.1,(jetAt height arg.1).1,(jetAt height arg.1).2.1,arg.2)) _ (joint site inside)
      (by
        have pull : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => jetAt height arg.1) (site,(jetAt height site).2.2) :=
          ContDiffAt.comp (g := jetAt height) (f := Prod.fst) (site,(jetAt height site).2.2) smoothJet contDiffAt_fst
        exact contDiffAt_fst.prodMk (pull.fst.prodMk (pull.snd.fst.prodMk contDiffAt_snd)))

theorem prepared_regular {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} (smooth : ChamberSmooth height)
    (short : ∀ site ∈ chamber, |height site.1 site.2| ≤ 1 / 2 ^ 18) :
    Regular (sectionSlice (roundSection moving rows)) param height :=
  regular_of_joint smooth fun site inside => prepared_joint positive tube caps buffer inside (short site inside)

end Cartan.FoldedPreparedContactCalculus
