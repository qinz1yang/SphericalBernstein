import Cartan.Lib.FoldedGateTracePairingReduction
import Cartan.Proof.folded_contact_euler_normal_speed
import Cartan.Proof.folded_parallel_signed_speed_density
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedBracketingCoefficients

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateGlobalTraceOrientation

open Folded SharpContinuation FoldedCenterPreparation FoldedContactNormalVariation FoldedAngularSpliceAssembly
open FoldedContactTestIntegral FoldedContactEulerTesting FoldedGateMixedEuler FoldedGateTracePairingReduction

set_option maxHeartbeats 4000000

private def radius (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) :=
  Real.sqrt (1 - (FoldedAngularSpliceAssembly.center param sectionMap site.1 site.2 2) ^ 2)

private theorem center_velocity (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) :
    deriv (sample param sectionMap site.1 site.2) 0 = FoldedLogMeridianModel.insert
      (radius param sectionMap site • sliceNormal (sectionSlice sectionMap) site.1 site.2, 0) := by
  let points := sectionSlice sectionMap
  have angular : HasDerivAt (parallelSlice points site.1 site.2) (sliceNormal points site.1 site.2) 0 := by
    simpa using FoldedParallelVelocityCross.angle_derivative points site.1 site.2 0
  exact (FoldedLogMeridianModel.insert.hasFDerivAt.comp_hasDerivAt 0 ((angular.const_smul (radius param sectionMap site)).prodMk
    (hasDerivAt_const 0 (FoldedAngularSpliceAssembly.center param sectionMap site.1 site.2 2)))).deriv

theorem exists_orientation (data : MovingData) (dim : ℕ) (hd : 8 ≤ dim) (tube : BufferedTube data (parameter dim))
    (rows : BandRows) (caps : SmoothCapRows (fittedRows data (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection data rows)) (regular : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection data rows))) :
    ∃ orientation : ℝ, |orientation| = 1 ∧ SignedTraceLaw dim (roundSection data rows) orientation := by
  let param := parameter dim
  let sectionMap := roundSection data rows
  let points := sectionSlice sectionMap
  let graph := physicalAngularGraph param sectionMap (0 : Field ℝ)
  let feet := fun site : Site => (sectionBeta sectionMap site.1 site.2, site.2)
  let rad := radius param sectionMap
  let weight := fun site : Site => signedSpeedDensity param sectionMap 0 site.1 site.2
  let signAt := fun site => weight site / rad site
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters hd).1
  have rowsReg := fun band => (caps band).1
  have zeroSmooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have smallZero (time label : ℝ) : |(0 : Field ℝ) time label| ≤ 1/2^23 := by norm_num
  have opened : IsOpen strip := isOpen_univ.prod isOpen_Ioo
  have closed {site : Site} (inside : site ∈ strip) : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have radEq (site : Site) (inside : site ∈ strip) : rad site = Real.sqrt (param / (param + Real.exp (2*site.1))) :=
    congrArg Real.sqrt (FoldedSpliceRadius.center_radius data positive tube rows buffer site.1 (Ioo_subset_Icc_self inside.2))
  have radPos {site : Site} (inside : site ∈ strip) : 0 < rad site := by rw [radEq site inside]; positivity
  have radCont {site : Site} (inside : site ∈ strip) : ContinuousAt rad site := by
    have denom : 0 < param + Real.exp (2*site.1) := by positivity
    have reg : ContinuousAt (fun loc : Site => Real.sqrt (param/(param + Real.exp (2*loc.1)))) site := by fun_prop (disch := exact denom.ne')
    exact reg.congr_of_eventuallyEq (eventually_of_mem (opened.mem_nhds inside) radEq)
  have zeroWeight (site : Site) : parallelWeight param sectionMap site.1 site.2 0 = rad site := by
    simp [parallelWeight, ratio, rad, radius]
  have signed (site : Site) (inside : site ∈ strip) :=
    Proof.folded_parallel_signed_speed_density data dim hd tube rows caps buffer site.1 site.2 inside.2
  have canonical (site : Site) (inside : site ∈ strip) : |signAt site| = 1 ∧ ∀ field : Field ℝ, ChamberSmooth field →
      |field site.1 site.2| ≤ 1/2^23 → signedSpeedDensity param sectionMap field site.1 site.2 =
        signAt site * parallelWeight param sectionMap site.1 site.2 (field site.1 site.2) := by
    obtain ⟨sign, unit, law⟩ := signed site inside
    have base : weight site = sign * rad site := (law 0 zeroSmooth (smallZero ..)).trans (congrArg (sign * ·) (zeroWeight site))
    have eqn : signAt site = sign := (div_eq_iff (radPos inside).ne').mpr base
    rw [eqn]
    exact ⟨unit,law⟩
  have continuous : ContinuousOn signAt strip := by
    intro site inside
    have hood := opened.mem_nhds inside
    have weightNe : weight site ≠ 0 := by
      intro fails
      have unit := (canonical site inside).1
      simp [signAt, fails] at unit
    let raw := fun loc : Site => FoldedMeridianCofactor.areaNormal (graph loc.1 loc.2)
      (derivAxis 0 graph loc.1 loc.2) (derivAxis 1 graph loc.1 loc.2)
    have rawNe : raw (feet site) ≠ 0 := by
      intro hz
      have zero : compactNormal graph (feet site).1 (feet site).2 = 0 := by
        change direction (raw (feet site)) = 0
        simp [hz,direction]
      apply weightNe
      change _ / _ * inner ℝ _ (compactNormal graph (feet site).1 (feet site).2) = 0
      rw [zero, inner_zero_right, mul_zero]
    have footSmooth : ContDiffAt ℝ ∞ feet site := (FoldedInteriorAngularChart.beta_smooth_at data tube rows caps buffer
      site.1 site.2 inside.2).prodMk contDiffAt_snd
    have member : interior (feet site).1 (feet site).2 := ⟨(FoldedSquareInverse.sectionBeta_facts buffer _ (closed inside)).1,inside.2⟩
    have graphSmooth : ContDiffAt ℝ ∞ (uncurry graph) (feet site) := (FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsReg buffer
      zeroSmooth (fun x z _ => (smallZero x z).trans (by norm_num)) member).1
    have rawSmooth : ContDiffAt ℝ ∞ raw (feet site) := FoldedMeridianCofactor.area_smooth graphSmooth
      (CylinderInteriorPartialJets.axis_regular 0 (order := ∞) (by simpa using graphSmooth))
      (CylinderInteriorPartialJets.axis_regular 1 (order := ∞) (by simpa using graphSmooth))
    have normalC : ContinuousAt (fun loc : Site => compactNormal graph (feet loc).1 (feet loc).2) site :=
      (FoldedRoundSectionRegularity.direction_smooth rawSmooth rawNe).continuousAt.comp footSmooth.continuousAt
    have sliceNormalC := (FoldedEndpointAngularFrame.log_normal tube rowsReg buffer site.1 (closed inside)).1.continuousAt
    have velocityC : ContinuousAt (fun loc : Site => deriv (sample param sectionMap loc.1 loc.2) 0) site := by
      simp_rw [center_velocity]
      let velocity := fun loc : Site => (rad loc • sliceNormal points loc.1 loc.2, (0 : ℝ))
      have vc : ContinuousAt velocity site := ((radCont inside).smul sliceNormalC).prodMk (continuousAt_const (y := (0 : ℝ)))
      exact FoldedLogMeridianModel.insert.continuous.continuousAt.comp (x := site) (f := velocity) vc
    have smoothLag := lagrangian_regular positive tube rowsReg buffer zeroSmooth inside ((smallZero ..).trans (by norm_num))
    have massC : ContinuousAt (fun loc : Site => lagrangian points param (loc, FoldedContactEulerTesting.coordinates 0 loc)) site :=
      smoothLag.continuousAt.comp (f := fun loc => (loc, FoldedContactEulerTesting.coordinates 0 loc))
        (continuousAt_id.prodMk (coordinates_regular (zeroSmooth.contDiffAt hood)).continuousAt)
    have refC : ContinuousAt (reference points param) site :=
      (((CylinderTailWeight.mass_continuous positive.le).continuousAt.comp (x := site) continuousAt_fst).mul
        (show ContinuousAt (fun loc : Site => Real.cos (3 * loc.2)) site by fun_prop)).mul
          (continuous_slice positive.le regular inside).jac
    exact (((massC.div refC (reference_pos positive regular inside).ne').mul (velocityC.inner normalC)).div
      (radCont inside) (radPos inside).ne').continuousWithinAt
  let origin : Site := (0, Real.pi/12)
  have start : origin ∈ strip := ⟨trivial,by dsimp [origin]; positivity,by dsimp [origin]; linarith [Real.pi_pos]⟩
  let sign := signAt origin
  have unit : |sign| = 1 := (canonical origin start).1
  have connected : IsPreconnected strip := isPreconnected_univ.prod isPreconnected_Ioo
  have constant : EqOn signAt (fun _ => sign) strip := by
    have signNe : sign ≠ 0 := fun zero => by rw [zero, abs_zero] at unit; exact zero_ne_one unit
    apply connected.eq_of_sq_eq continuous continuousOn_const _ (fun _ => signNe) start rfl
    intro site inside
    change signAt site ^ 2 = sign ^ 2
    rw [← sq_abs, (canonical site inside).1, ← unit, sq_abs]
  refine ⟨sign,unit,?_⟩
  intro field smooth site inside small
  rw [Proof.folded_contact_euler_normal_speed data dim hd tube rows caps buffer field smooth site.1 site.2 inside.2 small,
    (canonical site inside).2 field smooth small, constant inside, mul_assoc]

end Cartan.FoldedGateGlobalTraceOrientation
