import Cartan.Lib.FoldedGraphWindowCalibration
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.FoldedSeedMeridian
import Cartan.Lib.FoldedContactNormalizedHessian
import Cartan.Lib.FoldedBufferedEnergyMass
import Cartan.Lib.FoldedPrescribedVolumePairing
import Cartan.Lib.SeedChamberGeometry
import Cartan.Proof.folded_contact_euler_normal_speed
import Cartan.Proof.folded_parallel_signed_speed_density

noncomputable section

open Function Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedAngularSourceMassChange

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianModel FoldedContactNormalVariation
open FoldedPrescribedVolumePairing

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

abbrev clock (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) := FoldedEndpointRadialWeights.logRadius (sectionMap site.1 site.2 2)

private theorem density_reparam {source target : Field (Vec 4)} {key : ℝ × ℝ → ℝ} {site : ℝ × ℝ}
    (smooth : DifferentiableAt ℝ (uncurry target) (key site,site.2)) (reg : DifferentiableAt ℝ key site)
    (agree : uncurry source =ᶠ[𝓝 site] uncurry target ∘ (fun pos => (key pos,pos.2))) (dim : ℕ) :
    (physicalGeometry dim source site.1 site.2).density = |deriv (fun beta => key (beta,site.2)) site.1| *
      (physicalGeometry dim target (key site) site.2).density := by
  let dest := (key site,site.2)
  let linear := fderiv ℝ (uncurry target) dest
  let keyed := fderiv ℝ key site
  let radial := keyed (1,0)
  let drift := keyed (0,1)
  let vx := derivAxis 0 target dest.1 dest.2
  let vz := derivAxis 1 target dest.1 dest.2
  have joint := (smooth.hasFDerivAt.comp site (reg.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_of_eventuallyEq agree
  have first : derivAxis 0 source site.1 site.2 = radial • vx := by
    rw [PhysicalChamberJets.axis_eq_fderiv joint.differentiableAt,joint.fderiv]
    change linear (radial,0) = radial • derivAxis 0 target dest.1 dest.2
    rw [PhysicalChamberJets.axis_eq_fderiv smooth,← map_smul]
    congr 1
    ext <;> simp [PhysicalChamberJets.axis]
  have second : derivAxis 1 source site.1 site.2 = drift • vx + vz := by
    rw [PhysicalChamberJets.axis_eq_fderiv joint.differentiableAt,joint.fderiv]
    change linear (drift,1) = drift • derivAxis 0 target dest.1 dest.2 + derivAxis 1 target dest.1 dest.2
    rw [PhysicalChamberJets.axis_eq_fderiv smooth,PhysicalChamberJets.axis_eq_fderiv smooth,← map_smul,← map_add]
    congr 1
    ext <;> simp [PhysicalChamberJets.axis]
  have det : (physicalGeometry dim source site.1 site.2).metric.det = radial^2 * (physicalGeometry dim target dest.1 dest.2).metric.det := by
    simp only [physicalGeometry,Matrix.det_fin_two,Matrix.of_apply,first,second,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    dsimp only [vx,vz]; ring
  have same : source site.1 site.2 = target dest.1 dest.2 := agree.self_of_nhds
  have step : deriv (fun beta => key (beta,site.2)) site.1 = radial :=
    (reg.hasFDerivAt.comp_hasDerivAt site.1 ((hasDerivAt_id site.1).prodMk (hasDerivAt_const _ _))).deriv
  change √((physicalGeometry dim source site.1 site.2).metric.det) * (∏ idx, gap (source site.1 site.2).ofLp idx) *
    (source site.1 site.2 2)^(dim-1) = _
  rw [det,same,step,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  change _ = |radial| * (√((physicalGeometry dim target dest.1 dest.2).metric.det) * (∏ idx, gap (target dest.1 dest.2).ofLp idx) * (target dest.1 dest.2 2)^(dim-1))
  ring

theorem clock_smooth {moving : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {site : ℝ × ℝ} (inside : interior site.1 site.2) : ContDiffAt ℝ ∞ (clock (roundSection moving rows)) site := by
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1,pi_pos],inside.2.2.le⟩
  obtain ⟨_,range,reg⟩ := FoldedEndpointGraphChart.sample_data tube regular buffer site inside.1 valid
  exact ((FoldedEndpointRadialWeights.smooth_weights positive range).1.comp site reg)

set_option maxHeartbeats 1300000 in
theorem physical_change {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    let param := parameter dim
    let sectionMap := roundSection moving rows
    let k := clock sectionMap
    (physicalGeometry dim (dilatedSection param sectionMap) site.1 site.2).density =
      |deriv (fun beta => k (beta,site.2)) site.1| * (physicalGeometry dim (model param sectionMap 0) (k site) site.2).density := by
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let k := clock sectionMap
  let dest := (k site,site.2)
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  have regular := fun band => (caps band).1
  have reg := (FoldedGraphWindowCalibration.model_regular hp tube regular buffer (height := 0) contDiffOn_const (by intros; norm_num)
    (site := dest) ⟨trivial,inside.2⟩).1
  apply density_reparam (source := dilatedSection param sectionMap) (target := model param sectionMap 0) (key := k) (site := site)
    (reg.differentiableAt (by simp)) ((clock_smooth hp tube regular buffer inside).differentiableAt (by simp))
  have domain := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  filter_upwards [domain] with pos h
  have valid : pos.2 ∈ labels := ⟨by linarith [h.2.1,pi_pos],h.2.2.le⟩
  exact (FoldedSeedMeridian.zero_graph_eq (sectionMap := sectionMap) (beta := pos.1) (label := pos.2) hp buffer h.1 valid (FoldedMeridianUndilation.roundSection_unit moving rows tube valid)).symm.trans
    (sample_eq (beta := pos.1) (label := pos.2) hp tube buffer 0 h.1 valid)

set_option maxHeartbeats 1600000 in
theorem center_mass {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection moving rows))) {site : ℝ × ℝ}
    (inside : site.2 ∈ Ioo (0:ℝ) (π/6)) :
    let param := parameter dim
    let sectionMap := roundSection moving rows
    3 / (√param)^5 * (physicalGeometry dim (model param sectionMap 0) site.1 site.2).density = mass param sectionMap site := by
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let sl := measureSlice points param site.1 site.2
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  have valid : site.2 ∈ labels := ⟨by linarith [inside.1,pi_pos],inside.2.le⟩
  have rowsReg := fun band => (caps band).1
  have strip : site ∈ FoldedGraphWindowCalibration.strip := ⟨trivial,inside⟩
  have ps := (FoldedEndpointAngularFrame.log_slice tube rowsReg buffer site.1 valid).1
  have ns := (FoldedEndpointAngularFrame.log_normal tube rowsReg buffer site.1 valid).1
  have d := FoldedLogGraphContactGram.density_model (dim := dim) (points := points) (height := 0) (site := site) (by omega) ps ns contDiffAt_const
    (FoldedGraphWindowCalibration.angular_data tube rowsReg buffer (height := 0) contDiffOn_const strip).2
  have zero (index : Fin 2) : derivAxis index (0:Field ℝ) site.1 site.2 = 0 := by simp [derivAxis]
  change (physicalGeometry dim (model param sectionMap 0) site.1 site.2).density = (√param)^5 * contactDensity points param site.1 site.2 0 _ _ at d
  rw [zero,zero] at d
  have factor := FoldedContactNormalizedHessian.contact_identity param points hp regular site.1 site.2 inside 0 (by simp) 0 0
  have ratio : 0 < √(1+sl.speed^2) := sqrt_pos.mpr (by positivity)
  have norm : (FoldedChamberHessianFiber.dataAt points param site.1 site.2).density 0 (FoldedChamberHessianFiber.normalizedSlope sl (timeRate param site.1 * 0) 0) = 1 := by
    simp [FoldedChamberHessianFiber.Fiber.density,FoldedChamberHessianFiber.normalizedSlope,FoldedChamberHessianFiber.dataAt,sl,ratio.ne',
      show √(1+(measureSlice points param site.1 site.2).speed^2) ≠ 0 from ratio.ne']
  dsimp only
  rw [d,factor,norm,mul_one]
  unfold mass sliceMass FoldedChamberHessianFiber.massRatio
  dsimp only [param,points,sectionMap,sl]
  field_simp [(sqrt_pos.mpr hp).ne'] <;> ring

theorem center_trace_square {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0:ℝ) (π/6)) :
    let param := parameter dim
    let sectionMap := roundSection moving rows
    (contactTrace (sectionSlice sectionMap) param 0 site.1 site.2)^2 =
      (FoldedBindingSourceLoad.density dim sectionMap (sectionBeta sectionMap site.1 site.2) site.2)^2 := by
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let beta := sectionBeta sectionMap site.1 site.2
  have valid : site.2 ∈ labels := ⟨by linarith [inside.1,pi_pos],inside.2.le⟩
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  have agree (source angle : ℝ) (h : interior source angle) : physicalAngularGraph param sectionMap 0 source angle = dilatedSection param sectionMap source angle := by
    have hl : angle ∈ labels := ⟨by linarith [h.2.1,pi_pos],h.2.2.le⟩
    exact FoldedSeedMeridian.zero_graph_eq hp buffer h.1 hl (FoldedMeridianUndilation.roundSection_unit moving rows tube hl)
  have base := (FoldedSquareInverse.sectionBeta_facts buffer site.1 valid).1
  have eqn := congrArg PhysicalGeometry.trace (SeedChamberGeometry.geometry_eq agree dim (beta := beta) (label := site.2) ⟨base,inside⟩)
  obtain ⟨orientation,unit,speed⟩ := Proof.folded_parallel_signed_speed_density moving dim dimension tube rows caps buffer site.1 site.2 inside
  have sign : orientation^2 = 1 := by rw [← sq_abs,unit]; norm_num
  dsimp only
  rw [Proof.folded_contact_euler_normal_speed moving dim dimension tube rows caps buffer 0 contDiffOn_const site.1 site.2 inside (by norm_num),
    speed 0 contDiffOn_const (by norm_num),mul_pow,mul_pow,sign,one_mul]
  change (√_ * FoldedAngularSpliceAssembly.ratio param sectionMap site.1 site.2 0)^2 * ((physicalGeometry dim (physicalAngularGraph param sectionMap 0) beta site.2).trace)^2 = _
  rw [eqn,show FoldedAngularSpliceAssembly.ratio param sectionMap site.1 site.2 0 = 1 by simp [FoldedAngularSpliceAssembly.ratio],mul_one]
  exact (mul_pow ..).symm

end Cartan.FoldedAngularSourceMassChange
