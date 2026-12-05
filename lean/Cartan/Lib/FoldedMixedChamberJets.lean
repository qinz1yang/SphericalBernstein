import Cartan.Lib.FoldedMixedFiberDifferential
import Cartan.Lib.FoldedContactJetIntegration
import Cartan.Lib.FoldedGateJacobiTesting

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedMixedChamberJets

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral
open FoldedContactJetIntegration FoldedMixedFiberDifferential

abbrev Site := ℝ × ℝ

def fieldJet (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (site : Site) : Jet :=
  (field site.1 site.2, slope points param field site)

def siteCoeff (points : Field (Vec 3)) (param : ℝ) (site : Site) : Coeff :=
  coeff (dataAt points param site.1 site.2)

theorem weight_cont {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    {site : Site} (inside : site ∈ strip) : ContinuousAt (weight points param) site := by
  have jets := continuous_slice hp regular inside
  have mass := (CylinderTailWeight.mass_continuous hp).continuousAt.comp (continuousAt_fst (p := site))
  exact (mass.mul (by fun_prop)).mul (jets.jac.mul (continuousAt_const.add (jets.speed.pow 2)).sqrt)

theorem coeff_cont {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    {site : Site} (inside : site ∈ strip) : ContinuousAt (siteCoeff points param) site := by
  have jets := continuous_slice hp regular inside
  exact (continuousAt_pi.mpr jets.curv).prodMk (jets.speed.prodMk (jets.speedZ.div jets.length
    (regular.2 site.1 site.2 inside.2).2.1.ne'))

theorem field_cont {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    {field : Field ℝ} (smoothField : ChamberSmooth field) {site : Site} (inside : site ∈ strip) :
    ContinuousAt (fieldJet points param field) site := by
  have jets := continuous_slice hp regular inside
  have hs : ContDiffAt ℝ 1 (Function.uncurry field) site :=
    ((smoothField site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).of_le (by simp)
  have axis (idx : Fin 2) := (CylinderInteriorPartialJets.axis_regular (order := 0) idx hs).continuousAt
  apply hs.continuousAt.prodMk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp (f := fun arg => (slope points param field arg).ofLp)
  apply continuousAt_pi.mpr
  intro idx
  fin_cases idx
  · exact (axis 1).div jets.length (regular.2 site.1 site.2 inside.2).2.1.ne'
  · have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
    exact ((rate.mul (axis 0)).sub (jets.drift.mul (axis 1))).div
      (continuousAt_const.add (jets.speed.pow 2)).sqrt (Real.sqrt_pos.mpr (by positivity)).ne'

theorem test_jet_zero (points : Field (Vec 3)) (param : ℝ) (test : chamberTests) {site : Site}
    (outside : site ∉ tsupport test.val) : fieldJet points param (testField test) site = 0 := by
  have zero := image_eq_zero_of_notMem_tsupport outside
  have dx : derivAxis 0 (testField test) site.1 site.2 = 0 := by
    change deriv (fun t => test.val (t,site.2)) site.1 = 0
    rw [(CylinderChamberDensity.radial_hasDerivAt test _ _).deriv]
    simp [CylinderChamberDensity.radialD, fderiv_of_notMem_tsupport ℝ outside]
  have dz : derivAxis 1 (testField test) site.1 site.2 = 0 := by
    change deriv (fun t => test.val (site.1,t)) site.2 = 0
    rw [(CylinderChamberDensity.angular_hasDerivAt test _ _).deriv]
    simp [CylinderChamberDensity.angularD, fderiv_of_notMem_tsupport ℝ outside]
  refine Prod.ext ?_ ?_
  · exact zero
  ext idx
  fin_cases idx <;> simp [fieldJet, FoldedContactJetIntegration.slope, normalizedSlope, dx, dz]

theorem zero_jet (points : Field (Vec 3)) (param : ℝ) (site : Site) :
    fieldJet points param 0 site = 0 := by
  refine Prod.ext ?_ ?_
  · rfl
  ext idx
  fin_cases idx <;> simp [fieldJet, FoldedContactJetIntegration.slope, normalizedSlope, derivAxis]

theorem affine_jet (points : Field (Vec 3)) (param : ℝ) {height speed : Field ℝ}
    (hs : ChamberSmooth height) (ds : ChamberSmooth speed) (amp : ℝ) {site : Site} (inside : site ∈ strip) :
    fieldJet points param (height + amp • speed) site =
      fieldJet points param height site + amp • fieldJet points param speed site := by
  have hd (field : Field ℝ) (smoothField : ChamberSmooth field) : DifferentiableAt ℝ (Function.uncurry field) site :=
    ((smoothField site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).differentiableAt (by simp)
  have dx (field : Field ℝ) (smoothField : ChamberSmooth field) : DifferentiableAt ℝ (fun t => field t site.2) site.1 :=
    (hd field smoothField).comp (g := Function.uncurry field) (f := fun t : ℝ => (t,site.2)) site.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have dz (field : Field ℝ) (smoothField : ChamberSmooth field) : DifferentiableAt ℝ (field site.1) site.2 :=
    (hd field smoothField).comp (g := Function.uncurry field) (f := fun t : ℝ => (site.1,t)) site.2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have axis (idx : Fin 2) : derivAxis idx (height + amp • speed) site.1 site.2 =
      derivAxis idx height site.1 site.2 + amp * derivAxis idx speed site.1 site.2 := by
    fin_cases idx
    · exact ((dx _ hs).hasDerivAt.add ((dx _ ds).hasDerivAt.const_mul amp)).deriv
    · exact ((dz _ hs).hasDerivAt.add ((dz _ ds).hasDerivAt.const_mul amp)).deriv
  refine Prod.ext ?_ ?_
  · rfl
  ext idx
  fin_cases idx <;> simp [fieldJet, FoldedContactJetIntegration.slope, normalizedSlope, axis, PiLp.add_apply, PiLp.smul_apply] <;> ring

theorem first_at {points : Field (Vec 3)} {param : ℝ} (factor : HasFiberDensity param points)
    (field : Field ℝ) (test : chamberTests) {site : Site} (inside : site ∈ strip)
    (positive : ∀ idx, 0 < Real.cos (field site.1 site.2) - (measureSlice points param site.1 site.2).curv idx *
      Real.sin (field site.1 site.2)) :
    3 * deriv (fun amp => contactDensity points param site.1 site.2
      (field site.1 site.2 + amp * testField test site.1 site.2)
      (derivAxis 0 field site.1 site.2 + amp * derivAxis 0 (testField test) site.1 site.2)
      (derivAxis 1 field site.1 site.2 + amp * derivAxis 1 (testField test) site.1 site.2)) 0 =
      weight points param site * first (siteCoeff points param site, fieldJet points param field site)
        (fieldJet points param (testField test) site) := by
  let base := fieldJet points param field site
  let dir := fieldJet points param (testField test) site
  let sl := measureSlice points param site.1 site.2
  let mass := timeWeight param site.1 / timeRate param site.1 * Real.cos (3 * site.2) * massRatio sl
  let data := siteCoeff points param site
  have live : ∀ᶠ amp : ℝ in 𝓝 0, ∀ idx, 0 < Real.cos (base.1 + amp * dir.1) - sl.curv idx * Real.sin (base.1 + amp * dir.1) := by
    rw [eventually_all]
    intro idx
    have cont : ContinuousAt (fun amp : ℝ => Real.cos (base.1 + amp * dir.1) - sl.curv idx * Real.sin (base.1 + amp * dir.1)) 0 := by fun_prop
    exact cont.tendsto.eventually_const_lt (by simpa [base, fieldJet, sl] using positive idx)
  have eqn : (fun amp => contactDensity points param site.1 site.2 (base.1 + amp * dir.1)
      (derivAxis 0 field site.1 site.2 + amp * derivAxis 0 (testField test) site.1 site.2)
      (derivAxis 1 field site.1 site.2 + amp * derivAxis 1 (testField test) site.1 site.2)) =ᶠ[𝓝 0]
      fun amp : ℝ => mass * density (data, base + amp • dir) := by
    filter_upwards [live] with amp ha
    rw [factor _ _ inside.2 _ ha]
    apply congrArg (mass * ·)
    apply congrArg ((dataAt points param site.1 site.2).density (base.1 + amp * dir.1))
    ext idx
    fin_cases idx <;> simp [base, dir, fieldJet, FoldedContactJetIntegration.slope, normalizedSlope, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have valid : Nonsingular (data, base) := (positive 0).ne'
  have rule := along (data := data) (base := base) (speed := dir) (amp := 0) (by simpa using valid)
  have result := eqn.deriv_eq.trans (rule.const_mul mass).deriv
  change 3 * _ = weight points param site * first (data, base) dir
  calc
    _ = 3 * (mass * first (data, base + 0 • dir) dir) := congrArg (3 * ·) result
    _ = _ := ?_
  rw [zero_smul, add_zero]
  dsimp only [weight, MovingWindowForms.radialMass, mass, sl]
  ring

end Cartan.FoldedMixedChamberJets
