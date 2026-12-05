import Cartan.Lib.FoldedGateJacobiFiber

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedGateJacobiAreaState

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactJetIntegration FoldedContactTestIntegral
open FoldedGateJacobiJets FoldedGateJacobiFiber

def state (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (site : Site) : Vec 3 :=
  pack (field site.1 site.2) (slope points param field site)

def coefficients (points : Field (Vec 3)) (param : ℝ) (site : Site) : Data :=
  params (dataAt points param site.1 site.2)

def partialDensity (points : Field (Vec 3)) (param : ℝ) (field dir : Field ℝ) (site : Site) : ℝ :=
  3 * deriv (fun amp => contactDensity points param site.1 site.2
    (field site.1 site.2 + amp * dir site.1 site.2)
    (derivAxis 0 field site.1 site.2 + amp * derivAxis 0 dir site.1 site.2)
    (derivAxis 1 field site.1 site.2 + amp * derivAxis 1 dir site.1 site.2)) 0

variable {points : Field (Vec 3)} {param : ℝ} {field : Field ℝ} {site : Site}

theorem weight_pos (hp : 0 ≤ param) (regular : Regular points) (inside : site ∈ strip) : 0 < weight points param site := by
  obtain ⟨_, length, gaps⟩ := regular.2 site.1 site.2 inside.2
  have cosine := FoldedBracketingDensity.cos_positive inside.2
  have jac : 0 < (measureSlice points param site.1 site.2).jac := div_pos (mul_pos length (Finset.prod_pos fun i _ => gaps i)) cosine
  have radial := div_pos (CylinderTailWeight.weight_pos hp site.1) (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one hp site.1))
  exact mul_pos (mul_pos radial (mul_pos (by norm_num) cosine)) (mul_pos jac (Real.sqrt_pos.mpr (by positivity)))

theorem weight_cont (hp : 0 ≤ param) (regular : Regular points) (inside : site ∈ strip) : ContinuousAt (weight points param) site := by
  have jets := continuous_slice hp regular inside
  have trig : Continuous (fun arg : Site => 3 * Real.cos (3 * arg.2)) := by fun_prop
  exact (((CylinderTailWeight.mass_continuous hp).continuousAt.comp continuousAt_fst).mul trig.continuousAt).mul
    (jets.jac.mul ((continuousAt_const.add (jets.speed.pow 2)).sqrt))

theorem coefficients_cont (hp : 0 ≤ param) (regular : Regular points) (inside : site ∈ strip) :
    ContinuousAt (coefficients points param) site := by
  have jets := continuous_slice hp regular inside
  have lenNe := (regular.2 site.1 site.2 inside.2).2.1.ne'
  exact (continuousAt_pi.mpr jets.curv).prodMk (jets.speed.prodMk (jets.speedZ.div jets.length lenNe))

theorem state_cont (hp : 0 ≤ param) (regular : Regular points) (smooth : ChamberSmooth field) (inside : site ∈ strip) :
    ContinuousAt (state points param field) site := by
  let sl := fun arg : Site => measureSlice points param arg.1 arg.2
  have jets := continuous_slice hp regular inside
  have first : ContDiffAt ℝ 1 (Function.uncurry field) site :=
    ((smooth site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).of_le (by simp)
  have axis (idx : Fin 2) := (CylinderInteriorPartialJets.axis_regular (order := 0) idx first).continuousAt
  have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp (f := fun arg => (state points param field arg).ofLp)
  apply continuousAt_pi.mpr
  intro index
  fin_cases index
  · exact first.continuousAt
  · exact (axis 1).div jets.length (regular.2 site.1 site.2 inside.2).2.1.ne'
  · exact ((rate.mul (axis 0)).sub (jets.drift.mul (axis 1))).div ((continuousAt_const.add (jets.speed.pow 2)).sqrt)
      (Real.sqrt_pos.mpr (by positivity)).ne'

theorem state_affine {sectionMap : Field (Vec 4)} (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap))
    {base ray : Field ℝ} (hb : ChamberSmooth base) (hr : ChamberSmooth ray) (amp : ℝ) (inside : site ∈ strip) :
    state (sectionSlice sectionMap) param (base + amp • ray) site =
      state (sectionSlice sectionMap) param base site + amp • state (sectionSlice sectionMap) param ray site := by
  let mass := weight (sectionSlice sectionMap) param site
  have hmass : √mass ≠ 0 := (Real.sqrt_pos.mpr (weight_pos hp regular inside)).ne'
  have hs : ChamberSmooth (amp • ray) := contDiffOn_const.mul hr
  have law := jet_add (param := param) (sectionMap := sectionMap) hb hs inside
  rw [jet_smul] at law
  change √mass • state _ _ _ _ = √mass • state _ _ _ _ + amp • √mass • state _ _ _ _ at law
  rw [smul_comm amp, ← smul_add] at law
  exact (smul_right_injective _ hmass) law

theorem off_support (test : chamberTests) (outside : site ∉ tsupport test.val) :
    testField test site.1 site.2 = 0 ∧ derivAxis 0 (testField test) site.1 site.2 = 0 ∧ derivAxis 1 (testField test) site.1 site.2 = 0 := by
  refine ⟨show test.val site = 0 from image_eq_zero_of_notMem_tsupport outside, ?_, ?_⟩
  · change deriv (fun x => test.val (x, site.2)) site.1 = 0
    rw [(CylinderChamberDensity.radial_hasDerivAt test site.1 site.2).deriv]
    simp [CylinderChamberDensity.radialD, fderiv_of_notMem_tsupport ℝ outside]
  · change deriv (fun x => test.val (site.1, x)) site.2 = 0
    rw [(CylinderChamberDensity.angular_hasDerivAt test site.1 site.2).deriv]
    simp [CylinderChamberDensity.angularD, fderiv_of_notMem_tsupport ℝ outside]

theorem partial_zero (test : chamberTests) (outside : site ∉ tsupport test.val) :
    partialDensity points param field (testField test) site = 0 := by
  obtain ⟨zero, first, second⟩ := off_support test outside
  simp [partialDensity, zero, first, second]

theorem state_zero (test : chamberTests) (outside : site ∉ tsupport test.val) :
    state points param (testField test) site = 0 := by
  obtain ⟨zero, first, second⟩ := off_support test outside
  ext index; fin_cases index <;> simp [state, pack, FoldedContactJetIntegration.slope, normalizedSlope, zero, first, second]

theorem partial_eq (identity : HasFiberDensity param points) (dir : Field ℝ) (inside : site ∈ strip)
    (stretch : ∀ index, 0 < Real.cos (field site.1 site.2) - (measureSlice points param site.1 site.2).curv index * Real.sin (field site.1 site.2)) :
    partialDensity points param field dir site = weight points param site *
      FoldedGateJacobiFiber.gradient (coefficients points param site) (state points param field site) (state points param dir site) := by
  let sl := measureSlice points param site.1 site.2
  let mass := timeWeight param site.1 / timeRate param site.1 * Real.cos (3 * site.2) * massRatio sl
  let coeff := coefficients points param site
  let base := state points param field site
  let ray := state points param dir site
  let along := fun amp : ℝ => base + amp • ray
  let angle := fun amp : ℝ => field site.1 site.2 + amp * dir site.1 site.2
  let dx := fun amp : ℝ => derivAxis 0 field site.1 site.2 + amp * derivAxis 0 dir site.1 site.2
  let dz := fun amp : ℝ => derivAxis 1 field site.1 site.2 + amp * derivAxis 1 dir site.1 site.2
  have near : ∀ᶠ amp in 𝓝 0, ∀ index, 0 < Real.cos (angle amp) - sl.curv index * Real.sin (angle amp) := by
    rw [eventually_all]; intro index
    have cont : Continuous (fun amp => Real.cos (angle amp) - sl.curv index * Real.sin (angle amp)) := by dsimp [angle]; fun_prop
    exact cont.continuousAt.eventually_const_lt (by simpa [angle] using stretch index)
  have eqn : (fun amp => contactDensity points param site.1 site.2 (angle amp) (dx amp) (dz amp)) =ᶠ[𝓝 0]
      fun amp => mass * lagrangian coeff (along amp) := by
    filter_upwards [near] with amp good
    rw [identity site.1 site.2 inside.2 (angle amp) good]
    congr 1
    change _ = (dataAt points param site.1 site.2).density (angle amp) (tail (along amp))
    congr 1
    ext index
    fin_cases index <;> simp [normalizedSlope, tail, along, base, ray, state, pack, FoldedContactJetIntegration.slope, dx, dz] <;> ring
  have good : regularAt coeff (base + (0 : ℝ) • ray) := by simpa [regularAt, coeff, coefficients, params, base, state, pack, dataAt] using (stretch 0).ne'
  have derivative := (line_first (data := coeff) (base := base) (ray := ray) (amp := 0) good).const_mul mass
  change 3 * deriv (fun amp => contactDensity points param site.1 site.2 (angle amp) (dx amp) (dz amp)) 0 = _
  rw [eqn.deriv_eq, derivative.deriv, zero_smul, add_zero]
  dsimp only [weight, MovingWindowForms.radialMass, mass, sl, coeff, base, ray]
  ring

end Cartan.FoldedGateJacobiAreaState
