import Cartan.Lib.PhysicalDistanceMeridianRank

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceSectionJet

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalChamberJets PhysicalVariationMeridian

abbrev Jet (Target : Type*) := Target × (Fin 2 → Target)
abbrev Frame := Jet (Vec 4) × Jet (Vec 4)
abbrev State := Frame × Jet ℝ

def jetAt {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : ℝ × ℝ → Target) (pair : ℝ × ℝ) : Jet Target :=
  (field pair, fun index => fderiv ℝ field pair (axis index))

def frameAt (center : PhysicalCenter) (pair : ℝ × ℝ) : Frame :=
  (jetAt (Function.uncurry (physicalPoint center)) pair,
    jetAt (Function.uncurry (compactNormal (physicalPoint center))) pair)

def heightJet (dim : ℕ) (center : PhysicalCenter) (height : Height dim) :=
  jetAt (Function.uncurry (sectionHeight dim center height))

def stateAt (dim : ℕ) (center : PhysicalCenter) (height : Height dim) (pair : ℝ × ℝ) : State :=
  (frameAt center pair, heightJet dim center height pair)

def ray (args : Vec 4 × Vec 4 × ℝ) := Round.normalPoint args.1 args.2.1 args.2.2

def rayArgs (state : State) := (state.1.1.1, state.1.2.1, state.2.1)

def tangent (state : State) (index : Fin 2) :=
  fderiv ℝ ray (rayArgs state) (state.1.1.2 index, state.1.2.2 index, state.2.2 index)

def metric (state : State) := Matrix.gram ℝ (tangent state)

def areaVector (state : State) := bivector (tangent state 0) (tangent state 1)

def weight (dim : ℕ) (state : State) := orbitWeight dim (ray (rayArgs state))

def density (dim : ℕ) (state : State) := ‖areaVector state‖ * weight dim state

def square (state : State) := quadratic (metric state)⁻¹ state.2.2 + (160 * state.2.1) ^ 2

theorem ray_smooth : ContDiff ℝ 2 ray := by unfold ray Round.normalPoint; fun_prop

private theorem args_smooth : ContDiff ℝ 1 rayArgs := by unfold rayArgs; fun_prop

theorem tangent_smooth (index : Fin 2) : ContDiff ℝ 1 (fun state => tangent state index) := by
  apply ((ray_smooth.fderiv_right (by norm_num)).comp args_smooth).clm_apply
  fun_prop

theorem vector_smooth : ContDiff ℝ 1 areaVector :=
  contDiff_bivector.comp ((tangent_smooth 0).prodMk (tangent_smooth 1))

theorem weight_smooth (dim : ℕ) : ContDiff ℝ 1 (weight dim) :=
  (contDiff_orbitWeight dim).comp ((ray_smooth.of_le (by norm_num)).comp args_smooth)

theorem density_locallyLipschitz (dim : ℕ) : LocallyLipschitz (density dim) := by
  have multiplication : ContDiff ℝ 1 (fun pair : ℝ × ℝ => pair.1 * pair.2) := by fun_prop
  exact multiplication.locallyLipschitz.comp
    ((lipschitzWith_one_norm.locallyLipschitz.comp vector_smooth.locallyLipschitz).prodMk (weight_smooth dim).locallyLipschitz)

theorem density_contDiffAt (dim : ℕ) {state : State} (regular : areaVector state ≠ 0) :
    ContDiffAt ℝ 1 (density dim) state := (vector_smooth.contDiffAt.norm ℝ regular).mul (weight_smooth dim).contDiffAt

theorem square_continuousAt {state : State} (regular : (metric state).det ≠ 0) :
    ContinuousAt square state := by
  have metricCont : Continuous metric := continuous_pi fun first => continuous_pi fun second =>
    (tangent_smooth first).continuous.inner (tangent_smooth second).continuous
  have inverse := (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ regular)).comp
    metricCont.continuousAt
  unfold square quadratic
  fun_prop

private theorem contDiffAt_fields {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} (regular : ContDiff ℝ 2 height) {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    ContDiffAt ℝ 2 (Function.uncurry (physicalPoint center)) pair ∧
    ContDiffAt ℝ 2 (Function.uncurry (compactNormal (physicalPoint center))) pair ∧
    ContDiffAt ℝ 2 (Function.uncurry (sectionHeight dim center height)) pair := by
  have pos := (PhysicalSectionRealization.section_contDiffAt tube member).of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)
  obtain ⟨nor, norReg, norEq⟩ := PhysicalDistanceVariationExtension.normal_extension tube
  refine ⟨pos, ?_, regular.contDiffAt.comp pair (((Polar.contDiff_sectionPoint dim).contDiffAt.of_le (by decide)).comp pair pos)⟩
  apply (norReg.of_le (by norm_num)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with point inside
  exact (norEq point inside).symm

theorem tangent_eq {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) (index : Fin 2) :
    derivAxis index (displacedSection dim center height) pair.1 pair.2 = tangent (stateAt dim center height pair) index := by
  obtain ⟨pos, nor, value⟩ := contDiffAt_fields tube regular member
  have combined := (pos.differentiableAt (by decide)).hasFDerivAt.prodMk
    ((nor.differentiableAt (by decide)).hasFDerivAt.prodMk (value.differentiableAt (by decide)).hasFDerivAt)
  have chain := (ray_smooth.differentiable (by decide) (rayArgs (stateAt dim center height pair))).hasFDerivAt.comp pair combined
  rw [axis_eq_fderiv (field := displacedSection dim center height) chain.differentiableAt]
  exact congrArg (fun linear : (ℝ × ℝ) →L[ℝ] Vec 4 => linear (axis index)) chain.fderiv

theorem metric_eq {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    (physicalGeometry dim (displacedSection dim center height) pair.1 pair.2).metric = metric (stateAt dim center height pair) := by
  ext first second
  change inner ℝ (derivAxis first (displacedSection dim center height) pair.1 pair.2)
    (derivAxis second (displacedSection dim center height) pair.1 pair.2) =
    inner ℝ (tangent (stateAt dim center height pair) first) (tangent (stateAt dim center height pair) second)
  rw [tangent_eq tube regular member, tangent_eq tube regular member]

theorem density_eq {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    (physicalGeometry dim (displacedSection dim center height) pair.1 pair.2).density = density dim (stateAt dim center height pair) := by
  rw [PhysicalVariationMeridian.density_eq, tangent_eq tube regular member, tangent_eq tube regular member]
  rfl

theorem square_eq {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (regular : ContDiff ℝ 2 height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    distanceSquare dim center height pair.1 pair.2 = square (stateAt dim center height pair) := by
  unfold distanceSquare square
  simp only [metric_eq tube regular member, axis_eq_fderiv ((contDiffAt_fields tube regular member).2.2.differentiableAt (by decide))]
  rfl

theorem state_variation {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height test : Height dim}
    (regular : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test) {pair : ℝ × ℝ} (member : pair ∈ chamber) (step : ℝ) :
    stateAt dim center (height + step • test) pair = stateAt dim center height pair + step • (0, heightJet dim center test pair) := by
  have base := (contDiffAt_fields tube regular member).2.2.differentiableAt (by decide)
  have direction := (contDiffAt_fields tube testReg member).2.2.differentiableAt (by decide)
  have deriv := base.hasFDerivAt.add (direction.hasFDerivAt.const_smul step)
  apply Prod.ext
  · simp [stateAt]
  · apply Prod.ext
    · rfl
    · funext index
      change (fderiv ℝ (fun pos => Function.uncurry (sectionHeight dim center height) pos +
        step • Function.uncurry (sectionHeight dim center test) pos) pair) (axis index) = _
      exact congrArg (fun linear : (ℝ × ℝ) →L[ℝ] ℝ => linear (axis index)) deriv.fderiv

end Cartan.PhysicalDistanceSectionJet
