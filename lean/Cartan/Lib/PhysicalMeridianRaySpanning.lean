import Cartan.Lib.PhysicalMeridianEulerEquation

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.PhysicalMeridianRaySpanning

open PlaneParametricEulerEquation PhysicalChamberForms PhysicalDistanceHomotopy

theorem range_of_unit_ray {ray : (Plane × ℝ) → Point} {site : Plane × ℝ}
    (reg : DifferentiableAt ℝ ray site) (rank : Function.Injective (fderiv ℝ ray site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖ray arg‖ = 1) {vector : Point} (perp : inner ℝ (ray site) vector = 0) :
    ∃ velocity, fderiv ℝ ray site velocity = vector := by
  let differential := fderiv ℝ ray site
  let position := ray site
  have squared : (fun arg => inner ℝ (ray arg) (ray arg)) =ᶠ[𝓝 site] fun _ => (1 : ℝ) := by
    filter_upwards [unit] with loc eqn; simp [eqn]
  have normal (step) : inner ℝ position (differential step) = 0 := by
    have compare := congrArg (fun linear : Plane × ℝ →L[ℝ] ℝ => linear step) squared.fderiv_eq
    rw [fderiv_inner_apply ℝ reg reg, (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) site).fderiv, _root_.zero_apply,
      real_inner_comm (fderiv ℝ ray site step) (ray site)] at compare
    rw [real_inner_comm]; change inner ℝ (fderiv ℝ ray site step) (ray site) = 0; linarith
  let complete : ((Plane × ℝ) × ℝ) →ₗ[ℝ] Point := (differential.toLinearMap).coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight position)
  have eval (pair : (Plane × ℝ) × ℝ) : complete pair = differential pair.1 + pair.2 • position := rfl
  have normOne : inner ℝ position position = 1 := squared.self_of_nhds
  have reads (pair) : inner ℝ position (complete pair) = pair.2 := by
    rw [eval, inner_add_right, real_inner_smul_right, normal, normOne, zero_add, mul_one]
  have injective : Function.Injective complete := by
    apply (injective_iff_map_eq_zero _).mpr
    intro pair eqn
    have radial := reads pair
    rw [eqn, inner_zero_right] at radial
    have vertical := radial.symm
    rw [eval, vertical, zero_smul, add_zero] at eqn
    exact Prod.ext (rank (eqn.trans differential.map_zero.symm)) vertical
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := complete) (by simp [Module.finrank_prod, Point, Plane, Vec])).mp injective
  obtain ⟨pair, equal⟩ := onto vector
  have vertical := (reads pair).symm.trans ((congrArg (inner ℝ position) equal).trans perp)
  rw [eval, vertical, zero_smul, add_zero] at equal
  exact ⟨pair.1, equal⟩

theorem tangent_span {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (signed : SignedC2 dim center height) (gate : Gate dim center height (1 / 2000))
    {site : Plane} (member : site ∈ chamber) {vector : Point}
    (perp : inner ℝ (displacedSection dim center height site.1 site.2) vector = 0) :
    ∃ first second offset : ℝ, vector =
      first • tangent (Function.uncurry (displacedSection dim center height)) 0 site +
      second • tangent (Function.uncurry (displacedSection dim center height)) 1 site +
      offset • TerminalChamberTestEquation.direction dim center height site.1 site.2 := by
  obtain ⟨data⟩ := PhysicalMeridianRayRank.exists_chamberRay tube bounds
  let heightOn := height ∘ data.sample
  let lift := fun loc : Plane => (loc, heightOn loc)
  have heightReg := signed.regular.comp data.sample_smooth
  have liftDer := (hasFDerivAt_id site (𝕜 := ℝ)).prodMk ((heightReg.differentiable (by decide) site).hasFDerivAt)
  have smooth := data.ray_smooth.differentiable (by decide) (lift site)
  have germ : Function.uncurry (displacedSection dim center height) =ᶠ[𝓝 site] data.ray ∘ lift := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with loc inside
    change _ = data.ray (loc, height (data.sample loc)); rw [data.ray_eq loc inside, data.sample_eq loc inside]; rfl
  have graphDer := (smooth.hasFDerivAt.comp site liftDer).congr_of_eventuallyEq germ
  let linear := fderiv ℝ data.ray (lift site)
  let slope := fderiv ℝ heightOn site
  have baseValue := germ.self_of_nhds
  have near : ∀ᶠ arg in 𝓝 (lift site), ‖data.ray arg‖ = 1 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds member)] with arg inside
    rcases arg with ⟨loc, offset⟩
    rw [data.ray_eq loc inside]; have frame := PhysicalSectionRayDifferential.rayFrame_at tube inside
    exact NormalTube.norm_normalPoint frame.point_unit frame.normal_unit frame.perpendicular offset
  have small : |heightOn site| ≤ 1 / 1024 := by
    change |height (data.sample site)| ≤ _; linarith [gate.1 _ (data.sample_mem site)]
  have orth : inner ℝ (data.ray (lift site)) vector = 0 := by
    change inner ℝ ((data.ray ∘ lift) site) vector = 0; rw [← baseValue]; exact perp
  obtain ⟨step, eqn⟩ := range_of_unit_ray smooth (data.ray_rank site member _ small) near orth
  have displaced (index) : tangent (Function.uncurry (displacedSection dim center height)) index site = linear (axis index, slope (axis index)) := by
    rw [tangent, graphDer.fderiv]; rfl
  let dir := TerminalChamberTestEquation.direction dim center height site.1 site.2
  have directionEq : dir = linear (0, 1) := by
    let pos := physicalPoint center site.1 site.2
    let nor := compactNormal (physicalPoint center) site.1 site.2
    have formula := (((hasDerivAt_id' (heightOn site)).cos.smul_const pos).add ((hasDerivAt_id' (heightOn site)).sin.smul_const nor))
    have path : HasDerivAt (fun offset => data.ray (site, offset)) (linear (0, 1)) (heightOn site) :=
      smooth.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ site).prodMk (hasDerivAt_id' _))
    have same := (formula.congr_of_eventuallyEq (Eventually.of_forall (fun offset => data.ray_eq site member offset))).unique path
    dsimp [dir, TerminalChamberTestEquation.direction, Round.normalDirection, heightOn, Function.comp_def] at ⊢ same
    simpa [pos, nor, data.sample_eq _ member, sectionHeight] using same
  refine ⟨step.1.1, step.1.2, step.2 - slope step.1, ?_⟩
  change vector = _ + _ + _ • dir
  rw [displaced, displaced, directionEq, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  change linear step = vector at eqn
  rw [← eqn]; congr 1
  have split : step.1.1 • axis 0 + step.1.2 • axis 1 = step.1 := by
    ext <;> simp [axis, PhysicalChamberJets.axis]
  apply Prod.ext
  · simpa [Prod.fst_add, Prod.smul_fst] using split.symm
  · change step.2 = step.1.1 * slope (axis 0) + step.1.2 * slope (axis 1) + (step.2 - slope step.1) * 1
    have slopeSum := congrArg slope split
    simp only [map_add, map_smul, smul_eq_mul] at slopeSum
    linarith

end Cartan.PhysicalMeridianRaySpanning
