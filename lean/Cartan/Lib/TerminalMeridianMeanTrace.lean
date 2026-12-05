import Cartan.Lib.MeridianReparametrizationIdentity
import Cartan.Lib.PhysicalMeridianRaySpanning
import Cartan.Lib.FoldedCofactorSpatialCalculus

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.TerminalMeridianMeanTrace

open PlaneParametricEulerEquation PhysicalMeridianEulerEquation MeridianReparametrizationIdentity
open PhysicalChamberForms PhysicalDistanceHomotopy

private def cofactorField (physical : Field Point) (site : Plane) : Point :=
  WithLp.toLp 2 (exteriorNormal ![(physical site.1 site.2).ofLp,
    (derivAxis 0 physical site.1 site.2).ofLp, (derivAxis 1 physical site.1 site.2).ofLp])

private theorem cofactor_regular {physical : Field Point} {site : Plane} (reg : ContDiffAt ℝ 2 (Function.uncurry physical) site) :
    ContDiffAt ℝ 1 (cofactorField physical) site := by
  have pos (index : Fin 4) : ContDiffAt ℝ 1 (fun loc : Plane => physical loc.1 loc.2 index) site :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.contDiffAt.comp _ (reg.of_le (by decide))
  have vel (row : Fin 2) (index : Fin 4) : ContDiffAt ℝ 1 (fun loc : Plane => derivAxis row physical loc.1 loc.2 index) site :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.contDiffAt.comp _ (FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) row reg)
  apply contDiffAt_euclidean.mpr
  intro index
  simp only [cofactorField, WithLp.ofLp_toLp, exteriorNormal, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ]
  repeat'
    first
    | exact contDiffAt_const
    | exact pos _
    | exact vel 0 _
    | exact vel 1 _
    | apply ContDiffAt.neg
    | apply ContDiffAt.mul
    | apply ContDiffAt.sub
    | apply ContDiffAt.add

theorem normal_residual {dim : ℕ} {physical : Field Point} (regular : FoldedEndpointOrbits.RegularMeridian physical)
    {site : Plane} (member : site ∈ chamber) :
    residual (meridianArea dim) (Function.uncurry physical) site (compactNormal physical site.1 site.2) =
      -(physicalGeometry dim physical site.1 site.2).density * (physicalGeometry dim physical site.1 site.2).trace := by
  let normal := compactNormal physical
  let field := Function.uncurry physical
  let geom := physicalGeometry dim physical site.1 site.2
  have atSite := regular _ _ member
  by_cases vanishes : cofactorField physical site = 0
  · have zero : compactNormal physical site.1 site.2 = 0 := by
      change Cartan.direction (cofactorField physical site) = 0; simp [vanishes, Cartan.direction]
    have traceZero : geom.trace = 0 := by
      unfold geom physicalGeometry; dsimp only
      rw [zero]
      have second : (Matrix.of fun row col : Fin 2 => inner ℝ (derivAxis row (derivAxis col physical) site.1 site.2) (0 : Point)) = 0 := by ext; simp
      rw [second]; simp [gap, Fin.sum_univ_three]
    change _ = -geom.density * geom.trace
    rw [zero, map_zero, traceZero, mul_zero]
  have normalReg : DifferentiableAt ℝ (Function.uncurry normal) site := by
    have cf := (cofactor_regular atSite.1).differentiableAt one_ne_zero
    exact ((cf.norm ℝ vanishes).inv (norm_ne_zero_iff.mpr vanishes)).smul cf
  have positive : 0 < geom.metric.det := (Matrix.posDef_gram_iff_linearIndependent.mpr atSite.2.2.1).det_pos
  have areaReg := (area_regular dim (blade_nonzero atSite.1 atSite.2.2.1)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have flux (row) : (fun loc => coefficient (meridianArea dim) field (slot row) loc (normal loc.1 loc.2)) =ᶠ[𝓝 site] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with loc inside
    have point := regular _ _ inside
    have tangents (index) : tangent field index loc = derivAxis index physical loc.1 loc.2 :=
      (PhysicalChamberJets.axis_eq_fderiv (point.1.differentiableAt (by decide)) _).symm
    apply coefficient_perp
    · simpa only [tangents] using point.2.2.1
    · intro index; rw [tangents, real_inner_comm]; exact (PhysicalSectionRayDifferential.compact_perp physical _ _).2 index
  have directionZero (row : Fin 2) : tangent (fun loc => coefficient (meridianArea dim) field (slot row) loc (normal loc.1 loc.2)) row site = 0 := by
    rw [tangent, (flux row).fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) site).fderiv, _root_.zero_apply]
  have decompose := rate_divergence atSite.1 areaReg normalReg
  have timeEq := PhysicalMeridianVariationTrace.normal_speed_trace (speed := normal) (amount := fun _ => (1 : ℝ)) dim atSite.1 normalReg
    (Eventually.of_forall fun _ => (one_smul ℝ _).symm) positive atSite.2.2.2.1.ne' (fun index => (atSite.2.2.2.2 index).ne')
  have eqn := (rate_eq_variation (velocity := normal) dim atSite.1 atSite.2.2.1 normalReg).trans timeEq
  rw [decompose] at eqn
  have first := directionZero 0
  have second := directionZero 1
  change tangent (fun loc => coefficient (meridianArea dim) field firstIn loc (Function.uncurry normal loc)) 0 site = 0 at first
  change tangent (fun loc => coefficient (meridianArea dim) field secondIn loc (Function.uncurry normal loc)) 1 site = 0 at second
  change _ + tangent (fun loc => coefficient (meridianArea dim) field firstIn loc (Function.uncurry normal loc)) 0 site +
    tangent (fun loc => coefficient (meridianArea dim) field secondIn loc (Function.uncurry normal loc)) 1 site = _ at eqn
  rw [first, second, add_zero, add_zero] at eqn
  simpa only [neg_one_mul, Prod.mk.eta, Function.uncurry, normal] using eqn

theorem terminal_trace_zero {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (solves : Solves dim center 1 height) (gate : Gate dim center height (1 / 2000))
    {beta label : ℝ} (inside : interior beta label) : (physicalGeometry dim (displacedSection dim center height) beta label).trace = 0 := by
  let _ : NeZero dim := ⟨by omega⟩
  let physical := displacedSection dim center height
  let site : Plane := (beta, label)
  have member : site ∈ chamber := inside
  have reg := regular_meridian small tube bounds solves.1 gate
  have here := reg beta label inside
  let form := residual (meridianArea dim) (Function.uncurry physical) site
  have independent : ∀ᶠ loc in 𝓝 site, LinearIndependent ℝ (fun col => tangent (Function.uncurry physical) col loc) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with loc hl
    have atLoc := reg loc.1 loc.2 hl
    simpa only [PhysicalChamberJets.axis_eq_fderiv (atLoc.1.differentiableAt (by decide)), Prod.mk.eta, tangent, physical] using atLoc.2.2.1
  have tangential (index) : form (tangent (Function.uncurry physical) index site) = 0 := residual_tangent dim index here.1 independent
  have ray := terminal_ray_equation small tube bounds solves gate site member
  obtain ⟨first, second, offset, split⟩ := PhysicalMeridianRaySpanning.tangent_span tube bounds solves.1 gate member
    (PhysicalSectionRayDifferential.compact_perp physical beta label).1
  have zero : form (compactNormal physical beta label) = 0 := by
    rw [split, map_add, map_add, map_smul, map_smul, map_smul]
    change first • form (tangent (Function.uncurry physical) 0 site) + second • form (tangent (Function.uncurry physical) 1 site) +
      offset • form (TerminalChamberTestEquation.direction dim center height site.1 site.2) = 0
    change form (TerminalChamberTestEquation.direction dim center height site.1 site.2) = 0 at ray
    rw [tangential, tangential, ray]; simp
  have normalEq := normal_residual (dim := dim) reg member
  change form (compactNormal physical beta label) = _ at normalEq
  rw [zero] at normalEq
  have positive : 0 < (physicalGeometry dim physical beta label).density := by
    have metric : 0 < (physicalGeometry dim physical beta label).metric.det := (Matrix.posDef_gram_iff_linearIndependent.mpr here.2.2.1).det_pos
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr metric) (Finset.prod_pos fun index _ => here.2.2.2.2 index)) (pow_pos here.2.2.2.1 _)
  exact (mul_eq_zero.mp normalEq.symm).resolve_left (neg_ne_zero.mpr positive.ne')

end Cartan.TerminalMeridianMeanTrace
