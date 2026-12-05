import Cartan.Lib.TransverseTubeCoordinates
import Cartan.Lib.TransverseRayEstimates

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.TransverseTubeVelocity

open PhysicalTubeTransfer Round TransverseRayFrame TransverseTubeCoordinates TransverseRayEstimates

variable {dim : ℕ} {base param : Parametrization dim} {normal baseNormal : AmbientField dim} {radius : ℝ}
  {baseEmb : NormalEmbedding ∞ ∞ base baseNormal}

def rayDirection (param : Parametrization dim) (normal : AmbientField dim) (pair : Sphere (dim + 4) × ℝ) :=
  normalDirection (position param pair.1) (field param normal pair.1) pair.2

def baseDirection (coords : Coordinates baseEmb radius) (q : Sphere (dim + 5)) :=
  rayDirection base baseNormal (coords.foot q, coords.height q)

theorem direction_unit {mp np} (emb : NormalEmbedding mp np param normal) (x : Sphere (dim + 4)) (t : ℝ) :
    ‖rayDirection param normal (x,t)‖ = 1 :=
  (frame_inner (TransverseRayFrame.frame emb x).1 (TransverseRayFrame.frame emb x).2.1 (TransverseRayFrame.frame emb x).2.2 t).1

theorem decompose (coords : Coordinates baseEmb radius) {curve : ℝ → Sphere (dim + 5)} {t : ℝ}
    (dc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (dim + 5)) curve t) (inside : curve t ∈ region base baseNormal radius)
    {v : Vec (dim + 6)} (speed : HasDerivAt (Subtype.val ∘ curve) v t) :
    let f := coords.foot ∘ curve
    let h := coords.height ∘ curve
    let dp := deriv (position base ∘ f) t
    let dn := deriv (field base baseNormal ∘ f) t
    let spatial := normalPoint dp dn (h t)
    let dir := baseDirection coords (curve t)
    HasDerivAt h (deriv h t) t ∧ v = spatial + deriv h t • dir ∧ ⟪dir, spatial⟫_ℝ = 0 ∧
    HasDerivAt (baseDirection coords ∘ curve)
      (normalDirection dp dn (h t) - deriv h t • (curve t).val) t := by
  dsimp only
  let f := coords.foot ∘ curve
  let h := coords.height ∘ curve
  have df := ((coords.smoothFoot _ inside).mdifferentiableAt (by simp)).comp t dc
  have dh : DifferentiableAt ℝ h t := mdifferentiableAt_iff_differentiableAt.mp
    (((coords.smoothHeight _ inside).mdifferentiableAt (by simp)).comp t dc)
  obtain ⟨dp,dn,pp,pn,np,nn⟩ := frame_along baseEmb (by simp) (by simp) df
  have eqn (u : ℝ) (hu : curve u ∈ region base baseNormal radius) :
      normalPoint ((position base ∘ f) u) ((field base baseNormal ∘ f) u) (h u) = (curve u).val :=
    congrArg Subtype.val (coords.encode _ hu).2
  have near : ∀ᶠ u in 𝓝 t, curve u ∈ region base baseNormal radius := dc.continuousAt (coords.openRegion.mem_nhds inside)
  have dp' := hasDerivAt_point dp dn dh.hasDerivAt
  have dn' := hasDerivAt_direction dp dn dh.hasDerivAt
  refine ⟨dh.hasDerivAt, speed.unique (dp'.congr_of_eventuallyEq (near.mono fun u hu => (eqn u hu).symm)),
    tangent_orthogonal pp pn np nn _, ?_⟩
  change HasDerivAt _ (_ - _ • (curve t).val) _
  rw [← eqn t inside]
  exact dn'

theorem component_bounds {amb : ℕ} {v spatial dir : Vec amb} {scalar : ℝ}
    (unit : ‖v‖ = 1) (udir : ‖dir‖ = 1) (eqn : v = spatial + scalar • dir)
    (orth : ⟪dir,spatial⟫_ℝ = 0) : |scalar| ≤ 1 ∧ ‖spatial‖ ≤ 1 := by
  have rev := (real_inner_comm dir spatial).trans orth
  have sum := norm_add_sq_real spatial (scalar • dir)
  rw [← eqn, unit, norm_smul, udir, Real.norm_eq_abs, mul_one, sq_abs, real_inner_smul_right, rev] at sum
  constructor
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖spatial‖], by nlinarith [sq_nonneg ‖spatial‖]⟩
  · nlinarith [sq_nonneg scalar]

theorem geodesic_diff {mp np} (emb : NormalEmbedding mp np param normal) (mpLe : 1 ≤ mp) (npLe : 1 ≤ np)
    (x : Sphere (dim + 4)) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 (dim + 5)) (fun s => sphereRay emb (x,s)) t ∧
    HasDerivAt (fun s => (sphereRay emb (x,s)).val) (rayDirection param normal (x,t)) t ∧
    HasDerivAt (fun s => rayDirection param normal (x,s)) (-(sphereRay emb (x,t)).val) t := by
  refine ⟨(sphereRaySmooth emb mpLe npLe).mdifferentiableAt (by decide) |>.comp t (mdifferentiableAt_const.prodMk mdifferentiableAt_id), ?_, ?_⟩
  · simpa [rayDirection, sphereRay, PhysicalSignedTube.rayMap, normalPoint] using hasDerivAt_point (hasDerivAt_const t (position param x))
      (hasDerivAt_const t (field param normal x)) (hasDerivAt_id t)
  · simpa [rayDirection, normalDirection, sphereRay, PhysicalSignedTube.rayMap] using hasDerivAt_direction (hasDerivAt_const t (position param x))
      (hasDerivAt_const t (field param normal x)) (hasDerivAt_id t)

def pairing (coords : Coordinates baseEmb radius) {mp np} (emb : NormalEmbedding mp np param normal)
    (x : Sphere (dim + 4)) (t : ℝ) := ⟪rayDirection param normal (x,t),baseDirection coords (sphereRay emb (x,t))⟫_ℝ

theorem height_rate (coords : Coordinates baseEmb radius) (emb : NormalEmbedding 4 3 param normal)
    (x : Sphere (dim + 4)) {t : ℝ} (inside : sphereRay emb (x,t) ∈ region base baseNormal radius) :
    let h := fun time => coords.height (sphereRay emb (x,time))
    HasDerivAt h (deriv h t) t ∧ |deriv h t| ≤ 1 := by
  obtain ⟨dc,dv,_⟩ := geodesic_diff emb (by norm_num) (by norm_num) x t
  obtain ⟨dh,eqn,orth,_⟩ := decompose coords dc inside dv
  exact ⟨dh,(component_bounds (direction_unit emb x t) (direction_unit baseEmb _ _) eqn orth).1⟩

theorem pairing_rate (coords : Coordinates baseEmb radius) (shape : ShapeBound base baseNormal 48)
    (emb : NormalEmbedding 4 3 param normal) (x : Sphere (dim + 4)) {t : ℝ}
    (inside : sphereRay emb (x,t) ∈ region base baseNormal radius) (small : |coords.height (sphereRay emb (x,t))| ≤ 9/500) :
    HasDerivAt (pairing coords emb x) (deriv (pairing coords emb x) t) t ∧ |deriv (pairing coords emb x) t| ≤ 400 := by
  let curve := fun s => sphereRay emb (x,s)
  let f := coords.foot ∘ curve
  let h := coords.height ∘ curve
  let dp := deriv (position base ∘ f) t
  let dn := deriv (field base baseNormal ∘ f) t
  obtain ⟨dc,dv,dw⟩ := geodesic_diff emb (by norm_num) (by norm_num) x t
  obtain ⟨dh,eqn,orth,dd⟩ := decompose coords dc inside dv
  obtain ⟨scalar,space⟩ := component_bounds (direction_unit emb x t) (direction_unit baseEmb _ _) eqn orth
  have df : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 (dim + 4)) f t := ((coords.smoothFoot _ inside).mdifferentiableAt (by simp)).comp t dc
  have sh := shape_along baseEmb (by simp) (by simp) shape df
  have tangent : ‖normalDirection dp dn (h t)‖ ≤ 398 := (parallel_rate_bound small sh).trans (by change 398 * ‖normalPoint dp dn (h t)‖ ≤ 398; linarith)
  have uq : ‖(curve t).val‖ = 1 := mem_sphere_zero_iff_norm.mp (curve t).property
  have variation : ‖normalDirection dp dn (h t) - deriv h t • (curve t).val‖ ≤ 399 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, uq, mul_one]
    change |deriv h t| ≤ 1 at scalar
    linarith
  have rate := dw.inner ℝ dd
  change HasDerivAt (pairing coords emb x) _ t at rate
  refine ⟨rate.differentiableAt.hasDerivAt, ?_⟩
  rw [rate.deriv]
  apply (abs_add_le ..).trans
  have first := abs_real_inner_le_norm (rayDirection param normal (x,t)) (normalDirection dp dn (h t) - deriv h t • (curve t).val)
  have second := abs_real_inner_le_norm (-(curve t).val) (baseDirection coords (curve t))
  rw [direction_unit emb,one_mul] at first
  rw [norm_neg,uq,one_mul,show ‖baseDirection coords (curve t)‖ = 1 from direction_unit baseEmb _ _] at second
  exact (add_le_add (first.trans variation) second).trans (by norm_num)

end Cartan.TransverseTubeVelocity
