import Cartan.Lib.TransverseTubeVelocity
import Cartan.Lib.BoundarylessNeighborhoodInverse

noncomputable section

open Set Filter Topology Manifold Function
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.TransverseTubeSliceRank

open PhysicalTubeTransfer PhysicalSignedTube Round TransverseRayFrame TransverseTubeCoordinates
  TransverseRayEstimates TransverseTubeVelocity

variable {dim : ℕ} {base param : Parametrization dim} {normal baseNormal : AmbientField dim} {radius : ℝ}
  {baseEmb : NormalEmbedding ∞ ∞ base baseNormal}

local instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

theorem ray_open_at (emb : NormalEmbedding 4 3 param normal) (rank : FullRank param normal)
    {pair : Sphere (dim + 4) × ℝ} (inside : pair ∈ slab dim) :
    map (sphereRay emb) (𝓝 pair) = 𝓝 (sphereRay emb pair) := by
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ,ℝ)
  have sm : ContMDiff model (𝓡 (dim + 5)) 1 (sphereRay emb) := sphereRaySmooth emb (by decide) (by decide)
  apply BoundarylessNeighborhoodInverse.map_nhds_of_full_rank (sm pair) _ (by simp [Module.finrank_prod])
  have chain := mfderiv_comp (I := model) (I' := 𝓡 (dim + 5)) (I'' := 𝓘(ℝ, Vec (dim + 6))) pair
    ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt (by decide))
    (sm.mdifferentiableAt (by decide))
  have full := rank pair inside
  change mfderiv model 𝓘(ℝ, Vec (dim + 6)) (rayMap param normal) pair = _ at chain
  rw [chain] at full
  intro left right eqn
  apply full
  exact congrArg (mfderiv (𝓡 (dim+5)) 𝓘(ℝ,Vec (dim+6)) Subtype.val (sphereRay emb pair)) eqn

theorem slice_rank (coords : Coordinates baseEmb radius) (emb : NormalEmbedding 4 3 param normal)
    (rank : FullRank param normal) (x : Sphere (dim + 4)) {t : ℝ} (inSlab : (x,t) ∈ slab dim)
    (inside : sphereRay emb (x,t) ∈ region base baseNormal radius) (positive : 0 < pairing coords emb x t) :
    Injective (mfderiv (𝓡 (dim + 4)) (𝓡 (dim + 4)) (fun z => coords.foot (sphereRay emb (z,t))) x) := by
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ,ℝ)
  have sm : ContMDiff model (𝓡 (dim + 5)) 1 (sphereRay emb) := sphereRaySmooth emb (by decide) (by decide)
  have raw : ContMDiff model 𝓘(ℝ,Vec (dim + 6)) 1 (rayMap param normal) := contMDiff_coe_sphere.comp sm
  apply (injective_iff_map_eq_zero _).2
  intro vec kernel
  obtain ⟨c,fromX,dc,velocity⟩ := realize (src := 𝓡 (dim+4)) x vec
  subst x
  let args := fun u : ℝ => (c u,t)
  let path := sphereRay emb ∘ args
  let project := fun z => coords.foot (sphereRay emb (z,t))
  let baseCurve := coords.foot ∘ path
  have da : MDifferentiableAt 𝓘(ℝ,ℝ) model args 0 := dc.prodMk mdifferentiableAt_const
  have pathDiff : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 (dim+5)) path 0 := (sm.mdifferentiableAt (by decide)).comp 0 da
  have dproj : MDifferentiableAt (𝓡 (dim+4)) (𝓡 (dim+4)) project (c 0) :=
    ((coords.smoothFoot _ inside).mdifferentiableAt (by simp)).comp (f := fun z => sphereRay emb (z,t)) (c 0)
      ((sm.mdifferentiableAt (by decide)).comp (f := fun z => (z,t)) (c 0) (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  have baseDiff : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 (dim+4)) baseCurve 0 := dproj.comp 0 dc
  have stationary : mfderiv 𝓘(ℝ,ℝ) (𝓡 (dim+4)) baseCurve 0 1 = 0 := by
    change mfderiv 𝓘(ℝ,ℝ) (𝓡 (dim+4)) (project ∘ c) 0 1 = _
    rw [mfderiv_comp 0 dproj dc]
    change mfderiv _ _ project (c 0) (mfderiv _ _ c 0 1) = _
    rw [velocity]
    exact kernel
  have dpZero : deriv (position base ∘ baseCurve) 0 = 0 := by
    rw [(curve_derivative baseDiff ((positionSmooth baseEmb).mdifferentiableAt (by simp))).deriv,stationary,map_zero]
    rfl
  have dnZero : deriv (field base baseNormal ∘ baseCurve) 0 = 0 := by
    rw [(curve_derivative baseDiff (baseEmb.smoothNormal.mdifferentiableAt (by simp))).deriv,stationary,map_zero]
    rfl
  obtain ⟨dp,dn,pp,pn,np,nn⟩ := frame_along emb (by decide) (by decide) dc
  let speed := normalPoint (deriv (position param ∘ c) 0) (deriv (field param normal ∘ c) 0) t
  have ds : HasDerivAt (Subtype.val ∘ path) speed 0 := by
    simpa only [zero_smul,add_zero] using! hasDerivAt_point dp dn (hasDerivAt_const (0:ℝ) t)
  obtain ⟨_,eqn,_,_⟩ := decompose coords pathDiff inside ds
  let scalar := deriv (coords.height ∘ path) 0
  have radial : speed = scalar • baseDirection coords (path 0) := by
    change speed = normalPoint (deriv (position base ∘ baseCurve) 0) (deriv (field base baseNormal ∘ baseCurve) 0) _ + _ at eqn
    simpa only [dpZero,dnZero,normalPoint,smul_zero,add_zero,zero_add] using eqn
  have perp : ⟪rayDirection param normal (c 0,t),speed⟫_ℝ = 0 := tangent_orthogonal pp pn np nn t
  rw [radial,real_inner_smul_right] at perp
  have scalarZero := (mul_eq_zero.mp perp).resolve_right positive.ne'
  have speedZero : speed = 0 := by rw [radial,scalarZero,zero_smul]
  have ambient := curve_derivative da (raw.mdifferentiableAt (by decide))
  have ds' : HasDerivAt (rayMap param normal ∘ args) speed 0 := ds
  have rateZero := (ambient.unique ds').trans speedZero
  have incoming := (rank _ inSlab) (rateZero.trans (map_zero _).symm)
  change mfderiv 𝓘(ℝ,ℝ) model (fun u => (c u,t)) 0 1 = 0 at incoming
  rw [mfderiv_prodMk dc mdifferentiableAt_const] at incoming
  exact velocity ▸ (congrArg (Prod.fst : Vec (dim+4) × ℝ → Vec (dim+4)) incoming)

end Cartan.TransverseTubeSliceRank
