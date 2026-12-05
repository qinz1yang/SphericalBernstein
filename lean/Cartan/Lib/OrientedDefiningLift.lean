import Cartan.Lib.DefiningCylinderLiftMean

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.OrientedDefiningLift

open Round Cylinder AngularCylinder CylinderSlabPackedTrace DefiningCylinderLiftMean

def liftGradient {dim : ℕ} (dir : Vec dim) (graph : LevelGraph 6) (pos : Point 6) :=
  let velocity := grad graph.defining pos
  join ((warp pos.1 * velocity.1) • dir) (velocity.2 - (Real.tanh pos.1 * velocity.1) • pos.2)

theorem gradient_continuous {dim : ℕ} (dir : Vec dim) {graph : LevelGraph 6} {pos : Point 6}
    (inside : pos ∈ graph.tube) : ContinuousAt (liftGradient dir graph) pos := by
  have vel := (gradSmoothAt (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds inside))).continuousAt
  have front := (((hasDerivAt_warp pos.1).continuousAt.comp (x := pos) continuousAt_fst).mul vel.fst).smul
    (continuousAt_const (y := dir))
  have factor := ((hasDerivAt_tanh_warp pos.1).continuousAt.comp (x := pos) continuousAt_fst).mul vel.fst
  have back := vel.snd.sub (factor.smul continuousAt_snd)
  change ContinuousAt (fun arg => join ((warp arg.1 * (grad graph.defining arg).1) • dir)
    ((grad graph.defining arg).2 - (Real.tanh arg.1 * (grad graph.defining arg).1) • arg.2)) pos
  simp_rw [← joinCLM_apply]
  exact (joinCLM dim 6).continuous.continuousAt.comp (x := pos) (front.prodMk back)

theorem trace_pairing {dim : ℕ} (large : 2 ≤ dim) {graph : LevelGraph 6} {point : Space 7}
    (member : point ∈ levels (region graph) (defining graph)) {dir : Vec dim} (unit : ‖dir‖ = 1)
    {patch : Patch (dim+4) (dim+6)} (here : patch.At (lifted dim graph) (liftAt point dir))
    {normal : Vec (dim+6)} (normalAt : NormalAt patch normal) :
    let carried := liftGradient dir graph (unpack point)
    let sign := ⟪direction carried,normal⟫_ℝ
    carried ≠ 0 ∧ |sign| = 1 ∧ weightedMean (drift dim) graph.defining (unpack point) =
      sign * (warp (axial point) * mean patch.chart patch.base normal) := by
  let velocity := productGradient (defining graph) point
  let carried := transport point dir velocity
  let size := length (grad graph.defining (unpack point))
  obtain ⟨diff,nonzero,regular⟩ := regular_data member.1
  have unpacked := unpack_gradient (point := point) (diff.differentiableAt (by simp))
  have firstCoord : axial velocity = (grad graph.defining (unpack point)).1 := congrArg Prod.fst unpacked
  have secondCoord : horizontal velocity = (grad graph.defining (unpack point)).2 := congrArg Prod.snd unpacked
  have identify : carried = liftGradient dir graph (unpack point) := by
    unfold carried transport liftGradient
    rw [firstCoord,secondCoord]; rfl
  change liftGradient dir graph (unpack point) ≠ 0 ∧ _
  rw [← identify]
  obtain ⟨base,atBase⟩ := (patches dim large graph).1 point member
  obtain ⟨carriedNe,_,_,conversion,unique⟩ := lifted_patch_mean large (region_open graph)
    (defining_smooth graph) member regular unit atBase here
  have quotient := (Proof.cylinder_quotient_level_trace _ _ (region_open graph) (defining_smooth graph)
    point member regular base atBase).1
  have traceEq := parallel_trace diff member.2.2.1 nonzero (drift dim)
  have transported : size * weightedMean (drift dim) graph.defining (unpack point) =
      warp (axial point) * mean patch.chart patch.base carried := by
    change parallelTrace (drift dim) graph.defining (unpack point) = _
    rw [traceEq,conversion,quotient]; rfl
  have carriedSize : ‖carried‖ = size := by
    have both := transport_inner member.2.2.1 unit (productGradient_radial (defining graph) member.2.2.1)
      (productGradient_radial (defining graph) member.2.2.1)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at both
    have eqNorm : ‖carried‖ = ‖velocity‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp both
    exact eqNorm.trans ((unpack_length velocity).symm.trans (congrArg length unpacked))
  obtain ⟨scalar,same⟩ := unique normal normalAt
  change scalar • carried = normal at same
  have signEq : ⟪direction carried,normal⟫_ℝ = scalar * size := by
    rw [← same,direction,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,carriedSize]
    field_simp [show size ≠ 0 from nonzero]
  have signUnit : |scalar * size| = 1 := by
    have eqNorm := normalAt.1
    rw [← same,norm_smul,Real.norm_eq_abs,carriedSize] at eqNorm
    rwa [abs_mul,abs_of_nonneg (show 0 ≤ size from length_nonneg _)]
  have square : (scalar * size)^2 = 1 := by rw [← sq_abs,signUnit,one_pow]
  have reverse : warp (axial point) * mean patch.chart patch.base normal =
      (scalar * size) * weightedMean (drift dim) graph.defining (unpack point) := by
    rw [← same,mean_smul_normal]
    linear_combination -scalar * transported
  refine ⟨carriedNe,signEq ▸ signUnit,?_⟩
  rw [signEq,reverse,← mul_assoc,← sq,square,one_mul]

end Cartan.OrientedDefiningLift
