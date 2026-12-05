import Cartan.Lib.BindingSolutionNormalSecants
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.EuclideanScalarGraphCoordinates
import Cartan.Lib.FoldedBindingAmbient

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingChartPoleProjection

open Round BindingSolutionNormalSecants EuclideanScalarGraphCoordinates FoldedGateNormalChart

def project (size : ℕ) : Vec (size + 1 + 6) →L[ℝ] Vec size × Vec 5 :=
  ((drop (0 : Fin (size + 1))).prodMap (ContinuousLinearMap.fst ℝ (Vec 5) ℝ)).comp
    (FoldedBindingAmbient.targetCoords (size + 1)).toContinuousLinearMap

theorem project_apply {size : ℕ} (point : Vec (size + 1 + 6)) : project size point =
    (drop 0 (coordinates (size + 1) point).fst, frame.symm (coordinates (size + 1) point).snd.fst) := rfl

theorem pole_fixed {dim : ℕ} (direction : Vec dim) : reflection dim (pole direction) = pole direction := by
  apply (coordinates dim).injective
  rw [Polar.coordinates_reflection, pole_blocks]
  simp

theorem signed_tangent_scalar {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (signed : SignedHypersurface dim surface normal)
    {direction : Vec dim} {patch : Patch (dim + 4) (dim + 6)}
    (here : patch.At (inSpace surface) (pole direction)) (velocity : Vec (dim + 4)) :
    (coordinates dim (fderiv ℝ patch.chart patch.base velocity)).snd.snd = 0 := by
  let value := normal (pole direction)
  have member : pole direction ∈ inSpace surface := here.1 ▸ here.locally_mem.self_of_nhds
  have unit := signed.unit.2 _ _ here
  have reversed := signed.reflected _ member
  rw [pole_fixed] at reversed
  have front : (coordinates dim value).fst = 0 := by
    have eqn := congrArg (fun other => (coordinates dim other).fst) reversed
    rw [map_neg, Polar.coordinates_reflection] at eqn
    change (coordinates dim value).fst = -(coordinates dim value).fst at eqn
    ext index
    have same := congrArg (fun vec : Vec dim => vec index) eqn
    change (coordinates dim value).fst index = -(coordinates dim value).fst index at same
    change (coordinates dim value).fst index = 0
    linarith
  have middle : (coordinates dim value).snd.fst = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    left
    have eqn := signed.rotated rotation 1 _ member
    rw [pole_rotate] at eqn
    have law := congrArg (fun other => (coordinates dim other).snd.fst.val) eqn.symm
    simp only [Polar.coordinates_act] at law
    exact law
  have nonzero : (coordinates dim value).snd.snd ≠ 0 := by
    intro vanish
    have eqn := Proof.NormalEquator.inner_scalar value value front middle
    have unitValue : ‖value‖ = 1 := unit.1
    rw [real_inner_self_eq_norm_sq, unitValue, vanish] at eqn
    norm_num at eqn
  have perp := tangent_orthogonal_to_normal unit velocity
  rw [real_inner_comm, Proof.NormalEquator.inner_scalar value _ front middle] at perp
  exact (mul_eq_zero.mp perp).resolve_right nonzero

theorem inner_pole_axis {dim : ℕ} (index : Fin dim) (point : Vec (dim + 6)) :
    ⟪point, pole (axis index)⟫_ℝ = (coordinates dim point).fst index := by
  let blocks := (split 5 1).trans (LinearIsometryEquiv.withLpProdCongr 2 frame lastCoord)
  have splitPole : split dim 6 (pole (axis index)) = WithLp.toLp 2 (axis index, 0) := by
    have front := congrArg (fun pos : Blocks dim => pos.fst) (pole_blocks (axis index))
    have back := congrArg (fun pos : Blocks dim => pos.snd) (pole_blocks (axis index))
    apply WithLp.ofLp_injective 2
    refine Prod.ext front ?_
    apply blocks.injective
    change blocks ((split dim 6 (pole (axis index))).snd) = blocks 0
    rw [map_zero]
    exact back
  rw [← (split dim 6).inner_map_map, splitPole]
  change ⟪((split dim 6) point).fst, axis index⟫_ℝ + ⟪((split dim 6) point).snd, 0⟫_ℝ = _
  simp [axis, EuclideanSpace.inner_single_right]
  rfl

theorem project_pole_bijective {size : ℕ} {surface : Set (Sphere (size + 1 + 5))}
    {normal : Vec (size + 1 + 6) → Vec (size + 1 + 6)}
    (signed : SignedHypersurface (size + 1) surface normal)
    {patch : Patch (size + 1 + 4) (size + 1 + 6)}
    (here : patch.At (inSpace surface) (pole (axis (0 : Fin (size + 1))))) :
    Function.Bijective ((project size).comp (fderiv ℝ patch.chart patch.base)) := by
  let dim := size + 1
  let linear := (project size).comp (fderiv ℝ patch.chart patch.base)
  have injective : Function.Injective linear := by
    apply (injective_iff_map_eq_zero _).mpr
    intro velocity zero
    let tangent := fderiv ℝ patch.chart patch.base velocity
    have radial := tangent_orthogonal_to_radius (here.smoothAt.differentiableAt (by simp))
      (here.locally_mem.mono fun _ mem => RoundVar.norm_of_mem_inSpace mem) velocity
    rw [here.1, inner_pole_axis] at radial
    have scalarZero := signed_tangent_scalar signed here velocity
    have horizontal : drop (0 : Fin (size + 1)) (coordinates dim tangent).fst = 0 := congrArg Prod.fst zero
    have middle : frame.symm (coordinates dim tangent).snd.fst = 0 := congrArg Prod.snd zero
    have front : (coordinates dim tangent).fst = 0 :=
      ext_coordinates 0 (horizontal.trans (map_zero _).symm) radial
    have vanish : tangent = 0 := by
      apply (FoldedBindingAmbient.targetCoords dim).injective
      rw [map_zero]
      exact Prod.ext front (Prod.ext middle scalarZero)
    obtain ⟨domain, inside, param⟩ := here.2
    exact param.2.2.1 _ inside (vanish.trans (map_zero _).symm)
  have dims : Module.finrank ℝ (Vec (size + 1 + 4)) = Module.finrank ℝ (Vec size × Vec 5) := by
    simp [Module.finrank_prod]
  exact ⟨injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp
    (show Function.Injective linear.toLinearMap from injective)⟩

end Cartan.BindingChartPoleProjection
