import Cartan.Lib.BindingSolutionNormalSecants
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.BindingChartAxialOrbit

open Round BindingSolutionNormalSecants

abbrev Tail := WithLp 2 (traceFree × ℝ)

def representative {dim : ℕ} (direction : Vec dim) (tail : Tail) : Vec (dim + 6) :=
  (coordinates dim).symm (WithLp.toLp 2 (Real.sqrt (1 - ‖tail‖ ^ 2) • direction, tail))

theorem representative_blocks {dim : ℕ} (direction : Vec dim) (tail : Tail) :
    coordinates dim (representative direction tail) =
      WithLp.toLp 2 (Real.sqrt (1 - ‖tail‖ ^ 2) • direction, tail) :=
  (coordinates dim).apply_symm_apply _

theorem representative_zero {dim : ℕ} (direction : Vec dim) :
    representative direction 0 = pole direction := by
  apply (coordinates dim).injective
  rw [representative_blocks, pole_blocks]
  simp

theorem representative_continuous {dim : ℕ} (direction : Vec dim) :
    Continuous (representative direction) := by
  apply (coordinates dim).symm.continuous.comp
  apply (WithLp.prod_continuous_toLp 2 _ _).comp
  exact (((continuous_const.sub (continuous_norm.pow 2)).sqrt).smul continuous_const).prodMk continuous_id

theorem representative_unit {dim : ℕ} {direction : Vec dim} (unit : ‖direction‖ = 1)
    {tail : Tail} (short : ‖tail‖ ≤ 1) : ‖representative direction tail‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← (coordinates dim).norm_map, representative_blocks, WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt (1 - ‖tail‖ ^ 2) • direction‖ ^ 2 + ‖tail‖ ^ 2 = 1 ^ 2
  rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by nlinarith [norm_nonneg tail])]
  ring

theorem tail_radius {dim : ℕ} (point : Vec (dim + 6)) :
    ‖(coordinates dim point).snd‖ = ‖nonaxial dim point‖ := by
  let blocks := (split 5 1).trans (LinearIsometryEquiv.withLpProdCongr 2 frame lastCoord)
  change ‖blocks ((split dim 6 point).snd)‖ = _
  rw [blocks.norm_map]
  conv_lhs => rw [← Cylinder.join_axialPart_nonaxial' point, Polar.split_join_vectors]
  rfl

theorem same_tail_membership {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    (symmetry : invariant surface) {first second : Vec (dim + 6)}
    (equalNorm : ‖first‖ = ‖second‖)
    (same : (coordinates dim first).snd = (coordinates dim second).snd) :
    first ∈ inSpace surface ↔ second ∈ inSpace surface := by
  have transfer (left right : Vec (dim + 6)) (norms : ‖left‖ = ‖right‖)
      (tails : (coordinates dim left).snd = (coordinates dim right).snd)
      (member : left ∈ inSpace surface) : right ∈ inSpace surface := by
    have frontNorm : ‖(coordinates dim left).fst‖ = ‖(coordinates dim right).fst‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have firstNorm := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim left)
      have secondNorm := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim right)
      rw [(coordinates dim).norm_map, norms, tails] at firstNorm
      rw [(coordinates dim).norm_map] at secondNorm
      linarith
    obtain ⟨motion, moves⟩ := Polar.exists_axial_orthogonal _ _ frontNorm
    have sent : act 1 motion left = right := by
      apply (coordinates dim).injective
      rw [Polar.coordinates_act]
      apply WithLp.ofLp_injective 2
      refine Prod.ext moves ?_
      change WithLp.toLp 2 (conjugate 1 (coordinates dim left).snd.fst,
        (coordinates dim left).snd.snd) = (coordinates dim right).snd
      rw [PhysicalSectionRealization.conjugate_identity, tails]
      rfl
    change right ∈ Subtype.val '' surface
    rw [← symmetry 1 motion, ← sent]
    exact mem_image_of_mem _ member
  exact ⟨transfer _ _ equalNorm same, transfer _ _ equalNorm.symm same.symm⟩

end Cartan.BindingChartAxialOrbit
