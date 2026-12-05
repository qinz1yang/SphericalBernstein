import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.BindingDiskAngularInversion
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator

noncomputable section

open Set Metric Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Cartan.BindingScalarSliceGeometry

open FoldedBindingAmbient FoldedBindingMatrix BindingDiskAngularInversion

abbrev Site := Vec 5 × ℝ

def sectionPoint {dim : ℕ} (axis : Vec dim) (site : Site) : Vec (dim + 6) :=
  (targetCoords dim).symm (√(1 - ‖site.1‖ ^ 2 - site.2 ^ 2) • axis, site)

theorem section_blocks {dim : ℕ} (axis : Vec dim) (site : Site) :
    targetCoords dim (sectionPoint axis site) = (√(1 - ‖site.1‖ ^ 2 - site.2 ^ 2) • axis, site) :=
  (targetCoords dim).apply_symm_apply _

theorem site_norm_sq {dim : ℕ} (point : Vec (dim+6)) :
    ‖Round.nonaxial dim point‖ ^ 2 = ‖(targetCoords dim point).2.1‖ ^ 2 + (targetCoords dim point).2.2 ^ 2 := by
  change ‖Round.nonaxial dim point‖ ^ 2 = ‖frame.symm (coordinates dim point).snd.fst‖ ^ 2 + _
  rw [frame.symm.norm_map]
  have eqn := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point).snd
  rw [Real.norm_eq_abs, sq_abs] at eqn
  refine Eq.trans ?_ eqn
  let conv := ((split 5 1).trans (.withLpProdCongr 2 frame lastCoord))
  exact congrArg (fun val : ℝ => val ^ 2) (conv.norm_map (Round.nonaxial dim point)).symm

theorem ambient_norm_sq {dim : ℕ} (point : Vec (dim+6)) :
    ‖point‖ ^ 2 = ‖(targetCoords dim point).1‖ ^ 2 + ‖(targetCoords dim point).2.1‖ ^ 2 +
      (targetCoords dim point).2.2 ^ 2 := by
  change ‖point‖ ^ 2 = ‖(coordinates dim point).fst‖ ^ 2 + ‖frame.symm (coordinates dim point).snd.fst‖ ^ 2 + _
  rw [← (coordinates dim).norm_map point, WithLp.prod_norm_sq_eq_of_L2, frame.symm.norm_map,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, add_assoc]; rfl

theorem section_unit {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) {site : Site}
    (small : 0 ≤ 1 - ‖site.1‖ ^ 2 - site.2 ^ 2) : ‖sectionPoint axis site‖ = 1 := by
  have eqn := ambient_norm_sq (sectionPoint axis site)
  rw [section_blocks, norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt small] at eqn
  nlinarith only [eqn, norm_nonneg (sectionPoint axis site)]

theorem section_smooth {dim : ℕ} (axis : Vec dim) {site : Site} (small : 0 < 1 - ‖site.1‖ ^ 2 - site.2 ^ 2) :
    ContDiffAt ℝ ∞ (sectionPoint axis) site := by
  have reg : ContDiff ℝ ∞ (fun arg : Site => 1 - ‖arg.1‖ ^ 2 - arg.2 ^ 2) :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).sub (contDiff_snd.pow 2)
  exact (targetCoords dim).symm.contDiff.contDiffAt.comp site
    ((reg.contDiffAt.sqrt small.ne').smul contDiffAt_const |>.prodMk contDiffAt_id)

theorem act_blocks {dim : ℕ} (rotation : Rotation) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ)
    (point : Vec (dim+6)) : targetCoords dim (act rotation orthogonal point) =
      (WithLp.toLp 2 (orthogonal.val.mulVec (targetCoords dim point).1.ofLp),
        action rotation (targetCoords dim point).2.1, (targetCoords dim point).2.2) := by
  change ((coordinates dim (act rotation orthogonal point)).fst, frame.symm (coordinates dim
    (act rotation orthogonal point)).snd.fst, (coordinates dim (act rotation orthogonal point)).snd.snd) = _
  rw [Polar.coordinates_act]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg (fun matrix => frame.symm (conjugate rotation matrix))
    (frame.apply_symm_apply (coordinates dim point).snd.fst).symm

theorem reflect_blocks {dim : ℕ} (point : Vec (dim+6)) :
    targetCoords dim (reflection dim point) = ((targetCoords dim point).1, -(targetCoords dim point).2) := by
  change ((coordinates dim (reflection dim point)).fst, frame.symm (coordinates dim
    (reflection dim point)).snd.fst, (coordinates dim (reflection dim point)).snd.snd) = _
  rw [Polar.coordinates_reflection]
  exact Prod.ext rfl (Prod.ext (map_neg _ _) rfl)

theorem section_act {dim : ℕ} (axis : Vec dim) (rotation : Rotation) (site : Site) :
    act rotation 1 (sectionPoint axis site) = sectionPoint axis (action rotation site.1, site.2) := by
  apply (targetCoords dim).injective
  rw [act_blocks, section_blocks, section_blocks, (action rotation).norm_map]
  change (WithLp.toLp 2 ((1 : Matrix (Fin dim) (Fin dim) ℝ).mulVec _), _) = _
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem section_reflect {dim : ℕ} (axis : Vec dim) (site : Site) :
    reflection dim (sectionPoint axis site) = sectionPoint axis (-site) := by
  apply (targetCoords dim).injective
  rw [reflect_blocks, section_blocks, section_blocks]
  simp

private theorem action_one (matrix : Vec 5) : action 1 matrix = matrix := by
  change frame.symm (conjugate 1 (frame matrix)) = _
  have one : conjugate 1 (frame matrix) = frame matrix := by
    apply Subtype.ext
    change (1 : Mat) * _ * (1 : Mat)ᵀ = _
    simp
  rw [one, frame.symm_apply_apply]

theorem section_mem_iff {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1)
    {surface : Set (Sphere (dim+5))} (symmetry : invariant surface) (point : Sphere (dim+5)) :
    point ∈ surface ↔ sectionPoint axis (targetCoords dim point.val).2 ∈ Round.inSpace surface := by
  let blocks := targetCoords dim point.val
  have normSq := ambient_norm_sq point.val
  rw [mem_sphere_zero_iff_norm.mp point.property, one_pow] at normSq
  have root : √(1 - ‖blocks.2.1‖ ^ 2 - blocks.2.2 ^ 2) = ‖blocks.1‖ := by
    rw [show 1 - ‖blocks.2.1‖ ^ 2 - blocks.2.2 ^ 2 = ‖blocks.1‖ ^ 2 by dsimp [blocks]; linarith only [normSq],
      Real.sqrt_sq (norm_nonneg _)]
  have same : ‖blocks.1‖ = ‖√(1 - ‖blocks.2.1‖ ^ 2 - blocks.2.2 ^ 2) • axis‖ := by
    rw [root, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), unit, mul_one]
  obtain ⟨forward, hf⟩ := Polar.exists_axial_orthogonal _ _ same
  obtain ⟨back, hb⟩ := Polar.exists_axial_orthogonal _ _ same.symm
  have forwardEq : act 1 forward point.val = sectionPoint axis blocks.2 := by
    apply (targetCoords dim).injective
    rw [act_blocks, section_blocks, action_one]
    exact Prod.ext hf rfl
  have backEq : act 1 back (sectionPoint axis blocks.2) = point.val := by
    apply (targetCoords dim).injective
    rw [act_blocks, section_blocks, action_one]
    exact Prod.ext hb rfl
  constructor
  · intro member
    rw [← forwardEq, Round.inSpace, ← symmetry 1 forward]
    exact mem_image_of_mem _ ⟨point,member,rfl⟩
  · intro member
    have moved := mem_image_of_mem (act 1 back) member
    rw [Round.inSpace, symmetry, backEq] at moved
    obtain ⟨other, hit, eqn⟩ := moved
    exact Subtype.ext eqn ▸ hit

end Cartan.BindingScalarSliceGeometry
