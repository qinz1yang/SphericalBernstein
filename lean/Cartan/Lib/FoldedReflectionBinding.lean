import Cartan.Lib.FoldedLabelReflection
import Cartan.Lib.FoldedOrbitSymmetries
import Cartan.Lib.PolarSectionReordering
import Cartan.Lib.RoundReflectionInvolution

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedReflectionBinding

open Folded Polar FoldedLabelReflection FoldedOrbitSymmetries

theorem reflected_meridian {dim : ℕ} (axis : Vec dim) (sample : Vec 4) :
    ∃ rotation : specialOrthogonalGroup (Fin 3) ℝ,
      reflection dim (meridianPoint axis sample) = act rotation 1 (meridianPoint axis (mirror sample)) := by
  let swap := Equiv.swap (0 : Fin 3) 1
  obtain ⟨rotation, action⟩ := exists_rotation_permuting_diagonal swap
  refine ⟨rotation, (coordinates dim).injective ?_⟩
  rw [coordinates_reflection, coordinates_act]
  simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change sample 2 • axis = WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec ((mirror sample) 2 • axis.ofLp))
    rw [Matrix.one_mulVec]; rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change -(frame !₂[sample 0, sample 1, 0, 0, 0]).val =
        rotation.val * (frame !₂[(mirror sample) 0, (mirror sample) 1, 0, 0, 0]).val * rotation.valᵀ
      rw [section_frame_diagonal sample, section_frame_diagonal (mirror sample), action, Matrix.diagonal_neg]
      congr 1
      funext index
      fin_cases index <;> norm_num [swap, eigenvalues, mirror, Equiv.swap_apply_def] <;> ring
    · rfl

theorem sigma_preserves {dim : ℕ} (data : MovingData) (rows : BandRows) (param : ℝ) :
    let surface := orbitImage dim (dilatedSection param (roundSection data rows))
    sigma '' surface = surface := by
  dsimp only
  let physical := dilatedSection param (roundSection data rows)
  have maps : MapsTo sigma (orbitImage dim physical) (orbitImage dim physical) := by
    rintro point ⟨beta, hb, label, hl, axis, ha, rotation, hp⟩
    obtain ⟨reorder, heq⟩ := reflected_meridian axis (physical beta label)
    refine ⟨beta, hb, -label, ⟨by linarith [hl.2], by linarith [hl.1]⟩, axis, ha, rotation * reorder, ?_⟩
    change reflection dim point.val = _
    rw [hp, reflection_act, heq, act_act, one_mul, show physical beta (-label) = mirror (physical beta label) from dilated_neg ..]
  exact (maps.image_subset).antisymm (fun point member => ⟨sigma point, maps member, sigma_involutive dim point⟩)

def axialSample : Vec 4 := !₂[0, 0, 1, 0]

private theorem zero_of_neg_fixed {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {vec : space} (fixed : -vec = vec) : vec = 0 := by
  have cancel : (2 : ℝ) • vec = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    simpa only [fixed] using neg_add_cancel vec
  exact (smul_eq_zero.mp cancel).resolve_left (by norm_num)

theorem dilated_binding (data : MovingData) (rows : BandRows) {param : ℝ} (positive : 0 < param) :
    dilatedSection param (roundSection data rows) 0 0 = axialSample := by
  have hr : roundSection data rows 0 0 = axialSample := by
    ext index
    fin_cases index <;> simp [roundSection, foldedFrame, seedAngle, native, rotateSection, axialSample,
      EuclideanSpace.norm_eq, Fin.sum_univ_four]
  rw [dilatedSection, hr]
  ext index
  fin_cases index <;> simp [direction, axialSample, EuclideanSpace.norm_eq, Fin.sum_univ_four,
    Real.sqrt_pos.mpr positive, (Real.sqrt_pos.mpr positive).ne', Real.sqrt_sq_eq_abs]

theorem axial_in_surface {dim : ℕ} (data : MovingData) (rows : BandRows) {param : ℝ} (positive : 0 < param)
    {point : Sphere (dim + 5)} (fixed : sigma point = point) :
    point ∈ orbitImage dim (dilatedSection param (roundSection data rows)) := by
  have eq : reflection dim point.val = point.val := congrArg Subtype.val fixed
  have backEq := congrArg (fun vec => (coordinates dim vec).snd) eq
  rw [coordinates_reflection] at backEq
  change -(coordinates dim point.val).snd = (coordinates dim point.val).snd at backEq
  have zero : (coordinates dim point.val).snd = 0 := zero_of_neg_fixed backEq
  have unit := mem_sphere_zero_iff_norm.mp point.property
  have blocks := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point.val)
  rw [zero, norm_zero, zero_pow (by decide), add_zero, (coordinates dim).norm_map, unit] at blocks
  refine ⟨0, ⟨le_rfl, by positivity⟩, 0, ⟨by linarith [Real.pi_pos], by positivity⟩,
    (coordinates dim point.val).fst, by nlinarith [norm_nonneg (coordinates dim point.val).fst], 1, ?_⟩
  rw [act_identity, dilated_binding _ _ positive]
  apply (coordinates dim).injective
  rw [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [axialSample]
  · change (coordinates dim point.val).snd = _
    rw [zero]
    have vzero : (!₂[(axialSample 0), axialSample 1, 0, 0, 0] : Vec 5) = 0 := by
      ext index; fin_cases index <;> rfl
    rw [vzero, map_zero]; rfl

theorem exists_fixed (dim : ℕ) (positive : 0 < dim) : ∃ point : Sphere (dim + 5), sigma point = point := by
  let axis : Vec dim := EuclideanSpace.single ⟨0, positive⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis, EuclideanSpace.norm_single]
  let vec := (coordinates dim).symm (WithLp.toLp 2 (axis, 0))
  have blocks : coordinates dim vec = WithLp.toLp 2 (axis, 0) := (coordinates dim).apply_symm_apply _
  have squared := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim vec)
  rw [(coordinates dim).norm_map, blocks] at squared
  change ‖vec‖ ^ 2 = ‖axis‖ ^ 2 + ‖(0 : WithLp 2 (traceFree × ℝ))‖ ^ 2 at squared
  rw [unit, norm_zero] at squared
  refine ⟨⟨vec, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg vec])⟩, Subtype.ext ?_⟩
  apply (coordinates dim).injective
  change coordinates dim (reflection dim vec) = coordinates dim vec
  rw [coordinates_reflection, blocks]
  simp

end Cartan.FoldedReflectionBinding
