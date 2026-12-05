import Cartan.Spec.binding_disk_closure_through_axis
import Cartan.Lib.FoldedSheetOrbitLocalization
import Cartan.Lib.FoldedBindingAmbient

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open BindingDiskAngularInversion FoldedBindingAmbient

private theorem bindingDiskRadiusSq {dim : ℕ} (vec : Vec (dim + 6)) :
    ‖Round.nonaxial dim vec‖ ^ 2 =
      ‖(targetCoords dim vec).2.1‖ ^ 2 + (targetCoords dim vec).2.2 ^ 2 := by
  let tail : Vec 6 ≃ₗᵢ[ℝ] WithLp 2 (traceFree × ℝ) :=
    (split 5 1).trans (.withLpProdCongr 2 frame lastCoord)
  have blocks : tail (Round.nonaxial dim vec) = (coordinates dim vec).snd := rfl
  rw [← tail.norm_map (Round.nonaxial dim vec), blocks, WithLp.prod_norm_sq_eq_of_L2]
  change _ = ‖frame.symm (coordinates dim vec).snd.fst‖ ^ 2 + (coordinates dim vec).snd.snd ^ 2
  rw [frame.symm.norm_map, Real.norm_eq_abs, sq_abs]

private theorem bindingDiskPositionSq {dim : ℕ} (vec : Vec (dim + 6)) :
    ‖vec‖ ^ 2 = ‖(targetCoords dim vec).1‖ ^ 2 + ‖Round.nonaxial dim vec‖ ^ 2 := by
  have splitNorm := Cylinder.norm_join_sq' (Cylinder.axialPart dim vec) (Round.nonaxial dim vec)
  rw [Cylinder.join_axialPart_nonaxial'] at splitNorm
  exact splitNorm

private theorem bindingDiskPositiveClosure {dim : ℕ} {samples : Set (Sphere (dim + 5))}
    {scalar : Vec 5 → ℝ} {diskWidth width : ℝ} (widthBound : width ≤ diskWidth)
    (scalarContinuous : ContinuousOn scalar (Metric.ball 0 diskWidth))
    (agree : AgreeOn dim (Ioo 0 width) samples (diskLocus dim scalar))
    {point : Sphere (dim + 5)} (inside : ‖Round.nonaxial dim point.val‖ ∈ Ioo 0 width) :
    point ∈ closure samples ↔ point ∈ diskLocus dim scalar := by
  refine ⟨fun member => ?_, fun member => subset_closure ((agree point inside).mpr member)⟩
  have matrixBound : ‖(targetCoords dim point.val).2.1‖ ≤ ‖Round.nonaxial dim point.val‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [bindingDiskRadiusSq]
    linarith [sq_nonneg (targetCoords dim point.val).2.2]
  have inBall : (targetCoords dim point.val).2.1 ∈ Metric.ball 0 diskWidth := by
    rw [Metric.mem_ball, dist_zero_right]
    exact matrixBound.trans_lt (inside.2.trans_le widthBound)
  have scalarAt := scalarContinuous.continuousAt (Metric.isOpen_ball.mem_nhds inBall)
  have blocks : Continuous (fun other : Sphere (dim + 5) => targetCoords dim other.val) :=
    (targetCoords dim).continuous.comp continuous_subtype_val
  have near : ∀ᶠ other : Sphere (dim + 5) in 𝓝 point, ‖Round.nonaxial dim other.val‖ ∈ Ioo 0 width :=
    (isOpen_Ioo.preimage (FoldedSheetOrbitLocalization.pointRadius_continuous dim)).mem_nhds inside
  change (targetCoords dim point.val).2.2 = scalar (targetCoords dim point.val).2.1
  apply tendsto_nhds_unique_of_frequently_eq (blocks.snd.snd.continuousAt.tendsto)
    (scalarAt.comp (f := fun other : Sphere (dim + 5) => (targetCoords dim other.val).2.1)
      blocks.snd.fst.continuousAt).tendsto
  exact ((mem_closure_iff_frequently.mp member).and_eventually near).mono
    fun other both => (agree other both.2).mp both.1

theorem binding_disk_closure_through_axis : Cartan.Spec.binding_disk_closure_through_axis := by
  intro dim samples scalar diskWidth width widthPos widthBound origin scalarContinuous agree point collar
  by_cases pole : ‖Round.nonaxial dim point.val‖ = 0
  · have radiusSq := bindingDiskRadiusSq point.val
    rw [pole, zero_pow (by decide)] at radiusSq
    have matrixZero : (targetCoords dim point.val).2.1 = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg (targetCoords dim point.val).2.2])
    have scalarZero : (targetCoords dim point.val).2.2 = 0 := by
      nlinarith [sq_nonneg ‖(targetCoords dim point.val).2.1‖]
    have graph : point ∈ diskLocus dim scalar := by
      change (targetCoords dim point.val).2.2 = scalar (targetCoords dim point.val).2.1
      rw [matrixZero, scalarZero, origin]
    refine ⟨fun _ => graph, fun _ => ?_⟩
    let axis := (targetCoords dim point.val).1
    have axisUnit : ‖axis‖ = 1 := by
      have positionSq := bindingDiskPositionSq point.val
      rw [mem_sphere_zero_iff_norm.mp point.property, pole] at positionSq
      change ‖(targetCoords dim point.val).1‖ = 1
      nlinarith [norm_nonneg (targetCoords dim point.val).1]
    let weight := fun mat : Vec 5 => ‖mat‖ ^ 2 + (scalar mat) ^ 2
    let raw := fun mat : Vec 5 => (targetCoords dim).symm
      (Real.sqrt (1 - weight mat) • axis, mat, scalar mat)
    have blocks (mat : Vec 5) : targetCoords dim (raw mat) =
        (Real.sqrt (1 - weight mat) • axis, mat, scalar mat) := (targetCoords dim).apply_symm_apply _
    have atZero : weight 0 = 0 := by simp [weight, origin]
    have base : raw 0 = point.val := by
      apply (targetCoords dim).injective
      rw [blocks, atZero, origin, sub_zero, Real.sqrt_one, one_smul]
      exact Prod.ext rfl (Prod.ext matrixZero.symm scalarZero.symm)
    have inBall : (0 : Vec 5) ∈ Metric.ball 0 diskWidth := Metric.mem_ball_self (widthPos.trans_le widthBound)
    have scalarAt := scalarContinuous.continuousAt (Metric.isOpen_ball.mem_nhds inBall)
    have weightAt : ContinuousAt weight 0 := (continuousAt_id.norm.pow 2).add (scalarAt.pow 2)
    have rawAt : ContinuousAt raw 0 :=
      (targetCoords dim).symm.continuousAt.comp
        ((((continuousAt_const.sub weightAt).sqrt.smul continuousAt_const).prodMk
          (continuousAt_id.prodMk scalarAt)))
    have small : ∀ᶠ mat in 𝓝 (0 : Vec 5), weight mat < min 1 (width ^ 2) :=
      weightAt.eventually_lt continuousAt_const (by rw [atZero]; exact lt_min zero_lt_one (sq_pos_of_pos widthPos))
    rw [closure_subtype]
    apply mem_closure_of_tendsto (b := 𝓝[≠] (0 : Vec 5)) (f := raw)
    · rw [← base]
      exact rawAt.tendsto.mono_left nhdsWithin_le_nhds
    · have nonzero : ∀ᶠ mat in 𝓝[≠] (0 : Vec 5), mat ≠ 0 := self_mem_nhdsWithin
      filter_upwards [nonzero, small.filter_mono nhdsWithin_le_nhds] with mat distinct bound
      have radius : ‖Round.nonaxial dim (raw mat)‖ ^ 2 = weight mat := by rw [bindingDiskRadiusSq, blocks]
      have position := bindingDiskPositionSq (raw mat)
      rw [blocks, radius] at position
      change ‖raw mat‖ ^ 2 = ‖Real.sqrt (1 - weight mat) • axis‖ ^ 2 + weight mat at position
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), axisUnit, mul_one,
        Real.sq_sqrt (sub_nonneg.mpr (lt_min_iff.mp bound).1.le)] at position
      let other : Sphere (dim + 5) := ⟨raw mat, mem_sphere_zero_iff_norm.mpr
        ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [position]))⟩
      have weightPos : 0 < weight mat :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr distinct)) (sq_nonneg _)
      have inside : ‖Round.nonaxial dim (raw mat)‖ ∈ Ioo 0 width := by
        constructor
        · nlinarith [norm_nonneg (Round.nonaxial dim (raw mat))]
        · exact (sq_lt_sq₀ (norm_nonneg _) widthPos.le).mp (radius.trans_lt (lt_min_iff.mp bound).2)
      refine ⟨other, (agree other inside).mpr ?_, rfl⟩
      change (targetCoords dim (raw mat)).2.2 = scalar (targetCoords dim (raw mat)).2.1
      rw [blocks]
  · exact bindingDiskPositiveClosure widthBound scalarContinuous agree
      ⟨lt_of_le_of_ne (norm_nonneg _) (fun equal => pole equal.symm), collar⟩

end Cartan.Proof
