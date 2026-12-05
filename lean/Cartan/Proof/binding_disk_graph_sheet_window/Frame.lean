import Cartan.Lib.BindingGateMatrixDisk

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.BindingSheetFrame

def pairSplit (front back : ℕ) : Vec (front + back) ≃L[ℝ] Vec front × Vec back :=
  (split front back).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

def lastSplit (front : ℕ) : Vec (front + 1) ≃L[ℝ] Vec front × ℝ :=
  (pairSplit front 1).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr lastCoord.toContinuousLinearEquiv)

theorem pair_norm (front back : ℕ) (point : Vec (front + back)) :
    ‖point‖ ^ 2 = ‖(pairSplit front back point).1‖ ^ 2 + ‖(pairSplit front back point).2‖ ^ 2 := by
  rw [← (split front back).norm_map point, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem pair_symm_norm (front back : ℕ) (left : Vec front) (right : Vec back) :
    ‖(pairSplit front back).symm (left, right)‖ ^ 2 = ‖left‖ ^ 2 + ‖right‖ ^ 2 := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    pair_norm front back ((pairSplit front back).symm (left, right))

theorem last_norm (front : ℕ) (point : Vec (front + 1)) :
    ‖point‖ ^ 2 = ‖(lastSplit front point).1‖ ^ 2 + (lastSplit front point).2 ^ 2 := by
  rw [pair_norm front 1 point]
  change _ = ‖(pairSplit front 1 point).1‖ ^ 2 + (lastCoord (pairSplit front 1 point).2) ^ 2
  rw [← sq_abs (lastCoord _), ← Real.norm_eq_abs, lastCoord.norm_map]

theorem last_symm_norm (front : ℕ) (left : Vec front) (right : ℝ) :
    ‖(lastSplit front).symm (left, right)‖ ^ 2 = ‖left‖ ^ 2 + right ^ 2 := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    last_norm front ((lastSplit front).symm (left, right))

theorem pair_symm_join {front back : ℕ} (left : Vec front) (right : Vec back) :
    (pairSplit front back).symm (left, right) = Round.join left right := by
  apply (pairSplit front back).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (left, right) = WithLp.ofLp ((split front back) (Round.join left right))
  rw [Polar.split_join_blocks]

theorem last_symm_append (matrix : Vec 5) (value : ℝ) :
    (lastSplit 5).symm (matrix, value) = Round.appendReal matrix value := by
  apply (lastSplit 5).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · ext index
    fin_cases index <;> rfl
  · rfl

abbrev Turn (rank : ℕ) := Vec (rank + 1) ≃ₗᵢ[ℝ] Vec (rank + 1)

def pack {rank : ℕ} (turn : Turn rank) (base : Vec (rank + 5)) (depth value : ℝ) :
    Vec ((rank + 1) + 6) :=
  (pairSplit (rank + 1) 6).symm
    (turn.symm ((lastSplit rank).symm ((pairSplit rank 5 base).1, depth)),
      (lastSplit 5).symm ((pairSplit rank 5 base).2, value))

def read {rank : ℕ} (turn : Turn rank) (point : Vec ((rank + 1) + 6)) : Vec (rank + 5) × ℝ × ℝ :=
  let blocks := pairSplit (rank + 1) 6 point
  let axis := lastSplit rank (turn blocks.1)
  let tail := lastSplit 5 blocks.2
  ((pairSplit rank 5).symm (axis.1, tail.1), axis.2, tail.2)

theorem read_pack {rank : ℕ} (turn : Turn rank) (base : Vec (rank + 5)) (depth value : ℝ) :
    read turn (pack turn base depth value) = (base, depth, value) := by
  simp [pack, read]

theorem pack_read {rank : ℕ} (turn : Turn rank) (point : Vec ((rank + 1) + 6)) :
    pack turn (read turn point).1 (read turn point).2.1 (read turn point).2.2 = point := by
  simp [pack, read]

theorem read_smooth {rank : ℕ} (turn : Turn rank) : ContDiff ℝ ∞ (read turn) := by
  have axisReg := (lastSplit rank).contDiff (n := ∞) |>.comp
    (turn.contDiff.comp (pairSplit (rank + 1) 6).contDiff.fst)
  have tailReg := (lastSplit 5).contDiff (n := ∞) |>.comp (pairSplit (rank + 1) 6).contDiff.snd
  exact ((pairSplit rank 5).symm.contDiff.comp (axisReg.fst.prodMk tailReg.fst)).prodMk
    (axisReg.snd.prodMk tailReg.snd)

theorem pack_smooth {rank : ℕ} (turn : Turn rank) :
    ContDiff ℝ ∞ (fun coord : Vec (rank + 5) × ℝ × ℝ => pack turn coord.1 coord.2.1 coord.2.2) := by
  unfold pack
  fun_prop

theorem pack_norm {rank : ℕ} (turn : Turn rank) (base : Vec (rank + 5)) (depth value : ℝ) :
    ‖pack turn base depth value‖ ^ 2 = ‖base‖ ^ 2 + depth ^ 2 + value ^ 2 := by
  rw [pack, pair_symm_norm, turn.symm.norm_map, last_symm_norm, last_symm_norm, pair_norm rank 5 base]
  ring

theorem binding_frame {rank : ℕ} (point : Sphere ((rank + 1) + 5))
    (binding : point ∈ FoldedGateSheetLimits.binding (rank + 1)) :
    ∃ turn : Turn rank, read turn point.val = (0, 1, 0) := by
  let blocks := pairSplit (rank + 1) 6 point.val
  let tailMap := (split 5 1).trans (.withLpProdCongr 2 frame lastCoord)
  have tail : blocks.2 = 0 := by
    apply tailMap.injective
    rw [map_zero]
    exact binding
  let pole := (lastSplit rank).symm (0, 1)
  have axisUnit : ‖blocks.1‖ = 1 := by
    have normParts : ‖point.val‖ ^ 2 = ‖blocks.1‖ ^ 2 + ‖blocks.2‖ ^ 2 := pair_norm (rank + 1) 6 point.val
    rw [tail, norm_zero, mem_sphere_zero_iff_norm.mp point.property] at normParts
    nlinarith [norm_nonneg blocks.1]
  have poleUnit : ‖pole‖ = 1 := by
    have normPole := last_symm_norm rank 0 1
    change ‖pole‖ ^ 2 = _ at normPole
    rw [norm_zero] at normPole
    nlinarith [norm_nonneg pole]
  let turn : Turn rank := (ℝ ∙ (blocks.1 - pole))ᗮ.reflection
  have rotate : turn blocks.1 = pole := Submodule.reflection_sub (axisUnit.trans poleUnit.symm)
  refine ⟨turn, ?_⟩
  change ((pairSplit rank 5).symm (((lastSplit rank) (turn blocks.1)).1, ((lastSplit 5) blocks.2).1),
    ((lastSplit rank) (turn blocks.1)).2, ((lastSplit 5) blocks.2).2) = _
  simp [rotate, pole, tail]

theorem pack_mem_iff {rank : ℕ} {surface : FoldedGateImages.Surface (rank + 1)}
    {radius slab : ℝ} {height : Vec 5 → ℝ}
    (graph : BindingGateMatrixDisk.GraphOn surface radius slab height) (turn : Turn rank)
    (base : Vec (rank + 5)) (depth value : ℝ) (positive : 0 < depth)
    (unit : ‖pack turn base depth value‖ = 1)
    (matrixMem : (pairSplit rank 5 base).2 ∈ ball 0 radius) (valueMem : |value| < slab) :
    pack turn base depth value ∈ Round.inSpace (surface : Set _) ↔ value = height (pairSplit rank 5 base).2 := by
  let matrix := (pairSplit rank 5 base).2
  let axis := turn.symm ((lastSplit rank).symm ((pairSplit rank 5 base).1, depth))
  let tail := Round.appendReal matrix value
  have asJoin : pack turn base depth value = Round.join axis tail := by
    rw [pack, pair_symm_join, last_symm_append]
  have axisNe : axis ≠ 0 := by
    intro zeroAxis
    have normAxis : ‖axis‖ ^ 2 = ‖(pairSplit rank 5 base).1‖ ^ 2 + depth ^ 2 := by
      dsimp only [axis]
      rw [turn.symm.norm_map, last_symm_norm]
    rw [zeroAxis, norm_zero] at normAxis
    nlinarith [sq_nonneg ‖(pairSplit rank 5 base).1‖, sq_pos_of_pos positive]
  have normParts : ‖axis‖ ^ 2 + ‖tail‖ ^ 2 = 1 := by
    rw [← pair_symm_norm, pair_symm_join, ← asJoin, unit]
    norm_num
  have root : Real.sqrt (1 - ‖tail‖ ^ 2) = ‖axis‖ := by
    rw [show 1 - ‖tail‖ ^ 2 = ‖axis‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have normalized : ‖‖axis‖⁻¹ • axis‖ = 1 := by simp [norm_smul, axisNe]
  have asCap : BindingGateMatrixDisk.cap (‖axis‖⁻¹ • axis) matrix value = pack turn base depth value := by
    rw [asJoin]
    change Round.join (Real.sqrt (1 - ‖tail‖ ^ 2) • (‖axis‖⁻¹ • axis)) tail = _
    rw [root, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr axisNe), one_smul]
  rw [← asCap]
  exact graph.orbit matrix matrixMem value valueMem _ normalized

end Cartan.BindingSheetFrame
