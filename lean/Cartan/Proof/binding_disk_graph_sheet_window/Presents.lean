import Cartan.Proof.binding_disk_graph_sheet_window.Chart

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetFrame

set_option maxRecDepth 4096 in
theorem presents {rank : ℕ} (turn : Turn rank) {radius slab : ℝ}
    (radPos : 0 < radius) (radSmall : radius < 1 / 4) (slabPos : 0 < slab) (slabSmall : slab < 1 / 4)
    {surface : FoldedGateImages.Surface (rank + 1)} {height : Vec 5 → ℝ}
    (graph : BindingGateMatrixDisk.GraphOn surface radius slab height)
    (smooth : ContDiffOn ℝ ∞ (chart turn (radius / 8) height) (ball 0 2)) :
    (window turn (radius / 8) slab).Presents surface (chart turn (radius / 8) height) := by
  let scale := radius / 8
  have scalePos : 0 < scale := by dsimp [scale]; positivity
  refine ⟨smooth, ?_, ?_⟩
  · intro base member
    let scaled := scale • base
    let matrix := (pairSplit rank 5 scaled).2
    let value := height matrix
    let depth := Real.sqrt (1 - ‖scaled‖ ^ 2 - value ^ 2)
    have matrixMem : matrix ∈ ball 0 radius :=
      ball_subset_ball (by linarith) (scale_matrix_mem radPos member)
    have valueShort : |value| ≤ slab / 2 := graph.values matrix matrixMem
    have short : ‖scaled‖ < radius / 2 := scale_short radPos member
    have radicand := radicand_pos (base := scaled) (value := value) (by linarith) (by linarith)
    have depthPos : 0 < depth := Real.sqrt_pos.2 radicand
    have unit : ‖pack turn scaled depth value‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [pack_norm, show depth ^ 2 = 1 - ‖scaled‖ ^ 2 - value ^ 2 from Real.sq_sqrt radicand.le]
      ring
    constructor
    · change pack turn scaled depth value ∈ Round.inSpace (surface : Set _)
      exact (pack_mem_iff graph turn scaled depth value depthPos unit matrixMem (by linarith)).mpr rfl
    · change scale⁻¹ • (read turn (pack turn scaled depth value)).1 = base
      rw [read_pack]
      exact inv_smul_smul₀ scalePos.ne' base
  · intro point member
    obtain ⟨inSurface, inRegion⟩ := member
    let coord := read turn point
    have region : ‖coord.1‖ < scale ∧ 0 < coord.2.1 ∧ |coord.2.2| < slab := inRegion
    have unit : ‖point‖ = 1 := by
      obtain ⟨site, _, rfl⟩ := inSurface
      exact mem_sphere_zero_iff_norm.mp site.property
    have restore : pack turn coord.1 coord.2.1 coord.2.2 = point := pack_read turn point
    have packUnit : ‖pack turn coord.1 coord.2.1 coord.2.2‖ = 1 := by rwa [restore]
    have matrixMem : (pairSplit rank 5 coord.1).2 ∈ ball 0 radius := by
      apply mem_ball_zero_iff.mpr
      have short := (matrix_le coord.1).trans_lt region.1
      dsimp only [scale] at short
      linarith
    have heightEq := (pack_mem_iff graph turn coord.1 coord.2.1 coord.2.2 region.2.1 packUnit
      matrixMem region.2.2).mp (by rwa [restore])
    have normCoord := pack_norm turn coord.1 coord.2.1 coord.2.2
    rw [packUnit] at normCoord
    have root : Real.sqrt (1 - ‖coord.1‖ ^ 2 - coord.2.2 ^ 2) = coord.2.1 := by
      rw [show 1 - ‖coord.1‖ ^ 2 - coord.2.2 ^ 2 = coord.2.1 ^ 2 by linarith,
        Real.sqrt_sq region.2.1.le]
    refine ⟨scale⁻¹ • coord.1, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul_of_nonneg (inv_nonneg.mpr scalePos.le), inv_mul_eq_div]
      exact (div_le_one scalePos).mpr region.1.le
    · change pack turn (scale • (scale⁻¹ • coord.1))
        (Real.sqrt (1 - ‖scale • (scale⁻¹ • coord.1)‖ ^ 2 - height
          (pairSplit rank 5 (scale • (scale⁻¹ • coord.1))).2 ^ 2))
        (height (pairSplit rank 5 (scale • (scale⁻¹ • coord.1))).2) = point
      rw [smul_inv_smul₀ scalePos.ne', ← heightEq, root, restore]

end Cartan.BindingSheetFrame
