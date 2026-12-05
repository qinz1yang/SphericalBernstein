import Cartan.Spec.binding_embedded_disk_graph_smooth
import Cartan.Lib.BindingScalarSliceGeometry
import Cartan.Lib.EmbeddedGraphLipschitzReadout
import Cartan.Lib.FoldedSlabCenterLocation
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open BindingGateMatrixDisk BindingScalarSliceGeometry FoldedBindingAmbient

private theorem diskCap_section {dim : ℕ} (axis : Vec dim) (matrix : Vec 5) (value : ℝ) :
    cap axis matrix value = sectionPoint axis (matrix, value) := by
  apply (targetCoords dim).injective
  unfold cap FoldedBindingScalarReadout.capPoint
  rw [FoldedSlabCenterLocation.join_blocks, section_blocks,
    show ‖Round.appendReal matrix value‖ ^ 2 = ‖matrix‖ ^ 2 + value ^ 2 from
      CoreSlabOrbitCoordinates.append_sq matrix value, sub_add_eq_sub_sub]

private theorem diskBox_positive {radius slab value : ℝ} {matrix : Vec 5}
    (radiusSmall : radius < 1 / 4) (slabSmall : slab < 1 / 4)
    (inside : matrix ∈ ball 0 radius) (short : |value| < slab) :
    0 < 1 - ‖matrix‖ ^ 2 - value ^ 2 := by
  have matrixSmall : ‖matrix‖ < 1 / 4 := (mem_ball_zero_iff.mp inside).trans radiusSmall
  have squareMatrix := (sq_lt_sq₀ (norm_nonneg matrix) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr matrixSmall
  have squareValue := (sq_lt_sq₀ (abs_nonneg value) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr (short.trans slabSmall)
  rw [sq_abs] at squareValue
  linarith

private theorem diskSurface_read {dim : ℕ} {surface : FoldedGateImages.Surface dim}
    {radius slab : ℝ} {height : Vec 5 → ℝ} (graph : GraphOn surface radius slab height)
    (radiusSmall : radius < 1 / 4) (slabSmall : slab < 1 / 4) {point : Vec (dim + 6)}
    (member : point ∈ Round.inSpace (surface : Set _))
    (inside : (targetCoords dim point).2.1 ∈ ball 0 radius)
    (short : |(targetCoords dim point).2.2| < slab) :
    (targetCoords dim point).2.2 = height (targetCoords dim point).2.1 := by
  let blocks := targetCoords dim point
  have normEq := ambient_norm_sq point
  rw [RoundVar.norm_of_mem_inSpace member, one_pow] at normEq
  have square : 1 - ‖blocks.2.1‖ ^ 2 - blocks.2.2 ^ 2 = ‖blocks.1‖ ^ 2 := by
    dsimp only [blocks]
    linarith only [normEq]
  have positive : 0 < ‖blocks.1‖ ^ 2 := square ▸ diskBox_positive radiusSmall slabSmall inside short
  have nonzero : blocks.1 ≠ 0 := by
    intro zero
    simp [zero] at positive
  let axis := NormedSpace.normalize blocks.1
  have represents : cap axis blocks.2.1 blocks.2.2 = point := by
    apply (targetCoords dim).injective
    rw [diskCap_section, section_blocks]
    change (√(1 - ‖blocks.2.1‖ ^ 2 - blocks.2.2 ^ 2) • axis, blocks.2) = blocks
    rw [square, Real.sqrt_sq (norm_nonneg _), NormedSpace.norm_smul_normalize]
  apply (graph.orbit _ inside _ short axis (NormedSpace.norm_normalize nonzero)).mp
  rwa [represents]

theorem binding_embedded_disk_graph_smooth : Cartan.Spec.binding_embedded_disk_graph_smooth := by
  intro dim surface radius slab height bound dimPos _ radiusSmall slabPos slabSmall sphere graph lip base inside
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have short (matrix : Vec 5) (mem : matrix ∈ ball 0 radius) : |height matrix| < slab :=
    (graph.values matrix mem).trans_lt (by linarith)
  have baseNear := isOpen_ball.mem_nhds inside
  have samples : ∀ᶠ matrix in 𝓝 base, sectionPoint axis (matrix, height matrix) ∈ Round.inSpace (surface : Set _) := by
    filter_upwards [baseNear] with matrix mem
    rw [← diskCap_section]
    exact (graph.orbit matrix mem _ (short matrix mem) axis unit).mpr rfl
  let focus := sectionPoint axis (base, height base)
  have onSurface : focus ∈ Round.inSpace (surface : Set _) := samples.self_of_nhds
  obtain ⟨embedding, smooth, image⟩ := sphere
  letI : Nonempty (Sphere (dim + 4)) := by
    obtain ⟨target, inImage, _⟩ := onSurface
    rw [← image] at inImage
    obtain ⟨source, _⟩ := inImage
    exact ⟨source⟩
  have closed := RoundVar.closedSurface_of_embedding (dim + 4) (Sphere (dim + 4)) embedding smooth
  rw [image] at closed
  obtain ⟨patch, chart⟩ := closed.2.2 focus onSurface
  let siteRead := (ContinuousLinearMap.snd ℝ (Vec dim) (Vec 5 × ℝ)).comp (targetCoords dim).toContinuousLinearMap
  let matrixRead := (ContinuousLinearMap.fst ℝ (Vec 5) ℝ).comp siteRead
  let valueRead := (ContinuousLinearMap.snd ℝ (Vec 5) ℝ).comp siteRead
  have matrixSection (matrix : Vec 5) (amount : ℝ) : matrixRead (sectionPoint axis (matrix, amount)) = matrix :=
    congrArg (fun coords : Vec dim × Vec 5 × ℝ => coords.2.1) (section_blocks axis (matrix, amount))
  have valueSection (matrix : Vec 5) (amount : ℝ) : valueRead (sectionPoint axis (matrix, amount)) = amount :=
    congrArg (fun coords : Vec dim × Vec 5 × ℝ => coords.2.2) (section_blocks axis (matrix, amount))
  let region := matrixRead ⁻¹' ball 0 radius
  have near : region ∈ 𝓝 focus := matrixRead.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (by simpa only [focus, matrixSection] using inside))
  have nearSlab : ∀ᶠ point in 𝓝 focus, |valueRead point| < slab :=
    valueRead.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by simpa only [focus, valueSection] using short base inside)
  let residual := fun point => valueRead point - height (matrixRead point)
  have residualLip : LipschitzOnWith _ residual region := valueRead.lipschitzWith.lipschitzOnWith.sub
    (lip.comp matrixRead.lipschitzWith.lipschitzOnWith (fun _ mem => mem))
  apply ContDiffAt.contDiffWithinAt
  apply EmbeddedGraphLipschitzReadout.smooth_of_patch
    (regular := section_smooth axis (diskBox_positive radiusSmall slabSmall inside (short base inside)))
    (continuous := lip.continuousOn.continuousAt baseNear) (graph := samples) (chart := chart)
    (near := near) (bound := residualLip)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near,
      nearSlab.filter_mono nhdsWithin_le_nhds] with point member inRegion inSlab
    exact sub_eq_zero.mpr (diskSurface_read graph radiusSmall slabSmall member inRegion inSlab)
  · exact .of_forall fun amount => by simp only [residual, valueSection, matrixSection]

end Cartan.Proof
