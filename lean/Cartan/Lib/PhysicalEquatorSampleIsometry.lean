import Cartan.Lib.EquatorLatitudeCompactCharts
import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.PhysicalGraphSampling
import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Metric MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Cartan.PhysicalEquatorSampleIsometry

open PhysicalSignedTube

def horizontal (dim : ℕ) : Vec (dim + 5) →ₗᵢ[ℝ] Vec (dim + 6) where
  toFun point := (coordinates dim).symm (WithLp.toLp 2 (((split dim 5) point).fst,
    WithLp.toLp 2 (frame ((split dim 5) point).snd, 0)))
  map_add' first second := by
    rw [← (coordinates dim).symm.map_add, (split dim 5).map_add]
    change (coordinates dim).symm (WithLp.toLp 2 (_, WithLp.toLp 2 (frame (_ + _), _))) = _
    rw [map_add]
    exact congrArg (fun last : ℝ => (coordinates dim).symm (WithLp.toLp 2 (_, WithLp.toLp 2 (_, last))))
      (zero_add (0 : ℝ)).symm
  map_smul' scalar point := by
    rw [← (coordinates dim).symm.map_smul, (split dim 5).map_smul]
    change (coordinates dim).symm (WithLp.toLp 2 (_, WithLp.toLp 2 (frame (scalar • _), _))) = _
    rw [map_smul]
    exact congrArg (fun last : ℝ => (coordinates dim).symm (WithLp.toLp 2 (_, WithLp.toLp 2 (_, last))))
      (smul_zero scalar (M := ℝ)).symm
  norm_map' point := by
    change ‖(coordinates dim).symm (WithLp.toLp 2 (((split dim 5) point).fst,
      WithLp.toLp 2 (frame ((split dim 5) point).snd, (0 : ℝ))))‖ = ‖point‖
    rw [LinearIsometryEquiv.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (split dim 5).norm_map point, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    rw [WithLp.prod_norm_sq_eq_of_L2 ((split dim 5) point)]
    change _ + (‖frame ((split dim 5) point).snd‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = _
    simp

theorem horizontal_blocks (dim : ℕ) (point : Vec (dim + 5)) :
    coordinates dim (horizontal dim point) = WithLp.toLp 2 (((split dim 5) point).fst,
      WithLp.toLp 2 (frame ((split dim 5) point).snd, 0)) := (coordinates dim).apply_symm_apply _

def sphereMap (dim : ℕ) (foot : Sphere (dim + 4)) : Sphere (dim + 5) :=
  ⟨horizontal dim foot.val, mem_sphere_zero_iff_norm.mpr
    (((horizontal dim).norm_map _).trans (mem_sphere_zero_iff_norm.mp foot.property))⟩

theorem sphereMap_isometry (dim : ℕ) : Isometry (sphereMap dim) := fun first second =>
  (horizontal dim).isometry first.val second.val

theorem sphereMap_range (dim : ℕ) : range (sphereMap dim) = Polar.equator dim := by
  ext point
  constructor
  · rintro ⟨foot, rfl⟩
    change (coordinates dim (horizontal dim foot.val)).snd.snd = 0
    rw [horizontal_blocks]; rfl
  · intro member
    let block := coordinates dim point.val
    let front := (split dim 5).symm (WithLp.toLp 2 (block.fst, frame.symm block.snd.fst))
    have equal : horizontal dim front = point.val := by
      apply (coordinates dim).injective
      rw [horizontal_blocks]
      simp only [front, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      exact congrArg (fun value : ℝ => WithLp.toLp 2 (block.fst, WithLp.toLp 2 (block.snd.fst, value)))
        (show (coordinates dim point.val).snd.snd = 0 from member).symm
    have unit : ‖front‖ = 1 := by
      rw [← (horizontal dim).norm_map, equal]
      exact mem_sphere_zero_iff_norm.mp point.property
    exact ⟨⟨front, mem_sphere_zero_iff_norm.mpr unit⟩, Subtype.ext equal⟩

abbrev position (dim : ℕ) (foot : Sphere (dim + 4)) : Vec (dim + 6) := horizontal dim foot.val

theorem position_range (dim : ℕ) : range (position dim) = Round.inSpace (Polar.equator dim) := by
  rw [← sphereMap_range, Round.inSpace, ← range_comp]
  rfl

theorem source_finite (dim : ℕ) : (μH[(dim : ℝ) + 4] : Measure (Sphere (dim + 4))) univ < ⊤ := by
  have equal := (sphereMap_isometry dim).hausdorffMeasure_image (d := (dim : ℝ) + 4) (Or.inl (by positivity)) univ
  rw [image_univ, sphereMap_range] at equal
  rw [← equal]
  exact EquatorLatitudeArea.equator_area_finite dim

theorem area_eq (dim : ℕ) (field : Vec (dim + 6) → ℝ) : EquatorChamber.areaIntegral dim field =
    ∫ foot, field (position dim foot) ∂μH[(dim : ℝ) + 4] := by
  have iso := sphereMap_isometry dim
  have mapped := iso.map_hausdorffMeasure (d := (dim : ℝ) + 4) (Or.inl (by positivity))
  rw [sphereMap_range] at mapped
  rw [EquatorChamber.areaIntegral, ← mapped, iso.isClosedEmbedding.measurableEmbedding.integral_map]
  rfl

abbrev sourceSection4 (beta label : ℝ) := Round.appendReal (sourceSection beta label) 0

theorem horizontal_sample {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (axis : Vec dim) (beta label : ℝ) : horizontal dim (sourceSample rotation axis beta label) =
    act rotation 1 (Folded.meridianPoint axis (sourceSection4 beta label)) := by
  apply (coordinates dim).injective
  rw [horizontal_blocks, Polar.coordinates_act]
  simp only [sourceSample, Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change _ = WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec _)
    rw [Matrix.one_mulVec]; rfl
  · change WithLp.toLp 2 (frame (frame.symm _), (0 : ℝ)) = _
    rw [frame.apply_symm_apply]; rfl

end Cartan.PhysicalEquatorSampleIsometry
