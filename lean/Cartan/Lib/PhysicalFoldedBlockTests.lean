import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.EquatorMeridianStabilizer
import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.PhysicalChamberOrbitChords

noncomputable section

open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalFoldedBlockTests

open FoldedBindingAmbient FoldedBindingMatrix

def placed {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (sample : Vec 4) :=
  act rotation 1 (Folded.meridianPoint axis sample)

theorem placed_blocks {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (sample : Vec 4) :
    targetCoords dim (placed rotation axis sample) =
      (sample 2 • axis, action rotation (diagonal (sample 0) (sample 1)), sample 3) := by
  change ((coordinates dim (placed rotation axis sample)).fst, frame.symm (coordinates dim (placed rotation axis sample)).snd.fst,
    (coordinates dim (placed rotation axis sample)).snd.snd) = _
  simp only [placed, Polar.coordinates_act, Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply,
    show (↑(1 : Matrix.orthogonalGroup (Fin dim) ℝ) : Matrix (Fin dim) (Fin dim) ℝ) = 1 from rfl,
    Matrix.one_mulVec, WithLp.toLp_ofLp]
  rfl

theorem source_blocks {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    sourceCoords dim (PhysicalSignedTube.sourceSample rotation axis beta label) =
      (Real.cos beta • axis, action rotation (diagonal (Real.sin beta * Real.cos label) (Real.sin beta * Real.sin label))) := by
  change ((split dim 5 _).fst, (split dim 5 _).snd) = _
  simp only [PhysicalSignedTube.sourceSample, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem source_inner {dim : ℕ} (first second : Vec (dim+5)) : ⟪first,second⟫_ℝ =
    ⟪(sourceCoords dim first).1,(sourceCoords dim second).1⟫_ℝ +
    ⟪(sourceCoords dim first).2,(sourceCoords dim second).2⟫_ℝ := by
  rw [← (split dim 5).inner_map_map first second, WithLp.prod_inner_apply]
  rfl

theorem target_inner {dim : ℕ} (first second : Vec (dim+6)) : ⟪first,second⟫_ℝ =
    ⟪(targetCoords dim first).1,(targetCoords dim second).1⟫_ℝ +
    (⟪(targetCoords dim first).2.1,(targetCoords dim second).2.1⟫_ℝ +
    (targetCoords dim first).2.2 * (targetCoords dim second).2.2) := by
  have sq (position : Vec (dim+6)) : ‖position‖^2 = ‖(targetCoords dim position).1‖^2 +
      (‖(targetCoords dim position).2.1‖^2 + (targetCoords dim position).2.2^2) := by
    rw [← (coordinates dim).norm_map position, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change _ = _ + (‖frame.symm ((coordinates dim position).snd.fst)‖^2 + _)
    rw [frame.symm.norm_map, Real.norm_eq_abs, sq_abs]
    rfl
  have both := sq (first+second)
  rw [map_add] at both
  simp only [Prod.fst_add, Prod.snd_add, norm_add_sq_real] at both
  linarith [sq first, sq second]

theorem diagonal_inner (front back : ℝ) (vec : Vec 5) :
    ⟪diagonal front back, vec⟫_ℝ = front * vec 0 + back * vec 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, diagonal, dotProduct, Fin.sum_univ_five]; ring

theorem placed_inner {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (first second : Vec 4) :
    ⟪placed rotation axis first, placed rotation axis second⟫_ℝ = ⟪first,second⟫_ℝ := by
  rw [target_inner, placed_blocks, placed_blocks, (action rotation).inner_map_map, diagonal_inner,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, unit, FoldedSlice.inner4]
  simp [diagonal]; ring

theorem invariant_action (rotation : Rotation) (vec : Vec 5) : invariants (action rotation vec) = invariants vec := by
  simp [invariants, cubic, quadratic_action, LinearIsometry.inner_map_map]

def sourceMove (dim : ℕ) (rotation : Rotation) : (Vec dim × Vec 5) →L[ℝ] Vec (dim+5) :=
  (sourceCoords dim).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Vec dim)).prodMap (action rotation).toContinuousLinearMap)

theorem sourceMove_blocks {dim : ℕ} (rotation : Rotation) (pair : Vec dim × Vec 5) :
    sourceCoords dim (sourceMove dim rotation pair) = (pair.1, action rotation pair.2) :=
  (sourceCoords dim).apply_symm_apply _

theorem sourceMove_surjective {dim : ℕ} (rotation : Rotation) : Function.Surjective (sourceMove dim rotation) := by
  intro point
  obtain ⟨vec, eq⟩ := (LinearMap.injective_iff_surjective (f := (action rotation).toLinearMap)).mp
    (action rotation).injective (sourceCoords dim point).2
  refine ⟨((sourceCoords dim point).1,vec), (sourceCoords dim).injective ?_⟩
  rw [sourceMove_blocks]
  exact Prod.ext rfl eq

theorem block_smooth {dim : ℕ} {coeff : ℝ × ℝ → Vec 4} {pos : Vec dim × Vec 5}
    (smooth : ContDiffAt ℝ ∞ coeff (invariants pos.2)) : ContDiffAt ℝ ∞ (blockMap coeff) pos := by
  have sm := smooth.comp (f := fun sample : Vec dim × Vec 5 => invariants sample.2) pos
    (invariants_smooth.comp contDiff_snd).contDiffAt
  have hs := (contDiffAt_piLp 2).mp sm
  have hq := quadratic_smooth.comp (contDiff_snd (E := Vec dim))
  exact ((hs 2).smul contDiffAt_fst).prodMk (((hs 0).smul contDiffAt_snd |>.add ((hs 1).smul hq.contDiffAt)).prodMk (hs 3))

theorem ambient_smooth {dim : ℕ} {coeff : ℝ × ℝ → Vec 4} {pos : Vec (dim+5)}
    (smooth : ContDiffAt ℝ ∞ coeff (invariants (sourceCoords dim pos).2)) : ContDiffAt ℝ ∞ (ambient dim coeff) pos :=
  (targetCoords dim).symm.contDiff.contDiffAt.comp _ ((block_smooth smooth).comp _ (sourceCoords dim).contDiff.contDiffAt)

theorem ambient_sample {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) :
    ambient dim coeff (PhysicalSignedTube.sourceSample rotation axis beta label) =
      placed rotation axis (FoldedBindingFrame.meridian beta label (coeff (FoldedBindingFrame.parameters beta label))) := by
  let foot : Sphere (dim+4) := ⟨_, mem_sphere_zero_iff_norm.mpr
    (PhysicalChamberOrbitChords.source_norm rotation unit (beta,label))⟩
  apply ambient_on_presentation coeff foot
  · exact congrArg Prod.fst (source_blocks rotation axis beta label)
  · change frame ((sourceCoords dim (PhysicalSignedTube.sourceSample rotation axis beta label)).2) = _
    rw [source_blocks]
    exact frame.apply_symm_apply _

end Cartan.PhysicalFoldedBlockTests
