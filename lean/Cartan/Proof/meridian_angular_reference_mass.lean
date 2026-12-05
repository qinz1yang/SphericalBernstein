import Cartan.Spec.meridian_angular_reference_mass
import Cartan.Lib.PatchHausdorffLinearization

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open MeridianAngularCube

private def anglePair (dim : ℕ) : Vec (dim + 3) ≃L[ℝ] Vec dim × Vec 3 :=
  (split dim 3).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

private def insertBlocks (dim : ℕ) : Vec dim × traceFree →L[ℝ] Vec (dim + 6) :=
  let tail := (WithLp.prodContinuousLinearEquiv 2 ℝ traceFree ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ traceFree ℝ)
  let blocks := (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec dim) _).symm.toContinuousLinearMap
  (coordinates dim).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (blocks.comp ((ContinuousLinearMap.id ℝ (Vec dim)).prodMap tail))

private theorem insertBlocks_injective (dim : ℕ) : Function.Injective (insertBlocks dim) := by
  intro first second equal
  have same := (coordinates dim).symm.injective equal
  have sameAxis := congrArg (fun blocks : Blocks dim => blocks.fst) same
  have sameFlag := congrArg (fun blocks : Blocks dim => blocks.snd.fst) same
  exact Prod.ext sameAxis sameFlag

private theorem referenceSample_blocks {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart) :
    sample axis flag !₂[1, 0, 1, 0] = insertBlocks (dim + 1) ∘
      (Prod.map axis.axis (flagPoint ∘ flag.rotation) ∘ anglePair dim) := by
  funext angles
  change act _ 1 (Folded.meridianPoint _ _) = (coordinates _).symm
    (WithLp.toLp 2 (axis.axis (split dim 3 angles).fst,
      WithLp.toLp 2 (flagPoint (flag.rotation (split dim 3 angles).snd), (0 : ℝ))))
  simp [act, Folded.meridianPoint, flagPoint, FoldedGraphDiagonal.plane]

private theorem referenceFlag_smooth (flag : FlagChart) : ContDiff ℝ 1 (flagPoint ∘ flag.rotation) := by
  let transpose := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have smoothTranspose : ContDiff ℝ 1 (fun coord => (flag.rotation coord).val.transpose) :=
    transpose.contDiff.comp flag.smooth
  have smoothMatrix : ContDiff ℝ 1 (fun coord => (flagPoint (flag.rotation coord)).val) :=
    (flag.smooth.mul (contDiff_const (c := (FoldedGraphDiagonal.plane 1 0).val))).mul smoothTranspose
  obtain ⟨retract, inverse⟩ := traceFree.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have recover (point : traceFree) : retract point.val = point := DFunLike.congr_fun inverse point
  rw [show flagPoint ∘ flag.rotation = retract.toContinuousLinearMap ∘
      (fun coord => (flagPoint (flag.rotation coord)).val) from funext fun coord => (recover _).symm]
  exact retract.toContinuousLinearMap.contDiff.comp smoothMatrix

private theorem referenceSample_rank {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart)
    (angles : Vec (dim + 3)) (member : angles ∈ openCube (dim + 3)) :
    Function.Injective (fderiv ℝ (sample axis flag !₂[1, 0, 1, 0]) angles) := by
  let parts := anglePair dim angles
  have front : parts.1 ∈ openCube dim := fun index => member (Fin.castAdd 3 index)
  have back : parts.2 ∈ openCube 3 := fun index => member (Fin.natAdd dim index)
  have productDeriv := HasFDerivAt.prodMap parts
    (axis.smooth.differentiable (by decide) parts.1).hasFDerivAt
    ((referenceFlag_smooth flag).differentiable (by decide) parts.2).hasFDerivAt
  have derivative := (insertBlocks (dim + 1)).hasFDerivAt.comp angles
    (productDeriv.comp angles (anglePair dim).hasFDerivAt)
  rw [referenceSample_blocks, derivative.fderiv]
  intro first second equal
  have pairEqual := insertBlocks_injective (dim + 1) equal
  apply (anglePair dim).injective
  exact Prod.ext (axis.rank _ front (congrArg Prod.fst pairEqual))
    (flag.rank _ back (congrArg Prod.snd pairEqual))

private theorem cubeIntegral_pos {dim : ℕ} (weight : Vec dim → ℝ) (regular : Continuous weight)
    (nonneg : ∀ angles, 0 ≤ weight angles) (positive : ∀ angles ∈ openCube dim, 0 < weight angles) :
    0 < ∫ angles in openCube dim, weight angles := by
  have compactCube : IsCompact (closedCube dim) :=
    (PiLp.homeomorph 2 (fun _ : Fin dim => ℝ)).isCompact_preimage.mpr
      (isCompact_pi_infinite (fun _ => isCompact_Icc (α := ℝ) (a := 0) (b := 1)))
  have integrable : IntegrableOn weight (openCube dim) :=
    (regular.continuousOn.integrableOn_compact compactCube).mono_set
      (fun _ member index => ⟨(member index).1.le, (member index).2.le⟩)
  have openSet : IsOpen (openCube dim) := by
    simp only [openCube, ofPred_forall]
    exact isOpen_iInter_of_finite fun index =>
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) index).continuous
  have nonempty : (openCube dim).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), fun _ => by constructor <;> norm_num⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall nonneg) integrable).2
  exact lt_of_lt_of_le (openSet.measure_pos volume nonempty)
    (measure_mono fun angles member => ⟨(positive angles member).ne', member⟩)

theorem meridian_angular_reference_mass : Cartan.Spec.meridian_angular_reference_mass := by
  intro dim axis flag
  have regular : ContDiff ℝ 1 (sample axis flag !₂[1, 0, 1, 0]) := by
    rw [referenceSample_blocks]
    exact (insertBlocks (dim + 1)).contDiff.comp
      ((axis.smooth.prodMap (referenceFlag_smooth flag)).comp (anglePair dim).contDiff)
  have continuousWeight : Continuous (referenceWeight axis flag) :=
    PatchHausdorffArea.continuous_normDet.comp (regular.continuous_fderiv (by decide))
  refine ⟨continuousWeight, mul_pos (by exact_mod_cast PatchHausdorffArea.normalization_pos (dim + 5)) ?_⟩
  apply cubeIntegral_pos _ continuousWeight (fun _ => LinearMap.normDet_nonneg _)
  intro angles member
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm
    (((fderiv ℝ (sample axis flag !₂[1, 0, 1, 0]) angles).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp
      (referenceSample_rank axis flag angles member)))

end Cartan.Proof
