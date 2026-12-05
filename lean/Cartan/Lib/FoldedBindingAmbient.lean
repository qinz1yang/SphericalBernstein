import Cartan.Lib.FoldedBindingMatrix
import Cartan.Lib.FoldedBindingFrame
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.CartanOrbitBlocks

noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.FoldedBindingAmbient

open FoldedBindingMatrix FoldedBindingFrame

def sourceCoords (dim : ℕ) : Vec (dim+5) ≃L[ℝ] Vec dim × Vec 5 :=
  (split dim 5).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

def targetCoords (dim : ℕ) : Vec (dim+6) ≃L[ℝ] Vec dim × Vec 5 × ℝ :=
  (coordinates dim).toContinuousLinearEquiv.trans <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans <|
    (ContinuousLinearEquiv.refl ℝ _).prodCongr <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans <|
      frame.symm.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)

def blockMap {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (pos : Vec dim × Vec 5) : Vec dim × Vec 5 × ℝ :=
  let terms := coeff (invariants pos.2)
  (terms 2 • pos.1, terms 0 • pos.2 + terms 1 • FoldedBindingMatrix.quadratic pos.2, terms 3)

def ambient (dim : ℕ) (coeff : ℝ × ℝ → Vec 4) := (targetCoords dim).symm ∘ blockMap coeff ∘ sourceCoords dim

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
private theorem block_jet {dim : ℕ} {coeff : ℝ × ℝ → Vec 4} {stretch : ℝ}
    (smooth : ContDiffAt ℝ ∞ coeff (0,0)) (origin : coeff (0,0) = !₂[stretch,0,1,0])
    (nonzero : stretch ≠ 0) (front : Vec dim) : ContDiffAt ℝ ∞ (blockMap coeff) (front,0) ∧
      Function.Injective (fderiv ℝ (blockMap coeff) (front,0)) := by
  let frontL := ContinuousLinearMap.fst ℝ (Vec dim) (Vec 5)
  let matL := ContinuousLinearMap.snd ℝ (Vec dim) (Vec 5)
  let terms := fun pos : Vec dim × Vec 5 => coeff (invariants pos.2)
  have hh := invariants_smooth.comp (contDiff_snd (E := Vec dim))
  have sm : ContDiffAt ℝ ∞ terms (front,0) := by
    rw [← invariants_zero] at smooth
    exact smooth.comp (f := fun pos : Vec dim × Vec 5 => invariants pos.2) (front,0) hh.contDiffAt
  have idx := (contDiffAt_piLp 2).mp sm
  have hq := quadratic_smooth.comp (contDiff_snd (E := Vec dim))
  have zerojet : HasFDerivAt terms (0 : (Vec dim × Vec 5) →L[ℝ] Vec 4) (front,0) := by
    have ij : HasFDerivAt (fun pos : Vec dim × Vec 5 => invariants pos.2) (0 : (Vec dim × Vec 5) →L[ℝ] ℝ × ℝ) (front,0) := by
      simpa [matL, Function.comp_def] using invariants_derivative.comp (f := matL) (front,0) matL.hasFDerivAt
    rw [← invariants_zero] at smooth
    simpa [terms, Function.comp_def] using (smooth.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun pos : Vec dim × Vec 5 => invariants pos.2) (front,0) ij
  have zeroCoord (slot : Fin 4) : HasFDerivAt (fun pos => terms pos slot) (0 : (Vec dim × Vec 5) →L[ℝ] ℝ) (front,0) := by
    simpa [Function.comp_def] using ((EuclideanSpace.proj slot : Vec 4 →L[ℝ] ℝ).hasFDerivAt.comp (front,0) zerojet)
  have atPoint : terms (front,0) = !₂[stretch,0,1,0] := by simp [terms, invariants_zero, origin]
  have axis := (zeroCoord 2).smul (frontL.hasFDerivAt (x := (front,0)))
  have linear := (zeroCoord 0).smul (matL.hasFDerivAt (x := (front,0)))
  have quad := (zeroCoord 1).smul ((hq.differentiable (by simp) (front,0)).hasFDerivAt)
  have allDeriv := axis.prodMk ((linear.add quad).prodMk (zeroCoord 3))
  change HasFDerivAt (blockMap coeff) _ (front,0) at allDeriv
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (fun pos => (terms pos 2 • pos.1, terms pos 0 • pos.2 + terms pos 1 • FoldedBindingMatrix.quadratic pos.2, terms pos 3)) (front,0)
    exact ((idx 2).smul contDiffAt_fst).prodMk ((((idx 0).smul contDiffAt_snd).add ((idx 1).smul hq.contDiffAt)).prodMk (idx 3))
  · rw [allDeriv.fderiv]
    intro left right eqn
    apply Prod.ext
    · have eqFirst := congrArg Prod.fst eqn
      simpa [atPoint, frontL] using eqFirst
    · have eqMatrix := congrArg (fun pos : Vec dim × Vec 5 × ℝ => pos.2.1) eqn
      simpa [atPoint, matL, nonzero] using eqMatrix

theorem ambient_jet {dim : ℕ} {coeff : ℝ × ℝ → Vec 4} {stretch : ℝ}
    (smooth : ContDiffAt ℝ ∞ coeff (0,0)) (origin : coeff (0,0) = !₂[stretch,0,1,0])
    (nonzero : stretch ≠ 0) {point : Vec (dim+5)} (binding : (sourceCoords dim point).2 = 0) :
    ContDiffAt ℝ ∞ (ambient dim coeff) point ∧ Function.Injective (fderiv ℝ (ambient dim coeff) point) := by
  obtain ⟨hs, hr⟩ := block_jet smooth origin nonzero (sourceCoords dim point).1
  rw [← binding, Prod.mk.eta] at hs hr
  have left := (sourceCoords dim).hasFDerivAt (x := point)
  have middle := (hs.differentiableAt (by simp)).hasFDerivAt.comp point left
  have total := (targetCoords dim).symm.hasFDerivAt.comp point middle
  refine ⟨(targetCoords dim).symm.contDiff.contDiffAt.comp _ (hs.comp _ (sourceCoords dim).contDiff.contDiffAt), ?_⟩
  change Function.Injective (fderiv ℝ ((targetCoords dim).symm ∘ blockMap coeff ∘ sourceCoords dim) point)
  rw [total.fderiv]; exact (targetCoords dim).symm.injective.comp (hr.comp (sourceCoords dim).injective)

private theorem samples_matrix (rotation : Rotation) (beta label : ℝ) (coeff : Vec 4) :
    let input := plane rotation ((sourceSection beta label) 0,(sourceSection beta label) 1)
    let output := meridian beta label coeff
    plane rotation (output 0,output 1) = coeff 0 • input + coeff 1 • FoldedBindingMatrix.quadratic input := by
  dsimp only
  rw [quadratic_plane, ← map_smul, ← map_smul, ← map_add]
  apply congrArg (plane rotation)
  have fstTrig : Real.cos label * Real.sin (3*label) - Real.sin label * Real.cos (3*label) =
      2 * Real.cos label * Real.sin label := by
    have hh := Real.sin_sub (3*label) label
    rw [show 3*label-label = 2*label by ring, Real.sin_two_mul] at hh
    linarith only [hh]
  have sndTrig : Real.sin label * Real.sin (3*label) + Real.cos label * Real.cos (3*label) =
      Real.cos label^2 - Real.sin label^2 := by
    have hh := Real.cos_sub (3*label) label
    rw [show 3*label-label = 2*label by ring, Real.cos_two_mul] at hh
    linarith [Real.sin_sq_add_cos_sq label]
  apply Prod.ext <;> simp [meridian, rotateSection, sourceSection]
  · linear_combination Real.sin beta^2 * coeff 1 * fstTrig
  · linear_combination Real.sin beta^2 * coeff 1 * sndTrig

set_option maxRecDepth 4096 in
theorem ambient_on_presentation {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (point : Sphere (dim+4))
    (beta label : ℝ) (axis : Vec dim) (rotation : Rotation)
    (front : ((split dim 5) point.val).fst = Real.cos beta • axis)
    (matrix : FoldedOrbitLift.matrixPart point = conjugate rotation (frame !₂[(sourceSection beta label) 0,
      (sourceSection beta label) 1,0,0,0])) :
    ambient dim coeff point.val = act rotation 1 (Folded.meridianPoint axis (meridian beta label (coeff (parameters beta label)))) := by
  let input := plane rotation ((sourceSection beta label) 0,(sourceSection beta label) 1)
  have matEq : (sourceCoords dim point.val).2 = input := by
    exact (frame.symm_apply_apply _).symm.trans (congrArg frame.symm matrix)
  have invEq : invariants input = parameters beta label := invariants_plane rotation (Real.sin beta) label
  apply (targetCoords dim).injective
  rw [ambient, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  let terms := coeff (parameters beta label)
  let sample := meridian beta label terms
  change blockMap coeff (sourceCoords dim point.val) =
    ((coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).fst,
      frame.symm (coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).snd.fst,
      (coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).snd.snd)
  rw [Polar.coordinates_act]
  simp only [Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply,
    show (↑(1 : Matrix.orthogonalGroup (Fin dim) ℝ) : Matrix (Fin dim) (Fin dim) ℝ) = 1 from rfl, Matrix.one_mulVec]
  unfold blockMap; rw [matEq, invEq]
  change (terms 2 • ((split dim 5) point.val).fst, terms 0 • input + terms 1 • FoldedBindingMatrix.quadratic input, terms 3) =
    (sample 2 • axis, plane rotation (sample 0,sample 1), sample 3)
  rw [front, smul_smul, samples_matrix rotation beta label terms]
  apply Prod.ext
  · simp [sample, meridian, rotateSection, mul_comm]
  · rfl

end Cartan.FoldedBindingAmbient
