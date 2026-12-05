import Cartan.Spec.axial_reflected_force_face_limit
import Cartan.Lib.AxialPatchCurvatureExtension
import Cartan.Lib.AxialReflectionSecants

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.PatchFieldExtension Cartan.FrameTangentProjection
open Cartan.AxialReflectionSecants Cartan.AxialPatchCurvatureExtension

theorem axial_reflected_force_face_limit : Cartan.Spec.axial_reflected_force_face_limit := by
  intro surface normal reflected scale _ point onSurface heightZero patch valid
  obtain ⟨ambient, smooth, agree⟩ := exists_smooth_extension valid (reflected.2.1.1 point patch valid)
  let near := 𝓝[positivePart surface] point
  let axisMap := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)
  let vector : Space 7 := axis (Fin.last 6)
  let derivative := fderiv ℝ ambient
  let traceField := fun pos => traceValue pos (ambient pos) (derivative pos)
  let bendField := fun pos => directional pos (ambient pos) (derivative pos) vector
  let component := fun pos => axial (ambient pos)
  have ambientAt : ambient point = normal point := (eventually_nhdsWithin_iff.mp agree).self_of_nhds onSurface
  have zeroNormal := normal_axial_zero reflected onSurface heightZero
  have atPoint := curvature_eq reflected.2.1 valid (smooth.differentiableAt (by simp)) agree
  have traceBase : traceField point = mean patch.chart patch.base (normal point) := by
    simpa only [traceField, ambientAt, derivative] using atPoint.1.symm
  have bendBase : bendField point = bending patch (normal point) := by
    simpa only [bendField, ambientAt, derivative, vector] using atPoint.2.symm
  have innerAxis (pos : Space 7) : ⟪vector, pos⟫_ℝ = axial pos := by
    simp [vector, axis, axial, EuclideanSpace.inner_single_left]
  have projectFace : project point (normal point) vector = vector := by
    simp only [project, innerAxis, heightZero, zeroNormal, zero_smul, sub_zero]
  have diffBase : (axisMap.comp (derivative point)) vector = -bending patch (normal point) := by
    rw [atPoint.2]
    change axial (derivative point vector) = - -⟪derivative point (project point (normal point) vector), project point (normal point) vector⟫_ℝ
    rw [projectFace, neg_neg, real_inner_comm vector _, innerAxis]
  have strict := axisMap.hasStrictFDerivAt.comp point (smooth.hasStrictFDerivAt (by simp))
  have componentAgree : (axial ∘ ambient) =ᶠ[𝓝[inSpace surface] point] (axial ∘ normal) :=
    agree.mono fun _ heq => congrArg axial heq
  have quotient := quotient_limit reflected heightZero strict componentAgree
  change Tendsto _ near (𝓝 ((axisMap.comp (derivative point)) vector)) at quotient
  rw [diffBase] at quotient
  have ambientCont := smooth.continuousAt
  have derivativeCont : ContinuousAt derivative point := smooth.continuousAt_fderiv (by simp)
  have directionCont (dir : Space 7) : ContinuousAt (fun pos => directional pos (ambient pos) (derivative pos) dir) point := by
    let tangent := fun pos => project pos (ambient pos) dir
    have tangentCont : ContinuousAt tangent point := by
      dsimp only [tangent, project]
      fun_prop
    change ContinuousAt (fun pos => -⟪derivative pos (tangent pos), tangent pos⟫_ℝ) point
    fun_prop
  have traceCont : ContinuousAt traceField point := by
    exact tendsto_finsetSum Finset.univ fun idx _ => directionCont (axis idx)
  have traceLimit : Tendsto traceField near (𝓝 (traceField point)) := traceCont.continuousWithinAt
  have bendLimit : Tendsto bendField near (𝓝 (bendField point)) := (directionCont vector).continuousWithinAt
  rw [traceBase] at traceLimit
  rw [bendBase] at bendLimit
  have compCont : ContinuousAt component point := axisMap.continuous.continuousAt.comp ambientCont
  have compLimit : Tendsto component near (𝓝 (component point)) := compCont.continuousWithinAt
  rw [show component point = 0 from (congrArg axial ambientAt).trans zeroNormal] at compLimit
  have denLimit : Tendsto (fun pos => 1 - (1 - scale) * component pos ^ 2) near (𝓝 1) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := 1 - scale)).mul (compLimit.pow 2))
  have factorLimit := (tendsto_const_nhds (x := 1 - scale)).div denLimit one_ne_zero
  rw [div_one] at factorLimit
  have subsetSurface : positivePart surface ⊆ inSpace surface := fun _ hpos => hpos.1
  have targetEq : force scale surface normal =ᶠ[near] fun pos => traceField pos -
      (1 - scale) / (1 - (1 - scale) * component pos ^ 2) * bendField pos - 3 * (axial (normal pos) / axial pos) := by
    have localAgree := eventually_eventually_nhdsWithin.mpr agree
    have localDiff := (smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
    filter_upwards [localAgree.filter_mono (nhdsWithin_mono point subsetSurface),
      agree.filter_mono (nhdsWithin_mono point subsetSurface), localDiff.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := positivePart surface) (a := point)] with pos heq hs hd hm
    have existsPatch := reflected.1 pos hm.1
    have chosen : (patchAt 5 (inSpace surface) pos).At (inSpace surface) pos := by
      rw [patchAt, dite_eq_left existsPatch]
      exact existsPatch.choose_spec
    have geometry := curvature_eq reflected.2.1 chosen hd.differentiableAt_one heq
    dsimp only [force, forceAt, traceField, bendField, component, derivative, vector]
    rw [geometry.1, geometry.2, chosen.1, hs]
    ring
  apply (tendsto_congr' targetEq).2
  convert (traceLimit.sub (factorLimit.mul bendLimit)).sub ((tendsto_const_nhds (x := (3 : ℝ))).mul quotient) using 2 <;> ring

end Cartan.Proof
