import Cartan.Lib.AxialPatchCurvatureExtension
import Cartan.Lib.CompactRegularPatchArea

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.AxialBudgetCurvatureData

open Round Axial FrameTangentProjection AxialPatchCurvatureExtension

variable {surface : Set (Sphere 6)} {normal : Space 7 → Space 7}

def chosenMean (surface : Set (Sphere 6)) (normal : Space 7 → Space 7) (point : Space 7) : ℝ :=
  let patch := patchAt 5 (inSpace surface) point
  mean patch.chart patch.base (normal point)

def chosenBending (surface : Set (Sphere 6)) (normal : Space 7 → Space 7) (point : Space 7) : ℝ :=
  bending (patchAt 5 (inSpace surface) point) (normal point)

theorem continuous_data (regular : Regular 5 (inSpace surface)) (unit : UnitNormal 5 (inSpace surface) normal) :
    ContinuousOn normal (inSpace surface) ∧ ContinuousOn (chosenMean surface normal) (inSpace surface) ∧
      ContinuousOn (chosenBending surface normal) (inSpace surface) := by
  suffices localData : ∀ point ∈ inSpace surface, ContinuousWithinAt normal (inSpace surface) point ∧
      ContinuousWithinAt (chosenMean surface normal) (inSpace surface) point ∧
      ContinuousWithinAt (chosenBending surface normal) (inSpace surface) point from
    ⟨fun _ hp => (localData _ hp).1, fun _ hp => (localData _ hp).2.1, fun _ hp => (localData _ hp).2.2⟩
  intro point member
  obtain ⟨patch, valid⟩ := regular point member
  obtain ⟨ambient, smooth, agree⟩ := PatchFieldExtension.exists_smooth_extension valid (unit.1 point patch valid)
  have ambientCont := smooth.continuousAt
  have derivativeCont := smooth.continuousAt_fderiv (by simp)
  have directionCont (dir : Space 7) : ContinuousAt
      (fun pos => directional pos (ambient pos) (fderiv ℝ ambient pos) dir) point := by
    let tangent := fun pos => project pos (ambient pos) dir
    have tangentCont : ContinuousAt tangent point := by dsimp only [tangent, project]; fun_prop
    change ContinuousAt (fun pos => -⟪fderiv ℝ ambient pos (tangent pos), tangent pos⟫_ℝ) point
    fun_prop
  have traceCont : ContinuousAt (fun pos => traceValue pos (ambient pos) (fderiv ℝ ambient pos)) point :=
    tendsto_finsetSum Finset.univ fun idx _ => directionCont (axis idx)
  have agreement : ∀ᶠ pos in 𝓝[inSpace surface] point,
      chosenMean surface normal pos = traceValue pos (ambient pos) (fderiv ℝ ambient pos) ∧
      chosenBending surface normal pos = directional pos (ambient pos) (fderiv ℝ ambient pos) (axis (Fin.last 6)) := by
    have localDiff := (smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
    filter_upwards [eventually_eventually_nhdsWithin.mpr agree, agree, localDiff.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := inSpace surface) (a := point)] with pos locally same diff onSurface
    rw [same]
    exact curvature_eq unit (CompactRegularPatchArea.chosen_at regular onSurface) diff.differentiableAt_one locally
  exact ⟨ambientCont.continuousWithinAt.congr_of_eventuallyEq_of_mem agree.symm member,
    traceCont.continuousWithinAt.congr_of_eventuallyEq_of_mem (agreement.mono fun _ hp => hp.1) member,
    (directionCont _).continuousWithinAt.congr_of_eventuallyEq_of_mem (agreement.mono fun _ hp => hp.2) member⟩

end Cartan.AxialBudgetCurvatureData
