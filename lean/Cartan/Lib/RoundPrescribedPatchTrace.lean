import Cartan.Lib.FoldedEndpointDenseTrace
import Cartan.Lib.RoundIsometricPatchTrace
import Cartan.Lib.RoundPatchCurveTrace
import Cartan.Lib.RoundNormalTube

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundPrescribedPatchTrace

open Round

def AtPoint (dim : ℕ) {amb : ℕ} (carrier : Set (Space amb)) (normal : Space amb → Space amb)
    (prescribed : Space amb → ℝ) (point : Space amb) : Prop :=
  ∀ patch : Patch dim amb, patch.At carrier point → mean patch.chart patch.base (normal point) = prescribed point

theorem at_motion {dim amb : ℕ} {carrier : Set (Space amb)} {normal : Space amb → Space amb}
    {prescribed : Space amb → ℝ} {point : Space amb} (tested : AtPoint dim carrier normal prescribed point)
    (motion : Space amb ≃ₗᵢ[ℝ] Space amb) (preserves : motion '' carrier = carrier) (sign : ℝ)
    (normalSign : normal (motion point) = sign • motion (normal point))
    (forceSign : prescribed (motion point) = sign * prescribed point) :
    AtPoint dim carrier normal prescribed (motion point) := by
  intro patch here
  have back := RoundIsometricPatchTrace.at_image motion.symm here
  rw [← preserves, image_image] at back
  simp only [LinearIsometryEquiv.symm_apply_apply, image_id'] at back
  rw [normalSign, mean_smul_normal, forceSign]
  congr 1
  have transfer := RoundIsometricPatchTrace.mean_image motion.symm patch here.smoothAt (motion (normal point))
  rw [LinearIsometryEquiv.symm_apply_apply] at transfer
  exact transfer.symm.trans (tested _ back)

theorem graphTrace_zero {dim amb : ℕ} {patch : Patch dim amb} {normal : Space dim → Space amb}
    (unit : NormalAt patch (normal patch.base)) :
    graphTrace patch.chart normal 0 patch.base = mean patch.chart patch.base (normal patch.base) := by
  have graphEq : graphChart patch.chart normal 0 = patch.chart := by
    funext coord
    simp [graphChart, normalPoint]
  have tangent : tangentPart patch.chart patch.base (normal patch.base) = 0 := by
    simp [tangentPart, tangentCoeffs, unit.2.2, Matrix.mulVec, dotProduct]
  simp [graphTrace, graphNormal, graphEq, normalDirection, tangent, unit.1]

private theorem smooth_first {dim amb : ℕ} {chart : Space dim → Space amb} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ chart base) (index : Fin dim) :
    ContDiffAt ℝ ∞ (fun coord => first chart coord index) base :=
  (smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem mean_continuousAt {dim amb : ℕ} {chart field : Space dim → Space amb} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ chart base) (rank : Function.Injective (fderiv ℝ chart base))
    (normalSmooth : ContDiffAt ℝ ∞ field base) : ContinuousAt (fun coord => mean chart coord (field coord)) base := by
  have metricSmooth (row col : Fin dim) : ContDiffAt ℝ ∞ (fun coord => metric chart coord row col) base :=
    (smooth_first smooth row).inner ℝ (smooth_first smooth col)
  simp only [mean, shape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro col _
  exact (Angular.contDiffAt_coordinateInv metricSmooth (Angular.metric_det_pos rank).ne' row col).mul
    ((smooth_first (smooth_first smooth row) col).inner ℝ normalSmooth)

theorem of_dense {dim amb : ℕ} {carrier sample : Set (Space amb)} {normal : Space amb → Space amb}
    {prescribed : Space amb → ℝ} (normalReg : SmoothAlong dim carrier normal) (forceCont : Continuous prescribed)
    (inside : sample ⊆ carrier) (dense : carrier ⊆ closure sample)
    (test : ∀ point ∈ sample, AtPoint dim carrier normal prescribed point) :
    ∀ point, AtPoint dim carrier normal prescribed point := by
  intro point patch here
  have member : point ∈ carrier := here.1 ▸ here.locally_mem.self_of_nhds
  have often : ∃ᶠ target in 𝓝[carrier] point, target ∈ sample :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp (dense member)).mono fun _ hit => ⟨hit,inside hit⟩)
  obtain ⟨inverse, base, smooth, retract⟩ := here.coordinateRetraction
  have limit : Tendsto inverse (𝓝[carrier] point) (𝓝 patch.base) := base ▸ smooth.continuousAt.continuousWithinAt
  have seen : ∃ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ sample := limit.frequently
    ((often.and_eventually retract).mono fun _ hit => hit.2.symm ▸ hit.1)
  have lhs := mean_continuousAt here.smoothAt here.derivative_injective (normalReg _ _ here)
  have rhs := forceCont.continuousAt.comp (x := patch.base) here.smoothAt.continuousAt
  rw [← here.1]
  by_contra unequal
  have escape := (lhs.ne_iff_eventually_ne rhs).mp unequal
  obtain ⟨_,domain,atBase,param⟩ := here
  obtain ⟨coord, ⟨hit, inDomain⟩, different⟩ := ((seen.and_eventually (param.1.mem_nhds atBase)).and_eventually escape).exists
  exact different (test _ hit ⟨patch.chart,coord⟩ ⟨rfl,domain,inDomain,param⟩)

end Cartan.RoundPrescribedPatchTrace
