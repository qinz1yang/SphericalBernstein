import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.RoundCurveTwoJet
import Cartan.Lib.RoundMeanOrthonormalTrace

noncomputable section

open Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Round

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb} {patch : Patch dim amb}

def SurfaceCurveJet (surface : Set (Space amb)) (point speed accel : Space amb) : Prop :=
  ∃ curve : ℝ → Space amb, CurveJet curve point speed accel ∧ ∀ᶠ step in 𝓝 0, curve step ∈ surface

theorem SurfaceCurveJet.reparam {speed accel : Space amb} (h : SurfaceCurveJet surface point speed accel) (factor : ℝ) :
    SurfaceCurveJet surface point (factor • speed) ((factor * factor) • accel) := by
  obtain ⟨curve, jet, hm⟩ := h
  refine ⟨_, jet.reparam factor, ?_⟩
  have ht : Tendsto (fun x : ℝ => factor * x) (𝓝 0) (𝓝 0) := by simpa using (continuousAt_id.const_mul factor (x := (0 : ℝ))).tendsto
  exact ht.eventually hm

theorem Patch.At.curve_coordinates (hp : patch.At surface point) {speed accel : Space amb}
    (h : SurfaceCurveJet surface point speed accel) : ∃ vel acc : Space dim,
      fderiv ℝ patch.chart patch.base vel = speed ∧
      fderiv ℝ (fderiv ℝ patch.chart) patch.base vel vel + fderiv ℝ patch.chart patch.base acc = accel := by
  obtain ⟨curve, jet, hm⟩ := h
  obtain ⟨inv, hb, hs, he⟩ := hp.coordinateRetraction
  have hin := jet.comp hs
  rw [hb] at hin
  have hout := hin.comp hp.smoothAt
  have ht : Tendsto curve (𝓝 0) (𝓝[surface] point) := tendsto_nhdsWithin_iff.mpr ⟨jet.at_zero ▸ jet.velocity.continuousAt.tendsto, hm⟩
  have heq : patch.chart ∘ inv ∘ curve =ᶠ[𝓝 0] curve := ht.eventually he
  have hsame := hout.congr heq.symm
  exact ⟨_, _, hsame.velocity.unique jet.velocity, hsame.acceleration.unique jet.acceleration⟩

theorem Patch.At.trace_curve_frame {ι : Type*} [Fintype ι] (hp : patch.At surface point)
    {speed accel : ι → Space amb} (jets : ∀ index, SurfaceCurveJet surface point (speed index) (accel index))
    (hc : Fintype.card ι = dim) (ho : Orthonormal ℝ speed) (normal : Space amb)
    (hn : ∀ index, ⟪speed index, normal⟫_ℝ = 0) :
    (∀ dir, ⟪fderiv ℝ patch.chart patch.base dir, normal⟫_ℝ = 0) ∧
      mean patch.chart patch.base normal = ∑ index, ⟪accel index, normal⟫_ℝ := by
  choose frame bend hspeed hacc using fun index => hp.curve_coordinates (jets index)
  let tangent := fderiv ℝ patch.chart patch.base
  have hor : Orthonormal ℝ (fun index => tangent (frame index)) := by simpa only [tangent, hspeed] using ho
  have hsp : Submodule.span ℝ (range frame) = ⊤ :=
    (hor.linearIndependent.of_comp tangent.toLinearMap).span_eq_top_of_card_eq_finrank' (hc.trans finrank_euclideanSpace_fin.symm)
  have horth (dir : Space dim) : ⟪tangent dir, normal⟫_ℝ = 0 := by
    let form := (innerSL ℝ normal).comp tangent
    have hker : Submodule.span ℝ (range frame) ≤ LinearMap.ker form.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨index, rfl⟩
      change ⟪normal, fderiv ℝ patch.chart patch.base (frame index)⟫_ℝ = 0
      rw [hspeed, real_inner_comm (speed index) normal, hn]
    rw [hsp] at hker
    rw [real_inner_comm normal (tangent dir)]
    exact hker (show dir ∈ (⊤ : Submodule ℝ (Space dim)) from trivial)
  refine ⟨horth, (mean_eq_sum_hessian_frame hp.smoothAt normal frame hc hor).trans ?_⟩
  apply Finset.sum_congr rfl
  intro index _
  rw [← hacc, inner_add_left, horth, add_zero]

theorem Patch.At.curve_speed_orthogonal (hp : patch.At surface point) {speed accel normal : Space amb}
    (h : SurfaceCurveJet surface point speed accel) (hn : NormalAt patch normal) : ⟪speed, normal⟫_ℝ = 0 := by
  obtain ⟨vel, _, hvel, _⟩ := hp.curve_coordinates h
  rw [← hvel]
  rw [← derivative_frame_expansion (fderiv ℝ patch.chart patch.base) vel, sum_inner]
  simp only [real_inner_smul_left, show ∀ index, ⟪fderiv ℝ patch.chart patch.base (axis index), normal⟫_ℝ = 0 from hn.2.2, mul_zero, Finset.sum_const_zero]

theorem mean_smul_normal (chart : Space dim → Space amb) (base : Space dim) (scalar : ℝ) (normal : Space amb) :
    mean chart base (scalar • normal) = scalar * mean chart base normal := by
  have h : secondForm chart base (scalar • normal) = scalar • secondForm chart base normal := by
    ext row col
    simp [secondForm, real_inner_smul_right]
  simp [mean, shape, h, Matrix.mul_smul, Matrix.trace_smul]

end Cartan.Round
