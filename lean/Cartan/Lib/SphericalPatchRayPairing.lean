import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.SphericalPatchRayPairing

open Round

theorem smoothOn_of_smoothAlong {dim amb : ℕ} {surface : Set (Vec amb)}
    {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {field : Vec amb → target} (regular : Regular dim surface) (smooth : SmoothAlong dim surface field) :
    ContDiffOn ℝ ∞ field surface := by
  intro point member
  obtain ⟨patch,here⟩ := regular point member
  obtain ⟨recover,base,rs,agreement⟩ := here.coordinateRetraction
  have inChart := smooth point patch here
  rw [← base] at inChart
  exact (inChart.comp point rs).contDiffWithinAt.congr_of_eventuallyEq
    (agreement.mono fun other eqn => (congrArg field eqn).symm) (by simp [base,here.1])

theorem pairing_ne {dim : ℕ} {surface : Set (Sphere (dim+1))} {point normal velocity : Vec (dim+2)}
    {patch : Patch dim (dim+2)} (here : patch.At (inSpace surface) point) (unit : NormalAt patch normal)
    (radial : ⟪velocity,point⟫_ℝ = 0) {equation : Vec (dim+2) → ℝ}
    (smooth : DifferentiableAt ℝ equation point)
    (vanish : ∀ᶠ vec in 𝓝 point, vec ∈ inSpace surface → equation vec = 0)
    (detected : fderiv ℝ equation point velocity ≠ 0) : ⟪velocity,normal⟫_ℝ ≠ 0 := by
  intro perpendicular
  apply detected
  have sphere := here.locally_mem.mono fun _ member => RoundVar.norm_of_mem_inSpace member
  have chartDiff := here.smoothAt.differentiableAt (by simp)
  have onChart : equation ∘ patch.chart =ᶠ[𝓝 patch.base] fun _ => 0 :=
    here.locally_mem.mp ((here.1 ▸ chartDiff.continuousAt.tendsto).eventually vanish)
  have kills (idx : Fin dim) : fderiv ℝ equation point (first patch.chart patch.base idx) = 0 := by
    have same := onChart.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp patch.base (here.1.symm ▸ smooth) chartDiff, fderiv_fun_const, here.1] at same
    exact DFunLike.congr_fun same (axis idx)
  have part := FrameTangentProjection.tangentPart_eq (patch.chart patch.base) normal velocity
    (PatchCoordinates.frame_independent here)
    (by rw [real_inner_self_eq_norm_sq, sphere.self_of_nhds, one_pow])
    (by rw [real_inner_self_eq_norm_sq, unit.1, one_pow]) unit.2.1
    (fun idx => tangent_orthogonal_to_radius chartDiff sphere (axis idx)) unit.2.2
  simp only [FrameTangentProjection.project, here.1, radial, perpendicular, zero_smul, sub_zero] at part
  rw [← part, tangentPart, map_sum]
  simp [map_smul, kills]

end Cartan.SphericalPatchRayPairing
