import Cartan.Lib.FoldedGateChamberOrientation
import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Lib.RoundIsometricPatchTrace
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.RoundNormalTube

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedMeridianAxisTrace

open Folded Round FoldedEndpointOrbitTangents FoldedGateChamberOrientation

set_option maxHeartbeats 900000

theorem oriented_trace {size : ℕ} {physical : Field (Vec 4)} {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (smooth : ContDiffAt ℝ 2 (uncurry physical) site) (rank : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) (positive : 0 < physical site.1 site.2 2)
    (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index) {carrier : Set (Vec (size+1+6))}
    (contains : ∀ arg : ℝ × ℝ, interior arg.1 arg.2 → ContainsOrbit carrier (uncurry physical arg))
    {vector : Vec (size+1)} (length : ‖vector‖ = 1) {patch : Patch (size+1+4) (size+1+6)}
    (here : patch.At carrier (meridianPoint vector (uncurry physical site))) :
    let oriented := meridianPoint vector (compactNormal physical site.1 site.2)
    NormalAt patch oriented ∧ mean patch.chart patch.base oriented = (physicalGeometry (size+1) physical site.1 site.2).trace := by
  intro oriented
  obtain ⟨orth, effect⟩ := Polar.exists_axial_orthogonal (baseAxis size) vector ((baseAxis_unit size).trans length.symm)
  let motion := EquatorMeridianNormalCalculus.actionEquiv 1 orth
  have moved (sample : Vec 4) : motion (meridianPoint (baseAxis size) sample) = meridianPoint vector sample := by
    change act 1 orth _ = _
    rw [FoldedOrbitSymmetries.act_meridian, effect, FoldedOrbitSymmetries.act_identity]
  have back (sample : Vec 4) : motion.symm (meridianPoint vector sample) = meridianPoint (baseAxis size) sample := by
    rw [← moved, motion.symm_apply_apply]
  have containsBack (arg : ℝ × ℝ) (ok : interior arg.1 arg.2) : ContainsOrbit (motion.symm '' carrier) (uncurry physical arg) := by
    intro axis lengthAxis rotation
    refine ⟨motion (act rotation 1 (meridianPoint axis _)), ?_, motion.symm_apply_apply _⟩
    change act 1 orth (act rotation 1 _) ∈ carrier
    rw [Polar.act_act, one_mul, mul_one, FoldedOrbitSymmetries.act_meridian]
    exact contains arg ok _ ((Polar.norm_axial_orthogonal orth axis).trans lengthAxis) rotation
  have reverse := RoundIsometricPatchTrace.at_image motion.symm here
  rw [back] at reverse
  obtain ⟨normalAt, value⟩ := FoldedPrincipalMeridianMean.trace (physical := physical) inside smooth rank unit positive gaps containsBack reverse
  have normalBack : motion.symm oriented = meridianPoint (baseAxis size) (compactNormal physical site.1 site.2) := back _
  rw [← normalBack] at normalAt value
  refine ⟨⟨(motion.symm.norm_map _).symm.trans normalAt.1, ?_, ?_⟩, ?_⟩
  · exact (motion.symm.inner_map_map ..).symm.trans normalAt.2.1
  · intro idx
    have same := PatchJets.first_linear motion.symm.toLinearIsometry.toContinuousLinearMap (here.smoothAt.differentiableAt (by simp)) idx
    have perp := normalAt.2.2 idx
    change ⟪first (motion.symm.toLinearIsometry.toContinuousLinearMap ∘ patch.chart) patch.base idx, motion.symm oriented⟫_ℝ = 0 at perp
    rw [same] at perp
    exact (motion.symm.inner_map_map ..).symm.trans perp
  · exact (RoundIsometricPatchTrace.mean_image motion.symm patch here.smoothAt oriented).symm.trans value

theorem graphNormal_of_positive {dim : ℕ} {chart frame : Vec dim → Vec (dim + 2)} {height : Vec dim → ℝ}
    {base : Vec dim} {surface : Set (Sphere (dim+1))} {point : Vec (dim+2)}
    (here : (⟨graphChart chart frame height, base⟩ : Patch dim (dim+2)).At (inSpace surface) point)
    {oriented : Vec (dim+2)} (hn : NormalAt (⟨graphChart chart frame height, base⟩ : Patch dim (dim+2)) oriented)
    (radial : ⟪normalDirection (chart base) (frame base) (height base), point⟫_ℝ = 0)
    (positive : 0 < ⟪normalDirection (chart base) (frame base) (height base), oriented⟫_ℝ) :
    graphNormal chart frame height base = oriented := by
  let patch : Patch dim (dim+2) := ⟨graphChart chart frame height, base⟩
  let ray := normalDirection (chart base) (frame base) (height base)
  have sphere := here.locally_mem.mono fun _ member => RoundVar.norm_of_mem_inSpace member
  have ht := FrameTangentProjection.tangentPart_eq (chart := patch.chart) (base := base) (patch.chart base) oriented ray
    (PatchCoordinates.frame_independent here) (by rw [real_inner_self_eq_norm_sq, sphere.self_of_nhds, one_pow])
    (by rw [real_inner_self_eq_norm_sq, hn.1, one_pow]) hn.2.1
    (fun idx => tangent_orthogonal_to_radius (here.smoothAt.differentiableAt (by simp)) sphere (axis idx)) hn.2.2
  have projected : ray - tangentPart patch.chart base ray = ⟪ray, oriented⟫_ℝ • oriented := by
    rw [ht, FrameTangentProjection.project, show patch.chart base = point from here.1, radial, zero_smul, sub_zero, sub_sub_cancel]
  change ‖ray - tangentPart patch.chart base ray‖⁻¹ • (ray - tangentPart patch.chart base ray) = oriented
  rw [projected, norm_smul, hn.1, mul_one, Real.norm_eq_abs, abs_of_pos positive, smul_smul, inv_mul_cancel₀ positive.ne', one_smul]

end Cartan.FoldedMeridianAxisTrace
