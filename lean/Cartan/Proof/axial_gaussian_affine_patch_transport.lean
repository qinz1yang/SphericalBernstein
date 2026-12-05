import Cartan.Spec.axial_gaussian_affine_patch_transport
import Cartan.Lib.AxialMeridianStretch
import Cartan.Lib.EmbeddedPatchGerms
import Cartan.Lib.EquatorLatitudeCoordinates
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter Topology NormedSpace
open scoped ContDiff

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AxialMeridianStretch

private def affineProject (point : Space 7) : Space 6 :=
  (Real.sqrt 3 / axial point) • horizontal point

private def affineRecover (target : Space 6) : Space 7 :=
  normalize (meridian.symm (Real.sqrt 3, target))

private theorem projectSmooth {point : Space 7} (height : 0 < axial point) :
    ContDiffAt ℝ ∞ affineProject point :=
  (contDiffAt_const.div (Polar.Latitude.scalar_smooth (size := 6)).contDiffAt height.ne').smul
    (Polar.Latitude.front_smooth (size := 6)).contDiffAt

private theorem recoverSmooth : ContDiff ℝ ∞ affineRecover := by
  have smooth : ContDiff ℝ ∞ (fun target : Space 6 => meridian.symm (Real.sqrt 3, target)) :=
    meridian.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  apply contDiff_iff_contDiffAt.mpr
  intro target
  have nonzero : meridian.symm (Real.sqrt 3, target) ≠ 0 := by
    intro vanishes
    have height : Real.sqrt 3 = 0 := by
      simpa using congrArg (fun point : Space 7 => (meridian point).1) vanishes
    exact (by positivity : 0 < Real.sqrt 3).ne' height
  exact (Polar.Latitude.normalize_smooth nonzero).comp target smooth.contDiffAt

private theorem recoverProject {point : Space 7} (unit : ‖point‖ = 1) (height : 0 < axial point) :
    affineRecover (affineProject point) = point := by
  have ray : meridian.symm (Real.sqrt 3, affineProject point) = (Real.sqrt 3 / axial point) • point := by
    apply meridian.injective
    rw [meridian.apply_symm_apply, map_smul, meridian_apply]
    apply Prod.ext
    · change Real.sqrt 3 = (Real.sqrt 3 / axial point) * axial point
      rw [div_mul_cancel₀ _ height.ne']
    · rfl
  rw [affineRecover, ray, normalize_smul_of_pos (div_pos (by positivity) height),
    normalize_eq_self_of_norm_eq_one unit]

theorem axial_gaussian_affine_patch_transport : Cartan.Spec.axial_gaussian_affine_patch_transport := by
  intro surface
  refine ⟨fun _ member => member, ?_⟩
  intro point positive patch atPoint
  obtain ⟨center, domain, baseInside, param⟩ := atPoint
  have sourceMem := EmbeddedPatchGerms.chart_mapsTo param
  obtain ⟨openDomain, smooth, injective, embedding, region, openRegion, imageEq⟩ := param
  let restricted := domain ∩ patch.chart ⁻¹' {pos : Space 7 | 0 < axial pos}
  have openHeight : IsOpen {pos : Space 7 | 0 < axial pos} :=
    isOpen_lt continuous_const (Polar.Latitude.scalar_smooth (size := 6)).continuous
  have openRestricted : IsOpen restricted :=
    smooth.continuousOn.isOpen_inter_preimage openDomain openHeight
  let imageChart := affineProject ∘ patch.chart
  have imageSmooth (coord : Space 5) (inside : coord ∈ restricted) : ContDiffAt ℝ ∞ imageChart coord :=
    (projectSmooth inside.2).comp coord (smooth.contDiffAt (openDomain.mem_nhds inside.1))
  have imageSmoothOn : ContDiffOn ℝ ∞ imageChart restricted :=
    fun coord inside => (imageSmooth coord inside).contDiffWithinAt
  have recovers (coord : Space 5) (inside : coord ∈ restricted) :
      affineRecover (imageChart coord) = patch.chart coord :=
    recoverProject (NormalTube.sphere_of_mem (sourceMem inside.1)) inside.2
  refine ⟨congrArg affineProject center, restricted, ⟨baseInside, ?_⟩, openRestricted,
    imageSmoothOn, ?_, ?_, affineRecover ⁻¹' region, openRegion.preimage recoverSmooth.continuous, ?_⟩
  · change 0 < axial (patch.chart patch.base)
    rw [center]
    exact positive.2
  · intro coord inside
    have germ : affineRecover ∘ imageChart =ᶠ[𝓝 coord] patch.chart :=
      Filter.mem_of_superset (openRestricted.mem_nhds inside) (fun base hb => recovers base hb)
    have deriv := germ.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (recoverSmooth.differentiable (by simp) _)
      ((imageSmooth coord inside).differentiableAt (by simp))] at deriv
    intro left right equal
    apply injective coord inside.1
    rw [← deriv]
    exact congrArg (fderiv ℝ affineRecover (imageChart coord)) equal
  · change IsEmbedding (restricted.domRestrict imageChart)
    apply IsEmbedding.of_comp imageSmoothOn.continuousOn.domRestrict recoverSmooth.continuous
    have subset : restricted ⊆ domain := fun _ inside => inside.1
    have eq : affineRecover ∘ restricted.domRestrict imageChart =
        domain.domRestrict patch.chart ∘ Set.inclusion subset :=
      funext fun coord => recovers coord.val coord.property
    rw [eq]
    exact embedding.comp (IsEmbedding.inclusion subset)
  · change imageChart '' restricted = gaussianImage surface ∩ affineRecover ⁻¹' region
    ext target
    constructor
    · rintro ⟨coord, inside, rfl⟩
      refine ⟨⟨patch.chart coord, ⟨sourceMem inside.1, inside.2⟩, rfl⟩, ?_⟩
      have member : patch.chart coord ∈ inSpace surface ∩ region :=
        imageEq ▸ mem_image_of_mem patch.chart inside.1
      change affineRecover (imageChart coord) ∈ region
      rw [recovers coord inside]
      exact member.2
    · rintro ⟨⟨pos, hp, rfl⟩, hr⟩
      change affineRecover (affineProject pos) ∈ region at hr
      rw [recoverProject (NormalTube.sphere_of_mem hp.1) hp.2] at hr
      obtain ⟨coord, hc, eq⟩ := imageEq.symm ▸ (show pos ∈ inSpace surface ∩ region from ⟨hp.1, hr⟩)
      refine ⟨coord, ⟨hc, ?_⟩, congrArg affineProject eq⟩
      change 0 < axial (patch.chart coord)
      rw [eq]
      exact hp.2

end Cartan.Proof
