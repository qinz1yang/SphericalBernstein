import Cartan.Spec.round_tube_coordinates_of_ray_rank_injective
import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.BoundarylessImmersionLocalEquivalence
import Cartan.Lib.InjectiveLocalDiffeomorphImage
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Manifold Metric Set
open scoped ContDiff Manifold EuclideanSpace

namespace Cartan.Proof

open PhysicalSignedTube Round

theorem round_tube_coordinates_of_ray_rank_injective :
    Cartan.Spec.round_tube_coordinates_of_ray_rank_injective := by
  classical
  intro dim base normal radius _ frame uniqueness fullRank
  let src := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let strip := {pair : Sphere (dim + 4) × ℝ | |pair.2| < radius}
  have stripOpen : IsOpen strip := isOpen_lt continuous_snd.abs continuous_const
  have member (source : Sphere (dim + 4)) : (base source).val ∈ inSpace (range base) :=
    ⟨base source, mem_range_self source, rfl⟩
  have unit (pair : Sphere (dim + 4) × ℝ) : rayMap base normal pair ∈ sphere 0 1 := by
    obtain ⟨normalUnit, orthogonal⟩ := frame.unit _ (member pair.1)
    exact mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint
      (mem_sphere_zero_iff_norm.mp (base pair.1).property) normalUnit orthogonal _)
  let ray : Sphere (dim + 4) × ℝ → Sphere (dim + 5) := fun pair => ⟨_, unit pair⟩
  have baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) ∞
      (fun source => (base source).val) :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp frame.embedded.contMDiff
  have ambientSmooth : ContMDiff src 𝓘(ℝ, Vec (dim + 6)) ∞ (rayMap base normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (baseSmooth.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (frame.smoothNormal.comp contMDiff_fst))
  have raySmooth : ContMDiff src (𝓡 (dim + 5)) ∞ ray := ambientSmooth.codRestrict_sphere unit
  have charts (pair : Sphere (dim + 4) × ℝ) (inside : pair ∈ strip) :
      IsLocalDiffeomorphAt src (𝓡 (dim + 5)) ∞ ray pair := by
    apply BoundarylessImmersionLocalEquivalence.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
    · simp [Module.finrank_prod]
    apply BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv (by simp) raySmooth
    have chain := mfderiv_comp (I := src) (I' := 𝓡 (dim + 5)) (I'' := 𝓘(ℝ, Vec (dim + 6))) pair
      ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := ∞)).mdifferentiableAt (by simp))
      (raySmooth.mdifferentiableAt (by simp))
    have rank := fullRank pair inside
    change mfderiv src 𝓘(ℝ, Vec (dim + 6)) (rayMap base normal) pair = _ at chain
    rw [chain] at rank
    intro left right equal
    apply rank
    simp only [ContinuousLinearMap.comp_apply, equal]
  have rayInjective : InjOn ray strip := fun _ hleft _ hright equal =>
    uniqueness hleft hright (congrArg Subtype.val equal)
  letI : Nonempty (Sphere (dim + 4)) := (NormedSpace.sphere_nonempty.mpr (by norm_num)).coe_sort
  obtain ⟨imageOpen, inverseSmooth⟩ :=
    InjectiveLocalDiffeomorphImage.open_image_and_smooth_inverse stripOpen rayInjective charts
  have imageEq : tubeRegion (range base) normal radius = ray '' strip := by
    ext target
    constructor
    · rintro ⟨_, ⟨_, ⟨source, rfl⟩, rfl⟩, angle, inside, equal⟩
      exact ⟨(source, angle), inside, Subtype.ext equal.symm⟩
    · rintro ⟨pair, inside, rfl⟩
      exact ⟨_, member pair.1, pair.2, inside, rfl⟩
  let inverse := Function.invFunOn ray strip
  let region := ray '' strip
  unfold TubeCoordinates
  rw [imageEq]
  refine ⟨imageOpen, region.indicator (fun target => (base (inverse target).1).val),
    region.indicator (fun target => (inverse target).2), ?_, ?_, ?_⟩
  · exact (baseSmooth.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn inverseSmooth)).congr
      (fun _ inside => indicator_of_mem inside _)
  · exact (contMDiff_snd.comp_contMDiffOn inverseSmooth).congr
      (fun _ inside => indicator_of_mem inside _)
  · rintro _ ⟨_, ⟨source, rfl⟩, rfl⟩ angle inside target equal
    have targetEq : target = ray (source, angle) := Subtype.ext equal
    subst target
    have onStrip : (source, angle) ∈ strip := inside
    have inImage : ray (source, angle) ∈ region := mem_image_of_mem _ onStrip
    have recovers : inverse (ray (source, angle)) = (source, angle) :=
      rayInjective.leftInvOn_invFunOn onStrip
    simp only [indicator_of_mem inImage, recovers, and_self]

end Cartan.Proof
