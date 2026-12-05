import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set MeasureTheory Manifold Metric
open scoped ContDiff Manifold MeasureTheory

namespace Cartan.SignedTubeGraphImageMass

open PhysicalSignedTube PhysicalDistanceHomotopy Round

def displacement {dim : ℕ} (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim)
    (point : Sphere (dim + 5)) : Vec (dim + 6) := normalPoint point.val (normal point.val) (height point.val)

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {height : Height dim} {base : Sphere (dim + 4) → Sphere (dim + 5)}

theorem graph_image_area (tube : SignedTube dim center normal) (covers : range base = surface dim center)
    (sites : Set (Sphere (dim + 4))) :
    area (graph (base '' sites) normal height) =
      μH[(dim : ℝ) + 4] ((displacement normal height ∘ base) '' sites) := by
  unfold area
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity))]
  congr 1
  ext target
  constructor
  · rintro ⟨point, ⟨vec, ⟨foot, ⟨source, member, rfl⟩, rfl⟩, eqn⟩, rfl⟩
    exact ⟨source, member, eqn⟩
  · rintro ⟨source, member, rfl⟩
    have belongs : (base source).val ∈ inSpace (surface dim center) :=
      ⟨base source, covers ▸ mem_range_self source, rfl⟩
    obtain ⟨unit, ortho⟩ := tube.unit _ belongs
    have onSphere := NormalTube.norm_normalPoint (mem_sphere_zero_iff_norm.mp (base source).property)
      unit ortho (height (base source).val)
    refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr onSphere⟩, ?_, rfl⟩
    exact ⟨(base source).val, ⟨base source, ⟨source, member, rfl⟩, rfl⟩, rfl⟩

theorem plot_smooth (embedded : IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 4 base)
    (normalSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 (fun point => normal (base point).val))
    (signed : SignedC2 dim center height) :
    ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 1 (displacement normal height ∘ base) := by
  letI : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have baseSmooth := (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).comp
    (embedded.contMDiff.of_le (by norm_num))
  have scalar := (signed.regular.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).contMDiff.comp baseSmooth
  exact ((Real.contDiff_cos.contMDiff.comp scalar).smul baseSmooth).add
    ((Real.contDiff_sin.contMDiff.comp scalar).smul (normalSmooth.of_le (by norm_num)))

theorem plot_injective (covers : range base = surface dim center)
    (tubeInj : InjOn (rayMap base normal) (univ ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024)))
    (short : PhysicalSchauderVariation.inTube dim center height) :
    Function.Injective (displacement normal height ∘ base) := by
  have inSlab (point : Sphere (dim + 4)) : (point, height (base point).val) ∈
      (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024) :=
    ⟨mem_univ _, abs_le.mp (short _ ⟨base point, covers ▸ mem_range_self point, rfl⟩).le⟩
  intro first second equal
  exact congrArg Prod.fst (tubeInj (inSlab first) (inSlab second) equal)

theorem displacement_reflected (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {point : Sphere (dim + 5)} (member : point ∈ surface dim center) :
    reflection dim (displacement normal height point) = displacement normal height (sigma point) := by
  have belongs : point.val ∈ inSpace (surface dim center) := ⟨point, member, rfl⟩
  change reflection dim (normalPoint point.val _ _) =
    normalPoint (reflection dim point.val) (normal (reflection dim point.val)) (height (reflection dim point.val))
  simp only [normalPoint, map_add, map_smul, tube.reflectedNormal _ belongs, signed.reflected _ belongs,
    Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg]

end Cartan.SignedTubeGraphImageMass
