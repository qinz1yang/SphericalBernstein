import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.NormalTubeLocal
import Cartan.Lib.PhysicalDistanceHomotopy

noncomputable section

open Set Metric Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalTubeHeightEmbedding

open PhysicalSignedTube Round

theorem exists_embedding_of_height {dim : ℕ} {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Vec (dim + 6) → ℝ}
    (tube : SignedTube dim center normal) (regular : ContDiff ℝ 2 height)
    (short : ∀ point ∈ inSpace (surface dim center), |height point| ≤ 1 / 1024) :
    ∃ endpoint : Sphere (dim + 4) → Sphere (dim + 5),
      IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 2 endpoint ∧
      range endpoint = graph (surface dim center) normal height := by
  let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨parametrize, embedding, covers, _, normalSmooth, rayInjective, rayRank⟩ := tube.parametrization
  let foot := Sphere (dim + 4)
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  have member (base : foot) : (parametrize base).val ∈ inSpace (surface dim center) :=
    ⟨parametrize base, covers ▸ mem_range_self base, rfl⟩
  have unit (pair : foot × ℝ) : rayMap parametrize normal pair ∈ sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint
      (mem_sphere_zero_iff_norm.mp (parametrize pair.1).property)
      (tube.unit _ (member pair.1)).1 (tube.unit _ (member pair.1)).2 _)
  have baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 2 (fun base => (parametrize base).val) :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp (embedding.contMDiff.of_le (by decide))
  have raySmooth : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 2 (rayMap parametrize normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (baseSmooth.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul ((normalSmooth.of_le (by decide)).comp contMDiff_fst))
  let field : foot → ℝ := fun base => height (parametrize base).val
  let sectionMap : foot → foot × ℝ := fun base => (base, field base)
  have fieldSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, ℝ) 2 field := regular.contMDiff.comp baseSmooth
  have sectionSmooth : ContMDiff (𝓡 (dim + 4)) model 2 sectionMap := contMDiff_id.prodMk fieldSmooth
  have inside (base : foot) : sectionMap base ∈ (univ : Set foot) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024) :=
    ⟨mem_univ _, abs_le.mp (short _ (member base))⟩
  let endpoint : foot → Sphere (dim + 5) := fun base => ⟨rayMap parametrize normal (sectionMap base), unit _⟩
  have endpointSmooth : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 5)) 2 endpoint :=
    (raySmooth.comp sectionSmooth).codRestrict_sphere (fun base => unit (sectionMap base))
  have injective : Function.Injective endpoint := by
    intro left right equal
    exact congrArg Prod.fst (rayInjective (inside left) (inside right) (congrArg Subtype.val equal))
  refine ⟨endpoint, ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by decide) endpointSmooth ?_,
    (endpointSmooth.continuous.isClosedEmbedding injective).isEmbedding⟩, ?_⟩
  · intro base left right equal
    have same := congrArg (mfderiv (𝓡 (dim + 5)) 𝓘(ℝ, Vec (dim + 6))
      ((↑) : Sphere (dim + 5) → Vec (dim + 6)) (endpoint base)) equal
    have coeChain := mfderiv_comp base
      ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt (by decide))
      (endpointSmooth.mdifferentiableAt (by decide))
    have rayChain := mfderiv_comp base (raySmooth.mdifferentiableAt (by decide))
      (sectionSmooth.mdifferentiableAt (by decide))
    rw [show ((↑) : Sphere (dim + 5) → Vec (dim + 6)) ∘ endpoint = rayMap parametrize normal ∘ sectionMap from rfl,
      rayChain] at coeChain
    change (_ ∘L _) left = (_ ∘L _) right at same
    rw [← coeChain] at same
    have sectionEqual := rayRank _ (inside base) same
    have sectionDeriv := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓡 (dim + 4)) (x := base))
      (fieldSmooth.mdifferentiableAt (by decide))
    change mfderiv (𝓡 (dim + 4)) model sectionMap base = _ at sectionDeriv
    rw [sectionDeriv, mfderiv_id] at sectionEqual
    exact congrArg Prod.fst sectionEqual
  · ext point
    constructor
    · rintro ⟨base, rfl⟩
      exact ⟨_, member base, rfl⟩
    · rintro ⟨_, ⟨base, hbase, rfl⟩, equal⟩
      obtain ⟨source, rfl⟩ : base ∈ range parametrize := covers.symm ▸ hbase
      exact ⟨source, Subtype.ext equal⟩

theorem exists_embedding_of_gated_solution {dim : ℕ} {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} {height : PhysicalDistanceHomotopy.Height dim} {time : ℝ}
    (tube : SignedTube dim center normal) (solution : PhysicalDistanceHomotopy.Solves dim center time height)
    (gate : PhysicalDistanceHomotopy.Gate dim center height (1 / 2000)) :
    ∃ endpoint : Sphere (dim + 4) → Sphere (dim + 5),
      IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 2 endpoint ∧
      range endpoint = graph (surface dim center) normal height := by
  apply exists_embedding_of_height tube solution.1.regular
  intro point member
  linarith [gate.1 point member]

end Cartan.PhysicalTubeHeightEmbedding
