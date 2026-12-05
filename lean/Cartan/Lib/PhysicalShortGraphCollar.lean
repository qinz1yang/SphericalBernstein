import Cartan.Lib.BoundarylessNeighborhoodInverse
import Cartan.Lib.RoundReversedGraphCollar
import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalShortGraphCollar

open PhysicalSignedTube Round

private def compress (time : ℝ) : ℝ :=
  (1 / 2048 : ℝ) * ((orderIsoIooNegOneOne ℝ time : Ioo (-1 : ℝ) 1) : ℝ)

private theorem compress_open : IsOpenEmbedding compress :=
  (Homeomorph.mulLeft₀ (1 / 2048 : ℝ) (by norm_num)).isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)

private theorem compress_bound (time : ℝ) : |compress time| < 1 / 2048 := by
  have bound := abs_lt.mpr (orderIsoIooNegOneOne ℝ time).property
  rw [compress, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2048)]
  linarith

private theorem compress_formula (time : ℝ) : compress time = (1 / 2048 : ℝ) * (time / (1 + |time|)) := by
  unfold compress orderIsoIooNegOneOne
  rfl

private theorem compress_zero : compress 0 = 0 := by simp [compress_formula]

private theorem compress_neg (time : ℝ) : compress (-time) = -compress time := by
  simp [compress_formula, neg_div]

private def translate {foot : Type*} [TopologicalSpace foot] (field : foot → ℝ)
    (cont : Continuous field) : foot × ℝ ≃ₜ foot × ℝ where
  toFun pair := (pair.1, field pair.1 + pair.2)
  invFun pair := (pair.1, pair.2 - field pair.1)
  left_inv := by rintro ⟨base, time⟩; simp
  right_inv := by rintro ⟨base, time⟩; simp
  continuous_toFun := continuous_fst.prodMk ((cont.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (cont.comp continuous_fst))

theorem exchanges_graph {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    {height : Vec (dim + 6) → ℝ} (tube : SignedTube dim center normal)
    (short : ShortSignedHeight dim center height) : exchangesSides (graph (surface dim center) normal height) := by
  let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨parametrize, embedding, covers, _, normalSmooth, rayInjective, fullRank⟩ := tube.parametrization
  let foot := Sphere (dim + 4)
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  have member (base : foot) : (parametrize base).val ∈ inSpace (surface dim center) :=
    ⟨parametrize base, covers ▸ mem_range_self base, rfl⟩
  have unit (pair : foot × ℝ) : rayMap parametrize normal pair ∈ sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint (mem_sphere_zero_iff_norm.mp (parametrize pair.1).property)
      (tube.unit _ (member pair.1)).1 (tube.unit _ (member pair.1)).2 _)
  let ray : foot × ℝ → Sphere (dim + 5) := fun pair => ⟨rayMap parametrize normal pair, unit pair⟩
  have baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 (fun base => (parametrize base).val) :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp (embedding.contMDiff.of_le (by norm_num))
  have rawSmooth : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 (rayMap parametrize normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (baseSmooth.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalSmooth.comp contMDiff_fst))
  have raySmooth : ContMDiff model (𝓡 (dim + 5)) 3 ray := rawSmooth.codRestrict_sphere unit
  let field : foot → ℝ := fun base => height (parametrize base).val
  have fieldCont : Continuous field := short.1.comp_continuous baseSmooth.continuous member
  let shift : foot × ℝ → foot × ℝ := (translate field fieldCont) ∘ Prod.map id compress
  have shiftOpen : IsOpenEmbedding shift := (translate field fieldCont).isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap compress_open)
  let slab := (univ : Set foot) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024)
  have shiftMem (pair : foot × ℝ) : shift pair ∈ slab := by
    refine ⟨mem_univ _, ?_⟩
    have offset := abs_lt.mp (short.2.1 _ (member pair.1))
    have width := abs_lt.mp (compress_bound pair.2)
    change -(1 / 1024 : ℝ) ≤ height (parametrize pair.1).val + compress pair.2 ∧
      height (parametrize pair.1).val + compress pair.2 ≤ 1 / 1024
    constructor <;> linarith
  have openAt (pair : foot × ℝ) (inside : pair ∈ slab) : map ray (𝓝 pair) = 𝓝 (ray pair) := by
    apply BoundarylessNeighborhoodInverse.map_nhds_of_full_rank (src := model) (dst := 𝓡 (dim + 5))
      (raySmooth.contMDiffAt.of_le (by norm_num))
    · have chain := mfderiv_comp (I := model) (I' := 𝓡 (dim + 5)) (I'' := 𝓘(ℝ, Vec (dim + 6))) pair
        ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt (by decide))
        (raySmooth.mdifferentiableAt (by decide))
      have rank := fullRank pair inside
      change mfderiv model 𝓘(ℝ, Vec (dim + 6)) (rayMap parametrize normal) pair = _ at chain
      rw [chain] at rank
      intro left right equal
      apply rank
      simp only [ContinuousLinearMap.comp_apply, equal]
    · simp [Module.finrank_prod]
  let collar := ray ∘ shift
  have collarOpen : IsOpenEmbedding collar := by
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨raySmooth.continuous.comp shiftOpen.continuous, ?_, ?_⟩
    · intro left right equal
      exact shiftOpen.injective (rayInjective (shiftMem left) (shiftMem right) (congrArg Subtype.val equal))
    · apply isOpenMap_iff_nhds_le.mpr
      intro pair
      rw [show collar = ray ∘ shift from rfl, ← Filter.map_map, shiftOpen.map_nhds_eq, openAt _ (shiftMem pair)]
      rfl
  have trace (base : foot) (time : ℝ) : (collar (base, time)).val =
      normalPoint (parametrize base).val (normal (parametrize base).val) (height (parametrize base).val + compress time) := rfl
  have atZero (base : foot) : (collar (base, 0)).val =
      normalPoint (parametrize base).val (normal (parametrize base).val) (height (parametrize base).val) := by
    rw [trace, compress_zero, add_zero]
  have image : range (fun base => collar (base, 0)) = graph (surface dim center) normal height := by
    ext point
    constructor
    · rintro ⟨base, rfl⟩
      exact ⟨_, member base, (atZero base).symm⟩
    · rintro ⟨_, ⟨base, hbase, rfl⟩, equal⟩
      obtain ⟨source, rfl⟩ : base ∈ range parametrize := covers.symm ▸ hbase
      exact ⟨source, Subtype.ext ((atZero source).trans equal)⟩
  rw [← image]
  let : SimplyConnectedSpace foot := RoundTopology.simplyConnectedSpace_sphere_of_two_le (k := dim + 4) (by omega)
  apply RoundReversedGraphCollar.exchanges_of_bicollar collar collarOpen
  intro base time
  obtain ⟨other, equal⟩ : sigma (parametrize base) ∈ range parametrize := by
    rw [covers, ← tube.reflectedImage]
    exact mem_image_of_mem sigma (covers ▸ mem_range_self base)
  refine ⟨other, Subtype.ext ?_⟩
  change reflection dim (collar (base, time)).val = (collar (other, -time)).val
  rw [trace, trace, equal]
  change reflection dim (normalPoint (parametrize base).val (normal (parametrize base).val)
    (height (parametrize base).val + compress time)) = normalPoint (reflection dim (parametrize base).val)
    (normal (reflection dim (parametrize base).val)) (height (reflection dim (parametrize base).val) + compress (-time))
  rw [short.2.2.2 _ (member base), tube.reflectedNormal _ (member base), compress_neg,
    show -height (parametrize base).val + -compress time = -(height (parametrize base).val + compress time) by ring]
  simp only [normalPoint, map_add, map_smul, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg]

end Cartan.PhysicalShortGraphCollar
