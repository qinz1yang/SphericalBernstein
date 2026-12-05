import Cartan.Lib.TransverseTubeSliceRank
import Cartan.Lib.PhysicalTubeDefiningFunction

noncomputable section

open Set Filter Topology Manifold Function
open scoped Manifold ContDiff InnerProductSpace

namespace Cartan.PhysicalFiniteSlabInverse

open PhysicalSignedTube PhysicalTubeTransfer TransverseRayFrame PhysicalTubeDefiningFunction

variable {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim}

abbrev sourceModel (dim : ℕ) := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)

structure Reader (base : Parametrization dim) (normal : AmbientField dim) where
  read : Vec (dim + 6) → Sphere (dim + 4) × ℝ
  reads : ∀ pair, |pair.2| < 1 / 1024 → read (rayMap base normal pair) = pair
  regular : ∀ pair, |pair.2| < 1 / 1024 →
    ContMDiffAt 𝓘(ℝ, Vec (dim + 6)) (sourceModel dim) 3 read (rayMap base normal pair)
  recovers : ∀ pair, |pair.2| < 1 / 1024 → ∀ᶠ point in 𝓝 (rayMap base normal pair),
    ‖point‖ • rayMap base normal (read point) = point

local instance sphereDimension : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem exists_reader (frame : NormalEmbedding 4 3 base normal) (rank : FullRank base normal)
    (injective : InjOn (rayMap base normal) (slab dim)) : Nonempty (Reader base normal) := by
  classical
  let : Nonempty (Sphere (dim + 4)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let ray := sphereRay frame
  let inverse := invFunOn ray (slab dim)
  have raySmooth : ContMDiff (sourceModel dim) (𝓡 (dim + 5)) 3 ray := sphereRaySmooth frame (by decide) le_rfl
  have left : LeftInvOn inverse ray (slab dim) :=
    (show InjOn ray (slab dim) from fun _ ha _ hb equal => injective ha hb (congrArg Subtype.val equal)).leftInvOn_invFunOn
  have atPair (pair : Sphere (dim + 4) × ℝ) (small : |pair.2| < 1 / 1024) :
      inverse (ray pair) = pair ∧ ContMDiffAt (𝓡 (dim + 5)) (sourceModel dim) 3 inverse (ray pair) ∧
      ray ∘ inverse =ᶠ[𝓝 (ray pair)] id := by
    have inSlab : pair ∈ slab dim := ⟨mem_univ _, abs_le.mp small.le⟩
    have near : slab dim ∈ 𝓝 pair := prod_mem_nhds univ_mem (Icc_mem_nhds (abs_lt.mp small).1 (abs_lt.mp small).2)
    have openMap := TransverseTubeSliceRank.ray_open_at frame rank inSlab
    change map ray (𝓝 pair) = 𝓝 (ray pair) at openMap
    have leftNear : inverse ∘ ray =ᶠ[𝓝 pair] id := eventually_of_mem near fun _ hp => left hp
    have rightNear : ray ∘ inverse =ᶠ[𝓝 (ray pair)] id := by
      rw [← openMap, eventuallyEq_map]
      exact leftNear.mono fun _ he => congrArg ray he
    have inverseCont : ContinuousAt inverse (ray pair) := by
      change Tendsto inverse (𝓝 (ray pair)) (𝓝 (inverse (ray pair)))
      rw [left inSlab, ← openMap, tendsto_map'_iff]
      exact tendsto_id.congr' leftNear.symm
    have hasRank : Injective (mfderiv (sourceModel dim) (𝓡 (dim + 5)) ray pair) := by
      have chain := mfderiv_comp (I := sourceModel dim) (I' := 𝓡 (dim + 5)) (I'' := 𝓘(ℝ, Vec (dim + 6))) pair
        ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt (by decide))
        (raySmooth.mdifferentiableAt (by decide))
      have full := rank pair inSlab
      change mfderiv (sourceModel dim) 𝓘(ℝ, Vec (dim + 6)) (rayMap base normal) pair = _ at chain
      rw [chain] at full
      exact fun _ _ he => full (congrArg (mfderiv (𝓡 (dim+5)) 𝓘(ℝ, Vec (dim+6)) Subtype.val (ray pair)) he)
    have immersion := BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv (by decide) raySmooth pair hasRank
    refine ⟨left inSlab, ?_, rightNear⟩
    apply (ContMDiffAt.iff_comp_isImmersionAt (φ := ray) (left inSlab ▸ immersion)).mpr
    exact ⟨inverseCont, contMDiffAt_id.congr_of_eventuallyEq rightNear⟩
  let read := inverse ∘ radialPoint (dim := dim)
  have radialEq (pair) : radialPoint (rayMap base normal pair) = ray pair := by
    change radialPoint (ray pair).val = ray pair
    simpa only [one_smul] using radialPoint_smul (ray pair) (by norm_num : (0 : ℝ) < 1)
  have nonzero (pair) : rayMap base normal pair ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp (ray pair).property).trans_ne one_ne_zero)
  refine ⟨⟨read, fun pair small => ?_, fun pair small => ?_, fun pair small => ?_⟩⟩
  · change inverse (radialPoint _) = pair
    rw [radialEq, (atPair pair small).1]
  · apply ContMDiffAt.comp _ _ ((radialPoint_regular (nonzero pair)).of_le (by decide : (3 : ℕ∞ω) ≤ 4))
    rw [radialEq]; exact (atPair pair small).2.1
  · have radialTend := (radialPoint_regular (nonzero pair)).continuousAt.tendsto
    rw [radialEq] at radialTend
    filter_upwards [radialTend.eventually (atPair pair small).2.2, eventually_ne_nhds (nonzero pair)] with point he nz
    have scaled := congrArg (fun target : Sphere (dim + 5) => ‖point‖ • target.val) he
    change ‖point‖ • rayMap base normal (read point) = ‖point‖ • (radialPoint point).val at scaled
    simpa [radialPoint, nz, smul_smul, norm_ne_zero_iff.mpr nz] using scaled

theorem exists_global_germ {amb : ℕ} {compactSet : Set (Vec amb)} (compact : IsCompact compactSet)
    {field : Vec amb → ℝ} (regular : ∀ point ∈ compactSet, ContDiffAt ℝ 3 field point) :
    ∃ distance : Vec amb → ℝ, ContDiff ℝ 3 distance ∧ ∀ point ∈ compactSet, distance =ᶠ[𝓝 point] field := by
  let region := {point | ContDiffAt ℝ 3 field point}
  have regionOpen : IsOpen region := isOpen_iff_mem_nhds.mpr fun point hp =>
    (show ContDiffAt ℝ 3 field point from hp).eventually (by decide)
  obtain ⟨cutoff, outside, inside, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, Vec amb)
    (n := 3) regionOpen.isClosed_compl compact.isClosed (Set.disjoint_left.mpr fun x hx hs => hx (regular x hs))
  let distance := fun point => cutoff point * field point
  refine ⟨distance, contDiff_iff_contDiffAt.mpr (fun point => ?_), fun point hp => ?_⟩
  · by_cases hp : point ∈ region
    · exact (contMDiff_iff_contDiff.mp cutoff.contMDiff).contDiffAt.mul hp
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [outside.filter_mono (nhds_le_nhdsSet (show point ∈ regionᶜ from hp))] with other he
      simp only [distance, he, zero_mul]
  · filter_upwards [inside.filter_mono (nhds_le_nhdsSet hp)] with other he
    simp only [distance, he, one_mul]

end Cartan.PhysicalFiniteSlabInverse
