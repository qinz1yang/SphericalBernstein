import Cartan.Lib.StereoGraphAreaPieces
import Cartan.Lib.ShortGraphChartJets
import Cartan.Lib.PhysicalShortGraphSymmetry
import Cartan.Lib.PhysicalSchauderVariation

noncomputable section

open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff

namespace Cartan.ShortTubeSourceGraph

open PhysicalSignedTube PhysicalDistanceHomotopy PhysicalSchauderVariation StereoGraphAreaPieces

abbrev Source (dim : ℕ) := Sphere (dim + 4)
abbrev Ambient (dim : ℕ) := Vec (dim + 6)
abbrev model (dim : ℕ) := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
abbrev slab (dim : ℕ) := (univ : Set (Source dim)) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024)

structure Data (dim : ℕ) (center : PhysicalCenter) (normal : Ambient dim → Ambient dim) where
  base : Source dim → Sphere (dim + 5)
  range_eq : range base = surface dim center
  baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Ambient dim) 2 (fun foot => (base foot).val)
  raySmooth : ContMDiff (model dim) 𝓘(ℝ, Ambient dim) 2 (rayMap base normal)
  rayInj : InjOn (rayMap base normal) (slab dim)
  rayRank : ∀ q ∈ slab dim, Function.Injective (mfderiv (model dim) 𝓘(ℝ, Ambient dim) (rayMap base normal) q)

variable {dim : ℕ} {center : PhysicalCenter} {normal : Ambient dim → Ambient dim}

theorem exists_data (tube : SignedTube dim center normal) : Nonempty (Data dim center normal) := by
  letI : Fact (Module.finrank ℝ (Ambient dim) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨base, embedded, covers, _, normalSmooth, rayInj, rayRank⟩ := tube.parametrization
  have bs : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Ambient dim) 2 (fun foot => (base foot).val) :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Ambient dim)).comp (embedded.contMDiff.of_le (by decide))
  refine ⟨⟨base, covers, bs, ?_, rayInj, rayRank⟩⟩
  exact ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (bs.comp contMDiff_fst)).add
    ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul ((normalSmooth.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp contMDiff_fst))

variable (data : Data dim center normal)

def placed (field : Height dim) (foot : Source dim) := rayMap data.base normal (foot, field (data.base foot).val)

theorem base_mem (foot : Source dim) : (data.base foot).val ∈ Round.inSpace (surface dim center) :=
  ⟨_, data.range_eq ▸ mem_range_self foot, rfl⟩

theorem graph_range (tube : SignedTube dim center normal) (field : Height dim) :
    Round.inSpace (Round.graph (surface dim center) normal field) = range (placed data field) := by
  rw [PhysicalShortGraphSymmetry.graph_vectors tube]
  change _ '' (Subtype.val '' surface dim center) = _
  rw [← data.range_eq, image_image, ← range_comp]
  rfl

theorem slab_mem {field : Height dim} (short : inTube dim center field) (foot : Source dim) :
    (foot, field (data.base foot).val) ∈ slab dim :=
  ⟨mem_univ _, abs_le.mp (short _ (base_mem data foot)).le⟩

theorem placed_injective {field : Height dim} (short : inTube dim center field) : Function.Injective (placed data field) :=
  fun a b he => congrArg Prod.fst (data.rayInj (slab_mem data short a) (slab_mem data short b) he)

include data in
theorem line_short {height test : Height dim} (hh : Continuous height) (ht : Continuous test)
    (short : inTube dim center height) : ∀ᶠ time : ℝ in 𝓝 0, inTube dim center (height + time • test) := by
  let pos := fun p : Source dim => (data.base p).val
  have cont : Continuous pos := data.baseSmooth.continuous
  let value := fun q : ℝ × Source dim => |height (pos q.2) + q.1 * test (pos q.2)|
  have cv : Continuous value := (((hh.comp cont).comp continuous_snd).add
    (continuous_fst.mul ((ht.comp cont).comp continuous_snd))).abs
  have allNear : {q | value q < 1/1024} ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ (univ : Set (Source dim)) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro p _
    rw [← nhds_prod_eq]
    apply (isOpen_lt cv continuous_const).mem_nhds
    simpa [value, pos] using short _ (base_mem data p)
  obtain ⟨times, near, region, whole, sub⟩ := Filter.mem_prod_iff.mp allNear
  filter_upwards [near] with t htime
  rintro _ ⟨p, member, rfl⟩
  obtain ⟨foot, rfl⟩ := data.range_eq.symm ▸ member
  exact sub (a := (t, foot)) ⟨htime, subset_of_mem_nhdsSet whole (mem_univ foot)⟩

variable (patch : Piece (dim + 4))

def position (x : Vec (dim+4)) := (data.base (patch.chart x)).val
def chartRay (arg : Vec (dim+4) × ℝ) := rayMap data.base normal (patch.chart arg.1, arg.2)

theorem position_regular : ContDiff ℝ 2 (position data patch) :=
  contMDiff_iff_contDiff.mp (data.baseSmooth.comp patch.regular)

theorem ray_regular : ContDiff ℝ 2 (chartRay data patch) := by
  have first : ContMDiff 𝓘(ℝ, Vec (dim+4) × ℝ) 𝓘(ℝ, Vec (dim+4)) 2 Prod.fst := contDiff_fst.contMDiff
  have last : ContMDiff 𝓘(ℝ, Vec (dim+4) × ℝ) 𝓘(ℝ, ℝ) 2 Prod.snd := contDiff_snd.contMDiff
  exact contMDiff_iff_contDiff.mp (data.raySmooth.comp ((patch.regular.comp first).prodMk last))

theorem chart_rank {field : Height dim} (hf : ContDiff ℝ 2 field) (small : inTube dim center field)
    (x : Vec (dim+4)) : Function.Injective (ShortGraphChartJets.tangent (position data patch) (chartRay data patch)
      (x, ShortGraphChartJets.jet field (position data patch x))) := by
  let scalar := field ∘ position data patch
  let lift := fun y => (patch.chart y, scalar y)
  have hs : ContMDiff 𝓘(ℝ, Vec (dim+4)) 𝓘(ℝ, ℝ) 2 scalar := (hf.comp (position_regular data patch)).contMDiff
  have hl : ContMDiff 𝓘(ℝ, Vec (dim+4)) (model dim) 2 lift := patch.regular.prodMk hs
  have li : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4)) (model dim) lift x) := by
    rw [show lift = (fun y => (patch.chart y, scalar y)) by rfl, mfderiv_prodMk (patch.regular.mdifferentiableAt (by decide))
      (hs.mdifferentiableAt (by decide))]
    intro a b he
    exact patch.rank x (congrArg Prod.fst he)
  have chain := mfderiv_comp (I := 𝓘(ℝ, Vec (dim+4))) (I' := model dim) (I'' := 𝓘(ℝ, Ambient dim)) x
    (data.raySmooth.mdifferentiableAt (by decide) (x := lift x)) (hl.mdifferentiableAt (by decide))
  have rank : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4)) 𝓘(ℝ, Ambient dim) (rayMap data.base normal ∘ lift) x) :=
    chain ▸ (data.rayRank _ (slab_mem data small (patch.chart x))).comp li
  rw [mfderiv_eq_fderiv] at rank
  change Function.Injective (fderiv ℝ (ShortGraphChartJets.graph (position data patch) (chartRay data patch) field) x) at rank
  rwa [(ShortGraphChartJets.graph_derivative _ _ (position_regular data patch) (ray_regular data patch) hf x).fderiv] at rank

end Cartan.ShortTubeSourceGraph
