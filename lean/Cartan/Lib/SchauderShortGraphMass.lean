import Cartan.Lib.SchauderShortGraphPatchGeometry
import Cartan.Lib.EquatorLatitudeCompactCharts
import Cartan.Lib.NormalTubeLocal
import Cartan.Proof.physical_schauder_finite_graph_atlas

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.SchauderShortGraphMass

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
open PhysicalSignedTube SchauderShortGraphPatchGeometry

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

def displaced {amb : ℕ} (normal : Vec amb → Vec amb) (height : Vec amb → ℝ) (point : Vec amb) :=
  Round.normalPoint point (normal point) (height point)

theorem graph_area_image (tube : SignedTube dim center normal) (height : Height dim) :
    area (Round.graph (surface dim center) normal height) =
      μH[((dim + 4 : ℕ) : ℝ)] (displaced normal height '' centerSet dim center) := by
  rw [EquatorLatitudeArea.area_inSpace, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ext point
  constructor
  · rintro ⟨curr, hcurr, rfl⟩
    exact hcurr
  · rintro ⟨curr, hc, rfl⟩
    have hu := tube.unit curr hc
    obtain ⟨foot, _, rfl⟩ := hc
    have hs : displaced normal height foot.val ∈ Metric.sphere 0 1 :=
      mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint (norm_eq_of_mem_sphere foot) hu.1 hu.2 _)
    exact ⟨⟨_, hs⟩, ⟨_, ⟨foot, ‹foot ∈ surface dim center›, rfl⟩, rfl⟩, rfl⟩

theorem center_compact (tube : SignedTube dim center normal) : IsCompact (centerSet dim center) := by
  obtain ⟨param, emb, imageEq, _⟩ := tube.parametrization
  change IsCompact (Subtype.val '' surface dim center)
  rw [← imageEq]
  exact (isCompact_range emb.isEmbedding.continuous).image continuous_subtype_val

theorem small_line (tube : SignedTube dim center normal) {height test : Height dim}
    (hg : Continuous height) (ht : Continuous test) (short : inTube dim center height) :
    ∀ᶠ step : ℝ in 𝓝 0, inTube dim center (height + step • test) := by
  apply (center_compact tube).eventually_forall_of_forall_eventually
  intro point hp
  have hc : Continuous fun pair : ℝ × Vec (dim + 6) => |height pair.2 + pair.1 * test pair.2| :=
    ((hg.comp continuous_snd).add (continuous_fst.mul (ht.comp continuous_snd))).abs
  exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using short point hp)

theorem displaced_inj (tube : SignedTube dim center normal) {height : Height dim} (short : inTube dim center height) :
    InjOn (displaced normal height) (centerSet dim center) := by
  obtain ⟨param, _, imageEq, _, _, rayInj, _⟩ := tube.parametrization
  have preimage {point} (hp : point ∈ centerSet dim center) : ∃ foot, (param foot).val = point := by
    change point ∈ Subtype.val '' surface dim center at hp
    rw [← imageEq, ← range_comp] at hp
    exact hp
  intro left hl right hr same
  obtain ⟨lp, hlp⟩ := preimage hl
  obtain ⟨rp, hrp⟩ := preimage hr
  have eqRay : rayMap param normal (lp, height left) = rayMap param normal (rp, height right) := by
    change Round.normalPoint (param lp).val (normal (param lp).val) _ = Round.normalPoint (param rp).val (normal (param rp).val) _
    rw [hlp, hrp]
    exact same
  have slab {foot : Sphere (dim + 4)} {point} (hp : point ∈ centerSet dim center) :
      (foot, height point) ∈ (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024) :=
    ⟨mem_univ _, (abs_lt.mp (short point hp)).1.le, (abs_lt.mp (short point hp)).2.le⟩
  have eqn : (lp, height left) = (rp, height right) := rayInj (slab hl) (slab hr) eqRay
  exact hlp.symm.trans ((congrArg (fun src => (param src).val) (congrArg Prod.fst eqn)).trans hrp)

theorem mass_finite (tube : SignedTube dim center normal) {height : Height dim} (hg : ContDiff ℝ 2 height) :
    μH[((dim + 4 : ℕ) : ℝ)] (displaced normal height '' centerSet dim center) < ⊤ := by
  classical
  obtain ⟨atlas⟩ := Proof.physical_schauder_finite_graph_atlas dim center normal tube
  let support := Metric.closedBall (0 : Vec (dim + 4)) 2
  let moved := fun index => displaced normal height ∘ (atlas.patch index).chart
  have finiteBall : μH[((dim + 4 : ℕ) : ℝ)] support < ⊤ := by
    rw [show (μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim + 4))) =
        PatchHausdorffArea.normalization (dim + 4) • volume from Measure.isAddLeftInvariant_eq_smul _ _]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (isCompact_closedBall _ _).measure_lt_top
  have pieceFinite (index) : μH[((dim + 4 : ℕ) : ℝ)] (moved index '' support) < ⊤ := by
    let patch := atlas.patch index
    have inclusion : support ⊆ ball (dim + 4) 3 := Metric.closedBall_subset_ball (by norm_num)
    have hc := (patch.regular.mono inclusion).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
    have hn := ((patch_graph_geometry tube patch).1.mono inclusion).of_le (by decide : (2 : ℕ∞ω) ≤ 3)
    have hh := hg.comp_contDiffOn hc
    have smooth : ContDiffOn ℝ 2 (moved index) support := (hh.cos.smul hc).add (hh.sin.smul hn)
    obtain ⟨bound, hb⟩ := smooth.exists_lipschitzOnWith (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact (hb.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ (dim + 4 : ℕ))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) finiteBall)
  have cover : displaced normal height '' centerSet dim center ⊆ ⋃ index, moved index '' support := by
    rintro _ ⟨point, hp, rfl⟩
    obtain ⟨index, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [atlas.partition point hp]; exact one_ne_zero)
    let patch := atlas.patch index
    have hs : point ∈ tsupport patch.cutoff := subset_tsupport _ nonzero
    apply mem_iUnion_of_mem index
    refine ⟨patch.project (point - patch.origin), ?_, congrArg (displaced normal height) (patch.recovers point hp hs)⟩
    exact Metric.ball_subset_closedBall ((Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) (patch.cutoffInside point hs))
  exact (measure_mono cover).trans_lt ((measure_iUnion_fintype_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun index _ => pieceFinite index))

end Cartan.SchauderShortGraphMass
