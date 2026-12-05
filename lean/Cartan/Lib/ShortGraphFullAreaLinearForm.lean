import Cartan.Lib.CompactGraphTestPairing
import Cartan.Lib.PhysicalPolarJetPairing
import Cartan.Lib.ShortTubeSourceGraph

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Cartan.ShortGraphFullAreaLinearForm

open PhysicalPolarJetPairing PhysicalDistanceHomotopy PhysicalSchauderVariation PhysicalSignedTube
  StereoGraphAreaPieces ShortTubeSourceGraph

variable {dim : ℕ} {center : PhysicalCenter} {normal : Ambient dim → Ambient dim}
  (data : Data dim center normal) (patch : Piece (dim + 4))

def image (field : Height dim) := (placed data field ∘ patch.chart) '' patch.domain

def pieceArea (field : Height dim) := (μH[((dim + 4 : ℕ) : ℝ)] (image data patch field)).toReal

theorem image_measurable {field : Height dim} (hf : ContDiff ℝ 2 field) (short : inTube dim center field) :
    MeasurableSet (image data patch field) := by
  apply patch.measurable.image_of_continuousOn_injOn _ ((placed_injective data short).comp patch.injective).injOn
  exact (ray_regular data patch).continuous.comp (continuous_id.prodMk (hf.continuous.comp
    (position_regular data patch).continuous)) |>.continuousOn

theorem image_finite {field : Height dim} (hf : ContDiff ℝ 2 field) (short : inTube dim center field) :
    μH[((dim + 4 : ℕ) : ℝ)] (image data patch field) ≠ ⊤ :=
  CompactGraphTestPairing.chart_area_finite (position_regular data patch) (ray_regular data patch) hf
    patch.measurable patch.subset patch.compact (fun x _ => chart_rank data patch hf short x)
    ((placed_injective data short).comp patch.injective).injOn

theorem piece_form {height : Height dim} (hh : ContDiff ℝ 2 height) (short : inTube dim center height) :
    ∃ form : Traces dim →L[ℝ] ℝ, ∀ (test : Height dim) (ht : ContDiff ℝ 2 test),
      HasDerivAt (fun t : ℝ => pieceArea data patch (height + t • test)) (form (trace test ht)) 0 := by
  let foot := data.base ∘ patch.chart
  have fc : Continuous foot := (position_regular data patch).continuous.subtype_mk _
  obtain ⟨form, law⟩ := CompactGraphTestPairing.chart_firstVariation (position_regular data patch) (ray_regular data patch)
    hh patch.measurable patch.subset patch.compact fc (fun x _ => chart_rank data patch hh short x)
  refine ⟨form, ?_⟩
  intro test ht
  apply law ht (trace test ht) (fun _ => rfl)
  filter_upwards [line_short data hh.continuous ht.continuous short] with t small
  exact ⟨((placed_injective data small).comp patch.injective).injOn,
    fun x _ => chart_rank data patch (field := height + t • test) (hh.add (ht.const_smul t)) small x⟩

theorem area_sum (tube : SignedTube dim center normal) (left right : Piece (dim + 4))
    (sep : Disjoint (left.chart '' left.domain) (right.chart '' right.domain))
    (cover : left.chart '' left.domain ∪ right.chart '' right.domain = univ)
    {field : Height dim} (hf : ContDiff ℝ 2 field) (short : inTube dim center field) :
    (area (Round.graph (surface dim center) normal field)).toReal = pieceArea data left field + pieceArea data right field := by
  have imgs (p : Piece (dim + 4)) : image data p field = placed data field '' (p.chart '' p.domain) := by
    rw [image, image_comp]
  have unionEq : image data left field ∪ image data right field = range (placed data field) := by
    rw [imgs, imgs, ← image_union, cover, image_univ]
  have disj : Disjoint (image data left field) (image data right field) := by
    rw [imgs, imgs]; exact sep.image (placed_injective data short).injOn (subset_univ _) (subset_univ _)
  unfold area
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (dim : ℝ)+4))]
  change (μH[(dim : ℝ)+4] (Round.inSpace (Round.graph (surface dim center) normal field))).toReal = _
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_add, graph_range data tube, ← unionEq,
    measure_union disj (image_measurable data right hf short),
    ENNReal.toReal_add (image_finite data left hf short) (image_finite data right hf short)]
  rfl

theorem fullFirstArea_representation (tube : SignedTube dim center normal) {height : Height dim}
    (hh : ContDiff ℝ 2 height) (short : inTube dim center height) :
    ∃ form : Traces dim →L[ℝ] ℝ, ∀ (test : Height dim) (ht : ContDiff ℝ 2 test),
      fullFirstArea dim center normal height test = form (trace test ht) := by
  obtain ⟨data⟩ := exists_data tube
  obtain ⟨left, right, separated, cover⟩ := exists_pieces (dim+4)
  obtain ⟨first, hf⟩ := piece_form data left hh short
  obtain ⟨second, hs⟩ := piece_form data right hh short
  let scale : ℝ := PatchHausdorffArea.normalization (dim + 4)
  refine ⟨scale⁻¹ • (first + second), ?_⟩
  intro test ht
  have sum := ((hf test ht).add (hs test ht)).div_const scale
  unfold fullFirstArea
  have law : HasDerivAt (fun t : ℝ => (area (Round.graph (surface dim center) normal (height + t • test))).toReal / scale)
      ((first (trace test ht) + second (trace test ht)) / scale) 0 := by
    apply sum.congr_of_eventuallyEq
    filter_upwards [line_short data hh.continuous ht.continuous short] with t small
    exact congrArg (fun value : ℝ => value / scale) (area_sum data tube left right separated cover
      (field := height + t • test) (hh.add (ht.const_smul t)) small)
  rw [law.deriv]
  simp [div_eq_inv_mul, mul_add]

end Cartan.ShortGraphFullAreaLinearForm
