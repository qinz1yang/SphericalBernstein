import Cartan.Lib.RoundPatchCalculus
import Cartan.Lib.EuclidVarFirstVariation

/-!
Bridge from the round-sphere surface notions of `Cartan.Round` (patches, `ClosedSurface`)
to the Euclidean submanifold notions of `Cartan.EuclidVar`, and the
normalization between the Hausdorff measure on the sphere subtype and the Euclidean-normalized
Hausdorff measure `μHE` on the ambient space.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

variable {d amb : ℕ}

theorem parametrizesOn_injOn {S : Set (Space amb)} {chart : Space d → Space amb}
    {D : Set (Space d)} (h : ParametrizesOn S chart D) : InjOn chart D := by
  intro a ha b hb hab
  have := h.2.2.2.1.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
  simpa using this

theorem parametrizesOn_isLocalParametrization {S : Set (Space amb)} (hS : IsCompact S)
    {chart : Space d → Space amb} {D : Set (Space d)} (h : ParametrizesOn S chart D) :
    ∃ W, IsOpen W ∧ chart '' D = S ∩ W ∧ IsLocalParametrization ⊤ S D W chart := by
  obtain ⟨hD, hsmooth, hinj, hemb, W, hW, himage⟩ := h
  refine ⟨W, hW, himage, hD, hW, hsmooth, parametrizesOn_injOn ⟨hD, hsmooth, hinj, hemb, W, hW, himage⟩,
    by rw [himage, inter_comm], ?_, hinj⟩
  intro K hK hKW
  set f : D → Space amb := fun b => chart b
  have hK' : IsCompact (K ∩ S) := hK.inter_right hS.isClosed
  have hrange : K ∩ S ⊆ range f := by
    rintro y ⟨hyK, hyS⟩
    have : y ∈ chart '' D := by rw [himage]; exact ⟨hyS, hKW hyK⟩
    obtain ⟨b, hb, rfl⟩ := this
    exact ⟨⟨b, hb⟩, rfl⟩
  have hc : IsCompact (f ⁻¹' (K ∩ S)) := hemb.isInducing.isCompact_preimage' hK' hrange
  have heq : D ∩ chart ⁻¹' K = Subtype.val '' (f ⁻¹' (K ∩ S)) := by
    ext b
    constructor
    · rintro ⟨hb, hbK⟩
      refine ⟨⟨b, hb⟩, ⟨hbK, ?_⟩, rfl⟩
      have : chart b ∈ chart '' D := mem_image_of_mem _ hb
      rw [himage] at this
      exact this.1
    · rintro ⟨⟨b, hb⟩, ⟨hbK, _⟩, rfl⟩
      exact ⟨hb, hbK⟩
  rw [heq]
  exact hc.image continuous_subtype_val

theorem patch_isLocalParametrization {S : Set (Space amb)} (hS : IsCompact S)
    {patch : Patch d amb} {point : Space amb} (h : patch.At S point) :
    ∃ D W, patch.base ∈ D ∧ point ∈ W ∧ IsOpen W ∧ patch.chart '' D = S ∩ W ∧
      ParametrizesOn S patch.chart D ∧ IsLocalParametrization ⊤ S D W patch.chart := by
  obtain ⟨hpt, D, hbD, hpar⟩ := h
  obtain ⟨W, hW, himage, hloc⟩ := parametrizesOn_isLocalParametrization hS hpar
  have hmem : point ∈ S ∩ W := by
    rw [← himage, ← hpt]; exact mem_image_of_mem _ hbD
  exact ⟨D, W, hbD, hmem.2, hW, himage, hpar, hloc⟩

theorem regular_isEuclideanSubmanifold {S : Set (Space amb)} (hS : IsCompact S)
    (hreg : Regular d S) : IsEuclideanSubmanifold (E := Space d) ⊤ S := by
  refine ⟨le_top, fun y hy => ?_⟩
  obtain ⟨patch, hpatch⟩ := hreg y hy
  obtain ⟨D, W, _, hyW, _, _, _, hloc⟩ := patch_isLocalParametrization hS hpatch
  exact ⟨D, W, patch.chart, hyW, hloc⟩

theorem isEuclideanSubmanifold_mono {r s : ℕ∞} {S : Set (Space amb)}
    (h : IsEuclideanSubmanifold (E := Space d) r S) (h1 : 1 ≤ s) (hsr : s ≤ r) :
    IsEuclideanSubmanifold (E := Space d) s S := by
  refine ⟨h1, fun y hy => ?_⟩
  obtain ⟨V, W, φ, hyW, hV, hW, hφ, hinj, himg, hprop, hder⟩ := h.2 y hy
  exact ⟨V, W, φ, hyW, hV, hW, hφ.of_le (by exact_mod_cast hsr), hinj, himg, hprop, hder⟩

theorem inSpace_isCompact {surface : Set (Cartan.Sphere (d + 1))} (h : IsCompact surface) :
    IsCompact (inSpace surface) :=
  h.image continuous_subtype_val

theorem norm_of_mem_inSpace {surface : Set (Cartan.Sphere (d + 1))} {y : Space (d + 2)}
    (hy : y ∈ inSpace surface) : ‖y‖ = 1 := by
  obtain ⟨p, _, rfl⟩ := hy
  simp

theorem closedSurface_isEuclidean {surface : Set (Cartan.Sphere (d + 1))}
    (h : ClosedSurface d surface) :
    IsEuclideanSubmanifold (E := Space d) ⊤ (inSpace surface) :=
  regular_isEuclideanSubmanifold (inSpace_isCompact h.2.1) h.2.2

/-! ### Measures -/

/-- The ratio between the Euclidean-normalized Hausdorff measure and Mathlib's Hausdorff measure. -/
def hFactor (d : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]

theorem hFactor_ne_zero (d : ℕ) : hFactor d ≠ 0 :=
  Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d

theorem hFactor_pos (d : ℕ) : 0 < (hFactor d : ℝ) := by
  have := hFactor_ne_zero d
  positivity

theorem muHE_eq (d : ℕ) {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[d] : Measure X) = hFactor d • μH[d] :=
  Measure.euclideanHausdorffMeasure_def d

theorem muH_sphere_image (m : ℕ) (d : ℝ) (hd : 0 ≤ d) (s : Set (Cartan.Sphere m)) :
    μH[d] s = μH[d] (Subtype.val '' s : Set (Space (m + 1))) :=
  ((isometry_subtype_coe).hausdorffMeasure_image (Or.inl hd) s).symm

theorem muHE_toReal_eq (d : ℕ) (s : Set (Space amb)) :
    ((μHE[d] : Measure (Space amb)) s).toReal = (hFactor d : ℝ) * ((μH[d] : Measure (Space amb)) s).toReal := by
  rw [muHE_eq d, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
  simp

theorem setIntegral_sphere_eq (m : ℕ) (d : ℝ) (hd : 0 ≤ d) (s : Set (Cartan.Sphere m))
    (g : Space (m + 1) → ℝ) :
    ∫ p in s, g p.val ∂(μH[d] : Measure (Cartan.Sphere m)) =
      ∫ y in Subtype.val '' s, g y ∂(μH[d] : Measure (Space (m + 1))) := by
  have hemb : MeasurableEmbedding (Subtype.val : Cartan.Sphere m → Space (m + 1)) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hmap : Measure.map (Subtype.val : Cartan.Sphere m → Space (m + 1)) μH[d] =
      (μH[d] : Measure (Space (m + 1))).restrict (range Subtype.val) :=
    (isometry_subtype_coe).map_hausdorffMeasure (Or.inl hd)
  calc ∫ p in s, g p.val ∂(μH[d] : Measure (Cartan.Sphere m))
      = ∫ p in Subtype.val ⁻¹' (Subtype.val '' s), g p.val ∂(μH[d] : Measure (Cartan.Sphere m)) := by
        rw [preimage_image_eq _ Subtype.val_injective]
    _ = ∫ y in Subtype.val '' s, g y ∂(Measure.map (Subtype.val : Cartan.Sphere m → Space (m + 1))
          μH[d]) := (hemb.setIntegral_map _ _).symm
    _ = _ := by
        rw [hmap, Measure.restrict_restrict' hemb.measurableSet_range,
          inter_eq_left.2 (image_subset_range _ _)]

theorem setIntegral_muHE_eq (d : ℕ) (s : Set (Space amb)) (g : Space amb → ℝ) :
    ∫ y in s, g y ∂(μHE[d] : Measure (Space amb)) =
      (hFactor d : ℝ) * ∫ y in s, g y ∂(μH[d] : Measure (Space amb)) := by
  rw [muHE_eq d, Measure.restrict_smul, integral_smul_nnreal_measure]
  rfl

theorem integral_subtype_eq_setIntegral {M : Set (Space amb)} (hM : MeasurableSet M) (d : ℕ)
    (g : Space amb → ℝ) :
    ∫ y : M, g y.1 ∂((μHE[d] : Measure (Space amb)).comap Subtype.val) =
      ∫ y in M, g y ∂(μHE[d] : Measure (Space amb)) :=
  integral_subtype_comap hM g

end Cartan.RoundVar
