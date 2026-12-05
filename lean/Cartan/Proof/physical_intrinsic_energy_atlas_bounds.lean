import Cartan.Spec.physical_intrinsic_energy_atlas_bounds
import Cartan.Lib.SchauderPatchIntrinsicEnergy

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore
open PhysicalSchauderAtlas SchauderAtlasIntrinsicGeometry SchauderIntrinsicEnergyDensity

theorem physical_intrinsic_energy_atlas_bounds : Cartan.Spec.physical_intrinsic_energy_atlas_bounds := by
  classical
  intro dim center atlas lower upper lowerPos upperPos compare
  let carrier := centerSet dim center
  let measure : Measure (Vec (dim + 6)) := μH[((dim + 4 : ℕ) : ℝ)]
  let patchSet (index : Fin atlas.count) (radius : ℝ) := (atlas.patch index).chart '' ball (dim + 4) radius
  let density (test : Test dim center) := surfaceDensity carrier test.val
  let mass (test : Test dim center) (piece : Set (Vec (dim + 6))) := ∫ point in piece, density test point ∂measure
  let chartEnergy (test : Test dim center) (index : Fin atlas.count) (radius : ℝ) :=
    ballEnergy radius (test.val ∘ (atlas.patch index).chart)
  have regular (test : Test dim center) : ContDiff ℝ 2 test.val :=
    (show SignedC2 dim center test.val from test.property).regular
  have densityNN (test : Test dim center) := surfaceDensity_nonneg carrier test.val
  have chartNN (test : Test dim center) (index : Fin atlas.count) (radius : ℝ) : 0 ≤ chartEnergy test index radius :=
    integral_nonneg (coordinateDensity_nonneg _)
  have intrinsic (test : Test dim center) : lower * mass test carrier ≤ energySq test ∧
      energySq test ≤ upper * mass test carrier := by
    simpa only [mass, density, measure, Nat.cast_add, Nat.cast_ofNat, PhysicalCenterHausdorffEnergy.centerIntegral,
      PhysicalCenterHausdorffEnergy.testDensity, surfaceDensity, carrier] using compare test
  have intCarrier (test : Test dim center) : IntegrableOn (density test) carrier measure :=
    (surfaceDensity_continuousOn atlas (regular test)).integrableOn_of_subset_isCompact (compact_carrier atlas)
      (compact_carrier atlas).measurableSet Subset.rfl (hausdorff_finite_carrier atlas).ne
  have localBounds (index : Fin atlas.count) : ∃ low high : ℝ, 0 < low ∧ 0 < high ∧ ∀ test : Test dim center,
      ∀ radius : ℝ, radius ≤ 2 → low * chartEnergy test index radius ≤ mass test (patchSet index radius) ∧
        mass test (patchSet index radius) ≤ high * chartEnergy test index radius := by
    obtain ⟨low, high, hl, hh, estimate⟩ := SchauderPatchIntrinsicEnergy.energy_comparison atlas (atlas.patch index)
    exact ⟨low, high, hl, hh, fun test => estimate (regular test)⟩
  choose low high lowPos highPos estimate using localBounds
  have restriction (index : Fin atlas.count) : ∃ bound : ℝ, 0 < bound ∧ ∀ test : Test dim center,
      chartEnergy test index 2 ≤ bound * energySq test := by
    have hpos := mul_pos lowerPos (lowPos index)
    refine ⟨(lower * low index)⁻¹, inv_pos.mpr hpos, ?_⟩
    intro test
    have sub : patchSet index 2 ⊆ carrier := image_subset_iff.mpr fun _ inside =>
      SchauderShortGraphPatchGeometry.chart_mem _ (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) inside)
    have massLe : mass test (patchSet index 2) ≤ mass test carrier :=
      setIntegral_mono_set (intCarrier test) (ae_of_all _ (densityNN test)) (Eventually.of_forall sub)
    have bound : (lower * low index) * chartEnergy test index 2 ≤ energySq test := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((estimate index test 2 le_rfl).1.trans massLe) lowerPos.le).trans (intrinsic test).1
    calc
      chartEnergy test index 2 = (lower * low index)⁻¹ * ((lower * low index) * chartEnergy test index 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (inv_pos.mpr hpos).le
  have cover : carrier = ⋃ index, patchSet index 1 := radius_one_cover atlas
  refine ⟨fun test => (mul_nonneg lowerPos.le (integral_nonneg (densityNN test))).trans (intrinsic test).1,
    ?_, restriction, ?_⟩
  · intro test zeroEnergy point member
    obtain ⟨index, coord, inside, rfl⟩ := mem_iUnion.mp (cover.subset member)
    obtain ⟨bound, _, estimateTwo⟩ := restriction index
    have vanishes : chartEnergy test index 2 = 0 := le_antisymm (by simpa [zeroEnergy] using estimateTwo test)
      (chartNN test index 2)
    have traceReg := (regular test).comp_contDiffOn ((atlas.patch index).regular.of_le (by decide : (2 : ℕ∞ω) ≤ 4))
    exact ballEnergy_eq_zero_trace traceReg vanishes ((Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) inside)
  · let total := 1 + ∑ index, high index
    have sumNN : 0 ≤ ∑ index, high index := Finset.sum_nonneg fun index _ => (highPos index).le
    have totalPos : 0 < total := by dsimp [total]; linarith
    have highLe (index : Fin atlas.count) : high index ≤ total := by
      have oneTerm := Finset.single_le_sum (fun other (_ : other ∈ Finset.univ) => (highPos other).le) (Finset.mem_univ index)
      dsimp [total]
      linarith
    refine ⟨upper * total, mul_pos upperPos totalPos, ?_⟩
    intro test
    have coverLe : mass test carrier ≤ ∑ index, mass test (patchSet index 1) := by
      have unionInt : IntegrableOn (density test) (⋃ index, patchSet index 1) measure := cover ▸ intCarrier test
      exact (congrArg (mass test) cover).le.trans
        (IntrinsicChartAreaIntegral.finite_cover_integral_le (fun index => patchSet index 1) (densityNN test) unionInt)
    have sumLe : (∑ index, mass test (patchSet index 1)) ≤ total * ∑ index, chartEnergy test index 1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun index _ => (estimate index test 1 (by norm_num)).2.trans
        (mul_le_mul_of_nonneg_right (highLe index) (chartNN test index 1))
    calc
      energySq test ≤ upper * mass test carrier := (intrinsic test).2
      _ ≤ upper * (total * ∑ index, chartEnergy test index 1) := mul_le_mul_of_nonneg_left (coverLe.trans sumLe) upperPos.le
      _ = _ := (mul_assoc ..).symm

end Cartan.Proof
