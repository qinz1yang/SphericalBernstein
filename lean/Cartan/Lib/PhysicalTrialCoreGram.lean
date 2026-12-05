import Cartan.Lib.PhysicalTrialCoreMajorant

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.PhysicalTrialCoreGram

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalTrialCoreFunctions
open PhysicalTrialCoreMajorant PhysicalTrialEnergyComparison PhysicalTrialPlaneAlgebra

theorem gram_convergence {dim : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter} (hs : 0 < (center.baseStretch : ℝ))
    (bounds : ChamberBounds dim center) (coeff offset : ℝ) (first second : Fin 2) :
    let smooth := fun slot => testSeq center.baseStretch (trialSamples dim slot)
    let entry := fun index => pair dim center coeff offset (smooth first index) (smooth second index)
    (∀ index, Integrable (entry index) rectangle) ∧
      Tendsto (fun index => integral (entry index)) atTop (𝓝 (physicalTrialGram dim center coeff offset first second)) := by
  let firstRow := trialSamples dim first
  let secondRow := trialSamples dim second
  let smooth := fun slot => testSeq center.baseStretch (trialSamples dim slot)
  let entry := fun index => pair dim center coeff offset (smooth first index) (smooth second index)
  let limit := pair dim center coeff offset (target center.baseStretch firstRow) (target center.baseStretch secondRow)
  obtain ⟨factor, hfactor, hpair⟩ := pair_le_source dim_ge bounds coeff offset
  obtain ⟨majF, hiF, hF⟩ := sequence_majorant dim_ge hs firstRow
  obtain ⟨majS, hiS, hS⟩ := sequence_majorant dim_ge hs secondRow
  let major := fun p => factor * (majF p + majS p)
  have hi : Integrable major rectangle := (hiF.add hiS).const_mul factor
  have hbound (index : ℕ) : ∀ᵐ p ∂rectangle, ‖entry index p‖ ≤ major p := by
    filter_upwards [ae_interior] with p hp
    exact (hpair _ _ p hp).trans (mul_le_mul_of_nonneg_left (add_le_add (hF index p hp) (hS index p hp)) hfactor)
  have hmeas (index : ℕ) : AEStronglyMeasurable (entry index) rectangle :=
    pair_measurable bounds coeff offset (testSeq_smooth hs _ index) (testSeq_smooth hs _ index)
  have heq : ∀ᵐ p ∂rectangle, ∀ᶠ index in atTop, entry index p = limit p :=
    pair_eventually center coeff offset hs firstRow secondRow
  have hlim : ∀ᵐ p ∂rectangle, Tendsto (fun index => entry index p) atTop (𝓝 (limit p)) :=
    heq.mono fun _ hp => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hp)
  have hli : Integrable limit rectangle := by
    apply hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    filter_upwards [heq, ae_all_iff.mpr hbound] with p hpeq hp
    obtain ⟨index, he⟩ := hpeq.exists
    rw [← he]; exact hp index
  have he : integral limit = physicalTrialGram dim center coeff offset first second := by
    rw [integral_eq hli]
    rfl
  change (∀ index, Integrable (entry index) rectangle) ∧ Tendsto (fun index => integral (entry index)) _ _
  exact ⟨fun index => hi.mono' (hmeas index) (hbound index), he ▸
    tendsto_integral_of_dominated_convergence major hmeas hi hbound hlim⟩

theorem negative_plane {dim : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter} (hs : 0 < (center.baseStretch : ℝ))
    (bounds : ChamberBounds dim center) (trials : physicalTrials dim center) (shifted : Bool) :
    Spectral.HasNegativePlane (form dim center (alpha shifted) (shift shifted)) 2 := by
  let test := fun slot index => testSeq center.baseStretch (trialSamples dim slot) index
  let entry := fun first second index => pair dim center (alpha shifted) (shift shifted) (test first index) (test second index)
  let gram := physicalTrialGram dim center (alpha shifted) (shift shifted)
  have conv (first second : Fin 2) : (∀ index, Integrable (entry first second index) rectangle) ∧
      Tendsto (fun index => integral (entry first second index)) atTop (𝓝 (gram first second)) :=
    gram_convergence dim_ge hs bounds _ _ first second
  have close (first second : Fin 2) : ∀ᶠ index in atTop,
      |integral (entry first second index) - gram first second| < 1 :=
    (Metric.tendsto_nhds.mp (conv first second).2) 1 zero_lt_one
  obtain ⟨index, hf, hm, hl⟩ := ((close 0 0).and ((close 1 0).and (close 1 1))).exists
  let core (slot : Fin 2) : tests := ⟨test slot index, testSeq_mem hs _ index⟩
  apply plane_of_approximate_entries trials shifted _ (combine (core 0) (core 1))
    (integral (entry 0 0 index)) (integral (entry 1 0 index)) (integral (entry 1 1 index))
  · exact form_combine (first := core 0) (second := core 1) (testSeq_smooth hs _ index) (testSeq_smooth hs _ index)
      ((conv 0 0).1 index) ((conv 1 0).1 index) ((conv 1 1).1 index)
  · exact ⟨hf, hm, hl⟩

end Cartan.PhysicalTrialCoreGram
