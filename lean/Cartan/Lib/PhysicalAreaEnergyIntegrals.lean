import Cartan.Lib.PhysicalAreaVariationData
import Cartan.Proof.angular_forcing_weighted_cauchy

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalAreaEnergyIntegrals

open PhysicalAreaChamberJets PhysicalAreaChamberMeasure PhysicalDistanceMassForms PhysicalDistanceHomotopy
open PhysicalChamberForms PhysicalAreaSpatialRegularity PhysicalAreaVariationData

structure BoundedMeasurable (field : Site → ℝ) : Prop where
  meas : Measurable field
  bound : ∃ cap : ℝ, ∀ site, ‖field site‖ ≤ cap

theorem BoundedMeasurable.mul {left right : Site → ℝ} (hl : BoundedMeasurable left) (hr : BoundedMeasurable right) :
    BoundedMeasurable (fun site => left site * right site) := by
  obtain ⟨lc, hleft⟩ := hl.bound
  obtain ⟨rc, hright⟩ := hr.bound
  refine ⟨hl.meas.mul hr.meas, lc * rc, fun site => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hleft site) (hright site) (norm_nonneg _) ((norm_nonneg _).trans (hleft site))

theorem BoundedMeasurable.square {field : Site → ℝ} (good : BoundedMeasurable field) :
    BoundedMeasurable (fun site => field site ^ 2) := by simpa only [pow_two] using good.mul good

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} (data : Data dim center)

def dirichlet (test : SignedHeight dim center) (site : Site) :=
  quadratic (geometry dim center site.1.1 site.1.2).metric⁻¹ (sectionJet dim center test.val site.1.1 site.1.2)

def potentialTerm (test : SignedHeight dim center) (site : Site) := potential dim center site * scalar test site ^ 2

include data

theorem dirichlet_eq (test : SignedHeight dim center) (site : Site) :
    ‖(data.jet site test).2‖ ^ 2 = dirichlet test site := (data.agrees _ _ site.2).2.2.1 _

theorem potential_eq (test : SignedHeight dim center) (site : Site) :
    fiberPotential (data.curv site) * (data.jet site test).1 ^ 2 = potentialTerm test site :=
  congrArg (· * scalar test site ^ 2) (data.agrees _ _ site.2).1

theorem dirichlet_good (test : SignedHeight dim center) : BoundedMeasurable (dirichlet test) := by
  obtain ⟨cap, _, hc⟩ := data.jet_bound test
  constructor
  · have inverse : Continuous (fun site : Site => (geometry dim center site.1.1 site.1.2).metric⁻¹) :=
      continuousOn_iff_continuous_domRestrict.mp data.bounds.regular.2.1
    have jetC (index : Fin 2) : Continuous (fun site : Site => sectionJet dim center test.val site.1.1 site.1.2 index) :=
      axis_continuous (scalar_regular data.tube test) index
    have entry (row col : Fin 2) := continuous_pi_iff.mp (continuous_pi_iff.mp inverse row) col
    exact (continuous_finsetSum Finset.univ (fun row _ => (jetC row).mul (continuous_finsetSum Finset.univ
      (fun col _ => (entry row col).mul (jetC col))))).measurable
  · refine ⟨cap ^ 2, fun site => ?_⟩
    rw [← dirichlet_eq data, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (hc site)) _

theorem scalar_good (test : SignedHeight dim center) : BoundedMeasurable (scalar test) := by
  obtain ⟨cap, _, hcap⟩ := data.jet_bound test
  exact ⟨(scalar_continuous data.tube test).measurable, cap, fun site => (norm_fst_le (data.jet site test)).trans (hcap site)⟩

theorem trace_good : BoundedMeasurable (trace dim center) := by
  refine ⟨trace_measurable data.tube data.bounds, 1 / 10 ^ 8, fun site => ?_⟩
  have bound := (fiber_caps data.agrees data.bounds site).2
  change |fiberTrace (data.model.curv _ _)| ≤ _ at bound
  rw [(data.agrees _ _ site.2).2.1] at bound
  exact bound

theorem potential_good (test : SignedHeight dim center) : BoundedMeasurable (potentialTerm test) := by
  have positive (site : Site) : 0 ≤ potential dim center site :=
    (Nat.cast_nonneg _).trans (data.bounds.curvature _ _ site.2).1
  have pot : BoundedMeasurable (potential dim center) := by
    refine ⟨(continuousOn_iff_continuous_domRestrict.mp data.bounds.regular.2.2).measurable, 4393, fun site => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (positive site)]
    exact (data.bounds.curvature _ _ site.2).2.1.trans (by split <;> norm_num)
  exact pot.mul (scalar_good data test).square

theorem energy_integrals (test : SignedHeight dim center) :
    gradientEnergy test = (∫ site, dirichlet test site ∂measure dim center) ∧
    potentialEnergy test = (∫ site, potentialTerm test site ∂measure dim center) :=
  ⟨weightedIntegral_eq data.bounds _ (dirichlet_good data test).meas (dirichlet_good data test).bound,
    weightedIntegral_eq data.bounds _ (potential_good data test).meas (potential_good data test).bound⟩

theorem trace_integral (test : SignedHeight dim center) :
    traceLoad test = ∫ site, trace dim center site * scalar test site ∂measure dim center :=
  let good := (trace_good data).mul (scalar_good data test)
  weightedIntegral_eq data.bounds _ good.meas good.bound

theorem mass_integral (test : SignedHeight dim center) :
    massPair test test = ∫ site, scalar test site ^ 2 ∂measure dim center := by
  simp only [pow_two]
  have good := (scalar_good data test).mul (scalar_good data test)
  exact weightedIntegral_eq data.bounds _ good.meas good.bound

theorem trace_load_bound (test : SignedHeight dim center) :
    |traceLoad test| ≤ traceBound dim * Real.sqrt (massPair test test) := by
  letI := finite_measure data.bounds
  have hg := (trace_good data).square
  have hv := (scalar_good data test).square
  have traceLt : (∫ site, trace dim center site ^ 2 ∂measure dim center) < traceBound dim ^ 2 := by
    have convertTrace := weightedIntegral_eq data.bounds (fun beta label => (geometry dim center beta label).trace ^ 2) hg.meas hg.bound
    exact convertTrace.symm.trans_lt data.bounds.traceSquare
  have cauchy := Proof.AngularForcingWeightedCauchyAux.sq_integral_le_of_sq_le_mul
    (μ := measure dim center) (G := fun site => trace dim center site * scalar test site)
    (bounded_integrable hg.meas hg.bound) (bounded_integrable hv.meas hv.bound)
    (ae_of_all _ fun site => sq_nonneg _) (ae_of_all _ fun site => sq_nonneg _)
    (ae_of_all _ fun site => (mul_pow ..).le)
  have massNonneg : 0 ≤ massPair test test := by rw [mass_integral data]; exact integral_nonneg fun _ => sq_nonneg _
  have boundNonneg : 0 ≤ traceBound dim := by unfold traceBound; split <;> norm_num
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg boundNonneg (Real.sqrt_nonneg _))).mp
  rw [sq_abs, trace_integral data, mul_pow, Real.sq_sqrt massNonneg, mass_integral data]
  exact cauchy.trans (mul_le_mul_of_nonneg_right traceLt.le (integral_nonneg fun _ => sq_nonneg _))

end Cartan.PhysicalAreaEnergyIntegrals
