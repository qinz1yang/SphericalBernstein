import Cartan.Spec.folded_source_trace_density_row_stability
import Cartan.Lib.FoldedSourceContinuousDensity
import Cartan.Lib.FoldedSourceDensityCollars

noncomputable section

open Function Set Filter
open scoped Topology

namespace Cartan.Proof

set_option maxHeartbeats 1400000

open Folded FoldedCenterPreparation SharpContinuation FoldedRowBanachParameter FoldedRadialRowCollars
open FoldedSourceTraceJets FoldedSourceTraceWall FoldedSourceContinuousDensity FoldedBindingSourceLoad

private def halfMiddle : Set Site := middle ∩ (univ ×ˢ half)

private theorem middle_estimate {data : MovingData} {dim : ℕ} (positive : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) {error : ℝ} (he : 0 < error) :
    ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ halfMiddle,
      |extended data dim ((change,SquareRadialSelector.beta site.1),site.2) -
        extended data dim ((0,SquareRadialSelector.beta site.1),site.2)| < error := by
  have compact : IsCompact halfMiddle := middle_compact.inter_right (isClosed_univ.prod isClosed_Icc)
  apply compact.eventually_forall_of_forall_eventually (P := fun change site =>
    |extended data dim ((change,SquareRadialSelector.beta site.1),site.2) -
      extended data dim ((0,SquareRadialSelector.beta site.1),site.2)| < error)
  intro site member
  have hr := middle_interior member.1.1
  have angle : SquareRadialSelector.beta site.1 ∈ band :=
    ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hr.1), Real.arcsin_lt_pi_div_two.mpr
      (by nlinarith [Real.sq_sqrt hr.1.le, hr.2, Real.sqrt_nonneg site.1])⟩
  let actual := fun arg : Parameter × Site => ((arg.1,SquareRadialSelector.beta arg.2.1),arg.2.2)
  let reference := fun arg : Parameter × Site => (((0 : Parameter),SquareRadialSelector.beta arg.2.1),arg.2.2)
  have ac : Continuous actual := by dsimp [actual, SquareRadialSelector.beta]; fun_prop
  have fc : Continuous reference := by dsimp [reference, SquareRadialSelector.beta]; fun_prop
  have ec := extended_continuousAt (site := (SquareRadialSelector.beta site.1,site.2)) positive tube angle member.2.2
  have dc := ((ec.comp (f := actual) (ac.continuousAt (x := (0,site)))).sub
    (ec.comp (f := reference) (fc.continuousAt (x := (0,site))))).abs
  exact dc.eventually_lt continuousAt_const (by simpa only [actual, reference, Pi.sub_apply, comp_apply, sub_self, abs_zero] using he)

theorem folded_source_trace_density_row_stability : Cartan.Spec.folded_source_trace_density_row_stability := by
  intro data dim dimBound param tube error positive
  have hp : 0 < parameter dim := by
    unfold parameter
    have : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
    exact div_pos (by norm_num) (by linarith)
  obtain ⟨radius, hr, estimate⟩ := Metric.eventually_nhds_iff.mp (middle_estimate hp tube positive)
  refine ⟨radius / 2, half_pos hr, ?_⟩
  intro rows force ready
  dsimp only
  intro beta label inside
  let original := fittedRows data param
  have caps : SmoothCapRows original rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose original rows (radius / 2) := fun band => (ready.1 band).2.2
  change |density dim (roundSection data rows) beta label - density dim (roundSection data original) beta label| ≤ error
  by_cases cap : InCap (Real.sin beta ^ 2)
  · rw [FoldedSourceDensityCollars.cap_density (site := (beta,label)) caps cap dim, sub_self, abs_zero]
    exact positive.le
  obtain ⟨change, size, agrees⟩ := represents_rows (data := data) (param := param) (half_pos hr) caps close
  have eqn : roundSection data (rowsAt data param change) = roundSection data rows :=
    funext fun first => funext fun second => SquareRoundSpatialModel.round_model_eq agrees first second
  have readyChange := estimate (y := change) (by rw [dist_zero_right]; exact size.trans_lt (half_lt_self hr))
  have hm : (Real.sin beta ^ 2,label) ∈ halfMiddle := ⟨middle_of_not_cap (FoldedBufferRadialRecovery.radius_mem beta)
    (half_signed (Ioo_subset_Icc_self inside.2)) cap, trivial,Ioo_subset_Icc_self inside.2⟩
  have h := (readyChange (Real.sin beta ^ 2,label) hm).le
  have back := FoldedBufferRadialRecovery.beta_of_radius (Ioo_subset_Icc_self inside.1)
  change |extended data dim ((change,SquareRadialSelector.beta (Real.sin beta ^ 2)),label) -
    extended data dim ((0,SquareRadialSelector.beta (Real.sin beta ^ 2)),label)| ≤ error at h
  rw [show SquareRadialSelector.beta (Real.sin beta ^ 2) = beta from back,
    equals_density data dim (arg := ((change,beta),label)) inside.2.2.ne,
    equals_density data dim (arg := ((0,beta),label)) inside.2.2.ne] at h
  change |density dim (roundSection data (rowsAt data param change)) beta label -
    density dim (roundSection data (rowsAt data param 0)) beta label| ≤ error at h
  rw [eqn] at h
  simpa only [rowsAt, model_zero, original] using h

end Cartan.Proof
