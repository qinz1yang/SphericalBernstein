import Cartan.Spec.folded_source_trace_density_row_stability
import Cartan.Spec.folded_trace_source_cap_localization
import Cartan.Spec.folded_trace_source_physical_family_c2
import Cartan.Spec.folded_trace_source_fitted_frame_rank
import Cartan.Spec.folded_trace_source_fitted_divided_gaps
import Cartan.Spec.folded_trace_source_cofactor_wall
import Cartan.Spec.folded_trace_divided_density_continuous

namespace Cartan.Glue

open Set Filter Topology Folded FoldedCenterPreparation FoldedRowBanachParameter
open FoldedMeridianWall FoldedSourceTraceExtension SharpContinuation FoldedBindingSourceLoad

private theorem compact_error {Base Site : Type*} [NormedAddCommGroup Base] [TopologicalSpace Site]
    (value : Base × Site → ℝ) {box : Set Site} (compactBox : IsCompact box)
    (joint : ∀ site ∈ box, ContinuousAt value (0, site)) {error : ℝ} (positive : 0 < error) :
    ∀ᶠ change : Base in 𝓝 0, ∀ site ∈ box, |value (change, site) - value (0, site)| ≤ error := by
  apply compactBox.eventually_forall_of_forall_eventually
  intro site member
  have atSite := joint site member
  have freeze : ContinuousAt (fun arg : Base × Site => ((0 : Base), arg.2)) (0, site) :=
    continuousAt_const.prodMk continuousAt_snd
  have atZero : ContinuousAt (fun arg : Base × Site => value (0, arg.2)) (0, site) :=
    atSite.comp (f := fun arg : Base × Site => ((0 : Base), arg.2)) (x := (0, site)) freeze
  have difference : ContinuousAt (fun arg : Base × Site => |value arg - value (0, arg.2)|)
      (0, site) := (atSite.sub atZero).abs
  have start : |value (0, site) - value (0, site)| < error := by simpa using positive
  exact (difference.eventually_lt (g := fun _ => error) continuousAt_const start).mono fun _ bound => bound.le

theorem folded_source_trace_density_row_stability :
    Cartan.Spec.folded_trace_source_cap_localization →
    Cartan.Spec.folded_trace_source_physical_family_c2 →
    Cartan.Spec.folded_trace_source_fitted_frame_rank →
    Cartan.Spec.folded_trace_source_fitted_divided_gaps →
    Cartan.Spec.folded_trace_source_cofactor_wall →
    Cartan.Spec.folded_trace_divided_density_continuous →
    Cartan.Spec.folded_source_trace_density_row_stability := by
  intro localize smooth frame gaps wallZeros resolve moving dim dimension
  dsimp only
  intro tube error positive
  let original := fittedRows moving (parameter dim)
  let family := physicalFamily moving dim
  let value := fun arg : Parameter × ℝ × ℝ => resolvedDensity dim (family arg.1) arg.2.1 arg.2.2
  obtain ⟨core, compactCore, interiorCore, onCaps⟩ := localize moving dim
  let box := core ×ˢ Icc (0 : ℝ) wallAngle
  have compactBox : IsCompact box := compactCore.prod isCompact_Icc
  have joint (site : ℝ × ℝ) (member : site ∈ box) : ContinuousAt value (0, site) := by
    have inside := interiorCore member.1
    obtain ⟨axis, independent⟩ := frame moving dim dimension tube site.1 inside site.2 member.2
    exact resolve Parameter dim family 0 site.1 site.2
      (smooth moving dim dimension tube site.1 inside site.2 member.2) axis independent
      (gaps moving dim dimension tube site.1 inside site.2 member.2)
      (fun change beta => wallZeros moving (parameter dim) (model original change) beta)
  have uniform := compact_error value compactBox joint positive
  obtain ⟨radius, radiusPos, uniformAt⟩ := Metric.eventually_nhds_iff.mp uniform
  refine ⟨radius / 2, half_pos radiusPos, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows original rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose original rows (radius / 2) := fun band => (ready.1 band).2.2
  obtain ⟨change, normBound, represented⟩ := represents_rows (half_pos radiusPos) caps close
  have same : roundSection moving (model original change) = roundSection moving rows :=
    funext fun beta => funext fun label => SquareRoundSpatialModel.round_model_eq represented beta label
  change ∀ beta label, interior beta label →
    |density dim (roundSection moving rows) beta label - density dim (roundSection moving original) beta label| ≤ error
  intro beta label inside
  by_cases member : beta ∈ core
  · have small : dist change 0 < radius := by
      rw [dist_zero_right]
      exact normBound.trans_lt (half_lt_self radiusPos)
    have bound := uniformAt (y := change) small (beta, label) ⟨member, Ioo_subset_Icc_self inside.2⟩
    have agree (perturbation : Parameter) : value (perturbation, beta, label) =
        density dim (roundSection moving (model original perturbation)) beta label :=
      resolvedDensity_dilated dim _ beta label inside.2.2.ne
    rw [agree change, agree 0, model_zero, same] at bound
    exact bound
  · rw [onCaps rows caps beta label inside member, sub_self, abs_zero]
    exact positive.le

end Cartan.Glue
