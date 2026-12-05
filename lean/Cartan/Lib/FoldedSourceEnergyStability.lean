import Cartan.Lib.FittedPhysicalEnergyBudget
import Cartan.Lib.FoldedSourceContinuousDensity
import Cartan.Lib.FoldedSourceDensityCollars

noncomputable section

open Set Filter Function Topology MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedSourceEnergyStability

open Folded SharpContinuation FoldedCenterPreparation FoldedSourceTraceJets FoldedRowBanachParameter
open FoldedSourceTraceWall FoldedRadialRowCollars FittedPhysicalEnergyBudget

private def extension (data : MovingData) (dim : ℕ) (arg : Joint) :=
  3 / (√(parameter dim))^5 * (physicalGeometry dim (ray data (parameter dim) arg.1.1) arg.1.2 arg.2).density *
    (FoldedSourceContinuousDensity.extended data dim arg)^2

private theorem extension_eq (data : MovingData) (dim : ℕ) {arg : Joint} (hl : arg.2 ≠ wall) :
    extension data dim arg = sourceLoad dim (roundSection data (rowsAt data (parameter dim) arg.1.1)) arg.1.2 arg.2 := by
  rw [extension,FoldedSourceContinuousDensity.equals_density data dim hl]; rfl

private theorem extension_cont {data : MovingData} {dim : ℕ} (hp : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) {site : Site} (hb : site.1 ∈ band) (hl : site.2 ∈ half) :
    ContinuousAt (extension data dim) (((0:Parameter),site.1),site.2) := by
  let arg : Joint := (((0:Parameter),site.1),site.2)
  let family := ray data (parameter dim)
  have reg : ContDiffAt ℝ 2 (joined family) arg := ray_regular hp tube hb
  have vel (index : Fin 2) : ContinuousAt (joined (rate index family)) arg := (partial_regular (order := 1) reg index).continuousAt
  have gram (i j : Fin 2) : ContinuousAt (fun p => ⟪joined (rate i family) p,joined (rate j family) p⟫_ℝ) arg := (vel i).inner (vel j)
  have area : ContinuousAt (fun p : Joint => √((physicalGeometry dim (family p.1.1) p.1.2 p.2).metric.det)) arg := by
    simp only [physicalGeometry,Matrix.det_fin_two,Matrix.of_apply]
    exact (((gram 0 0).mul (gram 1 1)).sub ((gram 0 1).mul (gram 1 0))).sqrt
  have slot (index : Fin 4) := ((contDiffAt_piLp 2).mp reg index).continuousAt
  have gaps : ContinuousAt (fun p : Joint => ∏ index, gap (joined family p).ofLp index) arg := by
    simp only [Fin.prod_univ_three,gap,Matrix.cons_val]
    exact (((slot 0).mul ((slot 0).add (continuousAt_const.mul (slot 1)))).mul ((slot 0).sub (continuousAt_const.mul (slot 1))))
  exact (continuousAt_const.mul ((area.mul gaps).mul ((slot 2).pow (dim-1)))).mul
    ((FoldedSourceContinuousDensity.extended_continuousAt hp tube hb hl).pow 2)

private theorem cap_area {data : MovingData} {rows original : BandRows} (caps : SmoothCapRows original rows)
    {site : Site} (hc : InCap (sin site.1^2)) (param : ℝ) (dim : ℕ) :
    (physicalGeometry dim (dilatedSection param (roundSection data rows)) site.1 site.2).density =
      (physicalGeometry dim (dilatedSection param (roundSection data original)) site.1 site.2).density := by
  let actual := dilatedSection param (roundSection data rows)
  let fitted := dilatedSection param (roundSection data original)
  have radial : ContinuousAt (fun arg : Site => sin arg.1^2) site := by fun_prop
  have c := (native_closed_continuous (FoldedBufferRadialRecovery.radius_mem site.1)).comp (f := fun arg : Site => sin arg.1^2) radial
  have near : ∀ᶠ arg : Site in 𝓝 site, InCap (sin arg.1^2) := by
    rcases hc with lo | hi
    · exact (c.eventually_lt continuousAt_const lo).mono fun _ h => Or.inl h
    · exact (continuousAt_const.eventually_lt c hi).mono fun _ h => Or.inr h
  have same : uncurry actual =ᶠ[𝓝 site] uncurry fitted := by
    filter_upwards [near] with arg h
    have eqn := SquareRoundSpatialModel.round_congr (data := data) arg.1 arg.2 (fun band => (caps band).2 _
      (native_closed_mem (FoldedBufferRadialRecovery.radius_mem arg.1)) (h.imp LT.lt.le LT.lt.le))
    change dilatedSection param _ _ _ = dilatedSection param _ _ _
    simp only [dilatedSection,eqn]
  have ax (index : Fin 2) : derivAxis index actual site.1 site.2 = derivAxis index fitted site.1 site.2 :=
    (FoldedHessianMeridianJet.axis_germ same index).self_of_nhds
  change (physicalGeometry dim actual site.1 site.2).density = (physicalGeometry dim fitted site.1 site.2).density
  simp only [physicalGeometry,ax,show actual site.1 site.2 = fitted site.1 site.2 from same.self_of_nhds]

private def compactRegion := middle ∩ (univ ×ˢ half)

theorem fine_source_load (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    {error : ℝ} (he : 0 < error) : FineCenters moving dim (fun rows _ => ∀ beta label, interior beta label →
      |sourceLoad dim (roundSection moving rows) beta label - sourceLoad dim (roundSection moving (fittedRows moving (parameter dim))) beta label| ≤ error) := by
  let param := parameter dim
  have hp : 0 < param := (AxialLinkJacobian.physical_scale_bounds (dim := dim) (by omega)).1
  let sample := fun (change : Parameter) (site : Site) => extension moving dim ((change,SquareRadialSelector.beta site.1),site.2)
  have compact : IsCompact compactRegion := middle_compact.inter_right (isClosed_univ.prod isClosed_Icc)
  have estimate : ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ compactRegion, |sample change site-sample 0 site| < error := by
    apply compact.eventually_forall_of_forall_eventually
    intro site member
    have hr := middle_interior member.1.1
    have angle : SquareRadialSelector.beta site.1 ∈ band := ⟨arcsin_pos.mpr (sqrt_pos.mpr hr.1),arcsin_lt_pi_div_two.mpr
      (by nlinarith [sq_sqrt hr.1.le,hr.2,sqrt_nonneg site.1])⟩
    let actual := fun arg : Parameter × Site => ((arg.1,SquareRadialSelector.beta arg.2.1),arg.2.2)
    let fitted := fun arg : Parameter × Site => (((0:Parameter),SquareRadialSelector.beta arg.2.1),arg.2.2)
    have ca : Continuous actual := by dsimp [actual,SquareRadialSelector.beta]; fun_prop
    have cf : Continuous fitted := by dsimp [fitted,SquareRadialSelector.beta]; fun_prop
    have cs := extension_cont (site := (SquareRadialSelector.beta site.1,site.2)) hp tube angle member.2.2
    have cont := ((cs.comp (f := actual) (ca.continuousAt (x := (0,site)))).sub (cs.comp (f := fitted) (cf.continuousAt (x := (0,site))))).abs
    exact cont.eventually_lt continuousAt_const (by simpa only [actual,fitted,Pi.sub_apply,comp_apply,sub_self,abs_zero] using he)
  obtain ⟨radius,pos,valid⟩ := Metric.eventually_nhds_iff.mp estimate
  refine ⟨radius/2,half_pos pos,?_⟩
  intro rows force ready beta label inside
  let original := fittedRows moving param
  have caps : SmoothCapRows original rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  by_cases hc : InCap (sin beta^2)
  · simp only [sourceLoad,cap_area (data := moving) (site := (beta,label)) caps hc (parameter dim) dim,
      FoldedSourceDensityCollars.cap_density (data := moving) (site := (beta,label)) caps hc dim,original,param,sub_self,abs_zero,he.le]
  obtain ⟨change,size,reps⟩ := represents_rows (data := moving) (param := param) (half_pos pos) caps (fun band => (ready.1 band).2.2)
  have eqn : roundSection moving (rowsAt moving param change) = roundSection moving rows :=
    funext fun angle => funext fun label => SquareRoundSpatialModel.round_model_eq reps angle label
  have mem : (sin beta^2,label) ∈ compactRegion := ⟨middle_of_not_cap (FoldedBufferRadialRecovery.radius_mem beta)
    (half_signed (Ioo_subset_Icc_self inside.2)) hc,trivial,Ioo_subset_Icc_self inside.2⟩
  have close := (valid (y := change) (by rw [dist_zero_right]; exact size.trans_lt (half_lt_self pos)) _ mem).le
  change |extension moving dim ((change,SquareRadialSelector.beta (sin beta^2)),label) -
    extension moving dim ((0,SquareRadialSelector.beta (sin beta^2)),label)| ≤ error at close
  rw [show SquareRadialSelector.beta (sin beta^2) = beta from FoldedBufferRadialRecovery.beta_of_radius (Ioo_subset_Icc_self inside.1),
    extension_eq moving dim inside.2.2.ne,extension_eq moving dim (arg := ((0,beta),label)) inside.2.2.ne] at close
  change |sourceLoad dim (roundSection moving (rowsAt moving param change)) beta label - sourceLoad dim (roundSection moving (rowsAt moving param 0)) beta label| ≤ error at close
  simpa only [eqn,rowsAt,model_zero] using close

end Cartan.FoldedSourceEnergyStability
