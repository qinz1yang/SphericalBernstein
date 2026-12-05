import Cartan.Lib.AngularResidualChartRate
import Cartan.Proof.cartan_binding_oriented_graph_trace_change
import Cartan.Lib.FoldedMeridianCofactor

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.MeridianResidualTwoJet

open Round Angular BindingTraceCoordinateJets

abbrev SpatialJet (dim amb : ℕ) := Vec amb × (Fin dim → Vec amb) × (Fin dim → Fin dim → Vec amb)

def spatialJet {dim amb : ℕ} (chart : Vec dim → Vec amb) (base : Vec dim) : SpatialJet dim amb :=
  (chart base, first chart base, second chart base)

theorem second_time_jet {dim amb : ℕ} {family : Parameter dim → Vec amb} {base : Vec dim}
    (near : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ family arg) (row col : Fin dim) :
    HasDerivAt (fun time => second (slice family time) base row col)
      (second (slice (velocity family) 0) base row col) 0 := by
  let column := dAlong family (spaceAxis col)
  have smooth := near.self_of_nhds
  have columnReg : ContDiffAt ℝ ∞ column (0, base) := contDiffAt_dAlong smooth _
  have rate := AngularResidualChartRate.first_time_jet columnReg row
  have equal : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), first (slice family arg.1) arg.2 col = column arg :=
    near.mono fun arg reg => first_eq_dAlong (reg.differentiableAt (by simp)) col
  obtain ⟨times, timesNear, sites, sitesNear, box⟩ := mem_nhds_prod_iff.mp equal
  have columnGerm (time : ℝ) (ht : time ∈ times) : (fun site => first (slice family time) site col) =ᶠ[𝓝 base] slice column time :=
    eventually_of_mem sitesNear fun site hx => @box (time, site) ⟨ht, hx⟩
  have velocityGerm : slice (velocity column) 0 =ᶠ[𝓝 base] fun site => first (slice (velocity family) 0) site col := by
    have nearReg := (continuousAt_const.prodMk (continuousAt_id (x := base)) :
      ContinuousAt (fun site : Vec dim => ((0 : ℝ), site)) base).tendsto.eventually near
    filter_upwards [sitesNear, nearReg] with site hx hs
    have equalTime : (fun time => column (time, site)) =ᶠ[𝓝 0] fun time => first (slice family time) site col :=
      eventually_of_mem timesNear fun time ht => (@box (time, site) ⟨ht, hx⟩).symm
    exact equalTime.deriv_eq.trans (AngularResidualChartRate.first_time_jet hs col).deriv
  apply (rate.congr_of_eventuallyEq (eventually_of_mem timesNear fun time ht => PatchJets.first_congr (columnGerm time ht) row)).congr_deriv
  exact PatchJets.first_congr velocityGerm row

theorem spatialJet_rate {dim amb : ℕ} {family : Parameter dim → Vec amb} {base : Vec dim}
    (near : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ family arg) :
    HasDerivAt (fun time => spatialJet (slice family time) base)
      (spatialJet (slice (velocity family) 0) base) 0 := by
  have val : DifferentiableAt ℝ (fun time => family (time, base)) 0 :=
    (near.self_of_nhds.differentiableAt (by simp)).comp 0 (differentiableAt_id.prodMk (differentiableAt_const base))
  exact val.hasDerivAt.prodMk ((hasDerivAt_pi.mpr (AngularResidualChartRate.first_time_jet near.self_of_nhds)).prodMk
    (hasDerivAt_pi.mpr fun row => hasDerivAt_pi.mpr fun col => second_time_jet near row col))

theorem spatialJet_congr {dim amb : ℕ} {left right : Vec dim → Vec amb} {base : Vec dim}
    (agree : left =ᶠ[𝓝 base] right) : spatialJet left base = spatialJet right base :=
  Prod.ext agree.self_of_nhds (Prod.ext (funext (PatchJets.first_congr agree)) (funext fun row => funext (PatchJets.second_congr agree row)))

def jetNormal (data : SpatialJet 2 4) : Vec 4 :=
  direction (FoldedMeridianCofactor.areaNormal data.1 (data.2.1 0) (data.2.1 1))

def traceOnJet (dim : ℕ) (data : SpatialJet 2 4) : ℝ :=
  let normal := jetNormal data
  let gram := Matrix.gram ℝ data.2.1
  let form : SqMat 2 := fun row col => ⟪data.2.2 row col, normal⟫_ℝ
  BindingOrientedGraphTrace.totalTrace dim data.1 normal ((gram⁻¹ * form).trace)

theorem trace_on_jet (dim : ℕ) {chart : Vec 2 → Vec 4} {base : Vec 2} (smooth : ContDiffAt ℝ 2 chart base) :
    (physicalGeometry dim (slices chart) (base 0) (base 1)).trace = traceOnJet dim (spatialJet chart base) :=
  BindingOrientedGraphTrace.trace_slices dim smooth

theorem traceOnJet_smooth (dim : ℕ) {data : SpatialJet 2 4}
    (cofactor : FoldedMeridianCofactor.areaNormal data.1 (data.2.1 0) (data.2.1 1) ≠ 0)
    (metricDet : (Matrix.gram ℝ data.2.1).det ≠ 0) (gaps : ∀ index, gap data.1.ofLp index ≠ 0)
    (axial : data.1 2 ≠ 0) : ContDiffAt ℝ ∞ (traceOnJet dim) data := by
  have column (index : Fin 2) : ContDiffAt ℝ ∞ (fun arg : SpatialJet 2 4 => arg.2.1 index) data := by fun_prop
  have normal : ContDiffAt ℝ ∞ jetNormal data := FoldedRoundSectionRegularity.direction_smooth
    (FoldedMeridianCofactor.area_smooth contDiffAt_fst (column 0) (column 1)) cofactor
  have gram (row col : Fin 2) : ContDiffAt ℝ ∞ (fun arg : SpatialJet 2 4 => Matrix.gram ℝ arg.2.1 row col) data :=
    (column row).inner ℝ (column col)
  have gapReg (index : Fin 3) : ContDiff ℝ ∞ (fun vec : Vec 4 => gap vec.ofLp index) := by
    fin_cases index
    · change ContDiff ℝ ∞ (fun vec : Vec 4 => vec 0); fun_prop
    · change ContDiff ℝ ∞ (fun vec : Vec 4 => vec 0 + Real.sqrt 3 * vec 1); fun_prop
    · change ContDiff ℝ ∞ (fun vec : Vec 4 => vec 0 - Real.sqrt 3 * vec 1); fun_prop
  unfold traceOnJet BindingOrientedGraphTrace.totalTrace
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · change ContDiffAt ℝ ∞ (fun arg : SpatialJet 2 4 => ∑ row, ∑ col, (Matrix.gram ℝ arg.2.1)⁻¹ row col *
        ⟪arg.2.2 col row, jetNormal arg⟫_ℝ) data
      apply ContDiffAt.sum; intro row _; apply ContDiffAt.sum; intro col _
      exact (Angular.contDiffAt_coordinateInv gram metricDet row col).mul ((by fun_prop :
        ContDiffAt ℝ ∞ (fun arg : SpatialJet 2 4 => arg.2.2 col row) data).inner ℝ normal)
    · apply ContDiffAt.sum; intro index _
      exact (((gapReg index).contDiffAt.comp data normal).div ((gapReg index).contDiffAt.comp data contDiffAt_fst) (gaps index)).neg
  · exact contDiffAt_const.mul (((contDiffAt_piLp 2).mp normal 2).neg.div (by fun_prop) axial)

end Cartan.MeridianResidualTwoJet
