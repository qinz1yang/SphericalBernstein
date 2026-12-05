import Cartan.Lib.FoldedCayleyCompactMeridian
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedTubeDualCoordinate
import Cartan.Lib.FoldedBufferRadialRecovery

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedCayleyMeridianComparison

open Folded FoldedSquareTube FoldedCenterPreparation FoldedInvariantTubeJetMetric FoldedSixJetRowChart
open FoldedSixJetInverseChart FoldedBarrierFittedRegularity FoldedCayleyCompactMeridian
open FoldedBarrierRawEuler (wall)

theorem fitted_independent {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^18) :
    ∀ first second : ℝ, first • coordinateDeriv (ray (angularSlice data param)) pos 1 +
      second • coordinateDeriv (ray (angularSlice data param)) pos 2 = 0 → first = 0 ∧ second = 0 := by
  let pts := angularSlice data param
  let time := pos 0
  let angle := pos 2
  let ell := pos 1
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have chart := Proof.folded_square_reference_chart data param tube buffer.radial
  have fr := FoldedContactRegularFrame.of_regular (site := (time,ell)) param (FoldedFittedCenterHessian.fitted_smooth tube _)
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (time,ell)) chart (chamber_mem label)))
  obtain ⟨lower,hl,bounds⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have stretch := (bounds time ell angle (chamber_mem label) small).1
  rw [FoldedFittedCenterHessian.fitted_slice] at stretch
  have along := CoreSlabMeridianRates.angular_derivative fr angle
  have verticalJet := ((Real.hasDerivAt_cos angle).smul_const (pts time ell)).add
    ((Real.hasDerivAt_sin angle).smul_const (sliceNormal pts time ell))
  have colA : coordinateDeriv (ray pts) pos 1 = _ := along.deriv
  have colV : coordinateDeriv (ray pts) pos 2 = vertical pts pos := verticalJet.deriv
  have orth : ⟪coordinateDeriv (ray pts) pos 1,coordinateDeriv (ray pts) pos 2⟫_ℝ = 0 := by
    rw [colA,colV,real_inner_smul_left,real_inner_comm]
    apply mul_eq_zero_of_right
    change ⟪-Real.sin angle • pts time ell + Real.cos angle • sliceNormal pts time ell,FoldedContactGram.tangent pts time ell⟫_ℝ = 0
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,fr.pointTangent,fr.normalTangent]; ring
  have unit : ‖coordinateDeriv (ray pts) pos 2‖ ^ 2 = 1 := by
    rw [colV]; change ‖-Real.sin angle • pts time ell + Real.cos angle • sliceNormal pts time ell‖ ^ 2 = 1
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,fr.pointNormal,norm_smul,norm_smul,fr.pointUnit,fr.normalUnit]
    simp [Real.norm_eq_abs,sq_abs]
  apply FoldedTubeHeightMeridian.independent_of_perp _ orth unit
  exact norm_pos_iff.mp (hl.trans_le stretch)

theorem fitted_positive {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^18) :
    (metric (angularSlice data param) param pos).PosDef :=
  gram_positive (by unfold timeRate; positivity) (fitted_independent tube label small)

def Errors (ref actual : Field (Vec 3)) (param error : ℝ) (pos : Triple) : Prop := ∀ vec : Triple,
  |quadratic (metric ref param pos) vec - quadratic (metric actual param pos) vec| ≤ error * quadratic (metric actual param pos) vec ∧
  |quadratic (hessian ref param pos) vec - quadratic (hessian actual param pos) vec| ≤ error * quadratic (metric actual param pos) vec

private theorem homogeneous (matrix : SqMat 3) (scalar : ℝ) (vec : Triple) :
    quadratic matrix (scalar • vec) = scalar ^ 2 * quadratic matrix vec := by
  simp [quadratic,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

theorem compact_errors {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) {window : Set ℝ} (compact : IsCompact window)
    {error : ℝ} (he : 0 < error) : SharpContinuation.FineCenters data dim (fun rows _ => ∀ pos : Triple,
      pos 0 ∈ window → pos 1 ∈ Icc (0:ℝ) wall → |pos 2| ≤ 1/2^22 →
      Errors (angularSlice data (SharpContinuation.parameter dim)) (sectionSlice (roundSection data rows)) (SharpContinuation.parameter dim) error pos) := by
  let param := SharpContinuation.parameter dim
  have hp := (FoldedBracketingCoefficients.parameters dimension).1
  let intervals : Fin 3 → Set ℝ := ![window,Icc (0:ℝ) wall,Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let box : Set Triple := univ.pi intervals
  have cb : IsCompact box := isCompact_univ_pi fun idx => by fin_cases idx <;> first | exact compact | exact isCompact_Icc
  let units := Metric.sphere (0 : Triple) 1
  have cu : IsCompact units := isCompact_sphere 0 1
  let good := fun (change : Parameter) (sample : Triple × Triple) => let pts := points data param change; let ref := angularSlice data param
    RadialDescent (sectionAt data param change) →
    |quadratic (metric ref param sample.1) sample.2 - quadratic (metric pts param sample.1) sample.2| ≤ error * quadratic (metric pts param sample.1) sample.2 ∧
    |quadratic (hessian ref param sample.1) sample.2 - quadratic (hessian pts param sample.1) sample.2| ≤ error * quadratic (metric pts param sample.1) sample.2
  have zd : RadialDescent (sectionAt data param 0) := by rw [sectionAt,rowsAt_zero]; exact (FoldedCapRowCurvatureControl.fitted_section_buffer tube).radial
  have localGood (sample : Triple × Triple) (member : sample ∈ box ×ˢ units) :
      ∀ᶠ arg : Parameter × (Triple × Triple) in 𝓝 (0,sample), good arg.1 arg.2 := by
    let pos := sample.1
    have label : pos 1 ∈ Icc (0:ℝ) wall := member.1 1 (mem_univ _)
    obtain ⟨block,bend,bc,hc,agree⟩ := local_matrices hp tube (pos := pos) label
    let p := fun arg : Parameter × (Triple × Triple) => (arg.1,arg.2.1)
    let z := fun arg : Parameter × (Triple × Triple) => ((0:Parameter),arg.2.1)
    have pc : ContinuousAt p (0,sample) := continuousAt_fst.prodMk (continuous_fst.comp continuous_snd).continuousAt
    have zc : ContinuousAt z (0,sample) := continuousAt_const.prodMk (continuous_fst.comp continuous_snd).continuousAt
    have test {field : Joint → SqMat 3} (fc : ContinuousAt field (0,pos)) {proj : Parameter × (Triple × Triple) → Joint}
        (atOrigin : proj (0,sample) = (0,pos)) (c : ContinuousAt proj (0,sample)) :
        ContinuousAt (fun arg => quadratic (field (proj arg)) arg.2.2) (0,sample) := by
      have joint : Continuous (fun arg : SqMat 3 × Triple => quadratic arg.1 arg.2) := by unfold quadratic mulVec dotProduct; fun_prop
      exact joint.continuousAt.comp (f := fun arg => (field (proj arg),arg.2.2)) ((fc.comp_of_eq c atOrigin).prodMk (continuous_snd.comp continuous_snd).continuousAt)
    have small : |pos 2| ≤ 1/2^18 := (abs_le.mpr (member.1 2 (mem_univ _))).trans (by norm_num : (1/2^22:ℝ) ≤ 1/2^18)
    have nz : sample.2 ≠ 0 := by
      have normOne : ‖sample.2‖ = 1 := by simpa [units,Metric.mem_sphere] using member.2
      exact norm_ne_zero_iff.mp (normOne.trans_ne one_ne_zero)
    have bp := fitted_positive hp tube label small
    have atFit := (agree.self_of_nhds zd).1
    rw [points_zero] at atFit
    have budget : 0 < error * quadratic (block (0,pos)) sample.2 := by
      rw [atFit]; exact mul_pos he (by simpa [quadratic] using bp.dotProduct_mulVec_pos nz)
    have bound {field : Joint → SqMat 3} (fc : ContinuousAt field (0,pos)) : ∀ᶠ arg in 𝓝 (0,sample),
        |quadratic (field (z arg)) arg.2.2 - quadratic (field (p arg)) arg.2.2| < error * quadratic (block (p arg)) arg.2.2 := by
      apply ((test fc rfl zc).sub (test fc rfl pc)).abs.eventually_lt (continuousAt_const.mul (test bc rfl pc))
      simpa [z,p,pos] using budget
    filter_upwards [pc.tendsto agree,zc.tendsto agree,bound bc,bound hc] with arg act old mb hb descent
    obtain ⟨cm,ch⟩ := act descent
    obtain ⟨fm,fh⟩ := old zd
    dsimp only [p,z] at cm ch fm fh mb hb
    rw [points_zero] at fm fh
    exact ⟨by simpa only [cm,fm] using mb.le,by simpa only [ch,fh,cm] using hb.le⟩
  have uniform := (cb.prod cu).eventually_forall_of_forall_eventually localGood
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨_,radCut,radPos,radial⟩ := Proof.folded_square_radial_stability data param tube
  let cutoff := min radCut (radius/2)
  have positive : 0 < cutoff := lt_min radPos (half_pos hr)
  refine ⟨cutoff,positive,?_⟩
  intro rows force ready pos time label small vec
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows data param) rows cutoff := fun band => (ready.1 band).2.2
  obtain ⟨change,amount,reps⟩ := represents_rows positive caps close
  have sectionEq : sectionAt data param change = roundSection data rows := by
    funext beta label
    exact SquareRoundSpatialModel.round_congr _ _ fun band => reps band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have descent := radial rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  have near : dist change 0 < radius := by rw [dist_zero_right]; exact amount.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  have inBox : pos ∈ box := by intro index _; fin_cases index <;> first | exact time | exact label | exact abs_le.mp small
  by_cases zero : vec = 0
  · simp [zero,quadratic]
  let scaled := ‖vec‖⁻¹ • vec
  have val : scaled ∈ units := by simp [units,scaled,Metric.mem_sphere,norm_smul,zero]
  have result := ball (y := change) near (pos,scaled) ⟨inBox,val⟩ (sectionEq.symm ▸ descent)
  have recover : vec = ‖vec‖ • scaled := by simp [scaled,smul_smul,norm_ne_zero_iff.mpr zero]
  dsimp only [points] at result
  rw [sectionEq] at result
  rw [recover]; simp only [homogeneous,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg ‖vec‖),mul_left_comm error]
  exact ⟨mul_le_mul_of_nonneg_left result.1 (sq_nonneg _),mul_le_mul_of_nonneg_left result.2 (sq_nonneg _)⟩

end Cartan.FoldedCayleyMeridianComparison
