import Cartan.Lib.PhysicalEulerAtlas
import Cartan.Lib.SchauderAtlasIntrinsicGeometry
import Cartan.Lib.SchauderPatchRayCoordinates
import Cartan.Lib.SchauderJetTraceEquation
import Cartan.Lib.PhysicalSchauderLinearJets

noncomputable section

namespace Cartan.PhysicalEulerTraceGerms

open Set Filter PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalEulerAtlas
open scoped Topology InnerProductSpace

theorem chartValue_congr {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (time : ℝ) {left right : Vec dim → ℝ} {point : Vec dim} (eq : left =ᶠ[𝓝 point] right) :
    chartValue chart normal time left point = chartValue chart normal time right point := by
  have jets : DivergenceJets.firstJet left =ᶠ[𝓝 point] DivergenceJets.firstJet right := by
    filter_upwards [eq, eq.gradient] with x hx hg
    simp only [DivergenceJets.firstJet, hx, hg]
  unfold chartValue DivergenceJets.divergence
  rw [jets.eq_of_nhds]
  congr 2
  apply Finset.sum_congr rfl
  intro idx _
  have balance : (fun x => flux chart normal time (DivergenceJets.firstJet left x) idx) =ᶠ[𝓝 point]
      fun x => flux chart normal time (DivergenceJets.firstJet right x) idx :=
    jets.mono fun x hx => congrArg (fun jet => flux chart normal time jet idx) hx
  exact congrArg (fun linear : Vec dim →L[ℝ] ℝ => linear _) (balance.fderiv_eq (𝕜 := ℝ))

theorem field_congr {dim : ℕ} {center : PhysicalCenter}
    (atlas : Atlas (dim+4) (dim+6) (centerSet dim center)) (normal : Vec (dim+6) → Vec (dim+6))
    (time : ℝ) {left right : Height dim} (eq : EqOn left right (centerSet dim center)) :
    field atlas normal time left = field atlas normal time right := by
  funext point
  apply Finset.sum_congr rfl
  intro idx _
  let patch := atlas.patch idx
  change patch.cutoff point * _ = patch.cutoff point * _
  by_cases zero : patch.cutoff point = 0
  · rw [zero, zero_mul, zero_mul]
  · apply congrArg (patch.cutoff point * ·)
    apply chartValue_congr
    have inside := patch.cutoffInside point (subset_tsupport _ zero)
    have big : patch.project (point - patch.origin) ∈ ball (dim + 4) 3 :=
      Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) inside
    filter_upwards [Metric.isOpen_ball.mem_nhds big] with x hx
    exact eq (SchauderPatchRayCoordinates.chart_mem patch hx)

theorem short_near {dim : ℕ} {center : PhysicalCenter} (atlas : Atlas (dim+4) (dim+6) (centerSet dim center))
    (strong : TraceSpace dim center 2) {height : Height dim} (holder : HasHolderTrace dim center 2 height)
    (short : ∀ point ∈ centerSet dim center, |height point| < 1 / 1024) (time : ℝ) :
    ∀ᶠ pair : ℝ × strong.Carrier in 𝓝 (time,0),
      ∀ point ∈ centerSet dim center, |(height + strong.rep pair.2) point| < 1 / 1024 := by
  classical
  obtain ⟨representative, bound, eq, hb⟩ := holder
  have cont : ContinuousOn height (centerSet dim center) :=
    ((contDiffOn_univ.mp hb.regular).continuous.continuousOn).congr eq.symm
  by_cases nonempty : (centerSet dim center).Nonempty
  · obtain ⟨peak, hp, maxAt⟩ := (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).exists_isMaxOn nonempty cont.abs
    obtain ⟨cap, _, control⟩ := strong.firstJetBound
    have margin : ∀ᶠ pair : ℝ × strong.Carrier in 𝓝 (time,0), cap * ‖pair.2‖ < 1 / 1024 - |height peak| := by
      apply (continuous_const.mul continuous_snd.norm).continuousAt.eventually_lt continuousAt_const
      simpa using sub_pos.mpr (short peak hp)
    filter_upwards [margin] with pair h point member
    have peakBound : |height point| ≤ |height peak| := maxAt member
    exact (abs_add_le ..).trans_lt ((add_le_add peakBound (control pair.2 point).1).trans_lt (by linarith))
  · exact Eventually.of_forall fun _ point member => (nonempty ⟨point, member⟩).elim

theorem chartValue_expansion {dim amb : ℕ} {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
    {time : ℝ} {graph : Vec dim → ℝ} {point : Vec dim} (regular : ContDiffAt ℝ 2 graph point)
    (fluxReg : DifferentiableAt ℝ (flux chart normal time) (DivergenceJets.firstJet graph point)) :
    let jet := DivergenceJets.firstJet graph point
    chartValue chart normal time graph point =
      (SchauderJetTraceEquation.remainder (flux chart normal time) (source chart normal time) jet -
        PhysicalSchauderLinearJets.contraction (DivergenceJets.slopeDerivative (flux chart normal time) jet) graph point) /
          density chart normal (point, 0, 0) := by
  let fluxAt := flux chart normal time
  let alternative := fun _ : DivergenceJets.Jet dim => DivergenceJets.divergence fluxAt graph point
  have trace := SchauderJetTraceEquation.contraction_eq_remainder (source := alternative) regular fluxReg rfl
  dsimp only
  unfold chartValue
  congr 1
  unfold SchauderJetTraceEquation.remainder PhysicalSchauderLinearJets.contraction at *
  dsimp only [alternative, fluxAt] at trace
  dsimp only [DivergenceJets.axis] at trace ⊢
  linarith

end Cartan.PhysicalEulerTraceGerms
