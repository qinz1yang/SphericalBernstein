import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedSlabSourceChart
import Cartan.Lib.FoldedSlabPhysicalJets
import Cartan.Lib.FittedSourceTraceFrame

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedFrozenSourceCoordinates

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart SquareRadialSelector
open FoldedHessianMeridianJet FoldedMeridianCofactor FoldedPhysicalTraceFrame

abbrev Args := Parameter × Site
abbrev phys (data : MovingData) (param : ℝ) (change : Parameter) := dilatedSection param (sectionAt data param change)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem foot_chart {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (site : Site) :
    ∃ foot : Args → ℝ, ContDiffAt ℝ 2 foot (0,site) ∧ foot (0,site) ∈ FoldedSourceTraceJets.band ∧
      ∀ᶠ arg in 𝓝 (0,site), RadialDescent (sectionAt data param arg.1) →
        foot arg = sectionBeta (sectionAt data param arg.1) arg.2.1 arg.2.2 := by
  let origin : Args := (0,site)
  let ref := roundSection data (fittedRows data param)
  let sq := FoldedSlice.targetLevel site.1
  let radial := root ref sq site.2
  have member := FoldedSlice.targetLevel_mem site.1
  have hr : radial ∈ Ioo (0:ℝ) 1 := root_interior desc member _
  let residual := fun arg : Args × ℝ => level (sectionAt data param arg.1.1) arg.2 arg.1.2.2 - FoldedSlice.targetLevel arg.1.2.1
  have smooth : ContDiffAt ℝ 2 residual (origin,radial) := by
    have ray := section_regular (site := (origin,radial)) tube (rad := Prod.snd) (label := fun arg => arg.1.2.2)
      (change := fun arg => arg.1.1) (by fun_prop) (by fun_prop) (by fun_prop) hr
    apply ((((contDiffAt_piLp 2).mp ray 2).pow 2).of_le (by decide : (2 : WithTop ℕ∞) ≤ 6)).sub
    unfold FoldedSlice.targetLevel
    fun_prop (disch := positivity)
  have along : (fun value => residual (origin,value)) = fun value => level ref value site.2 - sq := by
    simp [origin,residual,sectionAt,ref,sq]
  have neg := (level_data desc site.2).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at neg
  let differential := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ Args ℝ
  have hd : HasFDerivAt (fun value => residual (origin,value)) differential radial :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by rw [along,deriv_sub_const]; exact neg.ne
  have inv : differential.IsInvertible := ⟨_, (hd.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn).unique hd⟩
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction nz inv
  have bs : ContDiffAt ℝ 2 branch origin := smooth.contDiffAt_implicitFunction nz inv
  have center : branch origin = radial := smooth.implicitFunction_apply_self nz inv
  have br : branch origin ∈ Ioo (0:ℝ) 1 := center.symm ▸ hr
  have vanish : residual (origin,radial) = 0 := by
    rw [congrFun along radial,(root_spec desc (Ioo_subset_Icc_self member) _).2,sub_self]
  refine ⟨fun arg => beta (branch arg), SquareRoundSpatialModel.beta_regular bs br,
    FoldedSlabSourceChart.beta_range br, ?_⟩
  filter_upwards [bs.continuousAt (Ioo_mem_nhds br.1 br.2),smooth.eventually_apply_implicitFunction nz inv] with arg hb he allowed
  exact congrArg beta (eq_root allowed (Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem _))
    (Ioo_subset_Icc_self hb) (sub_eq_zero.mp (he.trans vanish)))

theorem phys_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {arg : Args} (inside : arg.2.1 ∈ FoldedSourceTraceJets.band) :
    ContDiffAt ℝ 6 (fun pos : Args => phys data param pos.1 pos.2.1 pos.2.2) arg := by
  let rayAt := fun pos : Args => sectionAt data param pos.1 pos.2.1 pos.2.2
  have ray := section_regular (site := arg) tube (rad := fun pos : Args => Real.sin pos.2.1 ^ 2)
    (label := fun pos => pos.2.2) (change := Prod.fst) (by fun_prop) (by fun_prop) (by fun_prop)
    (FoldedSourceTraceJets.radial_mem inside)
  have direct : ContDiffAt ℝ 6 rayAt arg := by
    apply ray.congr_of_eventuallyEq
    have inclusion : ContinuousAt (fun pos : Args => pos.2.1) arg := by fun_prop
    filter_upwards [inclusion.eventually_mem (Ioo_mem_nhds inside.1 inside.2)] with pos hp
    rw [show beta (Real.sin pos.2.1 ^ 2) = pos.2.1 from FoldedBufferRadialRecovery.beta_of_radius (Ioo_subset_Icc_self hp)]
  let raw := fun pos : Args => (!₂[rayAt pos 0,rayAt pos 1,rayAt pos 2 / √param,rayAt pos 3] : Vec 4)
  apply SquareRoundSpatialModel.direction_regular (vec := raw) _
    (FoldedPhysicalCenterFrame.dilation_raw_ne_zero hp (FoldedSlabSourceChart.unit_section tube _ _ _))
  have slots := (contDiffAt_piLp 2).mp direct
  apply (contDiffAt_piLp 2).mpr
  intro slot
  fin_cases slot
  · exact slots 0
  · exact slots 1
  · exact (slots 2).div_const _
  · exact slots 3

attribute [local irreducible] Folded.roundSection Folded.fittedRows Folded.dilatedSection

theorem trace_frame {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {site : Site} (inside : site.1 ∈ FoldedSourceTraceJets.band) (label : site.2 ∈ labels) :
    ContDiffAt ℝ 2 (fun arg : Args => compactNormal (phys data param arg.1) arg.2.1 arg.2.2) (0,site) ∧
    ContDiffAt ℝ 1 (fun arg : Args => meridianTrace (phys data param arg.1) arg.2) (0,site) := by
  let field := fun arg : Args => phys data param arg.1 arg.2.1 arg.2.2
  let tangent := fun (index : Fin 2) (arg : Args) => derivAxis index (phys data param arg.1) arg.2.1 arg.2.2
  have smooth : ContDiffAt ℝ 6 field (0,site) := phys_regular hp tube inside
  have ts (index : Fin 2) : ContDiffAt ℝ 2 (tangent index) (0,site) :=
    axis_joint (field := field) (order := 2) index (smooth.of_le (by decide))
  have rank : Injective (fderiv ℝ (uncurry (phys data param 0)) site) := by
    simpa only [phys,sectionAt,rowsAt_zero] using FittedSourceTraceFrame.physical_rank hp tube inside label
  have diff : DifferentiableAt ℝ (uncurry (phys data param 0)) site :=
    (smooth.differentiableAt (by decide)).comp (f := fun pos : Site => ((0 : Parameter),pos)) site (by fun_prop)
  have unit (pos : Site) : ‖uncurry (phys data param 0) pos‖ = 1 :=
    physical_unit hp tube (rowsAt data param 0) pos
  obtain ⟨det,nz⟩ := FoldedSlabPhysicalJets.frame_of_derivative (phys data param 0) site diff unit rank
  let normal := fun arg : Args => compactNormal (phys data param arg.1) arg.2.1 arg.2.2
  have ns : ContDiffAt ℝ 2 normal (0,site) := by
    apply SquareRoundSpatialModel.direction_regular (site := ((0:Parameter),site)) (order := 2)
      (vec := fun arg => areaNormal (field arg) (tangent 0 arg) (tangent 1 arg)) _ nz
    let combine := fun arg : Args => (field arg,tangent 0 arg,tangent 1 arg)
    have area : ContDiffAt ℝ ∞ (fun arg : Vec 4 × Vec 4 × Vec 4 => areaNormal arg.1 arg.2.1 arg.2.2) (combine (0,site)) :=
      area_smooth (by fun_prop) (by fun_prop) (by fun_prop)
    exact (area.of_le (by simp)).comp (f := combine) (0,site) ((smooth.of_le (by decide)).prodMk ((ts 0).prodMk (ts 1)))
  refine ⟨ns,?_⟩
  have inverse (row col : Fin 2) : ContDiffAt ℝ 1 (fun arg : Args => (metric (phys data param arg.1) arg.2)⁻¹ row col) (0,site) :=
    Angular.contDiffAt_coordinateInv (field := fun arg : Args => metric (phys data param arg.1) arg.2)
      (p := ((0:Parameter),site)) (fun first second => ((ts first).inner ℝ (ts second)).of_le (by decide)) det row col
  unfold meridianTrace Matrix.trace Matrix.diag
  apply ContDiffAt.sum
  intro index _
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro slot _
  exact (inverse index slot).mul ((axis_joint (field := tangent index) (order := 1) slot (ts index)).inner ℝ (ns.of_le (by decide)))

end Cartan.FoldedFrozenSourceCoordinates
