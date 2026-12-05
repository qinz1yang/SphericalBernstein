import Cartan.Lib.FoldedSlabFittedFrame
import Cartan.Lib.FoldedSlabOrbitRatios

noncomputable section

open Set Filter Function Topology

namespace Cartan.FoldedSlabTraceExtension

open Folded FoldedSquareTube FoldedRowBanachParameter FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)
open FoldedSlabSourceChart FoldedSlabFittedFrame FoldedPhysicalParallelCoordinates FoldedPhysicalTraceFrame

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

attribute [local irreducible] Folded.roundSection Folded.dilatedSection compactNormal
  Folded.fittedRows FoldedRowBanachParameter.model

def radiusTrace (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (axis label : ℝ) :=
  let angle := latitude sectionMap axis label
  let phys := dilatedSection param sectionMap
  √(1 - (phys angle label 2) ^ 2) * (physicalGeometry dim phys angle label).trace

theorem trace_chart {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (chart : FittedChart data param) (dim : ℕ) {site : Site}
    (inside : site.1 ∈ Ioo (0 : ℝ) 1) (label : site.2 ∈ Icc (0 : ℝ) wall) :
    ∃ trace : Args → ℝ, ContinuousAt trace (0,site) ∧ ∀ᶠ arg : Args in 𝓝 (0,site),
      RadialDescent (modelSection data param arg.1) → arg.2.2 ∈ Ioo 0 wall →
      trace arg = radiusTrace dim param (modelSection data param arg.1) arg.2.1 arg.2.2 := by
  let origin : Args := (0,site)
  obtain ⟨branch,bs,angle,agree⟩ := latitude_chart tube desc inside
  have zd : RadialDescent (modelSection data param 0) := by simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using desc
  have bz : branch origin = latitude (reference data param) site.1 site.2 := by
    simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero,origin] using agree.self_of_nhds zd
  let phys := modelPhysical data param
  let field := fun arg : Args => phys arg.1 arg.2.1 arg.2.2
  let lift := fun arg : Args => (arg.1,branch arg,arg.2.2)
  have ls : ContDiffAt ℝ 2 lift origin := contDiffAt_fst.prodMk (bs.prodMk (contDiffAt_snd.comp origin contDiffAt_snd))
  have ps : ContDiffAt ℝ 2 field (lift origin) := physical_joint hp tube angle
  have rank : Injective (fderiv ℝ (fun pos : Site => field (origin.1,pos)) (lift origin).2) := by
    change Injective (fderiv ℝ (uncurry (modelPhysical data param 0)) (branch origin,site.2))
    rw [bz]
    simpa only [modelPhysical,modelSection,SquarePerturbedInverseChart.Section,model_zero,reference] using
      fitted_rank (site := site) hp tube desc chart inside (chamber_mem label)
  have unit (pos : Site) : ‖field (origin.1,pos)‖ = 1 := by
    obtain ⟨angle,label⟩ := pos
    simpa only [field,origin,phys,modelPhysical,modelSection,SquarePerturbedInverseChart.Section,
      uncurry,physical,Prod.fst,Prod.snd] using physical_unit hp tube (model (fittedRows data param) 0) (angle,label)
  have lu : ∀ pos : Site, ‖field ((lift origin).1,pos)‖ = 1 := by simp only [lift]; exact unit
  have lr : Injective (fderiv ℝ (fun pos : Site => field ((lift origin).1,pos)) (lift origin).2) := by
    simpa only [lift,Prod.fst,Prod.snd] using rank
  have joint := @FoldedSlabPhysicalJets.trace_frame_joint Parameter _ _ field (lift origin) ps lu lr
  obtain ⟨nr,mr⟩ := joint
  have fiberEq (change : Parameter) : FoldedHessianMeridianJet.fiberField field change = phys change := rfl
  simp only [fiberEq] at nr mr
  let foot := field ∘ lift
  let normal := fun arg : Args => compactNormal (phys arg.1) (branch arg) arg.2.2
  let meridian := fun arg : Args => meridianTrace (phys arg.1) (branch arg,arg.2.2)
  have fs : ContDiffAt ℝ 1 foot origin := ((ps.comp origin ls).of_le (by decide))
  have ns : ContDiffAt ℝ 1 normal origin := nr.comp (f := lift) origin (ls.of_le (by decide))
  have mc : ContinuousAt meridian origin := mr.comp (f := lift) ls.continuousAt
  let collect := fun arg : (Parameter × ℝ) × ℝ => (arg.1.1,arg.1.2,arg.2)
  let separate := fun arg : Args => ((arg.1,arg.2.1),arg.2.2)
  let base := ((0 : Parameter),site.1)
  have cs : ContDiffAt ℝ 1 collect (base,site.2) := by dsimp [collect]; fun_prop
  have sc : ContinuousAt separate origin := by dsimp [separate]; fun_prop
  obtain ⟨reserve,hr,bound⟩ := fitted_gap_bounds hp tube desc chart inside
  have line : ContinuousAt (fun val : ℝ => ((0 : Parameter),site.1,val)) site.2 := by fun_prop
  have near : ∀ᶠ val in 𝓝 site.2, branch (0,site.1,val) = latitude (reference data param) site.1 val := by
    filter_upwards [line.tendsto agree] with val hval
    simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using hval zd
  have lower : ∀ᶠ val in 𝓝[Ioo 0 wall] site.2, reserve ≤ gap (foot (collect (base,val))).ofLp 0 ∧
      reserve ≤ gap (foot (collect (base,val))).ofLp 1 ∧ reserve * Real.cos (3 * val) ≤ gap (foot (collect (base,val))).ofLp 2 := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with val he hv
    change reserve ≤ gap (phys 0 (branch (0,site.1,val)) val).ofLp 0 ∧ _
    simpa only [foot,collect,base,Function.comp_apply,field,lift,phys,modelPhysical,modelSection,
      SquarePerturbedInverseChart.Section,model_zero,he,Prod.fst,Prod.snd,reference] using bound val hv
  obtain ⟨orbit,oc,og⟩ := FoldedSlabOrbitRatios.orbit_extension (foot := foot ∘ collect) (normal := normal ∘ collect)
    (base := base) label hr (fs.comp (f := collect) (base,site.2) cs) (ns.comp (f := collect) (base,site.2) cs) lower
    (fun arg => FoldedSlabOrbitRatios.wall_fixed_gaps data (model (fittedRows data param) arg.1) param (branch (collect (arg,wall))))
  have axisAt : foot origin 2 = coordinate param site.1 := by
    change modelPhysical data param 0 (branch origin) site.2 2 = _
    simp only [modelPhysical,modelSection,SquarePerturbedInverseChart.Section,model_zero,bz]
    exact congrArg (fun vec : Vec 4 => vec 2) (fitted_pack hp tube desc inside site.2)
  have axisNe : foot origin 2 ≠ 0 := axisAt.trans_ne (div_pos inside.1 (denominator_pos hp (axis_square inside).2)).ne'
  let axial := fun arg : Args => -(normal arg 2) / (foot arg 2)
  have fc := ((contDiffAt_piLp 2).mp fs 2).continuousAt
  have ac : ContinuousAt axial origin := (((contDiffAt_piLp 2).mp ns 2).continuousAt.neg).div fc axisNe
  let trace := fun arg : Args => √(1 - (foot arg 2)^2) * (meridian arg + orbit (separate arg) + (dim - 1 : ℕ) * axial arg)
  have cont : ContinuousAt trace origin := ((continuousAt_const.sub (fc.pow 2)).sqrt).mul
    ((mc.add (oc.comp (f := separate) sc)).add (continuousAt_const.mul ac))
  refine ⟨trace,cont,?_⟩
  filter_upwards [agree] with arg he descent valid
  have sums := og (separate arg) valid
  dsimp only [Function.comp_apply,collect,separate,Prod.fst,Prod.snd] at sums
  dsimp only [trace]
  rw [sums]
  change √(1 - (phys arg.1 (branch arg) arg.2.2 2)^2) *
    (meridianTrace (phys arg.1) (branch arg,arg.2.2) +
      (∑ index : Fin 3, -(gap (compactNormal (phys arg.1) (branch arg) arg.2.2).ofLp index /
        gap (phys arg.1 (branch arg) arg.2.2).ofLp index)) +
      (dim-1 : ℕ) * (-(compactNormal (phys arg.1) (branch arg) arg.2.2 2) / phys arg.1 (branch arg) arg.2.2 2)) = _
  rw [he descent]
  rfl

end Cartan.FoldedSlabTraceExtension
