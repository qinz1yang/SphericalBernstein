import Cartan.Lib.FoldedSlabSourceChart
import Cartan.Lib.FoldedEndpointRadialChartRank
import Cartan.Lib.FoldedPhysicalTraceFrame
import Cartan.Proof.folded_square_parallel_gaps

noncomputable section

open Set Filter Function Topology

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace Cartan.FoldedSlabFittedFrame

open Folded FoldedSquareTube FoldedRowBanachParameter SquareRadialSelector FoldedSlabSourceChart
open FoldedPhysicalParallelCoordinates FoldedPhysicalCenterFrame

abbrev reference (data : MovingData) (param : ℝ) := roundSection data (fittedRows data param)

theorem fitted_axis_value {data : MovingData} {param axis : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (inside : axis ∈ Ioo (0 : ℝ) 1) (label : ℝ) :
    reference data param (latitude (reference data param) axis label) label 2 = axis := by
  let radial := root (reference data param) (axis ^ 2) label
  let point := reference data param (beta radial) label
  have hs := axis_square inside
  have hr := root_interior desc hs label
  have sq : point 2 ^ 2 = axis ^ 2 := (root_spec desc (Ioo_subset_Icc_self hs) label).2
  have pos : 0 < point 2 := by
    change 0 < FoldedRadialRowSection.axial _ _ _ radial
    rw [FoldedRadialRowSection.axial_eq _ _ _ (Ioo_subset_Icc_self hr),FoldedRadialRowSection.fitted_scale]
    exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)) (FittedSquareLevels.radial_facts tube label (Ioo_subset_Icc_self hr)).2.1
  exact (sq_eq_sq₀ pos.le inside.1.le).mp sq

theorem fitted_pack {data : MovingData} {param axis : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (inside : axis ∈ Ioo (0 : ℝ) 1) (label : ℝ) :
    dilatedSection param (reference data param) (latitude (reference data param) axis label) label =
      pack param (axis,fittedPoints data param (axis ^ 2) label) := by
  let angle := latitude (reference data param) axis label
  let point := reference data param angle label
  have eqn : point 2 = axis := fitted_axis_value tube desc inside label
  have small : point 2 ^ 2 < 1 := (congrArg (· ^ 2) eqn).trans_lt (axis_square inside).2
  have packed := dilate_as_pack hp (reference data param) angle label
    (unit_section tube (fittedRows data param) angle label) small
  change dilatedSection param (reference data param) angle label = pack param (point 2,direction (FoldedSlice.nonaxial point)) at packed
  change dilatedSection param (reference data param) angle label = pack param (axis,FoldedCenterPreparation.sliceAtSquare (reference data param) (axis ^ 2) label)
  rw [slice_eq]
  exact packed.trans (congrArg (fun val : ℝ => pack param (val,direction (FoldedSlice.nonaxial point))) eqn)

theorem fitted_rank {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (chart : FittedChart data param) {site : Site}
    (inside : site.1 ∈ Ioo (0 : ℝ) 1) (label : site.2 ∈ labels) :
    Injective (fderiv ℝ (uncurry (dilatedSection param (reference data param)))
      (latitude (reference data param) site.1 site.2,site.2)) := by
  let source := fun pos : Site => (latitude (reference data param) pos.1 pos.2,pos.2)
  let phys := uncurry (dilatedSection param (reference data param))
  obtain ⟨branch,bs,angle,agree⟩ := latitude_chart tube desc inside
  have atZero : RadialDescent (modelSection data param 0) := by simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using desc
  have freeze : ContinuousAt (fun pos : Site => ((0 : Parameter),pos)) site := by fun_prop
  have near : (fun pos : Site => branch (0,pos)) =ᶠ[𝓝 site] (fun pos => latitude (reference data param) pos.1 pos.2) := by
    filter_upwards [freeze.tendsto agree] with pos hx
    simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using hx atZero
  have atBase : branch (0,site) = (source site).1 := near.eq_of_nhds
  have ang : (source site).1 ∈ Ioo (0 : ℝ) (Real.pi / 2) := atBase ▸ angle
  have sdiff : DifferentiableAt ℝ source site :=
    (((bs.differentiableAt (by decide)).comp (f := fun pos : Site => ((0 : Parameter),pos)) site (by fun_prop)).congr_of_eventuallyEq near.symm).prodMk differentiableAt_snd
  have preg := physical_joint (arg := ((0 : Parameter),source site)) hp tube ang
  have pdiff : DifferentiableAt ℝ phys (source site) := by
    have hd := (preg.differentiableAt (by decide)).comp (f := fun pos : Site => ((0 : Parameter),pos)) (source site) (by fun_prop)
    change DifferentiableAt ℝ (fun pos : Site => dilatedSection param (reference data param) pos.1 pos.2) (source site)
    simpa only [modelPhysical,modelSection,SquarePerturbedInverseChart.Section,model_zero,Function.comp_def,reference] using hd
  let plane := fun pos : Site => (pos.1, fittedPoints data param (pos.1 ^ 2) pos.2)
  have hs := axis_square inside
  obtain ⟨field,fs,fe⟩ := FittedSquareInverse.local_chart tube ⟨hs.1.le,hs.2⟩ site.2
  let coords := fun pos : Site => (pos.1 ^ 2,pos.2)
  have cs : ContDiffAt ℝ 2 coords site := by dsimp [coords]; fun_prop
  have planar : DifferentiableAt ℝ plane site := by
    apply differentiableAt_fst.prodMk
    apply ((fs.comp (f := coords) site cs).differentiableAt (by decide)).congr_of_eventuallyEq
    filter_upwards [cs.continuousAt.tendsto fe] with pos hpos using hpos (sq_nonneg _)
  have imm := chart.immersed _ ⟨hs.1.le,hs.2⟩ _ label
  have prank : Injective (fderiv ℝ plane site) := by
    apply FoldedEndpointRadialChartRank.cylindrical_rank planar (ContinuousLinearMap.fst ℝ ℝ (Vec 3))
      (hasDerivAt_id site.1) one_ne_zero (Eventually.of_forall fun _ => rfl)
    have hd := (hasDerivAt_const site.2 site.1).prodMk (differentiableAt_of_deriv_ne_zero imm).hasDerivAt
    exact hd.deriv ▸ fun zero => imm (congrArg Prod.snd zero)
  have same : phys ∘ source =ᶠ[𝓝 site] pack param ∘ plane := by
    filter_upwards [continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)] with pos hpos
    exact fitted_pack hp tube desc hpos pos.2
  have dpack := (pack_smooth (p := plane site) hp hs.2).differentiableAt (by simp)
  have packed : Injective (fderiv ℝ (pack param ∘ plane) site) := by
    rw [fderiv_comp site dpack planar]
    exact (pack_injective_deriv hp hs.2).comp prank
  rw [← same.fderiv_eq,fderiv_comp site pdiff sdiff] at packed
  let linear := fderiv ℝ source site
  change Injective ((fderiv ℝ phys (source site)) ∘ linear) at packed
  have onto : Surjective linear := LinearMap.surjective_of_injective (f := linear.toLinearMap) packed.of_comp
  intro left right eqn
  obtain ⟨first,rfl⟩ := onto left
  obtain ⟨second,rfl⟩ := onto right
  exact congrArg linear (packed eqn)

theorem pack_gap (param axis : ℝ) (point : Vec 3) (index : Fin 3) :
    gap (pack param (axis,point)).ofLp index = √(1 - coordinate param axis ^ 2) * sliceGap point index := by
  fin_cases index <;> simp [pack,sliceGap,gap] <;> ring

theorem fitted_gap_bounds {data : MovingData} {param axis : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (chart : FittedChart data param) (inside : axis ∈ Ioo (0 : ℝ) 1) :
    ∃ reserve : ℝ, 0 < reserve ∧ ∀ label ∈ Ioo (0 : ℝ) (Real.pi/6),
      let point := dilatedSection param (reference data param) (latitude (reference data param) axis label) label
      reserve ≤ gap point.ofLp 0 ∧ reserve ≤ gap point.ofLp 1 ∧ reserve * Real.cos (3 * label) ≤ gap point.ofLp 2 := by
  obtain ⟨lower,hl,bounds⟩ := Proof.folded_square_parallel_gaps data param tube chart
  let radius := √(1-coordinate param axis ^ 2)
  have hs := axis_square inside
  have hr : 0 < radius := Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt hp hs.2))
  refine ⟨radius * lower / 3, by positivity, ?_⟩
  intro label hz
  dsimp only
  rw [fitted_pack hp tube desc inside,pack_gap,pack_gap,pack_gap]
  have full : label ∈ labels := ⟨by linarith [hz.1, Real.pi_pos],hz.2.le⟩
  have small (index : Fin 3) : lower * sourceGap label index ≤ sliceGap (fittedPoints data param (axis^2) label) index := by
    have bound := bounds (axis ^ 2) ⟨hs.1.le,hs.2⟩ (label,0) ⟨full,by constructor <;> norm_num⟩ index
    simpa [strip,parallelSlice] using bound
  obtain ⟨first,second,last⟩ := FoldedOrbitGapForms.half_source_bounds hz
  have cosBound : Real.cos (3 * label) ≤ 3 * (Real.pi / 6 - label) := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - 3 * label = 3 * (Real.pi/6-label) by ring]
    exact Real.sin_le (by linarith [hz.2])
  change radius * lower / 3 ≤ radius * _ ∧ radius * lower / 3 ≤ radius * _ ∧ radius * lower / 3 * _ ≤ radius * _
  have scale (index : Fin 3) := mul_le_mul_of_nonneg_left (small index) hr.le
  refine ⟨?_,?_,?_⟩
  · nlinarith only [scale 0,mul_le_mul_of_nonneg_left first (mul_pos hr hl).le,mul_pos hr hl]
  · nlinarith only [scale 1,mul_le_mul_of_nonneg_left second (mul_pos hr hl).le,mul_pos hr hl]
  · nlinarith only [scale 2,mul_le_mul_of_nonneg_left last (mul_pos hr hl).le,mul_le_mul_of_nonneg_left cosBound (mul_pos hr hl).le]

end Cartan.FoldedSlabFittedFrame
