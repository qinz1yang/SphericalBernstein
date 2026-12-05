import Cartan.Lib.SquarePerturbedCapLevels

noncomputable section

set_option maxHeartbeats 800000

namespace Cartan.SquareStripUniformEstimate

open Set Filter Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquarePerturbedInverseChart SquarePerturbedCapLevels
open scoped Topology

abbrev Pair := ℝ × ℝ
abbrev parallel (data : MovingData) (param : ℝ) (base : Base) := strip (points data param base.1) base.2

def Good (data : MovingData) (param tolerance : ℝ) (base : Base) (pair : Pair) : Prop :=
  let actual := parallel data param base
  let ref := parallel data param (0,base.2)
  ‖actual pair - ref pair‖ ≤ tolerance ∧ DifferentiableAt ℝ actual pair ∧
    DifferentiableAt ℝ (actual - ref) pair ∧ ‖fderiv ℝ (actual - ref) pair‖ ≤ tolerance

private theorem small_difference {source target : Type*} [TopologicalSpace source] [NormedAddCommGroup target]
    {field : source → target} {freeze : source → source} {site : source} {tolerance : ℝ}
    (smooth : ContinuousAt field site) (cont : ContinuousAt freeze site) (fixed : freeze site = site) (ht : 0 < tolerance) :
    ∀ᶠ arg in 𝓝 site, ‖field arg - field (freeze arg)‖ ≤ tolerance := by
  have h : ContinuousAt field (freeze site) := fixed.symm ▸ smooth
  exact ((smooth.sub (h.comp cont)).norm.eventually_lt continuousAt_const (by simpa [fixed, Function.comp_def] using ht)).mono fun _ h => h.le

theorem interior_good {data : MovingData} {param square tolerance : ℝ} {pair : Pair} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (ht : 0 < tolerance) (hu : square ∈ Ioo (0 : ℝ) 1) (hp : pair ∈ rectangle) :
    ∀ᶠ arg : Base × Pair in 𝓝 ((0,square),pair), Allowed data param arg.1.1 → Good data param tolerance arg.1 arg.2 := by
  let origin : Base × Pair := ((0,square),pair)
  let freeze : Base × Pair → Base × Pair := fun arg => ((0,arg.1.2),arg.2)
  have freezeCont : ContinuousAt freeze origin := by dsimp [freeze]; fun_prop
  obtain ⟨field,smooth,eq⟩ := parallel_chart tube desc chart hu hp
  let rate := fun arg : Base × Pair => fderiv ℝ (fun other => field (arg.1,other)) arg.2
  have rateCont : ContinuousAt rate origin := by
    have lift : ContDiffAt ℝ (0+1) (Function.uncurry (fun (arg : Base × Pair) other => field (arg.1,other))) (origin,origin.2) :=
      smooth.comp (origin,origin.2) (by fun_prop : ContDiffAt ℝ 1 (fun arg : (Base × Pair) × Pair => (arg.1.1,arg.2)) _)
    exact (lift.fderiv_succ (g := Prod.snd) (by fun_prop)).continuousAt
  have diffGerm : ∀ᶠ arg in 𝓝 origin, Allowed data param arg.1.1 →
      ((fun other => field (arg.1,other)) =ᶠ[𝓝 arg.2] parallel data param arg.1) ∧
        DifferentiableAt ℝ (parallel data param arg.1) arg.2 := by
    filter_upwards [smooth.eventually (by decide), eventually_eventually_nhds.mpr eq] with arg hs h allowed
    have ins : DifferentiableAt ℝ (fun other : Pair => (arg.1,other)) arg.2 := by fun_prop
    have germ : (fun other => field (arg.1,other)) =ᶠ[𝓝 arg.2] parallel data param arg.1 := by
      filter_upwards [ins.continuousAt.tendsto h] with other hh using hh allowed
    exact ⟨germ, ((hs.differentiableAt one_ne_zero).comp arg.2 ins).congr_of_eventuallyEq germ.symm⟩
  filter_upwards [diffGerm, freezeCont.tendsto diffGerm, small_difference smooth.continuousAt freezeCont rfl ht,
    small_difference rateCont freezeCont rfl ht] with arg ha hf valBound derivBound allowed
  obtain ⟨ga,da⟩ := ha allowed
  obtain ⟨gf,df⟩ := hf (allowed_zero desc)
  refine ⟨?_, da, da.sub df, ?_⟩
  · have va : field arg = parallel data param arg.1 arg.2 := ga.eq_of_nhds
    have vf : field (freeze arg) = parallel data param (0,arg.1.2) arg.2 := gf.eq_of_nhds
    rw [va,vf] at valBound
    exact valBound
  · have ra : rate arg = fderiv ℝ (parallel data param arg.1) arg.2 := ga.fderiv_eq
    have rf : rate (freeze arg) = fderiv ℝ (parallel data param (0,arg.1.2)) arg.2 := gf.fderiv_eq
    rw [ra,rf] at derivBound
    rw [fderiv_sub da df]; exact derivBound

theorem strip_of_eq {left right : Field (Vec 3)} {square : ℝ} (eq : left square = right square) :
    strip left square = strip right square := by
  funext arg; simp only [strip, parallelSlice, sliceNormal, derivAxis, eq]; rfl

theorem fitted_differentiable {data : MovingData} {param square : ℝ} (chart : FittedChart data param)
    (hu : square ∈ Ico (0 : ℝ) 1) (pair : Pair) (hp : pair ∈ rectangle) :
    DifferentiableAt ℝ (strip (fittedPoints data param) square) pair := by
  let curve := fittedPoints data param square
  have hc : DifferentiableAt ℝ curve pair.1 := ((chart.signed _ hu).contDiffAt _ hp.1).differentiableAt (by decide)
  have hn := FoldedMeridianParallelFrame.normal_differentiable (chart.signed _ hu) hp.1 (chart.immersed _ hu _ hp.1)
  exact ((by fun_prop : DifferentiableAt ℝ (fun arg : Pair => Real.cos arg.2) pair).smul (hc.comp pair differentiableAt_fst)).add
    ((by fun_prop : DifferentiableAt ℝ (fun arg : Pair => Real.sin arg.2) pair).smul (hn.comp (f := Prod.fst) pair differentiableAt_fst))

theorem uniform_good {data : MovingData} {param tolerance : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (ht : 0 < tolerance) : ∀ᶠ change : Parameter in 𝓝 0, Allowed data param change →
      ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle, Good data param tolerance (change,square) pair := by
  let compactSet := middleLevels data param ×ˢ rectangle
  have compact : IsCompact compactSet := (compact_levels tube).prod (isCompact_Icc.prod isCompact_Icc)
  have localEst (pt : ℝ × Pair) (mem : pt ∈ compactSet) : ∀ᶠ arg : Parameter × (ℝ × Pair) in 𝓝 (0,pt),
      Allowed data param arg.1 → Good data param tolerance (arg.1,arg.2.1) arg.2.2 := by
    have h := interior_good tube desc chart ht (levels_interior desc mem.1) mem.2
    have reassoc : ContinuousAt (fun arg : Parameter × (ℝ × Pair) => ((arg.1,arg.2.1),arg.2.2)) (0,pt) := by fun_prop
    exact reassoc.tendsto h
  filter_upwards [compact.eventually_forall_of_forall_eventually (P := fun change pt =>
    Allowed data param change → Good data param tolerance (change,pt.1) pt.2) localEst] with change h allowed square hu pair hp
  by_cases hm : square ∈ middleLevels data param
  · exact h (square,pair) ⟨hm,hp⟩ allowed
  · have eq := strip_of_eq (cap_slice desc allowed ⟨hu.1,hu.2.le⟩ hm)
    change strip (points data param change) square = strip (fittedPoints data param) square at eq
    unfold Good parallel
    simp only [points,Section,model_zero] at eq ⊢
    rw [eq, sub_self, sub_self, norm_zero]
    refine ⟨ht.le, fitted_differentiable chart hu pair hp, differentiableAt_const _, ?_⟩
    simpa using ht.le

end Cartan.SquareStripUniformEstimate
