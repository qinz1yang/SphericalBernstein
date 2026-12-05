import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.BindingSpeedCompactJets

open Folded SharpContinuation FoldedCenterPreparation FoldedContactFrameCalculus

abbrev Plane := ℝ × ℝ
abbrev Box := Plane × ℝ
abbrev wall := Real.pi / 6
abbrev chamber := Ioo (0 : ℝ) wall
abbrev closedLabels := Icc (0 : ℝ) wall
abbrev closedSites : Set Plane := univ ×ˢ closedLabels
abbrev baseBox : Set Plane := Icc (0 : ℝ) 1 ×ˢ closedLabels

def base (site : Plane) : Plane := (Real.exp (-site.1),site.2)
def graph (height : Field ℝ) (site : Plane) : Box := (base site,uncurry height site)

theorem base_mem {site : Plane} (time : 0 ≤ site.1) (label : site.2 ∈ closedLabels) : base site ∈ baseBox :=
  ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr time)⟩,label⟩

theorem compact_bound {E I : Type*} [TopologicalSpace E] {compactSet : Set E} (compact : IsCompact compactSet)
    (sites : Set I) (coord : I → E) (value : I → ℝ) (inside : MapsTo coord sites compactSet)
    (bounds : ∀ point ∈ compactSet, ∃ bound : ℝ, ∀ᶠ other in 𝓝 point,
      ∀ site ∈ sites, coord site = other → value site ≤ bound) : ∃ bound : ℝ, ∀ site ∈ sites, value site ≤ bound := by
  classical
  choose bound holds using bounds
  let cover := fun (point : E) (hit : point ∈ compactSet) => {other | ∀ site ∈ sites, coord site = other → value site ≤ bound point hit}
  obtain ⟨parts,covered⟩ := compact.elim_nhds_subcover' cover holds
  refine ⟨∑ point ∈ parts, |bound point.1 point.2|, ?_⟩
  intro site hit
  obtain ⟨point,part,here⟩ := mem_iUnion₂.mp (covered (inside hit))
  exact ((here site hit rfl).trans (le_abs_self _)).trans (Finset.single_le_sum (fun idx _ => abs_nonneg (bound idx.1 idx.2)) part)

theorem base_derivative (site direction : Plane) : fderiv ℝ base site direction =
    (-(Real.exp (-site.1)) * direction.1,direction.2) := by
  have first := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := site)).neg.exp
  have both := first.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt base _ site at both
  rw [both.fderiv]
  ext <;> simp <;> ring

theorem base_bound {site : Plane} (time : 0 ≤ site.1) (direction : Plane) : ‖fderiv ℝ base site direction‖ ≤ ‖direction‖ := by
  rw [base_derivative,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  apply max_le_max_right
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr time))

def Models {E : Type*} (coord : Plane → E) (sites : Set Plane) (value : Plane → ℝ) (point : E)
    [TopologicalSpace E] (model : E → ℝ) : Prop := ∀ᶠ arg in 𝓝 point, ∀ site ∈ sites, coord site = arg → value site = model arg

theorem model_germ {E F : Type*} [TopologicalSpace E] {coord : Plane → E} {field : Plane → F} {model : E → F}
    {site : Plane} (hl : site.2 ∈ chamber) (continuous : ContinuousAt coord site)
    (agrees : ∀ᶠ arg in 𝓝 (coord site), ∀ next ∈ closedSites, coord next = arg → field next = model arg) :
    field =ᶠ[𝓝 site] model ∘ coord := by
  have near : univ ×ˢ chamber ∈ 𝓝 site := (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,hl⟩
  filter_upwards [continuous.tendsto.eventually agrees,near] with next equality hit
  exact equality next ⟨trivial,Ioo_subset_Icc_self hit.2⟩ rfl

def directions (param : ℝ) (sectionMap : Field (Vec 4)) (site : Plane) (index : Fin 2) : Plane :=
  let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
  let scale := √(1 + slice.speed ^ 2)
  if index = 0 then (timeRate param site.1 / scale, -slice.drift / scale) else (0,1 / slice.length)

theorem differential_pair {height : Field ℝ} {site : Plane} (diff : DifferentiableAt ℝ (uncurry height) site)
    (direction : Plane) : fderiv ℝ (uncurry height) site direction =
      direction.1 * derivAxis 0 height site.1 site.2 + direction.2 * derivAxis 1 height site.1 site.2 := by
  have decomp : direction.1 • axisVector 0 + direction.2 • axisVector 1 = direction := by
    ext <;> simp [axisVector]
  rw [partial_eq diff, partial_eq diff]
  exact (by simpa only [map_add,map_smul,smul_eq_mul] using congrArg (fderiv ℝ (uncurry height) site) decomp.symm)

theorem slope_directions (param : ℝ) (sectionMap : Field (Vec 4)) {height : Field ℝ} {site : Plane}
    (diff : DifferentiableAt ℝ (uncurry height) site) : slopeSq param sectionMap height site.1 site.2 =
      (fderiv ℝ (uncurry height) site (directions param sectionMap site 0))^2 +
      (fderiv ℝ (uncurry height) site (directions param sectionMap site 1))^2 := by
  let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
  simp only [differential_pair diff, directions, Fin.isValue, if_true, one_ne_zero, if_false, zero_mul, zero_add]
  change (_)^2 / (1 + slice.speed ^ 2) + _^2 / slice.length ^ 2 = _
  let scale := √(1 + slice.speed ^ 2)
  have hs : scale^2 = 1 + slice.speed^2 := Real.sq_sqrt (by positivity)
  change _ = (timeRate param site.1 / scale * _ + -slice.drift / scale * _)^2 + (1/slice.length * _)^2
  rw [← hs]; ring

theorem metric_directions {param : ℝ} {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (hp : 0 < param) {centerBound : ℝ} (center : ∀ site : Plane, 0 ≤ site.1 → site.2 ∈ chamber →
      ‖derivAxis 0 (sectionSlice sectionMap) site.1 site.2‖ ≤ centerBound) :
    ∃ bound : ℝ, ∀ site : Plane, 0 ≤ site.1 → site.2 ∈ chamber → ∀ idx, ‖directions param sectionMap site idx‖ ≤ bound := by
  obtain ⟨lower,pos,stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  let cap := √(1+param)
  refine ⟨max (max cap (cap * |centerBound| / lower)) (1/lower), ?_⟩
  intro site ht hl idx
  let points := sectionSlice sectionMap
  let tangent := derivAxis 1 points site.1 site.2
  let velocity := timeRate param site.1 • derivAxis 0 points site.1 site.2
  let slice := measureSlice points param site.1 site.2
  have valid : site.2 ∈ labels := ⟨by linarith [hl.1,Real.pi_pos],hl.2.le⟩
  have length : lower ≤ ‖tangent‖ := by
    change lower ≤ ‖deriv (sectionSlice sectionMap site.1) site.2‖
    simpa only [parallelSlice, Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using
      (stretch site.1 site.2 0 valid (by norm_num)).1
  have ltang := pos.trans_le length
  have rate := FoldedLogMeridianWeights.rate_pos hp site.1
  have rateLe : timeRate param site.1 ≤ cap := by
    apply Real.sqrt_le_sqrt
    have expLe : 1 ≤ Real.exp (2*site.1) := Real.one_le_exp_iff.mpr (by linarith)
    linarith only [div_le_self hp.le expLe]
  have velLe : ‖velocity‖ ≤ cap * |centerBound| := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rate]
    exact mul_le_mul rateLe ((center site ht hl).trans (le_abs_self _)) (norm_nonneg _) (Real.sqrt_nonneg _)
  have drift : |slice.drift| ≤ cap * |centerBound| / lower := by
    change |⟪velocity,tangent⟫_ℝ / ‖tangent‖ ^ 2| ≤ _
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖tangent‖)]
    calc |⟪velocity,tangent⟫_ℝ| / ‖tangent‖^2 ≤ (‖velocity‖ * ‖tangent‖) / ‖tangent‖^2 := by gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖velocity‖ / ‖tangent‖ := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity) velLe pos length
  have scale : 1 ≤ √(1 + slice.speed^2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg slice.speed])
  have scalePos := zero_lt_one.trans_le scale
  fin_cases idx
  · change max (abs (timeRate param site.1 / √(1 + slice.speed^2))) (abs (-slice.drift / √(1 + slice.speed^2))) ≤ _
    simp only [abs_div,abs_neg,abs_of_pos rate,abs_of_pos scalePos]
    exact (max_le_max ((div_le_self rate.le scale).trans rateLe) ((div_le_self (abs_nonneg _) scale).trans drift)).trans (le_max_left ..)
  · change max (abs (0:ℝ)) (abs (1/‖tangent‖)) ≤ _
    rw [abs_zero,abs_of_pos (one_div_pos.mpr ltang),max_eq_right (one_div_nonneg.mpr ltang.le)]
    exact (one_div_le_one_div_of_le pos length).trans (le_max_right ..)

theorem local_jet {param : ℝ} {sectionMap : Field (Vec 4)} {height angular : Field ℝ}
    (smooth : ChamberSmooth height) (gate : ClosedJet param sectionMap height) {metricBound : ℝ}
    (metric : ∀ site : Plane, 0 ≤ site.1 → site.2 ∈ chamber → ∀ idx, ‖directions param sectionMap site idx‖ ≤ metricBound)
    {point : Box} {quotient : Box → ℝ} (reg : ContDiffAt ℝ 1 quotient point)
    (agrees : Models (graph height) closedSites (uncurry angular) point quotient) :
    ∃ cap : ℝ, ∀ᶠ arg in 𝓝 point, ∀ site : Plane, 0 ≤ site.1 → site.2 ∈ closedLabels → graph height site = arg →
      |uncurry angular site| ≤ cap ∧ (site.2 ∈ chamber → √(slopeSq param sectionMap angular site.1 site.2) ≤ cap) := by
  let top := ‖fderiv ℝ quotient point‖ + 1
  let scale := max metricBound 1
  let bound := top * scale
  have topPos : 0 ≤ top := by dsimp [top]; positivity
  have scalePos : 0 ≤ scale := zero_le_one.trans (le_max_right ..)
  have boundPos := mul_nonneg topPos scalePos
  refine ⟨max (|quotient point|+1) (2*bound), ?_⟩
  have nearD := (reg.continuousAt_fderiv (by simp)).norm.eventually_lt_const (show ‖fderiv ℝ quotient point‖ < top by dsimp [top]; linarith)
  have nearV := reg.continuousAt.abs.eventually_lt_const (show |quotient point| < |quotient point|+1 by linarith)
  filter_upwards [nearD,nearV,reg.eventually (by decide),eventually_eventually_nhds.mpr agrees] with arg derivative value argReg equality
  intro site ht hl heq
  subst arg
  refine ⟨((equality.self_of_nhds site ⟨trivial,hl⟩ rfl) ▸ value.le).trans (le_max_left ..), ?_⟩
  intro interior
  have hd := (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,interior⟩)).differentiableAt (by simp)
  have bd : DifferentiableAt ℝ base site := by unfold base; fun_prop
  have gd := bd.hasFDerivAt.prodMk hd.hasFDerivAt
  change HasFDerivAt (graph height) _ site at gd
  have germ := model_germ interior gd.continuousAt equality
  have chain := ((argReg.differentiableAt (by decide)).hasFDerivAt.comp site gd).congr_of_eventuallyEq germ
  have gr := gate.2 site.1 site.2 interior
  rw [slope_directions _ _ hd] at gr
  let part := fun idx => fderiv ℝ (uncurry height) site (directions param sectionMap site idx)
  change √(part 0 ^ 2 + part 1 ^ 2) ≤ _ at gr
  have test (idx : Fin 2) : |fderiv ℝ (uncurry angular) site (directions param sectionMap site idx)| ≤ bound := by
    let dir := directions param sectionMap site idx
    have component : |fderiv ℝ (uncurry height) site dir| ≤ (1:ℝ) := by
      change |part idx| ≤ 1
      apply le_trans _ (gr.trans (by norm_num))
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      fin_cases idx
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    rw [chain.fderiv]
    exact ((fderiv ℝ quotient (graph height site)).le_opNorm _).trans (mul_le_mul derivative.le
      (max_le ((base_bound ht dir).trans ((metric site ht interior idx).trans (le_max_left ..))) (component.trans (le_max_right ..)))
      (norm_nonneg _) topPos)
  rw [slope_directions _ _ chain.differentiableAt]
  apply le_trans _ (le_max_right ..)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have first := (sq_le_sq₀ (abs_nonneg _) boundPos).mpr (test 0)
  have second := (sq_le_sq₀ (abs_nonneg _) boundPos).mpr (test 1)
  rw [sq_abs] at first second
  nlinarith only [first, second,sq_nonneg bound]

end Cartan.BindingSpeedCompactJets
