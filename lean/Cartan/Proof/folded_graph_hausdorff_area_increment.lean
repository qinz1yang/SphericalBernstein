import Cartan.Spec.folded_graph_hausdorff_area_increment
import Cartan.Lib.FoldedGraphWindowCalibration

noncomputable section

open Set Filter Function Topology MeasureTheory Real
open scoped ContDiff ENNReal

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedChamberAreaPath FoldedLogMeridianModel
open FoldedLogOrbitPatches FoldedWindowOrbitExcision FoldedWindowOrbitArea FoldedChamberAreaWindow
open FoldedGraphWindowCalibration FoldedOddChamberTestPath

set_option maxHeartbeats 1000000

private theorem fixed_rest (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (test : chamberTests)
    (box : Window) (support : tsupport test.val ⊆ box.region) (amp : ℝ) :
    rest dim box (model param sectionMap (oddLine height test amp)) = rest dim box (model param sectionMap height) := by
  apply congrArg closure
  apply orbits_congr
  intro site hs
  have zero {arg : ℝ × ℝ} (out : arg ∉ box.region) : test.val arg = 0 :=
    by_contra fun h => out (support (subset_tsupport _ (show arg ∈ Function.support test.val from h)))
  have hzero := zero (arg := site) (fun h => hs.2 (Or.inl h))
  have hneg := zero (arg := FoldedLogOrbitPatches.flip site) (fun h => hs.2 (Or.inr h))
  have same : uncurry (oddLine height test amp) site = uncurry height site := by
    change height site.1 site.2 + amp * (test.val site - test.val (FoldedLogOrbitPatches.flip site)) = _
    rw [hzero,hneg,sub_self,mul_zero,add_zero]; rfl
  exact congrArg (fun amount => FoldedLogMeridianModel.insert (FoldedLogMeridianWeights.radius param site.1 •
    parallelSlice (sectionSlice sectionMap) site.1 site.2 amount, FoldedLogMeridianWeights.axis param site.1)) same

private theorem box_congr {box : Window} {left right : ℝ × ℝ → ℝ} (agree : EqOn left right box.region) :
    box.integral left = box.integral right := by
  simp only [Window.integral,intervalIntegral.integral_of_le box.width.le,intervalIntegral.integral_of_le box.height.le,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo; intro time ht
  apply setIntegral_congr_fun measurableSet_Ioo; intro label hl
  exact agree (show (time,label) ∈ box.region from ⟨ht,hl⟩)

private theorem box_scale (box : Window) (scale : ℝ) (field : ℝ × ℝ → ℝ) :
    box.integral (fun site => scale * field site) = scale * box.integral field := by simp [Window.integral,intervalIntegral.integral_const_mul]

private theorem normalized_increment {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {test : chamberTests}
    {box : Window} (support : tsupport test.val ⊆ box.region) (amp scale : ℝ) (moved base : ℝ × ℝ → ℝ)
    (intMoved : IntegrableOn moved box.region) (intBase : IntegrableOn base box.region)
    (movedEq : ∀ site ∈ box.region, moved site = scale * lineDensity param sectionMap height test amp site)
    (baseEq : ∀ site ∈ box.region, base site = scale * lineDensity param sectionMap height test 0 site) :
    scale * contactIncrement param sectionMap height test amp = 3 * (box.integral moved - box.integral base) := by
  let diff := fun site => 3 * (lineDensity param sectionMap height test amp site - lineDensity param sectionMap height test 0 site)
  have vanish (site) (h : site ∉ box.region) : diff site = 0 := by
    simp [diff, density_off_support param sectionMap height test amp (fun member => h (support member))]
  change scale * (∫ time : ℝ, ∫ label in (0:ℝ)..(π/6), diff (time,label)) = _
  rw [box.restrict_integral vanish,← box_scale]
  calc box.integral (fun site => scale * diff site) = box.integral (fun site => 3 * (moved site - base site)) := by
        apply box_congr; intro site hs; dsimp only [diff]; rw [movedEq site hs,baseEq site hs]; ring
    _ = 3 * box.integral (fun site => moved site - base site) := box_scale box 3 _
    _ = _ := by
      have integralDiff : IntegrableOn (fun site => moved site - base site) box.region := intMoved.sub intBase
      rw [box.integral_eq integralDiff,integral_sub intMoved intBase,box.integral_eq intMoved,box.integral_eq intBase]

theorem folded_graph_hausdorff_area_increment : Cartan.Spec.folded_graph_hausdorff_area_increment := by
  intro dim large
  have dimPos : 0 < dim := by omega
  have large' : 1 < dim := by omega
  have hp : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast large'))
  let scale := (√(parameter dim))^5
  let orbit := MeridianAngularMass.factor dim
  have pos : 0 < (2 * orbit * scale / 3) := div_pos (mul_pos (mul_pos (by norm_num) (MeridianAngularMass.factor_pos dim dimPos))
    (pow_pos (sqrt_pos.mpr hp) _)) (by norm_num)
  refine ⟨2 * orbit * scale / 3,pos,?_⟩
  intro data param tube rows caps sectionMap buffer height continuous smooth signed tiny surface finite test
  let field := fun amp => model param sectionMap (oddLine height test amp)
  let graph := fun amp => graphRange dim sectionMap (oddLine height test amp)
  let profile := fun amp => density dim (field amp)
  have atZero : oddLine height test 0 = height := by funext time label; simp [oddLine]
  have zeroGraph : graph 0 = surface := congrArg (graphRange dim sectionMap) atZero
  obtain ⟨box,support⟩ := exists_window test
  let fixed := area (rest dim box (model param sectionMap height))
  let small := fun amp => ∀ time label, label ∈ labels → |oddLine height test amp time label| ≤ 1/2^18
  have smallZero : small 0 := by
    intro time label valid; rw [atZero]; exact (tiny time label valid).trans (by norm_num)
  have bounds := eventually_small tiny test
  have reg : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (caps band).1
  have mass (amp : ℝ) (bound : small amp) :
      let front := area (orbits dim (field amp) box.region)
      area (graph amp) = fixed + (front + front) ∧ front < ⊤ ∧ front.toReal = orbit * box.integral (profile amp) := by
    let moved := oddLine height test amp
    have sweep := model_sweep hp tube reg buffer dim (continuous_path continuous test amp) bound (odd signed test amp)
    have total := sweep.mass box
    rw [fixed_rest dim param sectionMap height test box support amp] at total
    have equality := congrArg area (graph_closure hp tube buffer moved)
    exact ⟨equality.trans total,window_mass hp tube reg buffer dimPos box (smooth_path smooth test amp) bound⟩
  have zeroMass := mass 0 smallZero
  have fixedFinite : fixed ≠ ⊤ := by
    intro top
    have eqn := zeroMass.1
    rw [top,top_add,zeroGraph] at eqn
    exact finite.ne eqn
  have realMass (amp : ℝ) (bound : small amp) :
      (area (graph amp)).toReal = fixed.toReal + 2 * orbit * box.integral (profile amp) := by
    obtain ⟨parts,frontFinite,frontEq⟩ := mass amp bound
    rw [parts,ENNReal.toReal_add fixedFinite (ENNReal.add_ne_top.mpr ⟨frontFinite.ne,frontFinite.ne⟩),
      ENNReal.toReal_add frontFinite.ne frontFinite.ne,frontEq]; ring
  have int (amp : ℝ) (bound : small amp) : IntegrableOn (profile amp) box.region := by
    apply box.integrable
    intro site member
    exact (density_continuousAt dim (field := field amp) (model_regular hp tube reg buffer (smooth_path smooth test amp)
      bound (box.closed_inside member)).1).continuousWithinAt
  have law (amp : ℝ) (site : ℝ × ℝ) (member : site ∈ box.region) : profile amp site = scale * lineDensity param sectionMap height test amp site :=
    path_density large' tube reg buffer smooth test amp (box.closed_inside (region_closed box member))
  have initial : (area surface).toReal = fixed.toReal + 2 * orbit * box.integral (profile 0) := zeroGraph ▸ realMass 0 smallZero
  filter_upwards [bounds] with amp bound
  have increment := normalized_increment support amp scale (profile amp) (profile 0) (int amp bound) (int 0 smallZero) (law amp) (law 0)
  change (area (graph amp)).toReal = (area surface).toReal + _
  rw [realMass amp bound,initial]
  linear_combination -(2*orbit/3)*increment

end Cartan.Proof
