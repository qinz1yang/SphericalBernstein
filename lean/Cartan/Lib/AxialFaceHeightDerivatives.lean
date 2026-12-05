import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.AxialFaceHeightDerivatives

open Folded SharpContinuation FoldedCenterPreparation FoldedAxialBarrierContact AxialFocalWeightedEuler
open AxialFocalWeightedEuler renaming coordinates → faceCoordinates

def quadrant := Ioo (0 : ℝ) (3 / 8) ×ˢ Ioo (0 : ℝ) wall

def logSite (point : Plane) : Plane := (Real.log point.1, wall - point.2)

theorem fold_base {site : Plane} (inside : site ∈ sites) : fold (faceCoordinates site) = site := by
  exact Prod.ext (abs_of_nonneg inside.1.1) (by simp [fold, faceCoordinates, abs_of_nonneg (sub_nonneg.mpr inside.2.2)])

theorem fold_continuous : Continuous fold := continuous_fst.abs.prodMk (continuous_const.sub continuous_snd.abs)

theorem fold_near {site : Plane} (inside : site ∈ sites) : ∀ᶠ point in 𝓝 (faceCoordinates site), fold point ∈ sites := by
  have radius := (continuous_fst.comp fold_continuous).continuousAt (x := faceCoordinates site)
  have angle := (continuous_snd.comp fold_continuous).continuousAt (x := faceCoordinates site)
  have below : (fold (faceCoordinates site)).1 < 3 / 8 := (fold_base inside).symm ▸ inside.1.2
  have above : 0 < (fold (faceCoordinates site)).2 := (fold_base inside).symm ▸ inside.2.1
  filter_upwards [radius.eventually_lt_const below, angle.eventually_const_lt above] with point hr hz
  exact ⟨⟨abs_nonneg _,hr⟩,hz,sub_le_self _ (abs_nonneg _)⟩

theorem in_collar {site : Plane} (inside : site ∈ sites) : site ∈ collar :=
  ⟨⟨inside.1.1,inside.1.2.le⟩,⟨inside.2.1.le,inside.2.2⟩⟩

theorem reflected_continuous {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {site : Plane} (inside : site ∈ sites) : ContinuousAt (reflected value) (faceCoordinates site) := by
  have limit := fold_continuous.continuousAt (x := faceCoordinates site) |>.tendsto
  rw [fold_base inside] at limit
  have within := tendsto_nhdsWithin_iff.mpr ⟨limit, (fold_near inside).mono fun _ h => in_collar h⟩
  change Tendsto (value ∘ fold) _ (𝓝 (value (fold (faceCoordinates site))))
  rw [fold_base inside]
  exact (extend.1 site (in_collar inside)).tendsto.comp within

theorem step_limit (site : Plane) : Tendsto (inward site) positiveSteps (𝓝 (faceCoordinates site)) := by
  have regular : Continuous (inward site) := (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  simpa [inward, faceCoordinates] using (regular.tendsto 0).mono_left (show positiveSteps ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem step_quadrant {site : Plane} (inside : site ∈ sites) : ∀ᶠ step in positiveSteps, inward site step ∈ quadrant := by
  have small {bound : ℝ} (pos : 0 < bound) : ∀ᶠ step : ℝ in 𝓝[>] 0, step < bound :=
    (gt_mem_nhds pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),small (sub_pos.mpr inside.1.2),small inside.2.1]
    with step hs hr hz
  change 0 < step at hs
  exact ⟨⟨add_pos_of_nonneg_of_pos inside.1.1 hs,by change site.1 + step < _; linarith⟩,
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr inside.2.2) hs,by change wall - site.2 + step < wall; linarith⟩

theorem reflect_eq {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ quadrant) : reflected value point = uncurry height (logSite point) := by
  have label : wall - point.2 ∈ Ioo 0 wall := ⟨sub_pos.mpr inside.2.2,sub_lt_self _ inside.2.1⟩
  have er := Real.exp_log inside.1.1
  have box : (Real.exp (Real.log point.1),wall - point.2) ∈ collar := by
    rw [er]; exact ⟨⟨inside.1.1.le,inside.1.2.le⟩,⟨label.1.le,label.2.le⟩⟩
  simpa only [reflected, fold, abs_of_pos inside.1.1, abs_of_pos inside.2.1, er, logSite, uncurry] using
    extend.2 (Real.log point.1) (wall - point.2) box

theorem field_derivative {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    (smooth : ChamberSmooth height) {point : Plane} (inside : point ∈ quadrant) :
    DifferentiableAt ℝ (reflected value) point ∧ ∀ vel : Plane, fderiv ℝ (reflected value) point vel =
      vel.1 * (derivAxis 0 height (Real.log point.1) (wall-point.2) / point.1) -
        vel.2 * derivAxis 1 height (Real.log point.1) (wall-point.2) := by
  have germ : reflected value =ᶠ[𝓝 point] uncurry height ∘ logSite :=
    eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside) fun _ hp => reflect_eq extend hp
  have label : wall - point.2 ∈ Ioo 0 wall := ⟨sub_pos.mpr inside.2.2,sub_lt_self _ inside.2.1⟩
  have hd := (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show logSite point ∈ univ ×ˢ Ioo 0 wall from ⟨trivial,label⟩))).differentiableAt (by simp)
  let radial := (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let angular := (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have logD := (Real.hasDerivAt_log inside.1.1.ne').hasFDerivAt.comp point radial.hasFDerivAt
  have angD : HasFDerivAt (fun arg : Plane => wall - arg.2) (-angular) point := by
    exact (angular.hasFDerivAt (x := point)).neg.const_add wall
  have mapD := hd.hasFDerivAt.comp point (logD.prodMk angD)
  have diff := mapD.congr_of_eventuallyEq germ
  refine ⟨diff.differentiableAt,fun vel => ?_⟩
  rw [diff.fderiv]
  let pos := logSite point
  change (fderiv ℝ (uncurry height) pos) (vel.1 * point.1⁻¹,-vel.2) =
    vel.1 * (derivAxis 0 height pos.1 pos.2 / point.1) - vel.2 * derivAxis 1 height pos.1 pos.2
  rw [FoldedContactFrameCalculus.partial_eq (site := pos) hd 0, FoldedContactFrameCalculus.partial_eq (site := pos) hd 1]
  have split : (vel.1 * point.1⁻¹,-vel.2) = (vel.1 * point.1⁻¹) • FoldedContactFrameCalculus.axisVector 0 -
      vel.2 • FoldedContactFrameCalculus.axisVector 1 := by ext <;> simp [FoldedContactFrameCalculus.axisVector]
  rw [split,map_sub,map_smul,map_smul]; simp only [smul_eq_mul,div_eq_mul_inv]; ring

theorem directional_bounds {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection data rows) height)
    {value : Plane → ℝ} (extend : ExtendsHeight height value) (vel : Plane) :
    ∃ bound : ℝ, ∀ point ∈ quadrant, |fderiv ℝ (reflected value) point vel| ≤ bound := by
  obtain ⟨bound,_,chart⟩ := FoldedAxialRadiusDerivatives.derivative_bounds tube rows cap buffer
  refine ⟨|vel.1| * (1 / √param + 2 * bound) + |vel.2| * bound, fun point hp => ?_⟩
  have label : wall - point.2 ∈ Ioo 0 wall := ⟨sub_pos.mpr hp.2.2,sub_lt_self _ hp.2.1⟩
  obtain ⟨radial,angular,regular⟩ := chart point.1 ⟨hp.1.1,hp.1.2.trans (by norm_num)⟩ _ label
  have both := FoldedAxialRadiusSlope.partial_bounds positive hp.1.1 label gate radial angular regular
  rw [(field_derivative extend smooth hp).2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left both.1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left both.2 (abs_nonneg _))

end Cartan.AxialFaceHeightDerivatives
