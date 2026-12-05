import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedSpliceSheetRecovery
import Cartan.Lib.FoldedAxialBarrierContact

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedAxialMeridianSupport

open Folded FoldedCenterPreparation FoldedAxialBarrierContact FoldedAxialRadiusDerivatives
open FoldedSignedParallelCoordinates FoldedAngularReflectionLaw FoldedSpliceChamberFibres

def compactify (pos : Parameter) : Parameter := (compactAxis pos.1,pos.2)

private theorem of_recovery (chart : Parameter → Vec 4) (base : Parameter) (amp : ℝ)
    (touch : base.2.2 = amp * profile base.1) (inverse : Vec 4 → Parameter)
    (atBase : inverse (chart (compactify base)) = compactify base)
    (smooth : ContDiffAt ℝ ∞ inverse (chart (compactify base)))
    (law : ∀ᶠ pos in 𝓝 (compactify base), inverse (chart pos) = pos) :
    let sample := chart ∘ compactify
    ∃ field : Vec 4 → ℝ, ContDiffAt ℝ ∞ field (sample base) ∧ field (sample base) = 0 ∧
      (∀ᶠ pos in 𝓝 base, field (sample pos) = pos.2.2 - amp * profile pos.1) ∧
      HasDerivAt (fun amount => field (sample (base.1,base.2.1,amount))) 1 base.2.2 := by
  intro sample
  let compact := compactify base
  let residual := fun pos : Parameter => pos.2.2 - amp * (1 - 4 * (pos.1 ^ 2 / (1 - pos.1 ^ 2)))
  have residualSmooth : ContDiffAt ℝ ∞ residual compact := by
    dsimp only [residual]
    have denominator : 1 - compact.1 ^ 2 ≠ 0 := (sub_pos.mpr (compactAxis_lt base.1)).ne'
    fun_prop (disch := exact denominator)
  have recovered (radius : ℝ) : compactAxis radius ^ 2 / (1 - compactAxis radius ^ 2) = radius ^ 2 := by
    rw [div_eq_iff (sub_pos.mpr (compactAxis_lt radius)).ne',compactAxis_sq]
    field_simp [show 1 + radius ^ 2 ≠ 0 by positivity]
    <;> ring
  have reparam : Continuous compactify := by
    unfold compactify compactAxis
    have root : ∀ pos : Parameter, √(1 + pos.1 ^ 2) ≠ 0 := fun pos => (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuous_fst.div ((continuous_const.add (continuous_fst.pow 2)).sqrt) root).prodMk continuous_snd
  have agree : ∀ᶠ pos in 𝓝 base, (residual ∘ inverse) (sample pos) = pos.2.2 - amp * profile pos.1 := by
    have limit : Tendsto compactify (𝓝 base) (𝓝 compact) := reparam.continuousAt
    filter_upwards [limit.eventually law] with pos equal
    change residual (inverse (chart (compactify pos))) = _
    rw [equal]
    simp only [residual, compactify, recovered, profile]
  have zero := agree.self_of_nhds.trans (sub_eq_zero.mpr touch)
  have rs : ContDiffAt ℝ ∞ residual (inverse (sample base)) := atBase.symm ▸ residualSmooth
  refine ⟨residual ∘ inverse, rs.comp (sample base) smooth, zero, agree, ?_⟩
  have line : Continuous (fun amount : ℝ => (base.1,base.2.1,amount)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have limit : Tendsto (fun amount : ℝ => (base.1,base.2.1,amount)) (𝓝 base.2.2) (𝓝 base) :=
    line.continuousAt
  have same : (fun amount => (residual ∘ inverse) (sample (base.1,base.2.1,amount))) =ᶠ[𝓝 base.2.2]
      fun amount => amount - amp * profile base.1 := limit.eventually agree
  exact ((hasDerivAt_id' base.2.2).sub_const (amp * profile base.1)).congr_of_eventuallyEq same

theorem defining_germ {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {amp : ℝ} {site : ℝ × ℝ} {value : ℝ × ℝ → ℝ} (support : Supports value amp site) (small : |amp| ≤ 1 / 2 ^ 20) :
    let sample := packedChart data rows param ∘ compactify
    let base : Parameter := (site.1,site.2,value site)
    ∃ field : Vec 4 → ℝ, ContDiffAt ℝ ∞ field (sample base) ∧ field (sample base) = 0 ∧
      (∀ᶠ pos in 𝓝 base, field (sample pos) = pos.2.2 - amp * profile pos.1) ∧
      HasDerivAt (fun amount => field (sample (site.1,site.2,amount))) 1 (value site) := by
  intro sample base
  have profileBound : |profile site.1| ≤ 1 := by
    obtain ⟨lo,hi⟩ := support.1
    rw [abs_le,profile]
    constructor <;> nlinarith [sq_nonneg site.1, mul_nonneg (sub_nonneg.mpr hi.le) (by linarith : 0 ≤ 3 / 8 + site.1)]
  have valid : Valid (compactify base) := by
    have labelBound : -(Real.pi / 6) ≤ site.2 := by linarith [Real.pi_pos,support.2.1.1]
    refine ⟨compactAxis_lt _, ⟨labelBound,support.2.1.2⟩, ?_⟩
    change |value site| ≤ _
    rw [support.2.2.1,abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg amp) profileBound).trans small).trans (by norm_num)
  obtain ⟨inverse,atBase,smooth,law⟩ := FoldedSpliceSheetRecovery.smooth_recovery positive tube cap buffer valid
  exact of_recovery (packedChart data rows param) base amp support.2.2.1 inverse atBase smooth.self_of_nhds law

end Cartan.FoldedAxialMeridianSupport
