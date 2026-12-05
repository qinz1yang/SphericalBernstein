import Cartan.Lib.FoldedSlabTraceExtension
import Cartan.Lib.FoldedContactBlockBudget

noncomputable section

open Set Filter Topology

namespace Cartan.Proof.FrozenForceBuffer

open Folded FoldedSquareTube FoldedRowBanachParameter FoldedSlabSourceChart FoldedSlabFittedFrame
open FoldedSlabTraceExtension FoldedPhysicalParallelCoordinates FoldedContactBlockBudget

abbrev Shape := Fin 4 → ℝ
abbrev Perturbation := Parameter × Shape
abbrev Sample := Site × (Shape × ℝ)

def jacobian (shape : Shape) (angle : ℝ) : ℝ :=
  ∏ index, (Real.cos angle - shape index * Real.sin angle)

private theorem jacobian_lower {shape : Shape} {angle : ℝ} (bounded : ‖shape‖ ≤ 5)
    (height : |angle| ≤ heightGate) : 1 / 2 < jacobian shape angle := by
  have entry (index : Fin 4) : |shape index| ≤ 5 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).1 bounded index
  have factor (index : Fin 4) : 15 / 16 ≤ Real.cos angle - shape index * Real.sin angle :=
    (show (15 / 16 : ℝ) ≤ minStretch 5 by norm_num [minStretch,heightGate]).trans (stretch_bounds height (entry index)).1
  calc
    (1 / 2 : ℝ) < (15 / 16 : ℝ) ^ 4 := by norm_num
    _ = ∏ _ : Fin 4, (15 / 16 : ℝ) := by norm_num
    _ ≤ jacobian shape angle := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun index _ => factor index)

def window : Set Sample :=
  (Icc (Real.log (1/3)) (Real.log 12) ×ˢ Icc (0 : ℝ) (Real.pi/6)) ×ˢ
    (Metric.closedBall (0 : Shape) 5 ×ˢ Icc (-heightGate) heightGate)

def value (data : MovingData) (dim : ℕ) (param : ℝ) (change : Perturbation) (point : Sample) : ℝ :=
  radiusTrace dim param (modelSection data param change.1) (timeAxis point.1.1) point.1.2 /
    jacobian (point.2.1 + change.2) point.2.2

def stable (data : MovingData) (dim : ℕ) (param allowance : ℝ) (change : Perturbation) (point : Sample) : Prop :=
  RadialDescent (modelSection data param change.1) → point.1.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    |value data dim param change point - value data dim param 0 point| ≤ allowance ∧
      1 / 2 ≤ jacobian (point.2.1 + change.2) point.2.2

private theorem local_stable {data : MovingData} {param allowance : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (desc : RadialDescent (reference data param))
    (chart : FittedChart data param) (dim : ℕ) (positive : 0 < allowance) {point : Sample}
    (member : point ∈ window) : ∀ᶠ arg : Perturbation × Sample in 𝓝 (0,point),
      stable data dim param allowance arg.1 arg.2 := by
  let origin : Perturbation × Sample := (0,point)
  let lift := fun arg : Perturbation × Sample => (arg.1.1,timeAxis arg.2.1.1,arg.2.1.2)
  have lc : ContinuousAt lift origin := by
    dsimp [lift,timeAxis,FoldedSquareInverse.logSquare,FoldedSlice.targetLevel]
    fun_prop (disch := positivity)
  have inside : timeAxis point.1.1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr (FoldedSlice.targetLevel_mem _).1,
      (Real.sqrt_lt' one_pos).mpr (by simpa using (FoldedSlice.targetLevel_mem point.1.1).2)⟩
  obtain ⟨trace,tc,agree⟩ := trace_chart hp tube desc chart dim (site := (timeAxis point.1.1,point.1.2)) inside member.1.2
  let den := fun arg : Perturbation × Sample => jacobian (arg.2.2.1 + arg.1.2) arg.2.2.2
  have dc : ContinuousAt den origin := by dsimp [den,jacobian]; fun_prop
  have bounded : ‖point.2.1‖ ≤ 5 := by simpa only [Metric.mem_closedBall,dist_zero_right] using member.2.1
  have lower : 1 / 2 < den origin := by
    simpa only [den,origin,Prod.snd_zero,add_zero] using jacobian_lower bounded (abs_le.mpr member.2.2)
  let quotient := fun arg => trace (lift arg) / den arg
  have qc : ContinuousAt quotient origin := (tc.comp (f := lift) lc).div dc (by linarith only [lower] : den origin ≠ 0)
  have agrees : ∀ᶠ arg in 𝓝 origin, RadialDescent (modelSection data param arg.1.1) →
      arg.2.1.2 ∈ Ioo (0 : ℝ) (Real.pi/6) → quotient arg = value data dim param arg.1 arg.2 := by
    filter_upwards [lc.tendsto agree] with arg equal descent valid
    exact congrArg (· / den arg) (equal descent valid)
  let freeze := fun arg : Perturbation × Sample => ((0 : Perturbation),arg.2)
  have fc : ContinuousAt freeze origin := by fun_prop
  have close : ∀ᶠ arg in 𝓝 origin, |quotient arg - quotient (freeze arg)| < allowance :=
    ((qc.sub (qc.comp (f := freeze) fc)).abs).eventually (gt_mem_nhds (by simpa [freeze,origin] using positive))
  have zeroDesc : RadialDescent (modelSection data param 0) := by
    simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using desc
  filter_upwards [close,agrees,fc.tendsto agrees,dc.tendsto.eventually_const_lt lower] with arg hc ha hz hd
  intro descent valid
  rw [ha descent valid,hz zeroDesc valid] at hc
  exact ⟨hc.le,hd.le⟩

theorem uniform_stable {data : MovingData} {param allowance : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (desc : RadialDescent (reference data param))
    (chart : FittedChart data param) (dim : ℕ) (positive : 0 < allowance) :
    ∀ᶠ change : Perturbation in 𝓝 0, ∀ point ∈ window, stable data dim param allowance change point := by
  have compact : IsCompact window := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall (0 : Shape) 5).prod isCompact_Icc)
  exact compact.eventually_forall_of_forall_eventually (P := stable data dim param allowance)
    (fun _ member => local_stable hp tube desc chart dim positive member)

end Cartan.Proof.FrozenForceBuffer
