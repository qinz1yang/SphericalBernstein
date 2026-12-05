import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.UniformMeridianInverse
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Set Filter Topology

namespace Cartan.BindingDecayPolarEstimates

open Folded FoldedBindingCollar SharpContinuation

theorem radius_tail {param width : ℝ} (paramPos : 0 < param) (widthPos : 0 < width) :
    ∃ start : ℝ, ∀ logq ≥ start, radiusAt param logq < width := by
  refine ⟨Real.log (param / width^2) / 2, ?_⟩
  intro logq beyond
  have large : param / width^2 ≤ Real.exp (2*logq) := by
    rw [← Real.exp_log (div_pos paramPos (sq_pos_of_pos widthPos))]
    exact Real.exp_le_exp.mpr (by linarith)
  have mul := (div_le_iff₀ (sq_pos_of_pos widthPos)).mp large
  apply (Real.sqrt_lt' widthPos).mpr
  apply (div_lt_iff₀ (by positivity : 0 < param+Real.exp (2*logq))).mpr
  nlinarith only [mul, mul_pos paramPos (sq_pos_of_pos widthPos)]

theorem frame_error {param sectionMap} (polar : PolarFrame param sectionMap) {eps : ℝ} (positive : 0 < eps) :
    ∃ width > (0 : ℝ), ∀ radial, |radial| < width → ∀ label ∈ Icc (0 : ℝ) (Real.pi/6),
      |polar.point (radial,label) 2| ≤ eps ∧ |polar.normal (radial,label) 2 - 1| ≤ eps := by
  apply UniformMeridianInverse.compact_strip (region := Icc 0 (Real.pi/6)) isCompact_Icc
    (test := fun pair => |polar.point pair 2| ≤ eps ∧ |polar.normal pair 2 - 1| ≤ eps)
  intro label inside
  have atZero : (0 : ℝ) ∈ Icc 0 polar.width := ⟨le_rfl,polar.positive.le⟩
  have pointCont := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt.comp
    (polar.point_smooth 0 atZero label inside).continuousAt
  have normalCont := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt.comp
    (polar.normal_smooth 0 atZero label inside).continuousAt
  have pointZero : polar.point (0,label) 2 = 0 := congrArg (fun vec : Vec 3 => vec 2) (polar.limit_frame label inside).1
  have normalOne : polar.normal (0,label) 2 = 1 := congrArg (fun vec : Vec 3 => vec 2) (polar.limit_frame label inside).2
  filter_upwards [Metric.tendsto_nhds.mp pointCont.tendsto eps positive,
    Metric.tendsto_nhds.mp normalCont.tendsto eps positive] with pair hp hn
  change dist (polar.point pair 2) (polar.point (0,label) 2) < eps at hp
  change dist (polar.normal pair 2) (polar.normal (0,label) 2) < eps at hn
  exact ⟨by simpa only [Real.dist_eq, pointZero, sub_zero] using hp.le,
    by simpa only [Real.dist_eq, normalOne] using hn.le⟩

theorem sine_error {amp eps : ℝ} {point normal : Vec 3} (smallPoint : |point 2| ≤ eps)
    (smallNormal : |normal 2 - 1| ≤ eps) :
    |Real.sin amp| ≤ |(Real.cos amp • point + Real.sin amp • normal) 2| + 2*eps := by
  have estimate : |Real.cos amp * point 2| ≤ eps := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans smallPoint
  have estimate' : |Real.sin amp * (normal 2 - 1)| ≤ eps := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)).trans smallNormal
  let value := Real.cos amp * point 2 + Real.sin amp * normal 2
  have rewriteSin : Real.sin amp = value - (Real.cos amp * point 2 + Real.sin amp * (normal 2 - 1)) := by dsimp [value]; ring
  calc |Real.sin amp| = |value - (Real.cos amp * point 2 + Real.sin amp * (normal 2 - 1))| := congrArg abs rewriteSin
    _ ≤ |value| + |Real.cos amp * point 2 + Real.sin amp * (normal 2 - 1)| := abs_sub ..
    _ ≤ |value| + 2*eps := by linarith only [abs_add_le (Real.cos amp * point 2) (Real.sin amp * (normal 2 - 1)),estimate,estimate']

theorem close_labels {height : Field ℝ} (continuousHeight : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    {logq eps : ℝ} (bound : ∀ label ∈ Ioo (0 : ℝ) (Real.pi/6), |height logq label| ≤ eps) :
    ∀ label ∈ Icc (0 : ℝ) (Real.pi/6), |height logq label| ≤ eps := by
  have close : closure (Ioo (0 : ℝ) (Real.pi/6)) = Icc 0 (Real.pi/6) := closure_Ioo (by positivity : 0 < Real.pi/6).ne
  have cont : ContinuousOn (fun z : ℝ => |height logq z|) (Icc (0 : ℝ) (Real.pi/6)) := by
    apply (continuousHeight.comp (f := fun z : ℝ => (logq,z))
      (continuous_const.prodMk continuous_id).continuousOn ?_).abs
    intro z hz; exact ⟨trivial,by change -(Real.pi/6) ≤ z ∧ z ≤ Real.pi/6; exact ⟨by linarith [hz.1,Real.pi_pos],hz.2⟩⟩
  intro z hz
  exact le_on_closure bound (close ▸ cont) continuousOn_const (close ▸ hz)

end Cartan.BindingDecayPolarEstimates
