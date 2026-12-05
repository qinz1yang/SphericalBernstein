import Cartan.Lib.BindingDividedRayJet
import Cartan.Lib.BindingPolarMetricModel

noncomputable section

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDividedPolarJet

open FoldedBindingCollar BindingPolarMetricModel BindingDividedRayJet BindingDiskAngularInversion

set_option maxHeartbeats 1500000

abbrev heightCap : ℝ := 1 / 2 ^ 23
abbrev slopeCap : ℝ := 1 / 240000

def scaleRate (radial : ℝ) (idx : Fin 3) : ℝ := if idx = 0 then -(1 - radial ^ 2) else 0

def part {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site)
    (value : ℝ) (gradient : Gradient) (idx : Fin 3) :=
  readRate (angular polar site) (column polar site idx) (scaleRate site.1 idx) value gradient

def clock (radial : ℝ) := (Real.sqrt (1 - radial ^ 2))⁻¹

def length {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site) :=
  ‖column polar (site.1, site.2.1, 0) 1‖

def drift {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site) :=
  ⟪clock site.1 • column polar (site.1, site.2.1, 0) 0, column polar (site.1, site.2.1, 0) 1⟫_ℝ /
    length polar site ^ 2

def majorant {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site)
    (timePart labelPart : ℝ) :=
  (clock site.1 * timePart - drift polar site * labelPart) ^ 2 + labelPart ^ 2 / length polar site ^ 2

def Good {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site)
    (value : ℝ) (gradient : Gradient) : Prop :=
  |angular polar site 2 - value - Real.sin site.2.2| < Real.sin heightCap ∧
  1 / 2 < part polar site value gradient 2 ∧
  majorant polar site (part polar site value gradient 0) (part polar site value gradient 1) < slopeCap ^ 2

theorem column_cont {param sectionMap} (polar : PolarFrame param sectionMap) {site : Site}
    (rad : site.1 ∈ Icc 0 polar.width) (label : site.2.1 ∈ Icc 0 (Real.pi / 6)) (idx : Fin 3) :
    ContinuousAt (fun arg => column polar arg idx) site := by
  apply ((angular_smooth polar rad label).continuousAt_fderiv (by simp)).clm_apply
  fin_cases idx <;> simp [directions] <;> fun_prop

private theorem length_zero {param sectionMap} (polar : PolarFrame param sectionMap) {label : ℝ}
    (mem : label ∈ Icc 0 (Real.pi / 6)) (height : ℝ) : length polar (0, label, height) = 1 := by
  rw [length, columns_zero polar mem 0]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [limitLabel, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Real.sin_sq_add_cos_sq]

private theorem good_zero {param sectionMap} (polar : PolarFrame param sectionMap) {label height : ℝ}
    (mem : label ∈ Icc 0 (Real.pi / 6)) (gate : height ∈ heightWindow) : Good polar (0,label,height) 0 0 := by
  have sine := Real.sin_pos_of_pos_of_lt_pi (show 0 < heightCap by norm_num)
    (show heightCap < Real.pi by unfold heightCap; linarith [Real.pi_gt_three])
  have size : |height| ≤ heightCap := abs_le.mpr gate
  have cosine := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg height)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
    (show |height| < Real.pi / 3 by unfold heightCap at size; linarith [Real.pi_gt_three])
  rw [Real.cos_abs, Real.cos_pi_div_three] at cosine
  simp [Good, part, readRate, angular_zero polar mem, columns_zero polar mem, limitLabel, limitHeight,
    limitAngular, majorant, slopeCap]
  exact ⟨by simpa [heightCap] using sine, by simpa using cosine⟩

abbrev Parameters := ℝ × ℝ × Gradient

private theorem good_near {param sectionMap} (polar : PolarFrame param sectionMap) (pair : ℝ × ℝ)
    (mem : pair.1 ∈ Icc 0 (Real.pi / 6)) (gate : pair.2 ∈ heightWindow) :
    ∀ᶠ point : Parameters × (ℝ × ℝ) in 𝓝 (0,pair),
      Good polar (point.1.1, point.2) point.1.2.1 point.1.2.2 := by
  let base : Parameters × (ℝ × ℝ) := (0,pair)
  let site := fun point : Parameters × (ℝ × ℝ) => (point.1.1, point.2)
  let center := fun point : Parameters × (ℝ × ℝ) => (point.1.1, point.2.1, (0 : ℝ))
  have sc : ContinuousAt site base := by dsimp [site]; fun_prop
  have cc : ContinuousAt center base := by dsimp [center]; fun_prop
  have rad : (0 : ℝ) ∈ Icc 0 polar.width := ⟨le_rfl,polar.positive.le⟩
  have ac : ContinuousAt (fun point => angular polar (site point)) base :=
    (angular_smooth polar (site := site base) rad mem).continuousAt.comp sc
  have col (idx : Fin 3) : ContinuousAt (fun point => column polar (site point) idx) base :=
    (column_cont polar (site := site base) rad mem idx).comp sc
  have cen (idx : Fin 3) : ContinuousAt (fun point => column polar (center point) idx) base :=
    (column_cont polar (site := center base) rad mem idx).comp cc
  have coord {f : Parameters × (ℝ × ℝ) → Vec 3} (hc : ContinuousAt f base) :
      ContinuousAt (fun pt => f pt 2) base := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.continuousAt.comp hc
  have scaleCont (idx : Fin 3) : ContinuousAt (fun pt => scaleRate (site pt).1 idx) base := by
    dsimp [scaleRate, site]; split_ifs <;> fun_prop
  have pc (idx : Fin 3) : ContinuousAt (fun pt => part polar (site pt) pt.1.2.1 pt.1.2.2 idx) base := by
    unfold part readRate
    exact ((coord (col idx)).sub (continuousAt_fst.snd.snd.clm_apply
      ((matrixPart.continuous.continuousAt.comp (col idx)).add ((scaleCont idx).smul (matrixPart.continuous.continuousAt.comp ac))))).add
      ((scaleCont idx).mul continuousAt_fst.snd.fst)
  have clockCont : ContinuousAt (fun pt => clock (site pt).1) base := by
    unfold clock
    exact ((continuousAt_const.sub (sc.fst.pow 2)).sqrt).inv₀ (by simp [base,site])
  have lc : ContinuousAt (fun pt => length polar (site pt)) base := (cen 1).norm
  have nz : length polar (site base) ^ 2 ≠ 0 := by
    change length polar (0, pair.1, pair.2) ^ 2 ≠ 0
    rw [length_zero polar mem]; norm_num
  have dc : ContinuousAt (fun pt => drift polar (site pt)) base :=
    (((clockCont.smul (cen 0)).inner (cen 1)).div (lc.pow 2) nz)
  have mc : ContinuousAt (fun pt => majorant polar (site pt)
      (part polar (site pt) pt.1.2.1 pt.1.2.2 0) (part polar (site pt) pt.1.2.1 pt.1.2.2 1)) base :=
    (((clockCont.mul (pc 0)).sub (dc.mul (pc 1))).pow 2).add (((pc 1).pow 2).div (lc.pow 2) nz)
  have vc : ContinuousAt (fun pt => |angular polar (site pt) 2 - pt.1.2.1 - Real.sin (site pt).2.2|) base :=
    (((coord ac).sub continuousAt_fst.snd.fst).sub (Real.continuous_sin.continuousAt.comp sc.snd.snd)).abs
  obtain ⟨v,t,s⟩ := good_zero polar mem gate
  exact (vc.eventually_lt continuousAt_const v).and
    ((continuousAt_const.eventually_lt (pc 2) t).and (mc.eventually_lt continuousAt_const s))

theorem uniform {param sectionMap} (polar : PolarFrame param sectionMap) :
    ∃ delta > (0 : ℝ), ∀ (radial value : ℝ) (gradient : Gradient), |radial| < delta → |value| < delta → ‖gradient‖ < delta →
      ∀ label ∈ Icc 0 (Real.pi / 6), ∀ height ∈ heightWindow, Good polar (radial,label,height) value gradient := by
  let region := Icc (0 : ℝ) (Real.pi / 6) ×ˢ heightWindow
  have compact : IsCompact region := isCompact_Icc.prod isCompact_Icc
  have near := compact.eventually_forall_of_forall_eventually (x₀ := (0 : Parameters))
    (P := fun (data : Parameters) pair => Good polar (data.1,pair) data.2.1 data.2.2)
    (fun pair mem => good_near polar pair mem.1 mem.2)
  obtain ⟨delta,pos,inside⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨delta,pos,?_⟩
  intro radial value gradient hr hv hg label hl height hh
  have inBall : (radial,value,gradient) ∈ ball (0 : Parameters) delta := by
    rw [mem_ball_zero_iff]
    exact max_lt hr (max_lt hv hg)
  exact inside inBall (label,height) ⟨hl,hh⟩

end Cartan.BindingDividedPolarJet
