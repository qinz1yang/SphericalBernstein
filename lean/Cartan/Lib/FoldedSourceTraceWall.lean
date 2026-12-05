import Cartan.Lib.ParametricWallGapDivision
import Cartan.Lib.FittedSourceTraceFrame
import Cartan.Lib.FoldedTraceMotion

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedSourceTraceWall

open Folded FoldedSourceTraceJets FoldedRowBanachParameter FoldedSquareTube FoldedTraceMotion
open FittedSourceTraceFrame FoldedPhysicalParallelCoordinates

set_option maxHeartbeats 1000000

abbrev wall : ℝ := Real.pi / 6
abbrev half := Icc (0 : ℝ) wall
abbrev normal (data : MovingData) (param : ℝ) (change : Parameter) := compactNormal (ray data param change)

def gapField (field : Joint → Vec 4) (index : Fin 3) (arg : Joint) := gap (field arg).ofLp index

def closedGap (field : Joint → Vec 4) (index : Fin 3) : Joint → ℝ :=
  if index = 2 then ParametricWallGapDivision.divide wall (gapField field index) else gapField field index

theorem gap_regular {field : Joint → Vec 4} {arg : Joint} (hs : ContDiffAt ℝ 1 field arg) (index : Fin 3) :
    ContDiffAt ℝ 1 (gapField field index) arg := by
  have comps := (contDiffAt_piLp 2).mp hs
  fin_cases index
  · exact comps 0
  · exact (comps 0).add (contDiffAt_const.mul (comps 1))
  · exact (comps 0).sub (contDiffAt_const.mul (comps 1))

theorem closedGap_cont {field : Joint → Vec 4} {arg : Joint} (hs : ContDiffAt ℝ 1 field arg)
    (vanishes : ∀ base, gapField field 2 (base,wall) = 0) (index : Fin 3) :
    ContinuousAt (closedGap field index) arg := by
  by_cases last : index = 2
  · subst index
    exact ParametricWallGapDivision.divide_continuousAt (gap_regular hs 2) vanishes
  · simpa only [closedGap, if_neg last] using (gap_regular hs index).continuousAt

theorem half_signed {label : ℝ} (member : label ∈ half) : label ∈ labels :=
  ⟨by linarith [member.1, Real.pi_pos], member.2⟩

private theorem fixed_gap {vec : Vec 4} (fixed : vec = Mirror.wall.linear vec) : gap vec.ofLp 2 = 0 := by
  have comp : vec 0 = (vec 0 + √3 * vec 1) / 2 := congrArg (fun point : Vec 4 => point 0) fixed
  change vec 0 - √3 * vec 1 = 0
  linarith

theorem vanishing (data : MovingData) (param : ℝ) (base : Parameter × ℝ) :
    gapField (joined (ray data param)) 2 (base,wall) = 0 ∧ gapField (joined (normal data param)) 2 (base,wall) = 0 := by
  let rows := rowsAt data param base.1
  have fixed := Mirror.wall.physical data rows param base.2 wall
  have fixedNormal := Mirror.wall.physical_normal data rows param base.2 wall
  have edge : 2 * wall - wall = wall := by ring
  change ray data param base.1 base.2 (2 * wall - wall) = _ at fixed
  change normal data param base.1 base.2 (2 * wall - wall) = (1 : ℝ) • _ at fixedNormal
  rw [edge] at fixed fixedNormal
  rw [one_smul] at fixedNormal
  exact ⟨fixed_gap fixed, fixed_gap fixedNormal⟩

theorem gapRatio {point normalField : Joint → Vec 4} (index : Fin 3) {arg : Joint} (off : arg.2 ≠ wall) :
    closedGap normalField index arg / closedGap point index arg = gapField normalField index arg / gapField point index arg := by
  by_cases last : index = 2
  · simp only [closedGap, if_pos last, ParametricWallGapDivision.divide, if_neg off,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr (Ne.symm off))]
  · simp only [closedGap, if_neg last]

theorem denominator_positive {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {site : Site} (hb : site.1 ∈ band) (hl : site.2 ∈ half) (index : Fin 3) :
    0 < closedGap (joined (ray data param)) index ((0,site.1),site.2) := by
  obtain ⟨lower, positive, control⟩ := gap_control hp tube
  let field := joined (ray data param)
  let position := fun label : ℝ => (((0 : Parameter),site.1),label)
  let weight := fun label : ℝ => factor param (entry data param (site.1,label)) * lower
  have relate (label : ℝ) (valid : label ∈ half) : weight label * sourceGap label index ≤ gapField field index (position label) := by
    simpa only [weight, field, position, gapField, joined, ray, rowsAt, model_zero, FoldedPhysicalTraceFrame.physical,
      sectionAt] using control (site.1,label) hb (half_signed valid) index
  have posWeight (label : ℝ) : 0 < weight label := mul_pos
    (Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt hp (entry_bounds (site := (site.1,label)) tube hb).2))) positive
  have within (label : ℝ) (inside : label ∈ Ioo 0 wall) : weight label / 2 ≤ closedGap field index (position label) := by
    have bd := relate label (Ioo_subset_Icc_self inside)
    have src := FoldedOrbitGapForms.half_source_bounds inside
    have wp := posWeight label
    fin_cases index
    · change _ ≤ gapField field 0 (position label)
      exact (show weight label / 2 ≤ weight label * sourceGap label 0 by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa using src.1) wp.le).trans bd
    · change _ ≤ gapField field 1 (position label)
      exact (show weight label / 2 ≤ weight label * sourceGap label 1 by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa using src.2.1) wp.le).trans bd
    · change _ ≤ ParametricWallGapDivision.divide wall (gapField field 2) (position label)
      simp only [ParametricWallGapDivision.divide, position, if_neg inside.2.ne]
      apply (le_div_iff₀ (sub_pos.mpr inside.2)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith : weight label / 2 ≤ weight label)
        (sub_nonneg.mpr inside.2.le)).trans ((mul_le_mul_of_nonneg_left src.2.2 wp.le).trans bd)
  have entryCont : ContinuousAt (fun label => entry data param (site.1,label)) site.2 :=
    (((contDiffAt_piLp 2).mp (entry_regular tube hb) 2).continuousAt.comp
      (f := fun label : ℝ => (site.1,label)) (continuousAt_const.prodMk continuousAt_id))
  have axCont := (FoldedPhysicalCenterFrame.coordinate_smooth hp (entry_bounds tube hb).2).continuousAt.comp
    (f := fun label => entry data param (site.1,label)) entryCont
  have weightCont : ContinuousAt weight site.2 := ((continuousAt_const.sub (axCont.pow 2)).sqrt).mul continuousAt_const
  have gapCont := (closedGap_cont ((ray_regular (point := position site.2) hp tube hb).of_le (by decide))
    (fun base => (vanishing data param base).1) index).comp (f := position) (by dsimp [position]; fun_prop)
  have edgePos : (0 : ℝ) < wall := by positivity
  haveI : (𝓝[Ioo (0 : ℝ) wall] site.2).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo edgePos.ne]; exact hl)
  exact (half_pos (posWeight site.2)).trans_le (le_of_tendsto_of_tendsto (b := 𝓝[Ioo (0 : ℝ) wall] site.2)
    (weightCont.div_const 2).continuousWithinAt gapCont.continuousWithinAt
    (by filter_upwards [self_mem_nhdsWithin] with label inside using within label inside))

end Cartan.FoldedSourceTraceWall
