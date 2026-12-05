import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedContactRegularFrame

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.SlabCenterTubeColumns

set_option backward.isDefEq.respectTransparency false

open BindingCayleyColumns FoldedContactGram

abbrev Site := ℝ × ℝ × ℝ

def stations (time label : ℝ) : Coords 3 := ![time, label, 0]

def line (time label : ℝ) (axis : Fin 3) (arg : ℝ) : Site :=
  ![(arg, label, 0), (time, arg, 0), (time, label, arg)] axis

def chartSite (site : Site) := center site.1 site.2.1 site.2.2

theorem line_base (time label : ℝ) (axis : Fin 3) :
    line time label axis (stations time label axis) = (time, label, 0) := by
  fin_cases axis <;> rfl

theorem update_site (time label : ℝ) (axis : Fin 3) (arg : ℝ) :
    Function.update (center time label 0) (axis.castAdd 3) arg = chartSite (line time label axis arg) := by
  funext col; fin_cases axis <;> fin_cases col <;> rfl

def firstAngular (points : Field (Vec 3)) (time label : ℝ) : Fin 3 → Vec 3 :=
  ![derivAxis 0 points time label, derivAxis 1 points time label, sliceNormal points time label]

def secondAngular (points : Field (Vec 3)) (time label : ℝ) : Fin 3 → Fin 3 → Vec 3 :=
  let mixed := derivAxis 1 (derivAxis 0 points) time label
  let normal := sliceNormal points
  !![derivAxis 0 (derivAxis 0 points) time label, mixed, derivAxis 0 normal time label;
    mixed, derivAxis 1 (derivAxis 1 points) time label, derivAxis 1 normal time label;
    derivAxis 0 normal time label, derivAxis 1 normal time label, -points time label]

theorem second_symm (points : Field (Vec 3)) (time label : ℝ) (row col : Fin 3) :
    secondAngular points time label row col = secondAngular points time label col row := by
  fin_cases row <;> fin_cases col <;> rfl

def columns (points : Field (Vec 3)) (site : Site) : Fin 3 → Vec 3 :=
  let spatial := fun axis => Real.cos site.2.2 • derivAxis axis points site.1 site.2.1 +
    Real.sin site.2.2 • derivAxis axis (sliceNormal points) site.1 site.2.1
  ![spatial 0, spatial 1, ray points site.1 site.2.1 site.2.2]

theorem columns_zero (points : Field (Vec 3)) (time label : ℝ) (index : Fin 3) :
    columns points (time, label, 0) index = firstAngular points time label index := by
  fin_cases index <;> simp [columns, firstAngular, ray]

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

theorem time_line {field : Field Space} {time label : ℝ}
    (regular : DifferentiableAt ℝ (Function.uncurry field) (time, label)) :
    HasDerivAt (fun arg => field arg label) (derivAxis 0 field time label) time :=
  (regular.comp (f := fun arg : ℝ => (arg, label)) time (by fun_prop)).hasDerivAt

theorem label_line {field : Field Space} {time label : ℝ}
    (regular : DifferentiableAt ℝ (Function.uncurry field) (time, label)) :
    HasDerivAt (field time) (derivAxis 1 field time label) label :=
  (regular.comp (f := fun arg : ℝ => (time, arg)) label (by fun_prop)).hasDerivAt

theorem active_velocity {points : Field (Vec 3)} {param time label : ℝ}
    (frame : Frame points param time label) (height : ℝ) (index : Fin 3) :
    coordinateDeriv (tubeChart points) (center time label height) (index.castAdd 3) =
      insertMeridian (columns points (time, label, height) index) := by
  fin_cases index
  · have upd (arg : ℝ) : Function.update (center time label height) 0 arg = center arg label height := by
      funext col; fin_cases col <;> rfl
    change deriv (fun arg => tubeChart points (Function.update (center time label height) 0 arg)) time = _
    simp_rw [upd, chart_center]
    exact (insertMeridian.hasFDerivAt.comp_hasDerivAt time
      (((time_line frame.positionDiff).const_smul (Real.cos height)).add
        ((time_line frame.normalDiff).const_smul (Real.sin height)))).deriv
  · have upd (arg : ℝ) : Function.update (center time label height) 1 arg = center time arg height := by
      funext col; fin_cases col <;> rfl
    change deriv (fun arg => tubeChart points (Function.update (center time label height) 1 arg)) label = _
    simp_rw [upd, chart_center]
    exact (insertMeridian.hasFDerivAt.comp_hasDerivAt label
      (((label_line frame.positionDiff).const_smul (Real.cos height)).add
        ((label_line frame.normalDiff).const_smul (Real.sin height)))).deriv
  · have upd (arg : ℝ) : Function.update (center time label height) 2 arg = center time label arg := by
      funext col; fin_cases col <;> rfl
    change deriv (fun arg => tubeChart points (Function.update (center time label height) 2 arg)) height = _
    simp_rw [upd, chart_center]
    exact (insertMeridian.hasFDerivAt.comp_hasDerivAt height
      (((Real.hasDerivAt_cos height).smul_const (points time label)).add
        ((Real.hasDerivAt_sin height).smul_const (sliceNormal points time label)))).deriv

theorem trig_line (first second : Vec 3) :
    HasDerivAt (fun arg => Real.cos arg • first + Real.sin arg • second) second 0 := by
  exact (((Real.hasDerivAt_cos (0 : ℝ)).smul_const first).add
    ((Real.hasDerivAt_sin (0 : ℝ)).smul_const second)).congr_deriv (by simp)

theorem column_line {points : Field (Vec 3)} {param time label : ℝ}
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label))
    (frame : Frame points param time label) (axis index : Fin 3) :
    HasDerivAt (fun arg => columns points (line time label axis arg) index)
      (secondAngular points time label axis index) (stations time label axis) := by
  have spatial (coord : Fin 2) : DifferentiableAt ℝ (Function.uncurry (derivAxis coord points)) (time, label) :=
    (CylinderInteriorPartialJets.axis_regular (order := 1) coord smooth).differentiableAt one_ne_zero
  fin_cases axis
  · change HasDerivAt (fun arg => columns points (arg, label, 0) index) _ time
    simp_rw [columns_zero]
    fin_cases index
    · exact time_line (field := derivAxis 0 points) (spatial 0)
    · exact (time_line (spatial 1)).congr_deriv (FoldedContactFrameCalculus.mixed_eq 0 1 smooth)
    · exact time_line frame.normalDiff
  · change HasDerivAt (fun arg => columns points (time, arg, 0) index) _ label
    simp_rw [columns_zero]
    fin_cases index
    · exact label_line (spatial 0)
    · exact label_line (spatial 1)
    · exact label_line frame.normalDiff
  · fin_cases index
    · exact trig_line (derivAxis 0 points time label) (derivAxis 0 (sliceNormal points) time label)
    · exact trig_line (derivAxis 1 points time label) (derivAxis 1 (sliceNormal points) time label)
    · have diff := (((Real.hasDerivAt_sin (0 : ℝ)).neg).smul_const (points time label)).add
        ((Real.hasDerivAt_cos (0 : ℝ)).smul_const (sliceNormal points time label))
      exact diff.congr_deriv (by change _ = -points time label; simp)

end Cartan.SlabCenterTubeColumns
