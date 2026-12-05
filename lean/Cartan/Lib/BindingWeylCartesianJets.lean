import Cartan.Lib.BindingWeylSignedJets
import Cartan.Lib.BindingWeylFrozenShape

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.BindingWeylCartesianJets

open BindingDiagonalTrace BindingWeylGenerators BindingWeylJetAlgebra BindingWeylSignedJets BindingWeylFrozenShape

theorem vector_deriv {size : ℕ} {func : ℝ → Vec size} {value : Vec size} {arg : ℝ}
    (hd : ∀ entry, HasDerivAt (fun time => func time entry) (value entry) arg) : HasDerivAt func value arg := by
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin size => ℝ)
  exact equiv.symm.hasFDerivAt.comp_hasDerivAt arg (hasDerivAt_pi.mpr hd)

theorem lineX (first second : ℝ) : HasDerivAt (fun arg => (!₂[arg, second] : Disk)) !₂[1,0] first := by
  apply vector_deriv; intro entry; fin_cases entry
  · exact hasDerivAt_id _
  · exact hasDerivAt_const _ _

theorem lineY (first second : ℝ) : HasDerivAt (fun arg => (!₂[first, arg] : Disk)) !₂[0,1] second := by
  apply vector_deriv; intro entry; fin_cases entry
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_id _

theorem firstX {odd} (field : Scalar odd) (first second : ℝ) : HasDerivAt (fun arg => field !₂[arg, second])
    (componentX first second (jet field !₂[first,second]).grad) first := by
  convert ((factors field).deriv _).comp_hasDerivAt first (lineX first second) using 1
  · rfl
  · simp [componentX, jet, radialForm, cubicForm, coord]

theorem firstY {odd} (field : Scalar odd) (first second : ℝ) : HasDerivAt (fun arg => field !₂[first, arg])
    (componentY first second (jet field !₂[first,second]).grad) second := by
  convert ((factors field).deriv _).comp_hasDerivAt second (lineY first second) using 1
  · rfl
  · simp [componentY, jet, radialForm, cubicForm, coord]

theorem secondXX {odd} (field : Scalar odd) (first second : ℝ) :
    HasDerivAt (fun arg => componentX arg second (jet field !₂[arg, second]).grad)
      (hessXX first second (jet field !₂[first, second])) first := by
  let spl := factors field
  have hd := ((firstX spl.first first second).mul (hasDerivAt_id first)).add
    ((firstX spl.second first second).mul (((hasDerivAt_id first).const_mul 2).mul_const second))
  convert hd using 1
  · rfl
  · dsimp [hessXX, jet, spl, componentX]; ring

theorem secondXY {odd} (field : Scalar odd) (first second : ℝ) :
    HasDerivAt (fun arg => componentY arg second (jet field !₂[arg, second]).grad)
      (hessXY first second (jet field !₂[first, second])) first := by
  let spl := factors field
  have hd := ((firstX spl.first first second).mul_const second).add
    ((firstX spl.second first second).mul (((hasDerivAt_id first).pow 2).sub_const (second ^ 2)))
  convert hd using 1
  · rfl
  · dsimp [hessXY, jet, spl, componentX]; ring

theorem secondYX {odd} (field : Scalar odd) (first second : ℝ) :
    HasDerivAt (fun arg => componentX first arg (jet field !₂[first, arg]).grad)
      (hessYX first second (jet field !₂[first, second])) second := by
  let spl := factors field
  have hd := ((firstY spl.first first second).mul_const first).add
    ((firstY spl.second first second).mul ((hasDerivAt_id second).const_mul (2 * first)))
  convert hd using 1
  · rfl
  · dsimp [hessYX, jet, spl, componentY]; ring

theorem secondYY {odd} (field : Scalar odd) (first second : ℝ) :
    HasDerivAt (fun arg => componentY first arg (jet field !₂[first, arg]).grad)
      (hessYY first second (jet field !₂[first, second])) second := by
  let spl := factors field
  have hd := ((firstY spl.first first second).mul (hasDerivAt_id second)).add
    ((firstY spl.second first second).mul (((hasDerivAt_id second).pow 2).const_sub (first ^ 2)))
  convert hd using 1
  · rfl
  · dsimp [hessYY, jet, spl, componentY]; ring

def chart (axial : Scalar false) (height : Scalar true) : Field (Vec 4) := fun first second =>
  !₂[first, second, axial !₂[first,second], height !₂[first,second]]

theorem chart_deriv (axial : Scalar false) (height : Scalar true) (first second : ℝ) (axis : Fin 2) :
    derivAxis axis (chart axial height) first second = velocity first second (jet axial !₂[first,second]) (jet height !₂[first,second]) axis := by
  fin_cases axis <;> apply HasDerivAt.deriv <;> apply vector_deriv <;> intro entry <;> fin_cases entry
  all_goals first | exact hasDerivAt_id _ | exact hasDerivAt_const _ _ | exact firstX _ _ _ | exact firstY _ _ _

theorem chart_deriv₂ (axial : Scalar false) (height : Scalar true) (first second : ℝ) (axis other : Fin 2) :
    derivAxis axis (derivAxis other (chart axial height)) first second =
      acceleration first second (jet axial !₂[first,second]) (jet height !₂[first,second]) axis other := by
  have he : derivAxis other (chart axial height) = fun arg next => velocity arg next (jet axial !₂[arg,next]) (jet height !₂[arg,next]) other :=
    funext₂ fun arg next => chart_deriv ..
  rw [he]
  fin_cases axis <;> fin_cases other <;> apply HasDerivAt.deriv <;> apply vector_deriv <;> intro entry <;> fin_cases entry
  all_goals first | exact hasDerivAt_const _ _ | exact secondXX _ _ _ | exact secondXY _ _ _ | exact secondYX _ _ _ | exact secondYY _ _ _

def Agree {target : Type*} (left right : Field target) (first second : ℝ) :=
  (fun pair : ℝ × ℝ => left pair.1 pair.2) =ᶠ[𝓝 (first, second)] fun pair => right pair.1 pair.2

theorem deriv_agree {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {left right : Field target} {first second : ℝ} (he : Agree left right first second) (axis : Fin 2) :
    Agree (derivAxis axis left) (derivAxis axis right) first second := by
  filter_upwards [he.eventually_nhds] with pair localEq
  change (fun arg : ℝ × ℝ => left arg.1 arg.2) =ᶠ[𝓝 pair] (fun arg => right arg.1 arg.2) at localEq
  by_cases hz : axis = 0
  · simpa only [derivAxis, if_pos hz, Function.comp_def, id_eq] using! (localEq.comp_tendsto
      (continuousAt_id.prodMk (continuousAt_const (y := pair.2)) : ContinuousAt (fun arg : ℝ => (arg, pair.2)) pair.1)).deriv_eq
  · simpa only [derivAxis, if_neg hz, Function.comp_def, id_eq] using! (localEq.comp_tendsto
      ((continuousAt_const (y := pair.1)).prodMk continuousAt_id : ContinuousAt (fun arg : ℝ => (pair.1, arg)) pair.2)).deriv_eq

theorem trace_of_agree (dim : ℕ) {points : Field (Vec 4)} (axial : Scalar false) (height : Scalar true)
    (first second : ℝ) (regular : regularPair !₂[first,second]) (germ : Agree points (chart axial height) first second) :
    (physicalGeometry dim points first second).trace =
      traceValue dim (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3)
        (jet axial !₂[first,second]) (jet height !₂[first,second]) := by
  apply trace_of_derivatives _ _ _ _ _ _ regular
  · exact germ.eq_of_nhds
  · intro axis; exact (deriv_agree germ axis).eq_of_nhds.trans (chart_deriv ..)
  · intro axis other; exact (deriv_agree (deriv_agree germ other) axis).eq_of_nhds.trans (chart_deriv₂ ..)

end Cartan.BindingWeylCartesianJets
