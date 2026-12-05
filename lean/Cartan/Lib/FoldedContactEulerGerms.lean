import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

namespace Cartan.FoldedContactEulerGerms

open Set Filter Topology FoldedHessianMeridianJet

def momentum (axis : Fin 2) (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ :=
  fun time label =>
    let density := contactDensity points param time label (height time label)
    let radial := derivAxis 0 height time label
    let angular := derivAxis 1 height time label
    if axis = 0 then deriv (fun vel => density vel angular) radial else deriv (density radial) angular

def direct (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ := fun time label =>
  deriv (fun value => contactDensity points param time label value (derivAxis 0 height time label)
    (derivAxis 1 height time label)) (height time label)

def numerator (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ := fun time label =>
  derivAxis 0 (momentum 0 points param height) time label + derivAxis 1 (momentum 1 points param height) time label -
    direct points param height time label

def mass (points : Field (Vec 3)) (param : ℝ) : Field ℝ := fun time label =>
  timeWeight param time / timeRate param time * ‖derivAxis 1 points time label‖ *
    ∏ index : Fin 3, sliceGap (points time label) index

theorem trace_eq {points : Field (Vec 3)} {param time label : ℝ} (height : Field ℝ)
    (cosNe : Real.cos (3*label) ≠ 0) : contactTrace points param height time label =
      numerator points param height time label / mass points param time label := by
  unfold contactTrace numerator momentum direct mass measureSlice
  dsimp only
  congr 1
  field_simp

theorem normal_germ {left right : Field (Vec 3)} {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) :
    Function.uncurry (sliceNormal left) =ᶠ[𝓝 site] Function.uncurry (sliceNormal right) := by
  filter_upwards [eq,axis_germ eq 1] with pos same angular
  exact congrArg₂ (fun point tangent => direction (crossVec point tangent)) same angular

theorem density_germ {left right : Field (Vec 3)} (param : ℝ) {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) :
    ∀ᶠ pos : Site in 𝓝 site, contactDensity left param pos.1 pos.2 = contactDensity right param pos.1 pos.2 := by
  filter_upwards [eventually_eventually_nhds.mpr (eq.and (normal_germ eq))] with pos near
  have parallelEq (h : ℝ) : Function.uncurry (fun time label => parallelSlice left time label h) =ᶠ[𝓝 pos]
      Function.uncurry (fun time label => parallelSlice right time label h) := by
    filter_upwards [near] with arg ha
    exact congrArg₂ (fun point normal => Real.cos h • point + Real.sin h • normal) ha.1 ha.2
  have vert : parallelSlice left pos.1 pos.2 = parallelSlice right pos.1 pos.2 := funext fun h => (parallelEq h).self_of_nhds
  funext h radial angular
  have axisEq (axis : Fin 2) : derivAxis axis (fun time label => parallelSlice left time label h) pos.1 pos.2 =
      derivAxis axis (fun time label => parallelSlice right time label h) pos.1 pos.2 := (axis_germ (parallelEq h) axis).self_of_nhds
  simp only [contactDensity,axisEq,vert]

theorem numerator_germ {left right : Field (Vec 3)} (param : ℝ) (height : Field ℝ) {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) :
    Function.uncurry (numerator left param height) =ᶠ[𝓝 site] Function.uncurry (numerator right param height) := by
  have density := density_germ param eq
  have flux (axis : Fin 2) : Function.uncurry (momentum axis left param height) =ᶠ[𝓝 site]
      Function.uncurry (momentum axis right param height) := by
    filter_upwards [density] with pos same
    simp only [Function.uncurry,momentum,same]
  filter_upwards [density,axis_germ (flux 0) 0,axis_germ (flux 1) 1] with pos same radial angular
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) radial angular) (by simp only [direct,same])

theorem mass_germ {left right : Field (Vec 3)} (param : ℝ) {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) :
    Function.uncurry (mass left param) =ᶠ[𝓝 site] Function.uncurry (mass right param) := by
  filter_upwards [eq,axis_germ eq 1] with pos same tangent
  exact congrArg₂ (fun point column => timeWeight param pos.1 / timeRate param pos.1 * ‖column‖ *
    ∏ index : Fin 3, sliceGap point index) same tangent

theorem trace_germ {left right : Field (Vec 3)} (param : ℝ) (height : Field ℝ) {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) (cosNe : Real.cos (3*site.2) ≠ 0) :
    contactTrace left param height site.1 site.2 = contactTrace right param height site.1 site.2 := by
  rw [trace_eq height cosNe,trace_eq height cosNe]
  exact congrArg₂ (· / ·) (numerator_germ param height eq).self_of_nhds (mass_germ param eq).self_of_nhds

end Cartan.FoldedContactEulerGerms
