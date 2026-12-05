import Cartan.Lib.PhysicalEulerAtlas
import Cartan.Lib.SchauderChartRayImmersion
import Cartan.Lib.TransverseSlopeGramHessian
import Cartan.Lib.AngularAreaRegularity

noncomputable section

namespace Cartan.PhysicalEulerFiberFormula

open Set Filter DivergenceJets PhysicalSchauderAtlas TransverseSlopeGramHessian
open scoped ContDiff Topology InnerProductSpace

abbrev Geometry (dim amb : ℕ) := (Vec amb × Vec amb) × ((Vec dim →L[ℝ] Vec amb) × (Vec dim →L[ℝ] Vec amb))
abbrev Fiber (dim amb : ℕ) := Geometry dim amb × ℝ × Vec dim
abbrev Timed (dim amb : ℕ) := ℝ × Fiber dim amb
abbrev Data (dim amb : ℕ) := Timed dim amb × (Vec dim →L[ℝ] Timed dim amb)

variable {dim amb : ℕ}

def frame (geometry : Geometry dim amb) (z : ℝ) : Frame dim amb :=
  (Real.cos z • geometry.2.1 + Real.sin z • geometry.2.2,
    -Real.sin z • geometry.1.1 + Real.cos z • geometry.1.2)

def gram (arg : Fiber dim amb) := (Matrix.gram ℝ (tangent (frame arg.1 arg.2.1) arg.2.2)).det
def volume (arg : Fiber dim amb) := Real.sqrt (gram arg)
def zeroFiber (arg : Fiber dim amb) : Fiber dim amb := (arg.1, 0, 0)
def slope (arg : Fiber dim amb) := gradient (fun b => volume (arg.1,arg.2.1,b)) arg.2.2
def direct (arg : Fiber dim amb) := deriv (fun z => volume (arg.1,z,arg.2.2)) arg.2.1
def weighted (arg : Timed dim amb) := slope arg.2 - (1 - arg.1) • slope (zeroFiber arg.2)
def forcing (arg : Timed dim amb) := direct arg.2 - (1 - arg.1) * direct (zeroFiber arg.2)

def kernel (arg : Data dim amb) :=
  (forcing arg.1 - ∑ idx : Fin dim, (fderiv ℝ weighted arg.1 (arg.2 (axis idx))) idx) / volume (zeroFiber arg.1.2)

theorem gram_smooth : ContDiff ℝ ∞ (@gram dim amb) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  apply Angular.contDiffAt_coordinateDet
  intro row col
  have item (idx : Fin dim) : ContDiff ℝ ∞ (fun arg : Fiber dim amb => tangent (frame arg.1 arg.2.1) arg.2.2 idx) := by
    dsimp [tangent, frame]; fun_prop
  exact (item row).contDiffAt.inner ℝ (item col).contDiffAt

theorem volume_smooth {arg : Fiber dim amb} (pos : 0 < gram arg) : ContDiffAt ℝ ∞ volume arg :=
  gram_smooth.contDiffAt.sqrt pos.ne'

theorem terms_smooth {arg : Fiber dim amb} (pos : 0 < gram arg) :
    ContDiffAt ℝ ∞ slope arg ∧ ContDiffAt ℝ ∞ direct arg := by
  have vol := volume_smooth pos
  let withSlope := fun pair : Fiber dim amb × Vec dim => (pair.1.1,pair.1.2.1,pair.2)
  let withHeight := fun pair : Fiber dim amb × ℝ => (pair.1.1,pair.2,pair.1.2.2)
  have bs : ContDiff ℝ ∞ withSlope := by dsimp [withSlope]; fun_prop
  have zs : ContDiff ℝ ∞ withHeight := by dsimp [withHeight]; fun_prop
  have bcomp := vol.comp (f := withSlope) (arg,arg.2.2) bs.contDiffAt
  have zcomp := vol.comp (f := withHeight) (arg,arg.2.1) zs.contDiffAt
  have bder := bcomp.fderiv (f := fun (q : Fiber dim amb) b => volume (q.1,q.2.1,b))
    (g := fun q => q.2.2) (m := ∞) contDiffAt_snd.snd (by simp)
  have zder := zcomp.fderiv (f := fun (q : Fiber dim amb) z => volume (q.1,z,q.2.2))
    (g := fun q => q.2.1) (m := ∞) contDiffAt_snd.fst (by simp)
  exact ⟨(InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ bder,
    zder.clm_apply (contDiffAt_const (c := (1 : ℝ)))⟩

def region (dim amb : ℕ) : Set (Data dim amb) := {arg | 0 < gram arg.1.2 ∧ 0 < gram (zeroFiber arg.1.2)}

theorem region_open : IsOpen (region dim amb) := by
  have z : Continuous (@zeroFiber dim amb) := by unfold zeroFiber; fun_prop
  exact (isOpen_lt continuous_const (gram_smooth.continuous.comp (continuous_snd.comp continuous_fst))).inter
    (isOpen_lt continuous_const (gram_smooth.continuous.comp (z.comp (continuous_snd.comp continuous_fst))))

theorem kernel_smooth : ContDiffOn ℝ ∞ (@kernel dim amb) (region dim amb) := by
  intro arg member
  have z : ContDiff ℝ ∞ (@zeroFiber dim amb) := by unfold zeroFiber; fun_prop
  obtain ⟨b,z'⟩ := terms_smooth member.1
  obtain ⟨bz,zz⟩ := terms_smooth member.2
  have zreg := z.contDiffAt.comp arg.1 (contDiffAt_snd (n := ∞))
  have coeff : ContDiffAt ℝ ∞ (fun q : Timed dim amb => 1 - q.1) arg.1 := by fun_prop
  have fluxReg : ContDiffAt ℝ ∞ weighted arg.1 := (b.comp arg.1 contDiffAt_snd).sub (coeff.smul (bz.comp (f := zeroFiber ∘ Prod.snd) arg.1 zreg))
  have forceReg : ContDiffAt ℝ ∞ forcing arg.1 := (z'.comp arg.1 contDiffAt_snd).sub (coeff.mul (zz.comp (f := zeroFiber ∘ Prod.snd) arg.1 zreg))
  have dflux : ContDiffAt ℝ ∞ (fderiv ℝ weighted) arg.1 := fluxReg.fderiv_right (by simp)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.div
  · apply (forceReg.comp arg contDiffAt_fst).sub
    apply ContDiffAt.sum
    intro idx _
    have derivReg := (dflux.comp arg contDiffAt_fst).clm_apply ((contDiffAt_snd (n := ∞)).clm_apply (contDiffAt_const (c := axis idx)))
    exact (EuclideanSpace.proj idx (𝕜 := ℝ)).contDiff.contDiffAt.comp arg derivReg
  · exact (volume_smooth member.2).comp (f := fun q : Data dim amb => zeroFiber q.1.2) arg (zreg.comp arg contDiffAt_fst)
  · exact (Real.sqrt_pos.mpr member.2).ne'

def geometry (chart normalField : Vec dim → Vec amb) (x : Vec dim) : Geometry dim amb :=
  ((chart x,normalField x),(fderiv ℝ chart x,fderiv ℝ normalField x))

def arguments (chart normalField : Vec dim → Vec amb) (time : ℝ) (graph : Vec dim → ℝ) (x : Vec dim) : Timed dim amb :=
  (time, geometry chart normalField x, graph x, gradient graph x)

theorem density_formula {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb} {x : Vec dim}
    (hx : DifferentiableAt ℝ chart x) (hn : DifferentiableAt ℝ (normal ∘ chart) x) (z : ℝ) (b : Vec dim) :
    density chart normal (x,z,b) = volume (geometry chart (normal ∘ chart) x,z,b) := by
  have horizontal : fderiv ℝ (fun p => Round.normalPoint (chart p) (normal (chart p)) z) x =
      Real.cos z • fderiv ℝ chart x + Real.sin z • fderiv ℝ (normal ∘ chart) x :=
    ((hx.hasFDerivAt.const_smul (Real.cos z)).add (hn.hasFDerivAt.const_smul (Real.sin z))).fderiv
  simp only [density, horizontal]
  rfl

theorem partials_formula {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb} {x : Vec dim}
    (hx : DifferentiableAt ℝ chart x) (hn : DifferentiableAt ℝ (normal ∘ chart) x) (t z : ℝ) (b : Vec dim) :
    flux chart normal t (x,z,b) = weighted (t,geometry chart (normal ∘ chart) x,z,b) ∧
    source chart normal t (x,z,b) = forcing (t,geometry chart (normal ∘ chart) x,z,b) := by
  have same := density_formula hx hn
  simp [flux, source, weighted, forcing, slope, direct, zeroFiber, same]

theorem positive_gram {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb} {x : Vec dim}
    (hx : DifferentiableAt ℝ chart x) (hn : DifferentiableAt ℝ (normal ∘ chart) x) (z : ℝ) (b : Vec dim)
    (rank : PhysicalSchauderLinearJets.rankAt chart normal x z) : 0 < gram (geometry chart (normal ∘ chart) x,z,b) := by
  apply (gram_posDef (frame := frame (geometry chart (normal ∘ chart) x) z) _ b).det_pos
  have horizontal := ((hx.hasFDerivAt.const_smul (Real.cos z)).add (hn.hasFDerivAt.const_smul (Real.sin z))).fderiv
  change Function.Injective (fun pair : Vec dim × ℝ =>
    fderiv ℝ (fun p => Round.normalPoint (chart p) (normal (chart p)) z) x pair.1 + pair.2 • Round.normalDirection (chart x) (normal (chart x)) z) at rank
  unfold Round.normalPoint at rank
  change fderiv ℝ (fun p => Real.cos z • chart p + Real.sin z • normal (chart p)) x = _ at horizontal
  rw [horizontal] at rank
  exact rank

theorem chart_formula {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb} {x : Vec dim} {t : ℝ}
    {graph : Vec dim → ℝ} (hx : ContDiffAt ℝ 2 chart x) (hn : ContDiffAt ℝ 2 (normal ∘ chart) x)
    (hg : ContDiffAt ℝ 2 graph x)
    (member : (arguments chart (normal ∘ chart) t graph x, fderiv ℝ (arguments chart (normal ∘ chart) t graph) x) ∈ region dim amb) :
    PhysicalEulerAtlas.chartValue chart normal t graph x =
      kernel (arguments chart (normal ∘ chart) t graph x, fderiv ℝ (arguments chart (normal ∘ chart) t graph) x) := by
  let args := arguments chart (normal ∘ chart) t graph
  have regGeo : ContDiffAt ℝ 1 (geometry chart (normal ∘ chart)) x :=
    ((hx.of_le (by decide)).prodMk (hn.of_le (by decide))).prodMk
      ((hx.fderiv_right (by decide)).prodMk (hn.fderiv_right (by decide)))
  have reg : ContDiffAt ℝ 1 args x := contDiffAt_const.prodMk
    (regGeo.prodMk ((hg.of_le (by decide)).prodMk ((InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hg.fderiv_right (by decide)))))
  have zreg : ContDiff ℝ ∞ (@zeroFiber dim amb) := by unfold zeroFiber; fun_prop
  have coeff : ContDiffAt ℝ ∞ (fun q : Timed dim amb => 1 - q.1) (args x) := by fun_prop
  have fluxReg : ContDiffAt ℝ ∞ weighted (args x) := ((terms_smooth member.1).1.comp (args x) contDiffAt_snd).sub
    (coeff.smul ((terms_smooth member.2).1.comp (f := zeroFiber ∘ Prod.snd) (args x) (zreg.contDiffAt.comp (args x) contDiffAt_snd)))
  have fr := (fluxReg.differentiableAt (by simp)).hasFDerivAt.comp x (reg.differentiableAt (by decide)).hasFDerivAt
  have hx' := hx.differentiableAt (by decide)
  have hn' := hn.differentiableAt (by decide)
  unfold PhysicalEulerAtlas.chartValue kernel
  rw [density_formula hx' hn', show source chart normal t (firstJet graph x) = forcing (args x) from (partials_formula hx' hn' ..).2]
  congr 2
  apply Finset.sum_congr rfl
  intro idx _
  have eq : (fun p => flux chart normal t (firstJet graph p) idx) =ᶠ[𝓝 x] (fun p => weighted (args p) idx) := by
    filter_upwards [hx.eventually (by decide), hn.eventually (by decide)] with p hp hp'
    exact congrArg (fun w : Vec dim => w idx) (partials_formula (hp.differentiableAt (by decide)) (hp'.differentiableAt (by decide)) t _ _).1
  rw [eq.fderiv_eq]
  exact DFunLike.congr_fun (((EuclideanSpace.proj idx (𝕜 := ℝ)).hasFDerivAt.comp x fr).fderiv) (axis idx)

end Cartan.PhysicalEulerFiberFormula
