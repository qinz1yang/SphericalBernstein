import Cartan.Lib.FocalEulerJetCalculus
import Cartan.Lib.FoldedBindingContactGerms
import Cartan.Lib.RegularLevelTangentCurves

noncomputable section

open Filter Function Topology Set
open scoped ContDiff

namespace Cartan.FoldedFocalContactJets

open FocalEulerJetCalculus FoldedBindingContactGerms FoldedBindingBarrierComparison

def barrier (sign amp : ℝ) (site : Site) : ℝ := (sign * amp) * shape site.2

theorem barrier_smooth (sign amp : ℝ) (site : Site) : ContDiffAt ℝ 2 (barrier sign amp) site := by
  unfold barrier shape
  fun_prop

private theorem shape_mirror (label : ℝ) : shape (2 * wall - label) = shape label := by
  unfold shape
  rw [show 3 * (2 * wall - label) = Real.pi - 3 * label by unfold wall; ring, Real.sin_pi_sub]

private theorem shape_fold (label : ℝ) : shape (wall - |label - wall|) = shape label := by
  rcases le_total label wall with left | right
  · rw [abs_of_nonpos (sub_nonpos.mpr left), show wall - -(label - wall) = label by ring]
  · rw [abs_of_nonneg (sub_nonneg.mpr right), show wall - (label - wall) = 2 * wall - label by ring, shape_mirror]

theorem reflected_agrees (height : Field ℝ) {site : Site} (below : site.2 < wall) :
    uncurry height =ᶠ[𝓝 site] reflectedHeight height := by
  filter_upwards [continuousAt_snd.eventually_lt continuousAt_const below] with loc hloc
  simp [reflectedHeight, abs_of_neg (sub_neg.mpr hloc), uncurry]

structure Comparison (first second : Site → ℝ) (sign : ℝ) (site : Site) : Prop where
  value : first site = second site
  slope : fderiv ℝ first site = fderiv ℝ second site
  diagonal : ∀ index, sign * (partialAt (partialAt first (axis index)) (axis index) site -
    partialAt (partialAt second (axis index)) (axis index) site) ≤ 0
  mixed : ∀ inner outer : Fin 2, inner ≠ outer → partialAt (partialAt first (axis inner)) (axis outer) site =
    partialAt (partialAt second (axis inner)) (axis outer) site

theorem Comparison.jet_eq {first second : Site → ℝ} {sign : ℝ} {site : Site} (contact : Comparison first second sign site) :
    firstJet first site = firstJet second site := by simp only [firstJet, partialAt, contact.value, contact.slope]

private theorem signed_partial {first second : Site → ℝ} {site : Site} (sign : ℝ) (dir : Site)
    (hf : DifferentiableAt ℝ first site) (hs : DifferentiableAt ℝ second site) :
    partialAt (fun pos => sign * (first pos - second pos)) dir site = sign * (partialAt first dir site - partialAt second dir site) :=
  congrArg (fun linear : Site →L[ℝ] ℝ => linear dir) ((hf.hasFDerivAt.sub hs.hasFDerivAt).const_smul sign).fderiv

private theorem diagonal_nonpos {first second : Site → ℝ} {site : Site} {sign : ℝ}
    (hf : ContDiffAt ℝ 2 first site) (hs : ContDiffAt ℝ 2 second site)
    (maximum : IsLocalMax (fun pos => sign * (first pos - second pos)) site) (dir : Site) :
    sign * (partialAt (partialAt first dir) dir site - partialAt (partialAt second dir) dir site) ≤ 0 := by
  let diff := fun pos => sign * (first pos - second pos)
  have smooth : ContDiffAt ℝ 2 diff site := contDiffAt_const.mul (hf.sub hs)
  let line := fun step : ℝ => site + step • dir
  have atZero : line 0 = site := by simp [line]
  have lineCont : ContinuousAt line 0 := by unfold line; fun_prop
  have along : IsLocalMax (diff ∘ line) 0 := (atZero.symm ▸ maximum).comp_continuous lineCont
  have nonpos := RegularLevel.second_deriv_nonpos along ((atZero.symm ▸ smooth.continuousAt).comp lineCont)
  change deriv (deriv (fun step : ℝ => diff (site + step • dir))) 0 ≤ 0 at nonpos
  rw [line_second smooth] at nonpos
  have near : partialAt diff dir =ᶠ[𝓝 site] fun loc => sign * (partialAt first dir loc - partialAt second dir loc) := by
    filter_upwards [hf.eventually (by decide), hs.eventually (by decide)] with loc hr ht
    exact signed_partial sign dir (hr.differentiableAt (by decide)) (ht.differentiableAt (by decide))
  have eqn := congrArg (fun linear : Site →L[ℝ] ℝ => linear dir) (near.fderiv_eq (𝕜 := ℝ))
  change partialAt (partialAt diff dir) dir site = partialAt _ dir site at eqn
  rw [eqn, signed_partial sign dir ((partial_smooth (order := 1) hf dir).differentiableAt one_ne_zero)
    ((partial_smooth (order := 1) hs dir).differentiableAt one_ne_zero)] at nonpos
  exact nonpos

private theorem mixed_zero {field : Site → ℝ} {time : ℝ} (regular : ContDiffAt ℝ 2 field (time, wall))
    (even : ∀ arg label, field (arg, 2 * wall - label) = field (arg, label)) (inner outer : Fin 2) (different : inner ≠ outer) :
    partialAt (partialAt field (axis inner)) (axis outer) (time, wall) = 0 := by
  have along (arg : ℝ) : deriv (fun label => field (arg, label)) wall = 0 := by
    have eqn := congrArg (fun curve : ℝ → ℝ => deriv curve wall) (funext (even arg))
    change deriv (fun label => (fun val => field (arg, val)) (2 * wall - label)) wall = _ at eqn
    rw [deriv_comp_const_sub (fun val => field (arg, val)) (2 * wall) wall, show 2 * wall - wall = wall by ring] at eqn
    change -deriv (fun label => field (arg, label)) wall = deriv (fun label => field (arg, label)) wall at eqn
    linarith only [eqn]
  have timeLine : HasDerivAt (fun arg => (arg, wall)) (axis 0) time := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have flat : (fun arg => partialAt field (axis 1) (arg, wall)) =ᶠ[𝓝 time] fun _ => 0 := by
    filter_upwards [timeLine.continuousAt.tendsto.eventually (regular.eventually (by decide))] with arg hr
    have labelLine : HasDerivAt (fun label => (arg, label)) (axis 1) wall := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt wall labelLine).deriv.symm.trans (along arg)
  have dxz : partialAt (partialAt field (axis 1)) (axis 0) (time, wall) = 0 := by
    have rate := (((partial_smooth (order := 1) regular (axis 1)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun arg => (arg, wall)) time timeLine).deriv
    exact rate.symm.trans (flat.deriv_eq.trans (deriv_const ..))
  fin_cases inner <;> fin_cases outer
  · exact (different rfl).elim
  · rw [partial_second regular, (regular.isSymmSndFDerivAt (by simp)).eq, ← partial_second regular]
    exact dxz
  · exact dxz
  · exact (different rfl).elim

theorem contact_comparison {height : Field ℝ} {sign amp time : ℝ} (contact : signedContact height sign amp time wall)
    (smooth : ContDiffAt ℝ 2 (reflectedHeight height) (time, wall)) :
    Comparison (reflectedHeight height) (barrier sign amp) sign (time, wall) := by
  obtain ⟨signs, _, radial, positive, touch, bound⟩ := contact
  have square : sign * sign = 1 := by rcases signs with eqn | eqn <;> simp_all
  have nonzero : sign ≠ 0 := by intro hz; simp [hz] at square
  have scaled (pos : Site) : sign * barrier sign amp pos = amp * shape pos.2 := by
    unfold barrier
    calc sign * (sign * amp * shape pos.2) = sign * sign * (amp * shape pos.2) := by ring
         _ = _ := by rw [square, one_mul]
  have touching : reflectedHeight height (time, wall) = barrier sign amp (time, wall) := by
    apply mul_left_cancel₀ nonzero
    simpa [reflectedHeight, scaled] using touch
  have maximum : IsLocalMax (fun pos => sign * (reflectedHeight height pos - barrier sign amp pos)) (time, wall) := by
    have radialCont : ContinuousAt (fun pos : Site => Real.exp pos.1) (time, wall) := by fun_prop
    have labelCont : ContinuousAt (fun pos : Site => wall - |pos.2 - wall|) (time, wall) := by fun_prop
    have good : 0 < wall - |(time, wall).2 - wall| := by simpa using positive.1
    filter_upwards [continuousAt_const.eventually_lt radialCont radial, continuousAt_const.eventually_lt labelCont good]
      with pos hr hz
    change sign * (reflectedHeight height pos - barrier sign amp pos) ≤ sign * (reflectedHeight height (time, wall) - _)
    rw [touching, sub_self, mul_zero, mul_sub, scaled, ← shape_fold pos.2, sub_nonpos]
    exact bound _ _ hr.le ⟨hz.le, sub_le_self _ (abs_nonneg _)⟩
  have other := barrier_smooth sign amp (time, wall)
  refine ⟨touching, ?_, fun index => diagonal_nonpos smooth other maximum _, ?_⟩
  · have eqn := maximum.hasFDerivAt_eq_zero (((smooth.differentiableAt (by decide)).hasFDerivAt.sub
      (other.differentiableAt (by decide)).hasFDerivAt).const_smul sign)
    exact sub_eq_zero.mp ((smul_eq_zero.mp eqn).resolve_left nonzero)
  · intro inner outer different
    rw [mixed_zero smooth _ inner outer different, mixed_zero other _ inner outer different]
    · intro arg label
      simp only [barrier, shape_mirror]
    · intro arg label
      simp only [reflectedHeight, show 2 * wall - label - wall = -(label - wall) by ring, abs_neg]

end Cartan.FoldedFocalContactJets
