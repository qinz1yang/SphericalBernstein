import Cartan.Spec.folded_binding_focal_euler_limit
import Cartan.Lib.FoldedFocalTraceNormalization
import Cartan.Lib.FoldedFocalEulerContraction

noncomputable section

open Filter Function Topology Set
open scoped ContDiff

namespace Cartan.Proof

open FoldedBindingContactGerms FocalEulerJetCalculus FoldedFocalContactJets FoldedFocalEulerContraction

theorem folded_binding_focal_euler_limit : Cartan.Spec.folded_binding_focal_euler_limit := by
  intro points param height sign amp time
  dsimp only
  intro contact smooth regular elliptic
  let site : Site := (time, wall)
  let first := reflectedHeight height
  let second := barrier sign amp
  let lag := dividedDensity points param
  let mass := dividedMass points param
  let line := fun label : ℝ => (time, label)
  have hf : ContDiffAt ℝ 2 first site := smooth
  have hs : ContDiffAt ℝ 2 second site := barrier_smooth sign amp site
  have comparison : Comparison first second sign site := contact_comparison contact smooth
  have value : first site = height time wall := by simp [first, site, reflectedHeight]
  obtain ⟨densityReg, massCont, massPos⟩ := regular
  have rfirst : ContDiffAt ℝ 2 lag (firstJet first site) := by
    change ContDiffAt ℝ 2 lag (site, first site, _)
    rw [value]
    exact densityReg _
  have rsecond : ContDiffAt ℝ 2 lag (firstJet second site) := comparison.jet_eq ▸ rfirst
  let changeFlux := fun (index : Fin 2) => partialAt (flux lag first index) (axis index) site -
    partialAt (flux lag second index) (axis index) site
  have order (index : Fin 2) : sign * changeFlux index ≤ 0 := by
    apply flux_gap_nonpos comparison hf hs rfirst index
    apply diagonalCoefficient_nonneg rfirst
    change NonnegativeSlopeHessianAt points param time wall (first site)
    rwa [value]
  let regGap := fun loc => regularPart lag first loc - regularPart lag second loc
  have sameDirect : direct lag first site = direct lag second site := congrArg (partialAt lag (0, 1, 0)) comparison.jet_eq
  have regularEq : regGap site = changeFlux 0 + changeFlux 1 := by
    dsimp only [regGap, regularPart, changeFlux]
    rw [sameDirect]
    ring
  refine ⟨sign * (regGap site + changeFlux 1) / mass site, ?_, ?_⟩
  · apply div_nonpos_of_nonpos_of_nonneg _ massPos.le
    rw [regularEq]
    linarith only [order 0, order 1]
  · have lineRate : HasDerivAt line (axis 1) wall := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have approaching : Tendsto line (𝓝[<] wall) (𝓝 site) := lineRate.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have regularLimit : Tendsto (fun label => regGap (line label)) (𝓝[<] wall) (𝓝 (regGap site)) :=
      ((regularPart_continuous hf rfirst).sub (regularPart_continuous hs rsecond)).tendsto.comp approaching
    let gap := fun label => flux lag first 1 (line label) - flux lag second 1 (line label)
    have gapZero : gap wall = 0 := sub_eq_zero.mpr (congrArg (partialAt lag (slopeSlot (axis 1))) comparison.jet_eq)
    have gapRate : HasDerivAt gap (changeFlux 1) wall :=
      (((flux_smooth hf rfirst 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := line) wall lineRate).sub
        (((flux_smooth hs rsecond 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := line) wall lineRate)
    have singularLimit : Tendsto (fun label => gap label / (label - wall)) (𝓝[<] wall) (𝓝 (changeFlux 1)) := by
      have eqn : slope gap wall = fun label => gap label / (label - wall) :=
        funext fun label => by rw [slope_def_field, gapZero, sub_zero]
      rw [← eqn]
      exact (hasDerivAt_iff_tendsto_slope_left_right.mp gapRate).1
    have massLimit : Tendsto (fun label => mass (line label)) (𝓝[<] wall) (𝓝 (mass site)) := massCont.tendsto.comp approaching
    have total := ((regularLimit.add singularLimit).const_mul sign).div massLimit massPos.ne'
    apply total.congr'
    have wallPos : 0 < wall := FoldedBarrierFittedRegularity.positive_wall
    have inside : ∀ᶠ label in 𝓝[<] wall, label ∈ Ioo 0 wall :=
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds wallPos)).and self_mem_nhdsWithin
    have nearReg {field : Site → ℝ} (hr : ContDiffAt ℝ 2 field site) (coeff : ContDiffAt ℝ 2 lag (firstJet field site)) :
        ∀ᶠ label in 𝓝[<] wall, ContDiffAt ℝ 2 field (line label) ∧ ContDiffAt ℝ 2 lag (firstJet field (line label)) :=
      (approaching.eventually (hr.eventually (by decide))).and
        (((jet_smooth hr).continuousAt.tendsto.comp approaching).eventually (coeff.eventually (by decide)))
    filter_upwards [inside, nearReg hf rfirst, nearReg hs rsecond] with label hl firstReg secondReg
    have traceFirst := FoldedFocalTraceNormalization.trace_formula (points := points) (param := param) (site := line label)
      hl (reflected_agrees height hl.2) firstReg.1 firstReg.2
    have traceSecond := FoldedFocalTraceNormalization.trace_formula (points := points) (param := param) (site := line label)
      (raw := curry second) hl (Filter.EventuallyEq.rfl) secondReg.1 secondReg.2
    change sign * (regGap (line label) + gap label / (label - wall)) / mass (line label) =
      sign * (contactTrace points param height time label - contactTrace points param (curry second) time label)
    rw [traceFirst, traceSecond]
    change sign * ((regularPart lag first (line label) - regularPart lag second (line label)) +
      (flux lag first 1 (line label) - flux lag second 1 (line label)) / (label - wall)) / mass (line label) =
      sign * ((regularPart lag first (line label) + flux lag first 1 (line label) / (label - wall)) / mass (line label) -
        (regularPart lag second (line label) + flux lag second 1 (line label) / (label - wall)) / mass (line label))
    ring

end Cartan.Proof
