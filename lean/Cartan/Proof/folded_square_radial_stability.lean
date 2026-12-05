import Cartan.Spec.folded_square_radial_stability
import Cartan.Lib.FoldedRadialRowCollars
import Cartan.Lib.FoldedRadialRowJets
import Cartan.Lib.FoldedRadialRowSection

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

open Folded FoldedSquareTube FoldedCenterPreparation FoldedRadialRowModel
  FoldedRadialRowCollars FoldedRadialRowJets FoldedRadialRowSection

private theorem uniform_middle_jet {data : MovingData} {param : ℝ} (tube : BufferedTube data param) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ source ∈ middle, ∀ jet : Jet,
      ‖jet - rowJet (fittedRows data param) (native splineScale source.1)‖ < bound →
      0 < scale data (source, jet.1) ∧ rate data source jet < 0 := by
  let original := fittedRows data param
  let shifted := fun arg : Source × Jet => rowJet original (native splineScale arg.1.1) + arg.2
  let state := fun arg : Source × Jet => (arg.1, (shifted arg).1)
  let good := {arg : Source × Jet | 0 < scale data (state arg) ∧ rate data arg.1 (shifted arg) < 0}
  have core : middle ×ˢ ({0} : Set Jet) ⊆ _root_.interior good := by
    rintro ⟨source, offset⟩ ⟨hmid, hzero⟩
    obtain rfl : offset = 0 := hzero
    have hr := middle_interior hmid.1
    have hl := hmid.2
    have bounds := signed_bounds tube hl ⟨hr.1.le, hr.2.le⟩
    have hs0 : shifted (source, 0) = rowJet original (native splineScale source.1) := add_zero _
    have hst : state (source, 0) = rowState original source.1 source.2 := by
      simp only [state, hs0, rowState, rowJet, Prod.mk.eta]
    have offsetCont : ContinuousAt shifted (source, 0) :=
      ((fitted_jet_continuous data param hr).comp (f := fun arg : Source × Jet => arg.1.1)
        (by fun_prop)).add continuousAt_snd
    have stateCont : ContinuousAt state (source, 0) := continuousAt_fst.prodMk offsetCont.fst
    have scaleCont := (scale_regular data (point := state (source, 0)) hr bounds.1).continuousAt.comp
      (f := state) stateCont
    have rateCont := (rate_continuous data (point := (source, shifted (source, 0))) hr bounds.1).comp
      (f := fun arg : Source × Jet => (arg.1, shifted arg)) (continuousAt_fst.prodMk offsetCont)
    have scalePos : 0 < scale data (state (source, 0)) := by
      rw [hst, fitted_scale]
      exact bounds.2.1
    have rateNeg : rate data source (shifted (source, 0)) < 0 := by
      rw [hs0, rate_eq_derivWithin data original source.2 hr bounds.1]
      · simpa only [original, fitted_square] using bounds.2.2
      · exact fun band => (fitted_row_regular data param band (native_mem hr)).differentiableAt (by decide)
    exact mem_interior_iff_mem_nhds.mpr ((continuousAt_const.eventually_lt scaleCont scalePos).and
      (rateCont.eventually_lt continuousAt_const rateNeg))
  obtain ⟨radials, offsets, _, openOffsets, radialsMem, offsetsMem, subset⟩ :=
    generalized_tube_lemma middle_compact isCompact_singleton isOpen_interior core
  obtain ⟨bound, hb, ball⟩ := Metric.mem_nhds_iff.mp (openOffsets.mem_nhds (offsetsMem (mem_singleton 0)))
  refine ⟨bound, hb, ?_⟩
  intro source hmid jet close
  let delta := jet - rowJet original (native splineScale source.1)
  have hd : delta ∈ offsets := ball (by simpa only [Metric.mem_ball, dist_zero_right] using close)
  have hgood : (source, delta) ∈ good := interior_subset (subset ⟨radialsMem hmid, hd⟩)
  have he : shifted (source, delta) = jet := by dsimp only [shifted, delta]; abel
  change 0 < scale data (source, (shifted (source, delta)).1) ∧ rate data source (shifted (source, delta)) < 0 at hgood
  rwa [he] at hgood

theorem folded_square_radial_stability : Cartan.Spec.folded_square_radial_stability := by
  intro data param tube
  let original := fittedRows data param
  refine ⟨fitted_descent tube, ?_⟩
  obtain ⟨bound, hb, uniform⟩ := uniform_middle_jet tube
  refine ⟨bound, hb, ?_⟩
  intro rows caps close
  have interiorBounds {label radial : ℝ} (hl : label ∈ labels) (hr : radial ∈ Icc (0 : ℝ) 1)
      (outside : ¬InCap radial) : 0 < scale data (rowState rows radial label) ∧
        derivWithin (fun arg => square data (rowState rows arg label)) (Icc 0 1) radial < 0 := by
    have hm := middle_of_not_cap hr hl outside
    have hi := middle_interior hm.1
    have jetBound := uniform (radial, label) hm (rowJet rows (native splineScale radial))
      (jet_sub_lt hb close (native_mem hi))
    refine ⟨jetBound.1, ?_⟩
    rw [← rate_eq_derivWithin data rows label hi (signed_bounds tube hl hr).1]
    · exact jetBound.2
    · exact fun band => ((caps band).1.differentiable (by simp)) _
  apply descent_of_scale_square
  · intro label hl radial hr
    have closed : radial ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    by_cases cap : InCap radial
    · rw [cap_states_eq caps closed cap label, fitted_scale]
      exact (signed_bounds tube hl closed).2.1
    · exact (interiorBounds hl closed cap).1
  · intro label hl radial hr
    by_cases cap : InCap radial
    · have agree := (cap_states_eventuallyEq caps hr cap label).fun_comp (square data)
      have hd := agree.derivWithin_eq_of_mem hr
      exact hd.trans_lt (by simpa only [Function.comp_def, fitted_square] using (signed_bounds tube hl hr).2.2)
    · exact (interiorBounds hl hr cap).2

end Cartan.Proof
