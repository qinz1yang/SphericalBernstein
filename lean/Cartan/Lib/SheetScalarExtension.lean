import Cartan.Lib.SheetJetOperations
import Cartan.Lib.RoundExtension

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.SheetScalarExtension

open SheetJetConvergence

theorem extend_vanishing_jets {dim : ℕ} {Index : Type*} {along : Filter Index}
    {carrier : Set (Vec dim)} (compact : IsCompact carrier) (values : Index → Vec dim → ℝ)
    (charts : ∀ point ∈ carrier, ∃ (region : Set (Vec dim)) (fields : Index → Vec dim → ℝ),
      IsOpen region ∧ point ∈ region ∧ (∀ query ∈ region, ConvergesAt along fields 0 query) ∧
      ∀ᶠ index in along, EqOn (fields index) (values index) (carrier ∩ region)) :
    ∃ extensions : Index → Vec dim → ℝ, (∀ index, ContDiff ℝ ∞ (extensions index)) ∧
      (∀ᶠ index in along, EqOn (extensions index) (values index) carrier) ∧
      ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in along,
        ∀ point ∈ carrier, ‖iteratedFDeriv ℝ order (extensions index) point‖ < epsilon := by
  classical
  let property := fun region : Set (Vec dim) => ∃ fields : Index → Vec dim → ℝ,
    (∀ query ∈ region, ConvergesAt along fields 0 query) ∧
      ∀ᶠ index in along, EqOn (fields index) (values index) (carrier ∩ region)
  obtain ⟨count, weight, cover, _, covered, sumOne, good⟩ :=
    RoundVar.exists_finite_smooth_partition_near_compact carrier property compact (by
      intro query hq
      obtain ⟨region, fields, opened, inside, conv, agrees⟩ := charts query hq
      exact ⟨region, opened, inside, fields, conv, agrees⟩)
  choose patch propertyAt support using fun label => (good label).2.2
  choose fields conv agrees using propertyAt
  let term := fun label index point => weight label point * fields label index point
  have termConv (label) (point : Vec dim) : ConvergesAt along (term label) 0 point := by
    by_cases member : point ∈ tsupport (weight label)
    · change ConvergesAt along _ (fun _ => (0 : ℝ)) point
      simpa [term] using (convergesAt_global (weight label) (good label).1).mul
        (conv label point (support label member))
    · have zeroNear := notMem_tsupport_iff_eventuallyEq.mp member
      have near : ∀ᶠ sample : Index × Vec dim in along ×ˢ 𝓝 point, term label sample.1 sample.2 = 0 := by
        filter_upwards [tendsto_snd.eventually zeroNear] with sample h
        simp [term, h]
      exact (convergesAt_global (fun _ : Vec dim => (0 : ℝ)) contDiff_const).congr_germs
        ((eventually_germs_of_eventually (predicate := fun index query => term label index query = 0) near).mono
          fun _ eq => (show _ =ᶠ[𝓝 _] (0 : Vec dim → ℝ) from eq).symm) (.refl _ _)
  let assembled := fun index point => ∑ label, term label index point
  have regularTerm (label) : ∀ᶠ index in along, ContDiff ℝ ∞ (term label index) := by
    have onSupport := eventually_on_compact (predicate := fun index point => ContDiffAt ℝ ∞ (term label index) point)
      (good label).2.1 fun point _ => (termConv label point).smooth
    filter_upwards [onSupport] with index smooth
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases member : point ∈ tsupport (weight label)
    · exact smooth point member
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with query eq
      simp [term, eq]
  have lateSmooth : ∀ᶠ index in along, ContDiff ℝ ∞ (assembled index) := by
    filter_upwards [eventually_all.mpr regularTerm] with index smooth
    exact ContDiff.sum fun label _ => smooth label
  let extensions := fun index => if ContDiff ℝ ∞ (assembled index) then assembled index else 0
  refine ⟨extensions, fun index => ?_, ?_, ?_⟩
  · dsimp only [extensions]; split <;> first | assumption | exact contDiff_const
  · filter_upwards [lateSmooth, eventually_all.mpr agrees] with index smooth same
    intro point member
    simp only [extensions, ite_eq_left smooth, assembled]
    calc ∑ label, term label index point = ∑ label, weight label point * values index point := by
          apply Finset.sum_congr rfl
          intro label _
          by_cases active : weight label point = 0
          · simp [term, active]
          · exact congrArg (weight label point * ·)
              (same label ⟨member, support label (subset_closure active)⟩)
      _ = values index point := by rw [← Finset.sum_mul, sumOne point (covered member), one_mul]
  · intro order epsilon pos
    apply eventually_on_compact compact
    intro point _
    have total : ConvergesAt along assembled 0 point := by
      change ConvergesAt along _ (fun _ => (0 : ℝ)) point
      simpa [assembled] using convergesAt_finset_sum Finset.univ term (fun _ => (0 : Vec dim → ℝ))
        (fun label _ => termConv label point)
    have hconv := total.jets order order le_rfl
    have bound := Metric.tendsto_nhds.mp hconv epsilon pos
    filter_upwards [tendsto_fst.eventually lateSmooth, bound] with sample hs hb
    simpa [extensions, hs, iteratedFDeriv_fun_zero] using hb

end Cartan.SheetScalarExtension
