import Cartan.Lib.PhysicalPolarTestAverage
import Cartan.Lib.SignedGraphTestOrbits
import Cartan.Lib.ShortGraphChartJets

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.PhysicalPolarJetPairing

open ShortGraphChartJets PhysicalPolarTestAverage PhysicalDistanceHomotopy PhysicalSchauderVariation

abbrev Traces (dim : ℕ) := C(Sphere (dim + 5), Jet (dim + 6))

local instance (dim : ℕ) : ContinuousENorm (Traces dim) := @SeminormedAddGroup.toContinuousENorm (Traces dim) _

def trace {dim : ℕ} (field : Height dim) (regular : ContDiff ℝ 2 field) : Traces dim :=
  ⟨fun point => jet field point.val, (jet_regular regular).continuous.comp continuous_subtype_val⟩

variable {dim : ℕ} {test : Height dim}

def orbit (ht : ContDiff ℝ 2 test) (element : Group dim) : Traces dim :=
  trace (test ∘ operator element) (ht.comp (operator element).contDiff)

theorem orbit_apply (ht : ContDiff ℝ 2 test) (element : Group dim) (point : Sphere (dim + 5)) :
    orbit ht element point = (test (operator element point.val),
      (fderiv ℝ test (operator element point.val)).comp (operator element)) := by
  refine Prod.ext rfl ?_
  exact ((ht.differentiable (by decide) _).hasFDerivAt.comp _ (operator element).hasFDerivAt).fderiv

theorem orbit_continuous (ht : ContDiff ℝ 2 test) : Continuous (orbit ht) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Group dim × Sphere (dim + 5) => orbit ht q.1 q.2)
  simp_rw [orbit_apply]
  have cm := ((continuous_operator dim).comp (continuous_fst (Y := Sphere (dim + 5)))).clm_apply
    (continuous_subtype_val.comp continuous_snd)
  exact (ht.continuous.comp cm).prodMk (((ht.fderiv_right (m := 1) le_rfl).continuous.comp cm).clm_comp
    ((continuous_operator dim).comp continuous_fst))

set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem trace_average (ht : ContDiff ℝ 2 test) : trace (average test) (average_regular ht) =
    ∫ element, orbit ht element ∂mass dim := by
  have hc := orbit_continuous ht
  have hi : Integrable (orbit ht) (mass dim) := Continuous.integrable_of_hasCompactSupport
    (E := Traces dim) hc (HasCompactSupport.of_compactSpace _)
  ext1 point
  rw [ContinuousMap.integral_apply hi]
  have hip : Integrable (fun element => orbit ht element point) (mass dim) :=
    ((continuous_eval_const (F := Traces dim) point).comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Prod.ext
  · exact (ContinuousLinearMap.fst ℝ ℝ (Vec (dim+6) →L[ℝ] ℝ)).integral_comp_comm hip
  · change fderiv ℝ (average test) point.val = _
    refine Eq.trans ?_ ((ContinuousLinearMap.snd ℝ ℝ (Vec (dim+6) →L[ℝ] ℝ)).integral_comp_comm hip)
    simp_rw [orbit_apply]
    have moved : Continuous (fun pair : Vec (dim+6) × Group dim => operator pair.2 pair.1) :=
      ((continuous_operator dim).comp continuous_snd).clm_apply continuous_fst
    apply (CompactOrbitTestIntegral.hasFDerivAt_integral (mass := mass dim)
      (field := fun x g => test (operator g x))
      (rate := fun x g => (fderiv ℝ test (operator g x)).comp (operator g))
      (ht.continuous.comp moved) (((ht.fderiv_right (m := 1) le_rfl).continuous.comp moved).clm_comp
        ((continuous_operator dim).comp continuous_snd)) _ point.val).fderiv
    intro x g
    exact ((ht.differentiable (by decide) _).hasFDerivAt).comp _ (operator g).hasFDerivAt

theorem trace_oddPart (ht : ContDiff ℝ 2 test) : trace (oddPart test) (oddPart_regular ht) =
    (1 / 2 : ℝ) • (trace test ht + trace (fun x => -test (reflection dim x)) (ht.comp (reflection dim).contDiff).neg) := by
  ext1 point
  apply Prod.ext
  · change (1 / 2 : ℝ) * (test point.val - test _) = (1 / 2 : ℝ) * (test point.val + -test _); rw [sub_eq_add_neg]
  · let other := fun x => -test (reflection dim x)
    have ho : ContDiff ℝ 2 other := (ht.comp (reflection dim).contDiff).neg
    change fderiv ℝ (oddPart test) point.val = (1 / 2 : ℝ) • (fderiv ℝ test point.val + fderiv ℝ other point.val)
    have eq : oddPart test = fun x => (1 / 2 : ℝ) • (test x + other x) := by funext x; simp [oddPart, other, sub_eq_add_neg]
    rw [eq]
    exact (((ht.differentiable (by decide) point.val).hasFDerivAt.add (ho.differentiable (by decide) point.val).hasFDerivAt).const_smul (1 / 2 : ℝ)).fderiv

theorem projection_preserves {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (hh : SignedC2 dim center height)
    (form : Traces dim →L[ℝ] ℝ) (rep : ∀ (field : Height dim) (hs : ContDiff ℝ 2 field),
      fullFirstArea dim center normal height field = form (trace field hs)) (ht : ContDiff ℝ 2 test) :
    fullFirstArea dim center normal height test = fullFirstArea dim center normal height (projected test) := by
  have oddReg := oddPart_regular ht
  have rot (element : Group dim) : form (orbit oddReg element) = fullFirstArea dim center normal height (oddPart test) :=
    (rep _ _).symm.trans (SignedGraphTestOrbits.rotated_firstArea tube hh _ element.1 element.2)
  have hanti := SignedGraphTestOrbits.reflected_firstArea tube hh test
  rw [rep (projected test) (average_regular oddReg)]
  change _ = form (trace (average (oddPart test)) _)
  have hi : Integrable (orbit oddReg) (mass dim) := Continuous.integrable_of_hasCompactSupport
    (E := Traces dim) (orbit_continuous oddReg) (HasCompactSupport.of_compactSpace _)
  have comm := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := Traces dim) (Fₗ := ℝ) form hi
  rw [trace_average oddReg, ← comm]
  simp_rw [rot]
  rw [integral_const, probReal_univ, one_smul, rep _ oddReg, trace_oddPart ht, map_smul, map_add,
    ← rep test ht, ← rep (fun point => -test (reflection dim point)) (ht.comp (reflection dim).contDiff).neg, hanti, smul_eq_mul]
  ring

end Cartan.PhysicalPolarJetPairing
