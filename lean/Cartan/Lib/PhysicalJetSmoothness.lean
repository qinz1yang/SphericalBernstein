import Cartan.Lib.LocalHolderJetCalculus
import Cartan.Lib.ScalarSchauderForms
import Cartan.Lib.PhysicalJetGradientHolder

noncomputable section

open Set Filter Metric InnerProductSpace DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)} {firstBound buffer lower upper : ℝ}
  {bounds : ℕ → ℝ} {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}

theorem localHolder_congr {Base Target : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {openSet : Set Base} {left right : Base → Target}
    {order : ℕ} {exponent : ℝ} (isOpen : IsOpen openSet) (eq : EqOn left right openSet)
    (reg : LocalHolder order exponent right openSet) : LocalHolder order exponent left openSet := by
  refine ⟨reg.1.congr (fun _ member => eq member), ?_⟩
  intro compactSet compact inside
  obtain ⟨bound, estimate⟩ := reg.2 compactSet compact inside
  have same (pos) (member : pos ∈ compactSet) : iteratedFDeriv ℝ order left pos = iteratedFDeriv ℝ order right pos := by
    have germ : left =ᶠ[𝓝 pos] right := (isOpen.eventually_mem (inside member)).mono (fun _ mem => eq mem)
    exact (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) germ order).eq_of_nhds
  exact ⟨bound, fun pos member loc locMem => by rw [same pos member, same loc locMem]; exact estimate _ member _ locMem⟩

def forcingOnJet (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (direction : Space dim)
    (jet : Jet dim) : Space dim := source jet • direction - fderiv ℝ flux jet
      (direction, inner ℝ jet.2.2 direction, 0)

theorem forcingOnJet_firstJet (direction pos : Space dim) :
    forcingOnJet flux source direction (firstJet graph pos) = linearizedForcing flux source graph direction pos := by
  simp only [forcingOnJet, firstJet, linearizedForcing, horizontalFlux, directionalSlope, inner_gradient_left]

theorem contDiffAt_forcingOnJet {jet : Jet dim} (fluxReg : ContDiffAt ℝ ∞ flux jet)
    (sourceReg : ContDiffAt ℝ ∞ source jet) (direction : Space dim) :
    ContDiffAt ℝ ∞ (forcingOnJet flux source direction) jet := by
  have slopeReg : ContDiffAt ℝ ∞ (fun data : Jet dim => data.2.2) jet := contDiffAt_snd.comp jet contDiffAt_snd
  exact (sourceReg.smul (contDiffAt_const (c := direction))).sub
    ((fluxReg.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk ((slopeReg.inner ℝ contDiffAt_const).prodMk contDiffAt_const)))

theorem ControlledEquation.system_weak
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (margin : 0 < buffer) (index : Fin dim) :
    ∀ (test : Space dim → Space 1), ContDiff ℝ 1 test → HasCompactSupport test → tsupport test ⊆ domain →
      (∫ pos in domain, principalPair (slopeDerivative flux (firstJet graph pos))
          (fderiv ℝ (scalarLine ∘ directionalSlope graph (axis index)) pos) (fderiv ℝ test pos)) =
        ∫ pos in domain, forcingPair (linearizedForcing flux source graph (axis index) pos) (fderiv ℝ test pos) := by
  apply scalar_system_weak (openDomain := openDomain)
  · intro pos member
    exact (((control.regular.contDiffAt (openDomain.mem_nhds member)).fderiv_right (m := 1)
      (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  · have cont := ((control.linearizedField_contDiffOn openDomain margin (axis index)).continuousOn.add
      (control.forcing_contDiffOn openDomain margin (axis index)).continuousOn)
    exact cont.congr fun pos _ => (sub_add_cancel _ _).symm
  · exact (control.forcing_contDiffOn openDomain margin (axis index)).continuousOn
  · intro test
    exact control.linearizedField_weak openDomain margin index

theorem ControlledEquation.holder_succ
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (dimension : 1 ≤ dim) (margin : 0 < buffer) (lowerPos : 0 < lower)
    {order : ℕ} (orderPos : 1 ≤ order) {exponent : ℝ} (positive : 0 < exponent) (lessOne : exponent < 1)
    (holder : LocalHolder (order + 1) exponent graph domain) : LocalHolder (order + 1 + 1) exponent graph domain := by
  have jetHolder := localHolder_firstJet openDomain positive lessOne.le holder
  let tube := jetTube domain graph buffer
  have tubeOpen : IsOpen tube := isOpen_jetTube openDomain graph buffer
  have maps : MapsTo (firstJet graph) domain tube := fun _ member => firstJet_mem_jetTube member margin
  have coeffAt (jet) (member : jet ∈ tube) := control.coefficients jet member
  have coordinates := ((isLocallyHolderCk_succ_iff_fderiv dim ℝ order exponent graph domain openDomain).2.1 holder)
  apply ((isLocallyHolderCk_succ_iff_fderiv dim ℝ (order + 1) exponent graph domain openDomain).2.2)
  refine ⟨coordinates.1, fun index => ?_⟩
  let principal := fun pos => principalPair (slopeDerivative flux (firstJet graph pos))
  let forcing := fun pos => forcingPair (linearizedForcing flux source graph (axis index) pos)
  let value := directionalSlope graph (axis index)
  have coercive (pos) (member : pos ∈ domain) (form : LineJet dim) :
      lower * ‖form‖ ^ 2 ≤ principal pos form form := by
    rw [← norm_lineGradient form]
    exact (control.elliptic _ (maps member) _).1
  have principalReg (first second : LineJet dim) : LocalHolder order exponent (fun pos => principal pos first second) domain := by
    let transform := fun jet : Jet dim => inner ℝ (fderiv ℝ flux jet (0, 0, lineGradient first)) (lineGradient second)
    have transformReg : ContDiffOn ℝ ∞ transform tube := fun jet member =>
      ((((coeffAt jet member).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).inner ℝ contDiffAt_const).contDiffWithinAt
    apply localHolder_congr openDomain _ (localHolder_smooth_comp openDomain tubeOpen maps positive lessOne.le jetHolder transformReg)
    intro pos member
    exact congrArg (fun vec : Space dim => inner ℝ vec (lineGradient second))
      (slopeDerivative_apply ((coeffAt _ (maps member)).1.differentiableAt (by simp)) _)
  have forcingReg (form : LineJet dim) : LocalHolder order exponent (fun pos => forcing pos form) domain := by
    let transform := fun jet => inner ℝ (forcingOnJet flux source (axis index) jet) (lineGradient form)
    have transformReg : ContDiffOn ℝ ∞ transform tube := fun jet member =>
      ((contDiffAt_forcingOnJet (coeffAt jet member).1 (coeffAt jet member).2 _).inner ℝ contDiffAt_const).contDiffWithinAt
    apply localHolder_congr openDomain _ (localHolder_smooth_comp openDomain tubeOpen maps positive lessOne.le jetHolder transformReg)
    intro pos member
    exact congrArg (fun vec : Space dim => inner ℝ vec (lineGradient form)) (forcingOnJet_firstJet _ _).symm
  have encoded := localHolder_smooth_comp (image := univ) (transform := scalarLine) openDomain isOpen_univ
    (mapsTo_univ value _) positive lessOne.le (coordinates.2 index) scalarLine.toContinuousLinearEquiv.contDiff.contDiffOn
  have next := legendre_system_higher_regularity dim 1 dimension exponent positive lessOne order orderPos domain
    lower principal forcing (scalarLine ∘ value) openDomain lowerPos coercive principalReg forcingReg encoded
    (control.system_weak openDomain margin index)
  apply localHolder_congr openDomain _ (localHolder_smooth_comp (image := univ) (transform := scalarLine.symm)
    openDomain isOpen_univ (mapsTo_univ _ _) positive lessOne.le next scalarLine.symm.toContinuousLinearEquiv.contDiff.contDiffOn)
  intro pos _
  exact (scalarLine.symm_apply_apply _).symm

theorem ControlledEquation.smooth
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (dimension : 1 ≤ dim) (margin : 0 < buffer) (lowerPos : 0 < lower) :
    ContDiffOn ℝ smoothOrder graph domain := by
  have all (count : ℕ) : LocalHolder (count + 2) (1 / 2) graph domain := by
    induction count with
    | zero => exact localHolder_of_succ openDomain (by norm_num) (by norm_num) control.regular
    | succ count previous =>
      exact control.holder_succ openDomain dimension margin lowerPos (order := count + 1) (by omega)
        (by norm_num) (by norm_num) previous
  apply contDiffOn_infty.mpr
  intro count
  exact (all count).1.of_le (by exact_mod_cast Nat.le_add_right count 2)

end Cartan.DivergenceJets
