import Cartan.Lib.WeakDivergenceTranslations
import Cartan.Lib.NormalTubePatch

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.HessianGradientExchange

open Round

variable {dim : ℕ} {domain : Set (Space dim)}

theorem derivative_entry_continuousOn {field : Space dim → Space dim} (opened : IsOpen domain)
    (regular : ContDiffOn ℝ 1 field domain) (row col : Fin dim) :
    ContinuousOn (fun point => (fderiv ℝ field point (axis col)) row) domain :=
  (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp_continuousOn
    ((regular.continuousOn_fderiv_of_isOpen opened le_rfl).clm_apply continuousOn_const)

theorem test_entry_integrable {test : Space dim → Space dim} (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain)
    {value : Space dim → ℝ} (valueCont : ContinuousOn value domain) (row col : Fin dim) :
    IntegrableOn (fun point => value point * (fderiv ℝ test point (axis col)) row) domain := by
  let probe := fun point => (fderiv ℝ test point (axis col)) row
  have reg : Continuous probe := (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp
    ((testReg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sub : tsupport probe ⊆ tsupport test := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro point member
    contrapose! member
    simp only [Function.notMem_support, probe, fderiv_of_notMem_tsupport ℝ member, zero_apply, PiLp.zero_apply]
  exact (DivergenceJets.integrable_mul_local_test valueCont reg (compact.of_isClosed_subset
    (isClosed_tsupport _) sub) (sub.trans inside)).integrableOn

theorem weak_exchange {field test : Space dim → Space dim} (opened : IsOpen domain)
    (regular : ContDiffOn ℝ 1 field domain)
    (symmetric : ∀ point ∈ domain, ∀ row col, (fderiv ℝ field point (axis row)) col =
      (fderiv ℝ field point (axis col)) row) (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) (component row col : Fin dim) :
    (∫ point in domain, (fderiv ℝ field point (axis col)) component * (fderiv ℝ test point (axis row)) component) =
    ∫ point in domain, (fderiv ℝ field point (axis col)) row * (fderiv ℝ test point (axis component)) component := by
  let rotate : Space dim →L[ℝ] Space dim :=
    (EuclideanSpace.proj component).smulRight (axis row) - (EuclideanSpace.proj row).smulRight (axis component)
  let rotated := rotate ∘ field
  let probe := (EuclideanSpace.proj component (𝕜 := ℝ)) ∘ test
  have rotReg : ContDiffOn ℝ 1 rotated domain := rotate.contDiff.comp_contDiffOn regular
  have rotD (point) (member : point ∈ domain) (vec : Space dim) :
      fderiv ℝ rotated point vec = (fderiv ℝ field point vec) component • axis row -
        (fderiv ℝ field point vec) row • axis component := by
    rw [show fderiv ℝ rotated point = rotate.comp (fderiv ℝ field point) from
      (rotate.hasFDerivAt.comp point ((regular.contDiffAt (opened.mem_nhds member)).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have divZero (point) (member : point ∈ domain) : DivergenceJets.fieldDivergence rotated point = 0 := by
    change (∑ idx, (fderiv ℝ rotated point (axis idx)) idx) = 0
    simp_rw [rotD point member]
    simp [axis, smul_eq_mul, Finset.sum_sub_distrib, mul_ite]
    exact sub_eq_zero.mpr (symmetric point member row component)
  have weak := WeakDivergenceTranslations.linearized_weak (field := rotated) (source := fun _ => 0)
    opened rotReg contDiffOn_const (fun probe reg supp sub =>
      (DivergenceJets.fieldDivergence_weak opened rotReg reg supp sub).trans
        (congrArg Neg.neg (setIntegral_congr_fun opened.measurableSet (fun point member => by rw [divZero point member]))))
    (test := probe) ((EuclideanSpace.proj component).contDiff.comp testReg)
    (compact.comp_left (EuclideanSpace.proj component (𝕜 := ℝ)).map_zero)
    ((tsupport_comp_subset (EuclideanSpace.proj component (𝕜 := ℝ)).map_zero test).trans inside) (axis col)
  have probeD (point) (vec : Space dim) : fderiv ℝ probe point vec = (fderiv ℝ test point vec) component := by
    rw [show fderiv ℝ probe point = (EuclideanSpace.proj component).comp (fderiv ℝ test point) from
      ((EuclideanSpace.proj component).hasFDerivAt.comp point ((testReg.differentiable one_ne_zero) point).hasFDerivAt).fderiv]
    rfl
  have expand : (∫ point in domain, fderiv ℝ probe point (fderiv ℝ rotated point (axis col))) =
      ∫ point in domain, ((fderiv ℝ field point (axis col)) component * (fderiv ℝ test point (axis row)) component -
        (fderiv ℝ field point (axis col)) row * (fderiv ℝ test point (axis component)) component) := by
    apply setIntegral_congr_fun opened.measurableSet
    intro point member
    dsimp only
    rw [rotD point member, map_sub, map_smul, map_smul, probeD, probeD]; rfl
  rw [expand, integral_sub (test_entry_integrable testReg compact inside
    (derivative_entry_continuousOn opened regular component col) component row)
    (test_entry_integrable testReg compact inside (derivative_entry_continuousOn opened regular row col) component component)] at weak
  exact sub_eq_zero.mp (by simpa using weak)

end Cartan.HessianGradientExchange
