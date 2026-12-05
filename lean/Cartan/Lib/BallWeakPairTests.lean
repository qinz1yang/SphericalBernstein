import Cartan.Lib.BallDirichletTestEnergy
import Cartan.Lib.WeakTraceBallApproximation

noncomputable section

open MeasureTheory Filter Set DeGiorgi
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.BallWeakPairTests

open BallDirichletTestEnergy

variable {dim : ℕ} {domain : Set (Vec dim)}

theorem scalar_inner_integral {space : Type*} [MeasurableSpace space] {measure : Measure space}
    {first second : Lp ℝ 2 measure} {left right : space → ℝ}
    (firstEq : first =ᵐ[measure] left) (secondEq : second =ᵐ[measure] right) :
    inner ℝ first second = ∫ point, left point * right point ∂measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [firstEq, secondEq] with point oneEq twoEq
  rw [Real.inner_apply, oneEq, twoEq]

abbrev valueMap (domain : Set (Vec dim)) : EnergyPair domain →L[ℝ] Lp ℝ 2 (volume.restrict domain) :=
  WithLp.fstL 2 ℝ _ _

abbrev gradientMap (domain : Set (Vec dim)) : EnergyPair domain →L[ℝ] Lp (Vec dim) 2 (volume.restrict domain) :=
  WithLp.sndL 2 ℝ _ _

def weakGradientTest (opened : IsOpen domain) {probe : Vec dim → ℝ} (good : IsSmoothTestOn domain probe)
    (index : Fin dim) : EnergyPair domain →L[ℝ] ℝ :=
  let coordinate := (EuclideanSpace.proj (𝕜 := ℝ) index).compLpL 2 (volume.restrict domain)
  let test := testPair opened good
  (innerSL ℝ (coordinate test.snd)).comp (valueMap domain) +
    (innerSL ℝ test.fst).comp (coordinate.comp (gradientMap domain))

theorem weakGradientTest_apply (opened : IsOpen domain) {probe : Vec dim → ℝ}
    (good : IsSmoothTestOn domain probe) (index : Fin dim) {pair : EnergyPair domain}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (valueEq : pair.fst =ᵐ[volume.restrict domain] value)
    (derivativeEq : pair.snd =ᵐ[volume.restrict domain] derivative) :
    weakGradientTest opened good index pair =
      (∫ point in domain, value point * fderiv ℝ probe point (EuclideanSpace.single index 1)) +
        ∫ point in domain, derivative point index * probe point := by
  let coordinate := (EuclideanSpace.proj (𝕜 := ℝ) index).compLpL 2 (volume.restrict domain)
  let test := testPair opened good
  change inner ℝ (coordinate test.snd) pair.fst + inner ℝ test.fst (coordinate pair.snd) = _
  rw [real_inner_comm pair.fst (coordinate test.snd), real_inner_comm (coordinate pair.snd) test.fst]
  congr 1
  · apply scalar_inner_integral valueEq
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) index).coeFn_compLpL (p := 2) (μ := volume.restrict domain) test.snd,
      testPair_gradient opened good] with point coordEq gradEq
    rw [show coordinate test.snd point = (test.snd point) index from coordEq,
      show test.snd point = gradient probe point from gradEq, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  · apply scalar_inner_integral _ (testPair_value opened good)
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) index).coeFn_compLpL (p := 2) (μ := volume.restrict domain) pair.snd,
      derivativeEq] with point coordEq gradEq
    exact coordEq.trans (congrArg (fun vec : Vec dim => vec index) gradEq)

theorem weakGrad_iff_tests (opened : IsOpen domain) {pair : EnergyPair domain}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (valueEq : pair.fst =ᵐ[volume.restrict domain] value)
    (derivativeEq : pair.snd =ᵐ[volume.restrict domain] derivative) :
    HasWeakGrad derivative value domain ↔
    ∀ probe, ∀ good : IsSmoothTestOn domain probe, ∀ index, weakGradientTest opened good index pair = 0 := by
  constructor
  · intro weak probe good index
    rw [weakGradientTest_apply opened good index valueEq derivativeEq,
      weak index probe good.1 good.2.1 good.2.2, neg_add_cancel]
  · intro vanish index probe smooth compact inside
    have eq := vanish probe ⟨smooth, compact, inside⟩ index
    rw [weakGradientTest_apply opened (probe := probe) ⟨smooth, compact, inside⟩ index valueEq derivativeEq] at eq
    exact eq_neg_of_add_eq_zero_left eq

theorem energySpace_test_vanish [NeZero dim] (opened : IsOpen domain) {probe : Vec dim → ℝ}
    (good : IsSmoothTestOn domain probe) (index : Fin dim) (pair : energySpace opened) :
    weakGradientTest opened good index pair.val = 0 := by
  apply (Submodule.topologicalClosure_minimal _ _ (weakGradientTest opened good index).isClosed_ker) pair.property
  rintro _ ⟨test, smooth, rfl⟩
  have weak := (smoothTestWitness opened smooth).isWeakGrad
  change HasWeakGrad (smoothGradField test) test domain at weak
  rw [smoothGradField_eq_gradient] at weak
  exact ((weakGrad_iff_tests opened (testPair_value opened smooth) (testPair_gradient opened smooth)).mp weak) probe good index

theorem restrict_gradient {large : Set (Vec dim)} (measurable : MeasurableSet large) (inside : domain ⊆ large)
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (weak : HasWeakGrad derivative value large) : HasWeakGrad derivative value domain := by
  intro index probe regular compact supported
  have eq := weak index probe regular compact (supported.trans inside)
  have shrink (field : Vec dim → ℝ) (zero : ∀ point ∉ tsupport probe, field point = 0) :
      (∫ point in large, field point) = ∫ point in domain, field point :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurable.nullMeasurableSet inside
      (.of_forall fun point outside => zero point (fun member => outside.2 (supported member)))
  rw [shrink _ (fun point outside => by simp [fderiv_of_notMem_tsupport ℝ outside]),
    shrink _ (fun point outside => by simp [image_eq_zero_of_notMem_tsupport outside])] at eq
  exact eq

theorem restrict_equation {coeff : PhysicalHessianEnergyCore.BallCoefficients dim}
    {load value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (inside : domain ⊆ PhysicalSchauderAtlas.ball dim 2)
    (equation : PhysicalWeakTraceLimit.WeakEquation coeff load value derivative)
    {probe : Vec dim → ℝ} (good : IsSmoothTestOn domain probe) :
    (∫ point in domain, inner ℝ (coeff.principal point (derivative point)) (gradient probe point) +
      coeff.potential point * value point * probe point) = ∫ point in domain, load point * probe point := by
  have eq := equation probe ⟨good.1, good.2.1, good.2.2.trans inside⟩
  unfold PhysicalHessianEnergyCore.ballLoad at eq
  have shrink (field : Vec dim → ℝ) (zero : ∀ point ∉ tsupport probe, field point = 0) :
      (∫ point in PhysicalSchauderAtlas.ball dim 2, field point) = ∫ point in domain, field point :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Metric.isOpen_ball.measurableSet.nullMeasurableSet inside
      (.of_forall fun point outside => zero point (fun member => outside.2 (good.2.2 member)))
  rw [shrink _ (fun point outside => by simp [gradient, fderiv_of_notMem_tsupport ℝ outside,
    image_eq_zero_of_notMem_tsupport outside]),
    shrink _ (fun point outside => by simp [image_eq_zero_of_notMem_tsupport outside])] at eq
  exact eq

end Cartan.BallWeakPairTests
