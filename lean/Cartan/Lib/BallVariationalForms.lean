import Cartan.Lib.BallWeakPairTests
import Mathlib.MeasureTheory.Function.Holder

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace Cartan.BallVariationalForms

open BallDirichletTestEnergy BallWeakPairTests

variable {dim : ℕ} {domain : Set (Vec dim)}

abbrev MatrixClass (domain : Set (Vec dim)) := Lp (Vec dim →L[ℝ] Vec dim) ⊤ (volume.restrict domain)
abbrev PotentialClass (domain : Set (Vec dim)) := Lp ℝ ⊤ (volume.restrict domain)
abbrev LoadClass (domain : Set (Vec dim)) := Lp ℝ 2 (volume.restrict domain)

def matrixAction (domain : Set (Vec dim)) :=
  (ContinuousLinearMap.id ℝ (Vec dim →L[ℝ] Vec dim)).holderL (volume.restrict domain) ⊤ 2 2

def potentialAction (domain : Set (Vec dim)) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict domain) ⊤ 2 2

theorem matrixAction_ae (principal : MatrixClass domain) (field : Lp (Vec dim) 2 (volume.restrict domain)) :
    matrixAction domain principal field =ᵐ[volume.restrict domain] fun point => principal point (field point) :=
  (ContinuousLinearMap.id ℝ (Vec dim →L[ℝ] Vec dim)).coeFn_holder principal field

theorem potentialAction_ae (potential : PotentialClass domain) (field : LoadClass domain) :
    potentialAction domain potential field =ᵐ[volume.restrict domain] fun point => potential point * field point :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder potential field

def form (principal : MatrixClass domain) (potential : PotentialClass domain) :
    EnergyPair domain →L[ℝ] EnergyPair domain →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((matrixAction domain principal).comp (gradientMap domain)) (gradientMap domain) +
    (innerSL ℝ).bilinearComp ((potentialAction domain potential).comp (valueMap domain)) (valueMap domain)

def forcing (source : LoadClass domain) : EnergyPair domain →L[ℝ] ℝ := (innerSL ℝ source).comp (valueMap domain)

theorem form_integral {principal : MatrixClass domain} {potential : PotentialClass domain}
    {matrix : Vec dim → Vec dim →L[ℝ] Vec dim} {scalar : Vec dim → ℝ}
    (matrixEq : principal =ᵐ[volume.restrict domain] matrix) (potEq : potential =ᵐ[volume.restrict domain] scalar)
    {first second : EnergyPair domain} {value probe : Vec dim → ℝ} {derivative testGrad : Vec dim → Vec dim}
    (valueEq : first.fst =ᵐ[volume.restrict domain] value) (derivativeEq : first.snd =ᵐ[volume.restrict domain] derivative)
    (probeEq : second.fst =ᵐ[volume.restrict domain] probe) (gradEq : second.snd =ᵐ[volume.restrict domain] testGrad) :
    form principal potential first second = ∫ point in domain,
      inner ℝ (matrix point (derivative point)) (testGrad point) + scalar point * value point * probe point := by
  change inner ℝ (matrixAction domain principal first.snd) second.snd +
    inner ℝ (potentialAction domain potential first.fst) second.fst = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner ..) (L2.integrable_inner ..)]
  apply integral_congr_ae
  filter_upwards [matrixAction_ae principal first.snd, potentialAction_ae potential first.fst,
    matrixEq, potEq, valueEq, derivativeEq, probeEq, gradEq] with point fluxEq productEq matEq scalEq valEq derEq prEq grEq
  rw [fluxEq, productEq, matEq, scalEq, valEq, derEq, prEq, grEq, Real.inner_apply]

theorem forcing_integral {source : LoadClass domain} {load probe : Vec dim → ℝ} {pair : EnergyPair domain}
    (sourceEq : source =ᵐ[volume.restrict domain] load) (probeEq : pair.fst =ᵐ[volume.restrict domain] probe) :
    forcing source pair = ∫ point in domain, load point * probe point := scalar_inner_integral sourceEq probeEq

theorem form_tendsto {principals : ℕ → MatrixClass domain} {principal : MatrixClass domain}
    {potentials : ℕ → PotentialClass domain} {potential : PotentialClass domain}
    (matLimit : Tendsto principals atTop (𝓝 principal)) (potLimit : Tendsto potentials atTop (𝓝 potential))
    (pair : EnergyPair domain) : Tendsto (fun index => form (principals index) (potentials index) pair) atTop
      (𝓝 (form principal potential pair)) := by
  have first : Continuous (fun mat : MatrixClass domain =>
      (innerSL ℝ (matrixAction domain mat pair.snd)).comp (gradientMap domain)) := by fun_prop
  have second : Continuous (fun pot : PotentialClass domain =>
      (innerSL ℝ (potentialAction domain pot pair.fst)).comp (valueMap domain)) := by fun_prop
  exact ((first.tendsto principal).comp matLimit).add ((second.tendsto potential).comp potLimit)

theorem forcing_tendsto {sources : ℕ → LoadClass domain} {source : LoadClass domain}
    (converges : Tendsto sources atTop (𝓝 source)) : Tendsto (fun index => forcing (sources index)) atTop
      (𝓝 (forcing source)) := by
  have cont : Continuous (forcing (domain := domain)) := by unfold forcing; fun_prop
  exact (cont.tendsto _).comp converges

theorem matrix_diagonal_lower (principal : MatrixClass domain) (field : Lp (Vec dim) 2 (volume.restrict domain))
    {lower : ℝ} (elliptic : ∀ᵐ point ∂volume.restrict domain, ∀ vec : Vec dim,
      lower * ‖vec‖ ^ 2 ≤ inner ℝ (principal point vec) vec) :
    lower * ‖field‖ ^ 2 ≤ inner ℝ (matrixAction domain principal field) field := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, L2.inner_def]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) field field).const_mul lower) (L2.integrable_inner ..)
  filter_upwards [elliptic, matrixAction_ae principal field] with point bound fluxEq
  rw [fluxEq, real_inner_self_eq_norm_sq]
  exact bound _

theorem potential_diagonal_lower (potential : PotentialClass domain) (field : LoadClass domain)
    {bound : ℝ} (bounded : ∀ᵐ point ∂volume.restrict domain, ‖potential point‖ ≤ bound) :
    -(bound * ‖field‖ ^ 2) ≤ inner ℝ (potentialAction domain potential field) field := by
  have estimate : ‖potentialAction domain potential field‖ ≤ bound * ‖field‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [potentialAction_ae potential field, bounded] with point fieldEq boundAt
    rw [fieldEq, norm_mul]
    exact mul_le_mul_of_nonneg_right boundAt (norm_nonneg _)
  have upper := (abs_real_inner_le_norm (potentialAction domain potential field) field).trans
    (mul_le_mul_of_nonneg_right estimate (norm_nonneg _))
  nlinarith [neg_le_abs (inner ℝ (potentialAction domain potential field) field)]

theorem form_coercive_on_ball [NeZero dim] {center : Vec dim} {radius lower bound : ℝ}
    {principal : MatrixClass (Metric.ball center radius)} {potential : PotentialClass (Metric.ball center radius)}
    (radiusPos : 0 < radius) (lowerPos : 0 < lower) (boundNonneg : 0 ≤ bound)
    (small : 8 * radius ^ 2 * bound ≤ lower)
    (elliptic : ∀ᵐ point ∂volume.restrict (Metric.ball center radius), ∀ vec : Vec dim,
      lower * ‖vec‖ ^ 2 ≤ inner ℝ (principal point vec) vec)
    (bounded : ∀ᵐ point ∂volume.restrict (Metric.ball center radius), ‖potential point‖ ≤ bound)
    (pair : energySpace (Metric.isOpen_ball (x := center) (ε := radius))) :
    (lower / (2 * (1 + (2 * radius) ^ 2))) * ‖pair‖ ^ 2 ≤ form principal potential pair.val pair.val := by
  have poincare := energySpace_poincare radiusPos pair
  have squared : ‖pair.val.fst‖ ^ 2 ≤ (2 * radius) ^ 2 * ‖pair.val.snd‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) poincare 2
  have pairBound : ‖pair‖ ^ 2 ≤ (1 + (2 * radius) ^ 2) * ‖pair.val.snd‖ ^ 2 := by
    change ‖pair.val‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith
  have principalBound := matrix_diagonal_lower principal pair.val.snd elliptic
  have potentialBound := potential_diagonal_lower potential pair.val.fst bounded
  have denom : 0 < 1 + (2 * radius) ^ 2 := by positivity
  calc
    _ ≤ lower / (2 * (1 + (2 * radius) ^ 2)) * ((1 + (2 * radius) ^ 2) * ‖pair.val.snd‖ ^ 2) :=
      mul_le_mul_of_nonneg_left pairBound (by positivity)
    _ = lower / 2 * ‖pair.val.snd‖ ^ 2 := by field_simp
    _ ≤ _ := by
      change _ ≤ inner ℝ (matrixAction _ principal pair.val.snd) pair.val.snd +
        inner ℝ (potentialAction _ potential pair.val.fst) pair.val.fst
      nlinarith only [principalBound, potentialBound, mul_le_mul_of_nonneg_left squared boundNonneg,
        mul_le_mul_of_nonneg_right small (sq_nonneg ‖pair.val.snd‖)]

end Cartan.BallVariationalForms
