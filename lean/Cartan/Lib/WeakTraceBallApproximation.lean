import Cartan.Lib.PhysicalWeakTraceLimit

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Cartan.WeakTraceBallApproximation

structure SmoothData (dim : ℕ) where
  principal : Vec dim → Vec dim →L[ℝ] Vec dim
  potential : Vec dim → ℝ
  load : Vec dim → ℝ
  principalSmooth : ContDiff ℝ ∞ principal
  potentialSmooth : ContDiff ℝ ∞ potential
  loadSmooth : ContDiff ℝ ∞ load

structure Control {dim : ℕ} (domain : Set (Vec dim)) (lower bound : ℝ)
    (data : SmoothData dim) : Prop where
  symmetric : ∀ point ∈ domain, ∀ first second,
    inner ℝ (data.principal point first) second = inner ℝ first (data.principal point second)
  elliptic : ∀ point ∈ domain, ∀ direction,
    lower * ‖direction‖ ^ 2 ≤ inner ℝ (data.principal point direction) direction
  principal : EllipticRegularity.HolderJetBound domain 1 (1 / 8) bound data.principal
  potential : EllipticRegularity.HolderJetBound domain 0 (1 / 8) bound data.potential
  load : EllipticRegularity.HolderJetBound domain 0 (1 / 8) bound data.load

structure ApproximationOn {dim : ℕ} (domain : Set (Vec dim))
    (coeff : PhysicalHessianEnergyCore.BallCoefficients dim) (load : Vec dim → ℝ)
    (lower bound : ℝ) (data : ℕ → SmoothData dim) : Prop where
  control : ∀ index, Control domain lower bound (data index)
  principalLimit : TendstoUniformlyOn (fun index => (data index).principal) coeff.principal
    Filter.atTop domain
  potentialLimit : TendstoUniformlyOn (fun index => (data index).potential) coeff.potential
    Filter.atTop domain
  loadLimit : TendstoUniformlyOn (fun index => (data index).load) load Filter.atTop domain

structure WeakSolutionOn {dim : ℕ} (domain : Set (Vec dim)) (data : SmoothData dim)
    (value : Vec dim → ℝ) (derivative : Vec dim → Vec dim) : Prop where
  valueMemLp : MemLp value 2 (volume.restrict domain)
  derivativeMemLp : MemLp derivative 2 (volume.restrict domain)
  weakGradient : DeGiorgi.HasWeakGrad derivative value domain
  equation : ∀ probe : Vec dim → ℝ, ContDiff ℝ ∞ probe → HasCompactSupport probe →
    tsupport probe ⊆ domain →
    (∫ point in domain, inner ℝ (data.principal point (derivative point)) (gradient probe point) +
      data.potential point * value point * probe point) = ∫ point in domain, data.load point * probe point

structure ClassicalOn {dim : ℕ} (domain : Set (Vec dim)) (data : SmoothData dim)
    (field : Vec dim → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ field domain
  equation : ∀ point ∈ domain,
    -EllipticRegularity.fieldDivergence (fun other => data.principal other (gradient field other)) point +
      data.potential point * field point = data.load point

def RepresentsOn {dim : ℕ} (domain : Set (Vec dim)) (value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) (field : Vec dim → ℝ) : Prop :=
  (value =ᵐ[volume.restrict domain] field) ∧ (derivative =ᵐ[volume.restrict domain] gradient field)

structure PairLimit {dim : ℕ} (domain : Set (Vec dim)) (values : ℕ → Vec dim → ℝ)
    (derivatives : ℕ → Vec dim → Vec dim) (value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) : Prop where
  valuesMemLp : ∀ index, MemLp (values index) 2 (volume.restrict domain)
  derivativesMemLp : ∀ index, MemLp (derivatives index) 2 (volume.restrict domain)
  valueMemLp : MemLp value 2 (volume.restrict domain)
  derivativeMemLp : MemLp derivative 2 (volume.restrict domain)
  valueLimit : Filter.Tendsto (fun index => eLpNorm (values index - value) 2 (volume.restrict domain))
    Filter.atTop (nhds 0)
  derivativeLimit : Filter.Tendsto
    (fun index => eLpNorm (derivatives index - derivative) 2 (volume.restrict domain)) Filter.atTop (nhds 0)

theorem PairLimit.of_representatives {dim : ℕ} {domain : Set (Vec dim)}
    {values fields : ℕ → Vec dim → ℝ} {derivatives : ℕ → Vec dim → Vec dim}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (limit : PairLimit domain values derivatives value derivative)
    (represents : ∀ index, RepresentsOn domain (values index) (derivatives index) (fields index)) :
    PairLimit domain fields (fun index => gradient (fields index)) value derivative := by
  refine ⟨?_, ?_, limit.valueMemLp, limit.derivativeMemLp, ?_, ?_⟩
  · exact fun index => (memLp_congr_ae (represents index).1).mp (limit.valuesMemLp index)
  · exact fun index => (memLp_congr_ae (represents index).2).mp (limit.derivativesMemLp index)
  · exact limit.valueLimit.congr' (Filter.Eventually.of_forall fun index =>
      eLpNorm_congr_ae ((represents index).1.sub Filter.EventuallyEq.rfl))
  · exact limit.derivativeLimit.congr' (Filter.Eventually.of_forall fun index =>
      eLpNorm_congr_ae ((represents index).2.sub Filter.EventuallyEq.rfl))

end Cartan.WeakTraceBallApproximation
