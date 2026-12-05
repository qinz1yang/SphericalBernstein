import Cartan.Lib.RoundJacobiChartDivergence
import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff Matrix

namespace Cartan.RoundSignedJacobiFiniteJetFlux

open Round GaussianSection RoundJacobiChartDivergence

variable {dim : ℕ} (chart : Vec dim → Vec (dim + 2)) (field : Vec dim → ℝ)

def components (base : Vec dim) := (metric chart base)⁻¹.mulVec (first field base)

def tangentGradient (base : Vec dim) : Vec (dim + 2) :=
  ∑ index, components chart field base index • first chart base index

theorem principal_apply (base vector : Vec dim) (index : Fin dim) :
    principal chart base vector index = gaussDensity chart base * (metric chart base)⁻¹.mulVec vector index := by
  rfl

theorem principal_gradient (base : Vec dim) (index : Fin dim) :
    principal chart base (gradient field base) index = gaussDensity chart base * components chart field base index := by
  rw [principal_apply]
  congr 1
  exact congrArg (fun values => (metric chart base)⁻¹.mulVec values index)
    (funext (DivergenceJets.gradient_coordinate field base))

theorem inner_first_gradient {base : Vec dim} (positive : 0 < (metric chart base).det) (index : Fin dim) :
    ⟪first chart base index, tangentGradient chart field base⟫_ℝ = first field base index := by
  have cancel := congrFun (Matrix.mulVec_mulVec (first field base) (metric chart base) (metric chart base)⁻¹) index
  simp only [Matrix.mul_nonsing_inv _ positive.ne'.isUnit, Matrix.one_mulVec] at cancel
  simpa only [tangentGradient, inner_sum, real_inner_smul_right, components, mul_comm,
    Matrix.mulVec, dotProduct, metric] using cancel

theorem inner_gradient_vector (base : Vec dim) (vector : Vec (dim + 2)) :
    ⟪vector, tangentGradient chart field base⟫_ℝ =
      ∑ index, tangentCoeffs chart base vector index * first field base index := by
  simp only [tangentGradient, inner_sum, real_inner_smul_right, components, tangentCoeffs,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [NormalTube.metric_inv_symm chart base col row, real_inner_comm vector]
  ring

theorem coeff_gradient {base : Vec dim} (positive : 0 < (metric chart base).det) :
    tangentCoeffs chart base (tangentGradient chart field base) = components chart field base := by
  simp only [tangentCoeffs, inner_first_gradient chart field positive, components]

theorem divergence_eq_density_mul_laplace {base : Vec dim}
    (chartRegular : ContDiffAt ℝ 2 chart base) (fieldRegular : ContDiffAt ℝ 2 field base)
    (detNear : ∀ᶠ site in 𝓝 base, 0 < (metric chart site).det)
    (perp : ∀ index, ⟪chart base, first chart base index⟫_ℝ = 0) :
    EllipticRegularity.fieldDivergence (fun site => principal chart site (gradient field site)) base =
      gaussDensity chart base * laplace chart base field := by
  have positive := detNear.self_of_nhds
  have firstChart (index : Fin dim) := contDiffAt_first (m := 1) (chartRegular.of_le (by norm_num)) index
  have firstField (index : Fin dim) := contDiffAt_first (m := 1) (fieldRegular.of_le (by norm_num)) index
  have gradReg : ContDiffAt ℝ 1 (tangentGradient chart field) base := by
    apply ContDiffAt.sum
    intro index _
    have regular : ContDiffAt ℝ 1 (fun site => components chart field site index) base := by
      simp only [components, Matrix.mulVec, dotProduct]
      apply ContDiffAt.sum
      intro other _
      exact (contDiffAt_metric_inv_entry (m := 1) (chartRegular.of_le (by norm_num)) positive index other).mul
        (firstField other)
    exact regular.smul (firstChart index)
  have innerFirst (row col : Fin dim) :
      ⟪first chart base row, first (tangentGradient chart field) base col⟫_ℝ =
        second field base row col - ∑ index, tangentCoeffs chart base (second chart base row col) index *
          first field base index := by
    have germ : (fun site => ⟪first chart site row, tangentGradient chart field site⟫_ℝ) =ᶠ[𝓝 base]
        fun site => first field site row := detNear.mono fun _ good => inner_first_gradient chart field good row
    have deriv := ((firstChart row).differentiableAt one_ne_zero).hasFDerivAt.inner ℝ
      (gradReg.differentiableAt one_ne_zero).hasFDerivAt
    have equal := DFunLike.congr_fun (deriv.fderiv.symm.trans germ.fderiv_eq) (axis col)
    change ⟪first chart base row, first (tangentGradient chart field) base col⟫_ℝ +
      ⟪second chart base col row, tangentGradient chart field base⟫_ℝ = second field base col row at equal
    rw [NormalTube.second_symm chartRegular col row, NormalTube.second_symm fieldRegular col row,
      inner_gradient_vector] at equal
    linarith
  have normalZero : normalPart chart base (tangentGradient chart field base) = 0 := by
    unfold normalPart tangentPart
    rw [coeff_gradient chart field positive]
    exact sub_self _
  have radial : ⟪chart base, tangentGradient chart field base⟫_ℝ = 0 := by
    simp [tangentGradient, inner_sum, real_inner_smul_right, perp]
  have identity := divergence_identity chartRegular detNear gradReg
  rw [radial, sub_zero, normalZero, mean_eq_sum] at identity
  simp only [inner_zero_right, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at identity
  simp_rw [innerFirst] at identity
  refine Eq.trans ?_ identity.symm
  apply Finset.sum_congr rfl
  intro index _
  apply DFunLike.congr_fun _ (axis index)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [detNear] with site good
  rw [principal_gradient, coeff_gradient chart field good]

end Cartan.RoundSignedJacobiFiniteJetFlux
