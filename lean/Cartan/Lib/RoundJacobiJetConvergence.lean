import Cartan.Lib.InteriorHolderJetCompactness
import Cartan.Proof.cartan_equator_jacobi_rotation_trace

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cartan.RoundJacobiJetConvergence

open Round InteriorHolderJetCompactness Proof.EquatorJacobiRotationTrace

variable {dim amb : ℕ} (chart : Vec dim → Vec amb) (base : Vec dim) (normal : Vec amb)

private def patchJacobi (jet : SecondJet amb) : ℝ :=
  (∑ row, ∑ col, (metric chart base)⁻¹ row col *
    (jet.2 (first chart base row) (first chart base col) + jet.1.2 (second chart base row col) -
      ∑ slot, tangentCoeffs chart base (second chart base row col) slot * jet.1.2 (first chart base slot))) +
  ((shape chart base normal * shape chart base normal).trace + dim) * jet.1.1

private theorem patchJacobi_eq {field : Vec amb → ℝ} (regular : ContDiffAt ℝ 2 field (chart base))
    (smooth : ContDiffAt ℝ ∞ chart base) : jacobi chart base normal (field ∘ chart) =
      patchJacobi chart base normal (secondJet field (chart base)) := by
  simp only [jacobi, laplace, patchJacobi, secondJet, second_comp regular smooth, first_comp regular smooth,
    Function.comp_apply]

theorem jacobi_of_jet_tendsto {fields : ℕ → Vec amb → ℝ} {field : Vec amb → ℝ}
    (smooth : ContDiffAt ℝ ∞ chart base) (regular : ∀ index, ContDiffAt ℝ 2 (fields index) (chart base))
    (limitRegular : ContDiffAt ℝ 2 field (chart base))
    (converges : Tendsto (fun index => secondJet (fields index) (chart base)) atTop
      (𝓝 (secondJet field (chart base)))) :
    Tendsto (fun index => jacobi chart base normal (fields index ∘ chart)) atTop
      (𝓝 (jacobi chart base normal (field ∘ chart))) := by
  have continuous : Continuous (patchJacobi chart base normal) := by
    have value : Continuous (fun jet : SecondJet amb => jet.1.1) := continuous_fst.comp continuous_fst
    have slope (direction : Vec amb) : Continuous (fun jet : SecondJet amb => jet.1.2 direction) :=
      (continuous_snd.comp continuous_fst).clm_apply continuous_const
    have hessian (left right : Vec amb) : Continuous (fun jet : SecondJet amb => jet.2 left right) :=
      (continuous_snd.clm_apply continuous_const).clm_apply continuous_const
    unfold patchJacobi
    apply Continuous.add
    · apply continuous_finsetSum
      intro row _
      apply continuous_finsetSum
      intro col _
      apply continuous_const.mul
      apply Continuous.sub
      · exact (hessian _ _).add (slope _)
      · exact continuous_finsetSum _ fun slot _ => continuous_const.mul (slope _)
    · exact continuous_const.mul value
  simp_rw [fun index => patchJacobi_eq chart base normal (regular index) smooth,
    patchJacobi_eq chart base normal limitRegular smooth]
  exact (continuous.tendsto _).comp converges

end Cartan.RoundJacobiJetConvergence
