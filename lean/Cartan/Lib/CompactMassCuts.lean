import Mathlib
import Cartan.Lib.CompactMassSpectrum
import Cartan.Lib.SpectralFormIndex

noncomputable section

namespace Cartan.Spectral

open Module.End
open scoped InnerProductSpace

variable {Mass : Type*} [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]
  {resolvent : Mass →L[ℝ] Mass} {shift cut value : ℝ}

theorem eigenspace_le_massModesBelow (hpos : 0 < value) (hcut : value⁻¹ - shift < cut) :
    eigenspace resolvent.toLinearMap value ≤ massModesBelow resolvent shift cut :=
  le_iSup (fun eigen : {μ : ℝ // 0 < μ ∧ μ⁻¹ - shift < cut} =>
    eigenspace resolvent.toLinearMap eigen.val) ⟨value, hpos, hcut⟩

theorem eigenspace_le_massModesBelow_orthogonal (hsym : resolvent.IsSymmetric)
    (hout : ¬ value⁻¹ - shift < cut) :
    eigenspace resolvent.toLinearMap value ≤ (massModesBelow resolvent shift cut)ᗮ := by
  intro vector hv
  apply (Submodule.mem_orthogonal' _ _).mpr
  have hle : massModesBelow resolvent shift cut ≤ (eigenspace resolvent.toLinearMap value)ᗮ := by
    apply iSup_le
    intro eigen x hx
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    have hne : value ≠ eigen.val := by
      intro heq
      apply hout
      rw [heq]
      exact eigen.property.2
    exact hsym.orthogonalFamily_eigenspaces hne ⟨y, hy⟩ ⟨x, hx⟩
  intro x hx
  exact (Submodule.mem_orthogonal _ _).mp (hle hx) vector hv

theorem massModesBelow_mono {low high : ℝ} (hle : low ≤ high) :
    massModesBelow resolvent shift low ≤ massModesBelow resolvent shift high := by
  apply iSup_le
  intro eigen
  exact eigenspace_le_massModesBelow eigen.property.1 (eigen.property.2.trans_le hle)

theorem finiteDimensional_massModesBelow [CompleteSpace Mass] (hcompact : IsCompactOperator resolvent)
    (hsym : resolvent.IsSymmetric) (shift cut : ℝ) :
    FiniteDimensional ℝ (massModesBelow resolvent shift cut) := by
  classical
  let good := {μ : ℝ | HasEigenvalue resolvent.toLinearMap μ ∧ 0 < μ ∧ μ⁻¹ - shift < cut}
  let bound := |shift| + |cut| + 1
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have hfinite : good.Finite := by
    apply (CompactMass.finite_set_hasEigenvalue_of_le_abs resolvent hcompact hsym (inv_pos.mpr hbound)).subset
    intro μ hμ
    obtain ⟨heig, hp, hc⟩ := hμ
    refine ⟨heig, ?_⟩
    rw [abs_of_pos hp]
    apply le_of_lt ((inv_lt_comm₀ hp hbound).mp ?_)
    dsimp [bound]
    linarith [le_abs_self shift, le_abs_self cut]
  have heq : massModesBelow resolvent shift cut =
      ⨆ eigen : good, eigenspace resolvent.toLinearMap eigen.val := by
    apply le_antisymm
    · apply iSup_le
      intro eigen
      by_cases he : HasEigenvalue resolvent.toLinearMap eigen.val
      · exact le_iSup (fun index : good => eigenspace resolvent.toLinearMap index.val)
          ⟨eigen.val, he, eigen.property⟩
      · have hzero : eigenspace resolvent.toLinearMap eigen.val = ⊥ := not_ne_iff.mp he
        rw [hzero]; exact bot_le
    · exact iSup_le fun eigen : good => eigenspace_le_massModesBelow eigen.property.2.1 eigen.property.2.2
  rw [heq]
  letI : Finite good := hfinite.to_subtype
  letI (eigen : good) : FiniteDimensional ℝ (eigenspace resolvent.toLinearMap eigen.val) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hcompact eigen.val eigen.property.2.1.ne'
  infer_instance

end Cartan.Spectral
