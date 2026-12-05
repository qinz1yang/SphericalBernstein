import Cartan.Lib.FoldedPreparedContactCalculus
import Cartan.Lib.FoldedPrescribedEnergyTests

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedTraceEnergyReduction

open Folded SharpContinuation FoldedEnergyTesting FoldedPrescribedVolumePairing FoldedCenterPreparation
open FoldedContactWeakVariation FoldedGatedEnergyIntegrability FoldedPrescribedEnergyTests

def PointwiseTraceChange (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) : Prop :=
  ∀ time ∈ Icc (0 : ℝ) 1, ∀ map height, Solution dim sectionMap force time map height →
    ClosedJet (parameter dim) sectionMap height → ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ sign : ℝ, |sign| = 1 ∧
    ∀ site ∈ chamber, let points := sectionSlice sectionMap
      contactTrace points (parameter dim) height site.1 site.2 - (1 - time) * contactTrace points (parameter dim) 0 site.1 site.2 =
        sign * (1 - time) * volumeError (parameter dim) sectionMap force axis (BindingCayleyColumns.center site.1 site.2 (height site.1 site.2))

theorem weak_of_pointwise {moving : MovingData} {dim : ℕ} {rows : BandRows} {force : Vec (dim + 6) → ℝ}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (identity : PointwiseTraceChange dim (roundSection moving rows) force) : WeakTraceIdentity dim (roundSection moving rows) force := by
  intro time interval map height solution jet test
  obtain ⟨axis, unit, sign, signUnit, equation⟩ := identity time interval map height solution jet
  refine ⟨axis, unit, ?_⟩
  let sectionMap := roundSection moving rows
  let param := parameter dim
  let points := sectionSlice sectionMap
  let term := fun (field : Field ℝ) (site : ℝ × ℝ) => sliceMass param sectionMap site * contactTrace points param field site.1 site.2 * test.val site
  have gated : ∀ site ∈ chamber, |height site.1 site.2| ≤ 1 / 2 ^ 18 := fun site inside =>
    (jet.1 site.1 site.2 ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩).trans (by norm_num)
  obtain ⟨intHeight, heightVar⟩ := contactTrace_test_integral positive buffer
    (FoldedPreparedContactCalculus.prepared_regular positive tube caps buffer solution.smoothHeight gated) test
  have zeroSmooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  obtain ⟨intZero, zeroVar⟩ := contactTrace_test_integral positive buffer (height := 0)
    (FoldedPreparedContactCalculus.prepared_regular positive tube caps buffer zeroSmooth (by intros; norm_num)) test
  change Integrable (term height) stripMeasure at intHeight
  change Integrable (term 0) stripMeasure at intZero
  have equality : (fun site => term height site - (1 - time) * term 0 site) =ᵐ[stripMeasure]
      fun site => (sign * (1 - time)) * prescribedPairing sectionMap force axis height (testField test) site := by
    filter_upwards [ae_interior] with site inside
    have point := equation site ⟨mem_univ _, inside⟩
    calc
      _ = sliceMass param sectionMap site * (contactTrace points param height site.1 site.2 -
        (1 - time) * contactTrace points param 0 site.1 site.2) * test.val site := by dsimp only [term]; ring
      _ = _ := by rw [point]; dsimp only [prescribedPairing, testField]; ring
  change firstVariation param sectionMap height test = -∫ site, term height site ∂stripMeasure at heightVar
  change firstVariation param sectionMap 0 test = -∫ site, term 0 site ∂stripMeasure at zeroVar
  rw [heightVar, zeroVar]
  have integrated := integral_congr_ae equality
  rw [integral_sub intHeight (intZero.const_mul (1-time)), integral_const_mul, integral_const_mul] at integrated
  rw [show -(∫ site, term height site ∂stripMeasure) - (1-time) * -(∫ site, term 0 site ∂stripMeasure) =
    -((∫ site, term height site ∂stripMeasure) - (1-time) * (∫ site, term 0 site ∂stripMeasure)) by ring,
    abs_neg, integrated, abs_mul, abs_mul, signUnit, one_mul, abs_of_nonneg (sub_nonneg.mpr interval.2)]

theorem fine_weak_identity_of_pointwise (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim) (tube : BufferedTube moving (parameter dim))
    (geometry : FineCenters moving dim (fun rows force => PointwiseTraceChange dim (roundSection moving rows) force)) :
    FineCenters moving dim (fun rows force => WeakTraceIdentity dim (roundSection moving rows) force) := by
  obtain ⟨accuracy, positive, stable⟩ := (fine_sectionBuffer moving dim dimension tube).and geometry
  refine ⟨accuracy, positive, ?_⟩
  intro rows force ready
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have paramPos : 0 < parameter dim := div_pos (by norm_num) (by linarith)
  obtain ⟨buffer, law⟩ := stable rows force ready
  exact weak_of_pointwise paramPos tube (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) buffer law

end Cartan.FoldedTraceEnergyReduction
