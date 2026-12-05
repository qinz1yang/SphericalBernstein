-- Adapted from code by Zhengyang Zhang (Apache-2.0)
import Cartan.Lib.ScalarElliptic.Schauder.Elliptic.LegendreSystemHigherRegularity
import Cartan.Lib.PhysicalJetLinearization

noncomputable section

open DifferentialGeometry.Analysis.Schauder Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

abbrev LocalHolder {Base Target : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] := @isLocallyHolderCkAlpha Base Target _ _ _ _

section Calculus

variable {Base Middle Target : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Middle] [NormedSpace ℝ Middle] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {domain : Set Base} {image : Set Middle} {order : ℕ} {exponent : ℝ}

theorem localHolder_of_succ {value : Base → Target} (openDomain : IsOpen domain) (positive : 0 < exponent)
    (atMostOne : exponent ≤ 1) (reg : ContDiffOn ℝ (order + 1 : ℕ) value domain) :
    LocalHolder order exponent value domain :=
  ⟨reg.of_le (by exact_mod_cast Nat.le_succ order),
    isLocallyHolderCk_of_contDiffOn_succ _ _ _ _ _ _ positive atMostOne openDomain reg⟩

theorem localHolder_smooth_comp {value : Base → Middle} {transform : Middle → Target}
    (openDomain : IsOpen domain) (openImage : IsOpen image) (maps : MapsTo value domain image)
    (positive : 0 < exponent) (atMostOne : exponent ≤ 1) (holder : LocalHolder order exponent value domain)
    (reg : ContDiffOn ℝ ∞ transform image) : LocalHolder order exponent (transform ∘ value) domain :=
  isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _ positive atMostOne openDomain openImage maps
    (Or.inr (Or.inr (reg.of_le (by simp)))) holder.1 holder.2 (reg.of_le (by simp))
    (localHolder_of_succ openImage positive atMostOne (reg.of_le (by simp))).2

theorem localHolder_prod {left : Base → Middle} {right : Base → Target}
    (openDomain : IsOpen domain) (leftReg : LocalHolder order exponent left domain)
    (rightReg : LocalHolder order exponent right domain) :
    LocalHolder order exponent (fun pos => (left pos, right pos)) domain := by
  refine ⟨leftReg.1.prodMk rightReg.1, ?_⟩
  intro compactSet compact inside
  obtain ⟨leftBound, leftEst⟩ := leftReg.2 compactSet compact inside
  obtain ⟨rightBound, rightEst⟩ := rightReg.2 compactSet compact inside
  have deriv (pos) (member : pos ∈ compactSet) := iteratedFDeriv_prodMk
    (leftReg.1.contDiffAt (openDomain.mem_nhds (inside member)))
    (rightReg.1.contDiffAt (openDomain.mem_nhds (inside member))) (le_rfl (a := (order : ℕ∞ω)))
  refine ⟨max leftBound rightBound, fun pos member loc locMem => ?_⟩
  have nonneg := Real.rpow_nonneg (norm_nonneg (pos - loc)) exponent
  rw [deriv pos member, deriv loc locMem, ← ContinuousMultilinearMap.sub_prod_sub, ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((leftEst pos member loc locMem).trans (mul_le_mul_of_nonneg_right (le_max_left ..) nonneg))
    ((rightEst pos member loc locMem).trans (mul_le_mul_of_nonneg_right (le_max_right ..) nonneg))

end Calculus

theorem isOpen_jetTube {dim : ℕ} {domain : Set (Space dim)} (openDomain : IsOpen domain) (graph : Space dim → ℝ)
    (buffer : ℝ) : IsOpen (jetTube domain graph buffer) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro jet ⟨base, pos, member, near⟩
  filter_upwards [continuous_fst.continuousAt (openDomain.mem_nhds base),
    Metric.isOpen_ball.mem_nhds (show jet ∈ Metric.ball (firstJet graph pos) buffer from near)] with loc locMem locNear
  exact ⟨locMem, pos, member, locNear⟩

theorem localHolder_firstJet {dim : ℕ} {graph : Space dim → ℝ} {domain : Set (Space dim)} {order : ℕ} {exponent : ℝ}
    (openDomain : IsOpen domain) (positive : 0 < exponent) (atMostOne : exponent ≤ 1)
    (holder : LocalHolder (order + 1) exponent graph domain) : LocalHolder order exponent (firstJet graph) domain := by
  have gradDual := ((isLocallyHolderCk_succ_iff_fderiv dim ℝ order exponent graph domain openDomain).1.1 holder).2
  have grad := localHolder_smooth_comp (value := fderiv ℝ graph) openDomain isOpen_univ (mapsTo_univ ..)
    positive atMostOne gradDual (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.contDiff.contDiffOn
  exact localHolder_prod openDomain (localHolder_of_succ openDomain positive atMostOne contDiffOn_id)
    (localHolder_prod openDomain (localHolder_of_succ openDomain positive atMostOne holder.1) grad)

end Cartan.DivergenceJets
