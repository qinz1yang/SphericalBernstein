import Cartan.Lib.HessianGradientSystem
import Cartan.Lib.PhysicalJetSmoothness

noncomputable section

open Set Filter Topology InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.QuasilinearHessianRegularity

open Round HessianGradientForms DifferentialGeometry.Analysis.Schauder
open DivergenceJets (Jet firstJet LocalHolder localHolder_smooth_comp)

variable {dim : ℕ}

theorem gradient_entry {height : Space dim → ℝ} {point : Space dim} (regular : ContDiffAt ℝ 2 height point)
    (row col : Fin dim) : entry row col (fderiv ℝ (gradient height) point) = second height point row col := by
  change (fderiv ℝ (gradient height) point (axis col)) row = _
  rw [DivergenceJets.fderiv_gradient_apply regular]
  have coordinate (vector : Space dim) : ⟪vector, axis row⟫_ℝ = vector row := by
    simp [axis, EuclideanSpace.inner_single_right]
  rw [← coordinate, inner_gradient_left]
  rfl

theorem smooth_of_jet_equation {domain : Set (Space dim)} {jetDomain : Set (Jet dim)}
    (dimension : 1 ≤ dim) (opened : IsOpen domain) (jetOpen : IsOpen jetDomain)
    {height : Space dim → ℝ} {exponent : ℝ} (expPos : 0 < exponent) (expLt : exponent < 1)
    (initial : LocalHolder 2 exponent height domain) (maps : MapsTo (firstJet height) domain jetDomain)
    {matrix : Jet dim → Square dim} {source : Jet dim → ℝ}
    (matrixReg : ∀ row col, ContDiffOn ℝ ∞ (fun jet => matrix jet row col) jetDomain)
    (sourceReg : ContDiffOn ℝ ∞ source jetDomain)
    (elliptic : ∀ point ∈ domain, (matrix (firstJet height point)).PosDef)
    (equation : ∀ point ∈ domain, (∑ row, ∑ col, matrix (firstJet height point) row col *
      second height point row col) = source (firstJet height point)) : ContDiffOn ℝ ∞ height domain := by
  let jets := firstJet height
  have jetReg (point) (member : point ∈ domain) : ContDiffAt ℝ 1 jets point :=
    DivergenceJets.contDiffAt_firstJet (initial.1.contDiffAt (opened.mem_nhds member))
  intro point member
  let base := matrix (jets point)
  obtain ⟨lower, lowerPos, near⟩ := coercive_near (matrix := matrix ∘ jets) (point := point)
    (fun row col => ((matrixReg row col).contDiffAt (jetOpen.mem_nhds (maps member))).continuousAt.comp
      (jetReg point member).continuousAt) (elliptic point member)
  obtain ⟨patch, fits, patchOpen, here⟩ := mem_nhds_iff.mp ((opened.eventually_mem member).and near)
  have sub : patch ⊆ domain := fun loc h => (fits h).1
  have mapsPatch := maps.mono_left sub
  have regTwo := initial.1.mono sub
  have full (loc) (h : loc ∈ patch) : ContDiffAt ℝ 2 height loc := regTwo.contDiffAt (patchOpen.mem_nhds h)
  have gradReg : ContDiffOn ℝ 1 (gradient height) patch := fun loc h =>
    (jetReg loc (sub h)).snd.snd.contDiffWithinAt
  have symmetric (loc) (h : loc ∈ patch) (row col : Fin dim) :
      (fderiv ℝ (gradient height) loc (axis row)) col = (fderiv ℝ (gradient height) loc (axis col)) row := by
    change entry col row _ = entry row col _
    rw [gradient_entry (full loc h), gradient_entry (full loc h), NormalTube.second_symm (full loc h) col row]
  have contractionEq (loc) (h : loc ∈ patch) : contraction (matrix (jets loc)) (fderiv ℝ (gradient height) loc) =
      source (jets loc) := by simpa only [contraction_apply, gradient_entry (full loc h)] using equation loc (sub h)
  have weak := HessianGradientSystem.weak_system base patchOpen gradReg symmetric
    (sourceReg.continuousOn.comp (fun loc h => (jetReg loc (sub h)).continuousAt.continuousWithinAt) mapsPatch) contractionEq
  have all (count : ℕ) : LocalHolder (count + 2) exponent height patch := by
    induction count with
    | zero => exact ⟨regTwo, fun compactSet compact inside => initial.2 compactSet compact (inside.trans sub)⟩
    | succ count previous =>
      let order := count + 1
      have jetHolder : LocalHolder order exponent jets patch :=
        DivergenceJets.localHolder_firstJet patchOpen expPos expLt.le previous
      let form := fun loc => systemForm base (matrix (jets loc))
      let load := fun loc => source (jets loc) • (diagonal (dim := dim))
      have formReg (left right : Tensor dim) : LocalHolder order exponent (fun loc => form loc left right) patch := by
        apply localHolder_smooth_comp (transform := fun jet => systemForm base (matrix jet) left right)
          patchOpen jetOpen mapsPatch expPos expLt.le jetHolder
        intro jet mem
        simp only [systemForm_apply, contraction_apply]
        apply ContDiffWithinAt.add contDiffWithinAt_const
        apply ContDiffWithinAt.mul _ contDiffWithinAt_const
        apply ContDiffWithinAt.sub _ contDiffWithinAt_const
        apply ContDiffWithinAt.sum; intro row _; apply ContDiffWithinAt.sum; intro col _
        exact (matrixReg row col jet mem).mul contDiffWithinAt_const
      have loadReg (test : Tensor dim) : LocalHolder order exponent (fun loc => load loc test) patch :=
        localHolder_smooth_comp (transform := fun jet => source jet * diagonal test) patchOpen jetOpen mapsPatch
          expPos expLt.le jetHolder (sourceReg.mul contDiffOn_const)
      have gradHolder : LocalHolder order exponent (gradient height) patch :=
        localHolder_smooth_comp (transform := fun jet : Jet dim => jet.2.2) patchOpen jetOpen mapsPatch expPos expLt.le
          jetHolder ((contDiff_snd.comp contDiff_snd).contDiffOn)
      have gain := legendre_system_higher_regularity dim dim dimension exponent expPos expLt order (by simp [order]) patch
        lower form load (gradient height) patchOpen lowerPos (fun loc h => (fits h).2) formReg loadReg gradHolder weak
      apply (isLocallyHolderCk_succ_iff_fderiv dim ℝ (order + 1) exponent height patch patchOpen).1.2
      refine ⟨regTwo.of_le (by decide : (1 : ℕ∞ω) ≤ 2), ?_⟩
      apply DivergenceJets.localHolder_congr (right := (toDual ℝ (Space dim)) ∘ gradient height) patchOpen
      · intro loc _
        exact ((toDual ℝ (Space dim)).apply_symm_apply _).symm
      · exact localHolder_smooth_comp patchOpen isOpen_univ (mapsTo_univ ..) expPos expLt.le gain
          (toDual ℝ (Space dim)).toContinuousLinearEquiv.contDiff.contDiffOn
  have smooth : ContDiffOn ℝ ∞ height patch := contDiffOn_infty.mpr fun count =>
    (all count).1.of_le (by exact_mod_cast Nat.le_add_right count 2)
  exact (smooth.contDiffAt (patchOpen.mem_nhds here)).contDiffWithinAt

end Cartan.QuasilinearHessianRegularity
