import Cartan.Lib.FoldedSpliceChamberFibres
import Cartan.Lib.FoldedSpliceSmoothNeighborhood

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.FoldedSpliceSheetRecovery

open Folded FoldedCenterPreparation FoldedTraceMotion FoldedAngularReflectionLaw FoldedSpliceSpectralActions
open FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedClosedAngularGaps FoldedSpliceChamberFibres
open FoldedPhysicalParallelCoordinates FoldedClosedPhysicalTrace FoldedSignedTraceQuotient FoldedLocalTraceSplice
open FoldedCompactChartRecovery FoldedPhysicalCenterFrame FoldedSpliceSmoothNeighborhood

def optional (flag : Bool) (motion : Mirror) (p : Parameter) := if flag then action motion p else p
def optionalVec (flag : Bool) (motion : Mirror) (v : Vec 4) := if flag then motion.linear v else v
def optionalSign (flag : Bool) (motion : Mirror) := if flag then motion.sign else 1

theorem optional_sq (flag : Bool) (motion : Mirror) (p : Parameter) : (optional flag motion p).1 ^ 2 = p.1 ^ 2 := by
  cases flag
  · rfl
  · exact axisImage_sq motion _

theorem optional_continuous (flag : Bool) (motion : Mirror) : Continuous (optional flag motion) := by
  cases flag
  · exact continuous_id
  · change Continuous (fun p : Parameter => (axisImage motion p.1,motion.label p.2.1,motion.sign * p.2.2))
    cases motion <;> simp only [axisImage, Mirror.label, Mirror.swapAxis, Mirror.sign, Mirror.labelOrigin, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

section Frame

variable {data : MovingData} {rows : BandRows} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
  (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))

include hp tube cap buffer in
theorem optional_chart (flag : Bool) (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    packedChart data rows param (optional flag motion p) = optionalVec flag motion (packedChart data rows param p) := by
  cases flag
  · simp only [optional, optionalVec, Bool.false_eq_true, ↓reduceIte]
  · exact chart_image hp tube rows cap buffer motion bound

include hp tube cap buffer in
theorem optional_value (dim : ℕ) (flag : Bool) (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    regularValue data rows param dim (optional flag motion p) = optionalSign flag motion * regularValue data rows param dim p := by
  cases flag
  · exact (one_mul _).symm
  · exact value_image hp tube rows cap buffer dim motion bound

def word (a s w : Bool) (p : Parameter) := optional w .wall (optional s .seam (optional a .axial p))

theorem word_regular {param scale : ℝ} (i : AnnulusTest param scale) (a s w : Bool) :
    let q := word a s w (testParam i)
    q.1 ^ 2 < 1 ∧ q.1 ≠ 0 ∧ q.2.1 ≠ wallLabel := by
  have h := test_bounds i
  have hz : 0 < (testParam i).2.1 := i.property.1.1
  have upper : (testParam i).2.1 < wallLabel := i.property.1.2
  have wallPositive : 0 < wallLabel := by positivity
  have axis := h.1
  have bounded := h.2.1
  unfold wallLabel at *
  cases a <;> cases s <;> cases w <;>
    simp [word, optional, action, axisImage, Mirror.swapAxis, Mirror.label, Mirror.labelOrigin, bounded, axis] <;> linarith

include hp tube cap buffer

theorem word_value (dim : ℕ) (a s w : Bool) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    regularValue data rows param dim (word a s w p) = (if s then -1 else 1) * regularValue data rows param dim p := by
  have ha := (optional_sq a .axial p).trans_lt bound
  have hs := (optional_sq s .seam _).trans_lt ha
  rw [word, optional_value hp tube cap buffer dim w .wall hs, optional_value hp tube cap buffer dim s .seam ha,
    optional_value hp tube cap buffer dim a .axial bound]
  cases a <;> cases w <;> simp [optionalSign, Mirror.sign]

theorem word_chart (a s w : Bool) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    packedChart data rows param (word a s w p) = optionalVec w .wall (optionalVec s .seam (optionalVec a .axial (packedChart data rows param p))) := by
  have ha := (optional_sq a .axial p).trans_lt bound
  have hs := (optional_sq s .seam _).trans_lt ha
  rw [word, optional_chart hp tube cap buffer w .wall hs, optional_chart hp tube cap buffer s .seam ha,
    optional_chart hp tube cap buffer a .axial bound]

theorem incident_word (g : FoldedSpliceSpectralActions.Group) {base other : Parameter} (valid : Valid base) (otherValid : Valid other)
    (label : base.2.1 ∈ Icc (0 : ℝ) wallLabel) (collision : shift g (packedChart data rows param other) = packedChart data rows param base) :
    ∃ a s w : Bool, word a s w other = base ∧ (if s then (-1 : ℝ) else 1) = unitSign g.2 ∧
      ∀ p : Parameter, p.1 ^ 2 < 1 → packedChart data rows param (word a s w p) = shift g (packedChart data rows param p) := by
  obtain ⟨a,s,perm,how,sign⟩ := decompose g
  let middle := fun p => optional s .seam (optional a .axial p)
  have midValid : Valid (middle other) := by
    cases a <;> cases s <;> first | exact otherValid | exact axis_valid otherValid | exact seam_valid otherValid | exact seam_valid (axis_valid otherValid)
  have moved (p : Parameter) (bound : p.1 ^ 2 < 1) : shift g (packedChart data rows param p) =
      shift (FoldedSpliceSpectralActions.pure perm) (packedChart data rows param (middle p)) := by
    rw [how]
    apply congrArg (shift (FoldedSpliceSpectralActions.pure perm))
    change _ = packedChart data rows param (word a s false p)
    exact (word_chart hp tube cap buffer a s false bound).symm
  have same := (moved other otherValid.bounded).symm.trans collision
  obtain ⟨samePoint,stabilizer⟩ := classify hp tube cap buffer valid midValid label perm same
  rcases stabilizer with iden | ⟨wall,atWall⟩
  · subst perm
    refine ⟨a,s,false,samePoint,sign.symm,fun p bound => ?_⟩
    exact ((shift_one _).symm.trans (moved p bound).symm)
  · subst perm
    have fixed : action .wall base = base := by
      rcases base with ⟨v,z,h⟩
      change z = wallLabel at atWall
      subst z
      simp [action, axisImage, Mirror.swapAxis, Mirror.label, Mirror.labelOrigin, Mirror.sign, wallLabel]; ring
    refine ⟨a,s,true, (congrArg (action .wall) samePoint).trans fixed,sign.symm,fun p bound => ?_⟩
    have mb := (optional_sq s .seam (optional a .axial p)).trans_lt ((optional_sq a .axial p).trans_lt bound)
    exact (chart_image hp tube rows cap buffer .wall mb).trans ((mirror_group .wall _).symm.trans (moved p bound).symm)

theorem smooth_recovery {base : Parameter} (valid : Valid base) :
    let target := packedChart data rows param
    ∃ inverse : Vec 4 → Parameter, inverse (target base) = base ∧ SmoothNear inverse (target base) ∧
      ∀ᶠ p in 𝓝 base, inverse (target p) = p := by
  let angular := chart (signedAngular data rows)
  have good := signed_chart_regular tube rows cap buffer base valid.bounded valid.label valid.height
  have axial : ∀ᶠ x : Parameter in 𝓝 base, x.1 ^ 2 < 1 := (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds valid.bounded
  apply local_recovery (chart := pack param ∘ angular)
  · filter_upwards [axial,good.1] with x hb hs
    exact (pack_smooth hp (p := angular x) hb).comp _ hs
  · rw [fderiv_comp base ((pack_smooth hp (p := angular base) valid.bounded).differentiableAt (by simp)) (good.1.self_of_nhds.differentiableAt (by simp))]
    exact (pack_injective_deriv hp (p := angular base) valid.bounded).comp good.2

end Frame

end Cartan.FoldedSpliceSheetRecovery
