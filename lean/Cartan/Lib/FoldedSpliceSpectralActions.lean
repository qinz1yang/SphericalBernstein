import Cartan.Lib.FoldedSignedTraceQuotient
import Cartan.Lib.FoldedChamberChordCoordinates

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.FoldedSpliceSpectralActions

open Polar Polar.TracePlane FoldedTraceMotion FoldedLocalMeridianPrescription FoldedSignedMeridianExtension

abbrev Group := Weyl × ℤˣ

def unitSign (unit : ℤˣ) := ((unit : ℤ) : ℝ)

theorem sign_mul (left right : ℤˣ) : unitSign (left * right) = unitSign left * unitSign right := by simp [unitSign]

theorem sign_cases (unit : ℤˣ) : unitSign unit = 1 ∨ unitSign unit = -1 := by
  rcases Int.isUnit_eq_one_or unit.isUnit with h | h <;> simp [unitSign, h]

def shift (g : Group) (p : Vec 4) := coordOfValues (fun i => unitSign g.2 * eigenvalues p (g.1.1 i))
  (unitSign g.1.2 * p 2) (unitSign g.2 * p 3)

theorem shift_eigen (g : Group) (p : Vec 4) (i : Fin 3) : eigenvalues (shift g p) i = unitSign g.2 * eigenvalues p (g.1.1 i) := by
  apply congrFun (eigenvalues_coordOfValues _ _ _) i
  rw [← Finset.mul_sum, Equiv.sum_comp, ← roots_project, sum_roots, mul_zero]

theorem coord_ext {left right : Vec 4} (roots : ∀ i : Fin 3, eigenvalues left i = eigenvalues right i)
    (axis : left 2 = right 2) (height : left 3 = right 3) : left = right := by
  calc
    left = coordOfValues (eigenvalues left) (left 2) (left 3) := (coordOfValues_eigenvalues left).symm
    _ = coordOfValues (eigenvalues right) (right 2) (right 3) := by rw [funext roots, axis, height]
    _ = right := coordOfValues_eigenvalues right

theorem shift_mul (left right : Group) (p : Vec 4) : shift left (shift right p) = shift (right * left) p := by
  apply coord_ext
  · intro i
    simp only [shift_eigen, Prod.snd_mul, Prod.fst_mul, sign_mul, Equiv.Perm.mul_apply]
    ring
  · change unitSign left.1.2 * (unitSign right.1.2 * p 2) = unitSign (right.1.2 * left.1.2) * p 2
    rw [sign_mul]; ring
  · change unitSign left.2 * (unitSign right.2 * p 3) = unitSign (right.2 * left.2) * p 3
    rw [sign_mul]; ring

theorem shift_one (p : Vec 4) : shift 1 p = p := by
  apply coord_ext
  · intro i; simp [shift_eigen, unitSign]
  · simp [shift, unitSign, coordOfValues]
  · simp [shift, unitSign, coordOfValues]

theorem shift_smooth (g : Group) : ContDiff ℝ ∞ (shift g) := by
  have ev (i : Fin 3) : ContDiff ℝ ∞ (fun p : Vec 4 => eigenvalues p i) := by fin_cases i <;> simp [eigenvalues] <;> fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [shift, coordOfValues] <;> fun_prop (disch := assumption)

def groupOf (flip : Bool) (weyl : Weyl) : Group := (weyl, if flip then -1 else 1)

theorem orbit_eq {Index : Type*} (sample : Index → Vec 4) (test : Index × Bool × Weyl) :
    orbitPosition sample test = shift (groupOf test.2.1 test.2.2) (sample test.1) := by
  let point := sample test.1
  let w := test.2.2
  have eq (v : Vec 4) (i : Fin 3) : eigenvalues (reflectSample v) i = -eigenvalues v i := by
    fin_cases i <;> simp [reflectSample, eigenvalues] <;> ring
  apply coord_ext
  · intro i
    rw [shift_eigen]
    change eigenvalues (fromPlane (move w (project (if test.2.1 then reflectSample point else point)))) i = _
    rw [show ∀ p : Plane, eigenvalues (fromPlane p) = roots p from fun p => eigenvalues_coordOfValues (sum_roots p) _ _, roots_move, roots_project]
    cases h : test.2.1 <;> simp [groupOf, h, unitSign, eq, point, w]
  · change unitSign w.2 * (if test.2.1 then reflectSample point else point) 2 = unitSign w.2 * point 2
    cases test.2.1 <;> rfl
  · change (if test.2.1 then reflectSample point else point) 3 = unitSign (groupOf test.2.1 w).2 * point 3
    cases test.2.1 <;> simp [groupOf, unitSign, reflectSample]

def axisGroup : Group := ((1,-1),1)
def seamGroup : Group := ((Equiv.swap 0 1,1),-1)
def wallGroup : Group := ((Equiv.swap 1 2,1),1)
def pure (perm : Equiv.Perm (Fin 3)) : Group := ((perm,1),1)

theorem mirror_group (motion : Mirror) (p : Vec 4) :
    shift (match motion with | .axial => axisGroup | .seam => seamGroup | .wall => wallGroup) p = motion.linear p := by
  have root : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  cases motion <;> apply coord_ext
  all_goals first | (intro i; rw [shift_eigen]; fin_cases i <;> simp [axisGroup, seamGroup, wallGroup, unitSign, Mirror.linear, Mirror.apply,
    FoldedLabelReflection.mirror, FoldedSignedAxialSlice.flipAxis, eigenvalues, Equiv.swap_apply_def, root] <;> field_simp <;> ring_nf <;> norm_num <;> ring)
                  | (simp [shift, axisGroup, seamGroup, wallGroup, coordOfValues, unitSign, Mirror.linear, Mirror.apply,
                    FoldedLabelReflection.mirror, FoldedSignedAxialSlice.flipAxis])

theorem decompose (g : Group) : ∃ a s : Bool, ∃ perm : Equiv.Perm (Fin 3),
    (∀ point, shift g point = shift (pure perm) (if s then Mirror.seam.linear (if a then Mirror.axial.linear point else point)
      else (if a then Mirror.axial.linear point else point))) ∧ unitSign g.2 = if s then -1 else 1 := by
  obtain ⟨⟨perm,axis⟩,sym⟩ := g
  obtain ax | ax := Int.units_eq_one_or axis <;> obtain sy | sy := Int.units_eq_one_or sym <;> subst axis <;> subst sym
  · exact ⟨false,false,perm,fun _ => rfl,by simp [unitSign]⟩
  · refine ⟨false,true,Equiv.swap 0 1 * perm,?_,by simp [unitSign]⟩
    intro p
    simp only [↓reduceIte, ← mirror_group, shift_mul]
    congr 1
    change ((perm,(1 : ℤˣ)),(-1 : ℤˣ)) = seamGroup * pure (Equiv.swap 0 1 * perm)
    simp [seamGroup, pure, ← mul_assoc]
  · refine ⟨true,false,perm,?_,by simp [unitSign]⟩
    intro p
    change shift ((perm,-1),1) p = shift (pure perm) (Mirror.axial.linear p)
    rw [← mirror_group .axial, shift_mul]
    simp [axisGroup, pure]
  · refine ⟨true,true,Equiv.swap 0 1 * perm,?_,by simp [unitSign]⟩
    intro p
    simp only [↓reduceIte, ← mirror_group, shift_mul]
    congr 1
    change ((perm,(-1 : ℤˣ)),(-1 : ℤˣ)) = (axisGroup * seamGroup) * pure (Equiv.swap 0 1 * perm)
    simp [axisGroup, seamGroup, pure, ← mul_assoc]

end Cartan.FoldedSpliceSpectralActions
