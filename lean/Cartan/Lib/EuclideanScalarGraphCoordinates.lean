import Cartan.Lib.RoundMeanOrthonormalTrace

noncomputable section

open Set
open scoped InnerProductSpace ContDiff

namespace Cartan.EuclideanScalarGraphCoordinates

open Round

variable {dim : ℕ}

def drop (index : Fin (dim+1)) : Vec (dim+1) →L[ℝ] Vec dim := LinearMap.toContinuousLinearMap
  { toFun := fun point => WithLp.toLp 2 (fun slot => point (index.succAbove slot))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def insert (index : Fin (dim+1)) (base : Vec dim) (val : ℝ) : Vec (dim+1) := WithLp.toLp 2 (index.insertNth val base.ofLp)

@[simp] theorem insert_at (index : Fin (dim+1)) (base : Vec dim) (val : ℝ) : insert index base val index = val :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) index val base.ofLp

@[simp] theorem insert_other (index : Fin (dim+1)) (base : Vec dim) (val : ℝ) (slot : Fin dim) :
    insert index base val (index.succAbove slot) = base slot := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) index val base.ofLp slot

@[simp] theorem drop_apply (index : Fin (dim+1)) (point : Vec (dim+1)) (slot : Fin dim) :
    drop index point slot = point (index.succAbove slot) := rfl

@[simp] theorem drop_insert (index : Fin (dim+1)) (base : Vec dim) (val : ℝ) : drop index (insert index base val) = base := by ext; simp

@[simp] theorem insert_drop (index : Fin (dim+1)) (point : Vec (dim+1)) : insert index (drop index point) (point index) = point := by
  ext slot; refine Fin.succAboveCases index ?_ (fun next => ?_) slot <;> simp

theorem ext_coordinates (index : Fin (dim+1)) {left right : Vec (dim+1)} (same : drop index left = drop index right)
    (vertical : left index = right index) : left = right := by
  rw [← insert_drop index left, ← insert_drop index right, same, vertical]

@[simp] theorem drop_vertical (index : Fin (dim+1)) : drop index (axis index) = 0 := by
  ext slot; simp [axis, index.succAbove_ne slot]

@[simp] theorem drop_horizontal (index : Fin (dim+1)) (slot : Fin dim) : drop index (axis (index.succAbove slot)) = axis slot := by
  ext other; simp [axis, index.succAbove_right_injective.eq_iff]

theorem inner_drop (index : Fin (dim+1)) (left right : Vec (dim+1)) :
    inner ℝ left right = left index * right index + inner ℝ (drop index left) (drop index right) := by
  simp only [PiLp.inner_apply, Real.inner_apply]; rw [Fin.sum_univ_succAbove _ index]; simp

theorem insert_smooth (index : Fin (dim+1)) : ContDiff ℝ ∞ (fun pair : Vec dim × ℝ => insert index pair.1 pair.2) := by
  apply contDiff_euclidean.mpr; intro slot
  refine Fin.succAboveCases index ?_ (fun other => ?_) slot
  · simpa using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Vec dim × ℝ → ℝ))
  · simp only [insert_other]; fun_prop

theorem transverse_coordinate (linear : Vec dim →L[ℝ] Vec (dim+1)) (rank : Function.Injective linear) :
    ∃ index : Fin (dim+1), Function.Bijective ((drop index).comp linear) := by
  have missing : ∃ index, axis index ∉ LinearMap.range linear.toLinearMap := by
    by_contra! all
    have onto : Function.Surjective linear := by
      apply LinearMap.range_eq_top.mp; rw [eq_top_iff]; intro vec _
      rw [← sum_coord_axis vec]; exact Submodule.sum_mem _ fun slot _ => Submodule.smul_mem _ _ (all slot)
    have eqdim := (LinearEquiv.ofBijective linear.toLinearMap ⟨rank, onto⟩).finrank_eq
    simp [Vec] at eqdim
  obtain ⟨index, outside⟩ := missing
  have injective : Function.Injective ((drop index).comp linear) := by
    apply (injective_iff_map_eq_zero _).mpr; intro vec zero
    have dec : linear vec = linear vec index • axis index := by
      apply ext_coordinates index
      · rw [map_smul, drop_vertical, smul_zero]; exact zero
      · simp [axis]
    by_cases split : linear vec index = 0
    · exact rank ((dec.trans (by simp [split])).trans linear.map_zero.symm)
    · exfalso; apply outside; refine ⟨(linear vec index)⁻¹ • vec, ?_⟩
      change linear _ = _; rw [map_smul]; conv_lhs => arg 2; rw [dec]
      exact inv_smul_smul₀ split _
  exact ⟨index, injective, LinearMap.surjective_of_injective (f := ((drop index).comp linear).toLinearMap) injective⟩

end Cartan.EuclideanScalarGraphCoordinates
