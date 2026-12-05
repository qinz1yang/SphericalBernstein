import Cartan.Lib.AngularProductCylinder

noncomputable section

namespace Cartan.AngularCylinder

variable {size dim : ℕ}

theorem orthonormalCons {vectors : Fin dim → Vector size} {first : Vector size}
    (hv : Orthonormal ℝ vectors) (hh : inner ℝ first first = 1)
    (ho : ∀ i, inner ℝ (vectors i) first = 0) : Orthonormal ℝ (Fin.cons first vectors) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa using hh
  · simpa [Ne.symm (Fin.succ_ne_zero j), real_inner_comm (vectors _) first] using ho _
  · simpa using ho _
  · simpa using hv _ _

theorem frameBasisOrthonormal {radial normal : Vector (dim + 2)} {axes : Fin dim → Vector (dim + 2)}
    (haxes : Orthonormal ℝ axes) (hrr : inner ℝ radial radial = 1)
    (hnn : inner ℝ normal normal = 1) (hrn : inner ℝ radial normal = 0)
    (her : ∀ i, inner ℝ (axes i) radial = 0) (hen : ∀ i, inner ℝ (axes i) normal = 0) :
    Orthonormal ℝ (Fin.cons radial (Fin.cons normal axes)) := by
  apply orthonormalCons (orthonormalCons haxes hnn hen) hrr
  exact Fin.cases (by simpa [real_inner_comm radial normal] using hrn) (fun i => by simpa using her i)

def fullFrameBasis {vectors : Fin size → Vector size} (hf : Orthonormal ℝ vectors) :=
  OrthonormalBasis.mk hf (hf.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp)).ge

theorem sum_frame_diag {leftIndex rightIndex : Type*} [Fintype leftIndex] [Fintype rightIndex]
    (left : OrthonormalBasis leftIndex ℝ (Vector size)) (right : OrthonormalBasis rightIndex ℝ (Vector size))
    (form : Vector size →ₗ[ℝ] Vector size →ₗ[ℝ] ℝ) :
    ∑ i, form (left i) (left i) = ∑ j, form (right j) (right j) := by
  calc
    _ = ∑ i, ∑ j, inner ℝ (right j) (left i) * form (right j) (left i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => arg 1; arg 2; rw [← right.sum_repr' (left i)]
      simp [LinearMap.sum_apply]
    _ = ∑ j, ∑ i, inner ℝ (right j) (left i) * form (right j) (left i) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => arg 2; rw [← left.sum_repr' (right j)]
      simp [real_inner_comm (right j)]

end Cartan.AngularCylinder
