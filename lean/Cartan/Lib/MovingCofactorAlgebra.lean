import Cartan.Lib.SpatialHolomorphicJets

noncomputable section

open Set Complex
open scoped ContDiff

namespace Cartan.MovingCofactorAlgebra

open SpatialHolomorphicJets

variable {domain : Set (ℝ × ℝ)}

abbrev Input := ℂ × ℝ × ℝ

theorem const_reg (val : ℂ) : Regular domain (fun _ => val) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => differentiable_const _⟩

theorem param_reg : Regular domain (fun point => point.1) :=
  ⟨fun _ _ => contDiffAt_fst, fun _ _ => differentiable_id⟩

theorem spatial_reg {field : ℝ × ℝ → ℝ} (smooth : ∀ pos ∈ domain, ContDiffAt ℝ ∞ field pos) :
    Regular domain (fun point => (field point.2 : ℂ)) := by
  refine ⟨fun point hp => ?_, fun pos _ => differentiable_const (field pos : ℂ)⟩
  have cast : ContDiff ℝ ∞ (fun val : ℝ => (val : ℂ)) := ofRealCLM.contDiff
  simpa only [Function.comp_def] using cast.contDiffAt.comp point ((smooth _ hp).comp point contDiffAt_snd)

theorem reg_add {first second : Input → ℂ} (hf : Regular domain first) (hs : Regular domain second) :
    Regular domain (fun point => first point + second point) :=
  ⟨fun point hp => (hf.smooth point hp).add (hs.smooth point hp), fun pos hp => (hf.holomorphic pos hp).add (hs.holomorphic pos hp)⟩

theorem reg_sub {first second : Input → ℂ} (hf : Regular domain first) (hs : Regular domain second) :
    Regular domain (fun point => first point - second point) :=
  ⟨fun point hp => (hf.smooth point hp).sub (hs.smooth point hp), fun pos hp => (hf.holomorphic pos hp).sub (hs.holomorphic pos hp)⟩

theorem reg_mul {first second : Input → ℂ} (hf : Regular domain first) (hs : Regular domain second) :
    Regular domain (fun point => first point * second point) :=
  ⟨fun point hp => (hf.smooth point hp).mul (hs.smooth point hp), fun pos hp => (hf.holomorphic pos hp).mul (hs.holomorphic pos hp)⟩

theorem reg_div {first second : Input → ℂ} (hf : Regular domain first) (hs : Regular domain second)
    (ne : ∀ point, point.2 ∈ domain → second point ≠ 0) :
    Regular domain (fun point => first point / second point) :=
  ⟨fun point hp => by simpa only [div_eq_mul_inv, Pi.inv_apply] using (hf.smooth point hp).mul ((hs.smooth point hp).inv (ne point hp)),
    fun pos hp => (hf.holomorphic pos hp).div (hs.holomorphic pos hp) (fun param => ne (param,pos) hp)⟩

theorem reg_pow {field : Input → ℂ} (hf : Regular domain field) (expo : ℕ) :
    Regular domain (fun point => field point ^ expo) :=
  ⟨fun point hp => (hf.smooth point hp).pow expo, fun pos hp => (hf.holomorphic pos hp).pow expo⟩

theorem reg_sum {index : Type*} (indices : Finset index) {family : index → Input → ℂ}
    (hf : ∀ idx, Regular domain (family idx)) : Regular domain (fun point => ∑ idx ∈ indices, family idx point) := by
  constructor
  · intro point hp
    have smooth (idx : index) := (hf idx).smooth point hp
    fun_prop
  · intro pos hp
    have entire (idx : index) := (hf idx).holomorphic pos hp
    exact Differentiable.fun_sum (fun idx _ => entire idx)

theorem reg_prod {index : Type*} (indices : Finset index) {family : index → Input → ℂ}
    (hf : ∀ idx, Regular domain (family idx)) : Regular domain (fun point => ∏ idx ∈ indices, family idx point) := by
  constructor
  · intro point hp
    have smooth (idx : index) := (hf idx).smooth point hp
    fun_prop
  · intro pos hp
    have entire (idx : index) := (hf idx).holomorphic pos hp
    exact Differentiable.fun_finsetProd (fun idx _ => entire idx)

theorem reg_gap {field : Input → Fin 4 → ℂ} (hf : ∀ slot, Regular domain (fun point => field point slot))
    (index : Fin 3) : Regular domain (fun point => gap (field point) index) := by
  fin_cases index
  · exact hf 0
  · exact reg_add (hf 0) (reg_mul (const_reg _) (hf 1))
  · exact reg_sub (hf 0) (reg_mul (const_reg _) (hf 1))

theorem reg_normal {columns : Input → Fin 3 → Fin 4 → ℂ}
    (hc : ∀ row slot, Regular domain (fun point => columns point row slot)) (idx : Fin 4) :
    Regular domain (fun point => exteriorNormal (columns point) idx) := by
  simp only [exteriorNormal, Matrix.det_fin_three, Matrix.of_apply]
  repeat first | exact hc _ _ | exact const_reg _ | apply reg_mul | apply reg_sub | apply reg_add

theorem reg_weighted_minor {columns : Input → Fin 3 → Fin 4 → ℂ}
    (hc : ∀ row slot, Regular domain (fun point => columns point row slot)) (first second : Fin 2) :
    Regular domain (fun point => weightedCofactor (columns point) point.1 first second) := by
  unfold weightedCofactor
  dsimp only
  apply reg_mul (const_reg _)
  apply reg_sum
  intro row
  apply reg_sum
  intro col
  by_cases order : row < col
  · simp only [if_pos order]
    apply reg_mul
    · apply reg_mul
      · split
        · exact const_reg _
        · exact param_reg
      · exact reg_sub (reg_mul (hc _ _) (hc _ _)) (reg_mul (hc _ _) (hc _ _))
    · exact reg_sub (reg_mul (hc _ _) (hc _ _)) (reg_mul (hc _ _) (hc _ _))
  · simp only [if_neg order]
    exact const_reg 0

theorem re_slice_cont {field : Input → ℂ} (regular : Regular domain field) (sample : ℝ) :
    ContinuousOn (fun pos => (field ((sample : ℂ), pos)).re) domain := by
  intro pos hp
  apply continuous_re.continuousAt.comp_continuousWithinAt
  exact ((regular.smooth ((sample : ℂ),pos) hp).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

end Cartan.MovingCofactorAlgebra
