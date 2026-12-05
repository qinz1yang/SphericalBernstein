import Cartan.Lib.OffBindingGraphBoxes
import Cartan.Lib.TransverseSlopeGramHessian
import Cartan.Lib.RaySlopeGramCoordinates
import Cartan.Lib.SchauderSlopeAreaHessian
import Cartan.Lib.GaussianSectionDivergence

noncomputable section

open Set Metric Filter
open scoped InnerProductSpace ContDiff Topology

namespace Cartan.SphereBoxAreaJets

open OffBindingGraphBoxes DivergenceJets

variable {dim : ℕ}

abbrev Base (dim : ℕ) := Vec (dim + 4)
abbrev Ambient (dim : ℕ) := Vec (dim + 6)
abbrev Site (dim : ℕ) := Base dim × ℝ
abbrev BoxJet (dim : ℕ) := Jet (dim + 4)

def site (jet : BoxJet dim) : Site dim := (jet.1, jet.2.1)

def inside (pos : Site dim) : Prop := pos ∈ ball 0 4 ×ˢ Ioo (-2) 2

variable (box : SphereBox dim)

def vertical (pos : Site dim) : Ambient dim := fderiv ℝ box.place pos (0, 1)

def frame (pos : Site dim) : TransverseSlopeGramHessian.Frame (dim + 4) (dim + 6) :=
  ((fderiv ℝ box.place pos).comp (ContinuousLinearMap.inl ℝ _ _), vertical box pos)

def lift (jet : BoxJet dim) (index : Fin (dim + 4)) : Site dim := (Round.axis index, jet.2.2 index)

def tangent (jet : BoxJet dim) (index : Fin (dim + 4)) : Ambient dim :=
  fderiv ℝ box.place (site jet) (lift jet index)

def gram (jet : BoxJet dim) := Matrix.gram ℝ (tangent box jet)

def density (jet : BoxJet dim) := Real.sqrt (gram box jet).det

def flux (jet : BoxJet dim) : Base dim := gradient (fun slope => density box (jet.1, jet.2.1, slope)) jet.2.2

def along (jet : BoxJet dim) : Fin (dim + 4) → ℝ :=
  (gram box jet)⁻¹.mulVec fun index => inner ℝ (tangent box jet index) (vertical box (site jet))

def residual (jet : BoxJet dim) := vertical box (site jet) - ∑ index, along box jet index • tangent box jet index

def drift (jet : BoxJet dim) := density box jet * ∑ row, ∑ col, (gram box jet)⁻¹ row col *
  inner ℝ (tangent box jet row) (fderiv ℝ (vertical box) (site jet) (lift jet col))

def load (force : Ambient dim → ℝ) (jet : BoxJet dim) :=
  density box jet * ‖residual box jet‖ * force (box.place (site jet))

theorem place_smooth {pos : Site dim} (mem : inside pos) : ContDiffAt ℝ ∞ box.place pos :=
  box.smooth.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds mem)

theorem vertical_smooth {pos : Site dim} (mem : inside pos) : ContDiffAt ℝ ∞ (vertical box) pos :=
  ((place_smooth box mem).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem frame_apply (pos : Site dim) (vec : Base dim) (speed : ℝ) :
    (frame box pos).1 vec + speed • (frame box pos).2 = fderiv ℝ box.place pos (vec, speed) := by
  change fderiv ℝ box.place pos (vec, 0) + speed • fderiv ℝ box.place pos (0, 1) = _
  rw [← map_smul, ← map_add]
  simp

theorem density_frame (jet : BoxJet dim) :
    density box jet = TransverseSlopeGramHessian.area (frame box (site jet)) jet.2.2 := by
  unfold density gram TransverseSlopeGramHessian.area
  congr 2
  exact congrArg (Matrix.gram ℝ) (funext fun index => (frame_apply box _ _ _).symm)

theorem frame_rank {pos : Site dim} (mem : inside pos) : TransverseSlopeGramHessian.independent (frame box pos) := by
  intro left right equal
  exact box.rank pos mem (by simpa only [frame_apply, Prod.mk.eta] using equal)

theorem gram_positive {jet : BoxJet dim} (mem : inside (site jet)) : (gram box jet).PosDef := by
  have hr := TransverseSlopeGramHessian.gram_posDef (frame_rank box mem) jet.2.2.ofLp
  have equal : TransverseSlopeGramHessian.tangent (frame box (site jet)) jet.2.2.ofLp = tangent box jet :=
    funext fun index => frame_apply box _ _ _
  rwa [equal] at hr

theorem residual_ne {jet : BoxJet dim} (mem : inside (site jet)) : residual box jet ≠ 0 := by
  intro zero
  have image := sub_eq_zero.mp zero
  change fderiv ℝ box.place (site jet) (0, 1) = ∑ index, along box jet index •
    fderiv ℝ box.place (site jet) (lift jet index) at image
  simp only [← map_smul, ← map_sum] at image
  have pair := box.rank _ mem image
  have base := congrArg Prod.fst pair
  have height := congrArg Prod.snd pair
  simp only [Prod.fst_sum, Prod.snd_sum, lift] at base height
  have independent : LinearIndependent ℝ (@Round.axis (dim + 4)) := EuclideanSpace.orthonormal_single.linearIndependent
  have vanish := Fintype.linearIndependent_iff.mp independent (along box jet) base.symm
  simp [vanish] at height

theorem slope_positive {jet : BoxJet dim} (mem : inside (site jet)) :
    (∀ left right, ⟪slopeDerivative (flux box) jet left, right⟫_ℝ = ⟪left, slopeDerivative (flux box) jet right⟫_ℝ) ∧
      ∀ vec ≠ 0, 0 < ⟪slopeDerivative (flux box) jet vec, vec⟫_ℝ := by
  let horiz := (frame box (site jet)).1
  let speedVec := (frame box (site jet)).2
  obtain ⟨weight, speed, offset, matrix, weightPos, speedPos, positive, coordinates⟩ :=
    RaySlopeGramCoordinates.area_coordinates horiz speedVec (frame_rank box mem)
  have eqn : (fun slope => density box (jet.1, jet.2.1, slope)) = (fun slope : Base dim =>
      weight * Real.sqrt (1 + ⟪offset + speed • slope, Matrix.toEuclideanCLM (𝕜 := ℝ) matrix (offset + speed • slope)⟫_ℝ)) :=
    funext fun slope => (density_frame box _).trans (coordinates slope)
  simp only [slopeDerivative, flux, eqn]
  simpa only [sub_zero] using SchauderSlopeAreaHessian.positive_slope_hessian weight speed offset matrix
    weightPos speedPos positive jet.2.2 0

end Cartan.SphereBoxAreaJets
