import Cartan.Lib.PhysicalEulerChartSampling
import Cartan.Lib.NormalGraphJacobi
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.RoundMeanOrthonormalTrace

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3000000

namespace Cartan.NormalGraphHolderTraceKernel

open NormalTube Round PhysicalEulerFiberFormula

variable {dim amb : ℕ}

def unpack (data : Data dim amb) : JetData (Vec amb) dim :=
  ⟨data.1.2.1.1.1, data.1.2.1.1.2,
    fun index => data.1.2.1.2.1 (axis index), fun index => data.1.2.1.2.2 (axis index),
    fun row col => (data.2 (axis row)).2.1.2.1 (axis col), fun row col => (data.2 (axis row)).2.1.2.2 (axis col),
    data.1.2.2.1, fun index => (data.2 (axis index)).2.2.1,
    fun row col => ⟪(data.2 (axis row)).2.2.2, axis col⟫_ℝ⟩

def sampled (chart normals : Vec dim → Vec amb) (clock : ℝ) (height : Vec dim → ℝ) (base : Vec dim) : Data dim amb :=
  let args := arguments chart normals clock height
  (args base, fderiv ℝ args base)

theorem unpack_sampled {chart normals : Vec dim → Vec (dim+2)} {height : Vec dim → ℝ} {base : Vec dim}
    (chartReg : ContDiffAt ℝ 2 chart base) (normalReg : ContDiffAt ℝ 2 normals base)
    (heightReg : ContDiffAt ℝ 2 height base) (clock : ℝ) :
    unpack (sampled chart normals clock height base) = jetsAt chart normals height base := by
  have chartDiff := chartReg.differentiableAt (by decide)
  have normalDiff := normalReg.differentiableAt (by decide)
  have heightDiff := heightReg.differentiableAt (by decide)
  have chartSecond := (chartReg.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have normalSecond := (normalReg.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have heightSecond := (heightReg.fderiv_right (m := 1) (by decide)).differentiableAt_one
  let dual := (InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have grad := dual.hasFDerivAt.comp base heightSecond.hasFDerivAt
  have geo := (chartDiff.hasFDerivAt.prodMk normalDiff.hasFDerivAt).prodMk
    (chartSecond.hasFDerivAt.prodMk normalSecond.hasFDerivAt)
  have full := (hasFDerivAt_const clock base).prodMk (geo.prodMk (heightDiff.hasFDerivAt.prodMk grad))
  dsimp only [unpack, sampled, jetsAt]
  rw [show fderiv ℝ (arguments chart normals clock height) base = _ from full.fderiv]
  congr 1
  · funext row col
    exact (second_eq_fderiv2 chartReg row col).symm
  · funext row col
    exact (second_eq_fderiv2 normalReg row col).symm
  · funext row col
    exact InnerProductSpace.toDual_symm_apply.trans (second_eq_fderiv2 heightReg row col).symm

def safe (dim amb : ℕ) : Set (Data dim amb) := {data | ((unpack data).gm 1).det ≠ 0 ∧ (unpack data).Pr 1 ≠ 0}

def value (force : Vec amb → ℝ) (data : Data dim amb) : ℝ :=
  (unpack data).H 1 - (1 - data.1.1) * force (normalPoint (unpack data).x (unpack data).ν (unpack data).u0)

private theorem dir_smooth : ContDiff ℝ ∞ (fun data : Data dim amb => (unpack data).D 1) := by
  dsimp [unpack, JetData.D]; fun_prop

private theorem first_smooth (idx : Fin dim) : ContDiff ℝ ∞ (fun data : Data dim amb => (unpack data).A idx 1) := by
  dsimp only [JetData.A]
  have dir := dir_smooth (dim := dim) (amb := amb)
  unfold unpack at *
  dsimp only at *
  fun_prop

private theorem second_smooth (row col : Fin dim) : ContDiff ℝ ∞ (fun data : Data dim amb => (unpack data).S row col 1) := by
  have pair : ContDiff ℝ ∞ (fun data : Data dim amb => ⟪(data.2 (axis row)).2.2.2, axis col⟫_ℝ) :=
    (show ContDiff ℝ ∞ (fun data : Data dim amb => (data.2 (axis row)).2.2.2) by fun_prop).inner ℝ contDiff_const
  dsimp [JetData.S, JetData.D, unpack]; fun_prop

private theorem gram_entries (data : Data dim amb) (row col : Fin dim) :
    ContDiffAt ℝ ∞ (fun arg : Data dim amb => (unpack arg).gm 1 row col) data :=
  (first_smooth (amb := amb) row).contDiffAt.inner ℝ (first_smooth (amb := amb) col).contDiffAt

private theorem projected_smooth (data : Data dim amb) (unit : ((unpack data).gm 1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun arg : Data dim amb => (unpack arg).Pr 1) data := by
  apply (dir_smooth (dim := dim) (amb := amb)).contDiffAt.sub
  apply ContDiffAt.sum
  intro idx _
  have coeff : ContDiffAt ℝ ∞ (fun arg : Data dim amb => (((unpack arg).gm 1)⁻¹ *ᵥ (unpack arg).wv 1) idx) data := by
    change ContDiffAt ℝ ∞ (fun arg : Data dim amb => ∑ col, ((unpack arg).gm 1)⁻¹ idx col * (unpack arg).wv 1 col) data
    apply ContDiffAt.sum
    intro col _
    exact (Angular.contDiffAt_coordinateInv (gram_entries data) unit idx col).mul
      ((first_smooth (amb := amb) col).contDiffAt.inner ℝ (dir_smooth (dim := dim) (amb := amb)).contDiffAt)
  exact coeff.smul (first_smooth (amb := amb) idx).contDiffAt

theorem safe_open : IsOpen (safe dim amb) := by
  apply isOpen_iff_mem_nhds.mpr
  intro data member
  exact ((Angular.contDiffAt_coordinateDet (gram_entries data)).continuousAt.eventually_ne member.1).and
    ((projected_smooth data member.1).continuousAt.eventually_ne member.2)

theorem value_smooth {force : Vec amb → ℝ} (smooth : ContDiff ℝ ∞ force) :
    ContDiffOn ℝ ∞ (value (dim := dim) force) (safe dim amb) := by
  intro data member
  apply ContDiffAt.contDiffWithinAt
  have proj := projected_smooth data member.1
  have normal : ContDiffAt ℝ ∞ (fun arg : Data dim amb => (unpack arg).nu 1) data :=
    ((proj.norm ℝ member.2).inv (norm_ne_zero_iff.mpr member.2)).smul proj
  apply ContDiffAt.sub
  · simp only [JetData.H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    apply ContDiffAt.sum
    intro row _
    apply ContDiffAt.sum
    intro col _
    exact (Angular.contDiffAt_coordinateInv (gram_entries data) member.1 row col).mul
      ((second_smooth (amb := amb) col row).contDiffAt.inner ℝ normal)
  · dsimp [unpack, normalPoint]
    fun_prop

theorem value_sampled {chart normals : Vec dim → Vec (dim+2)} {height : Vec dim → ℝ} {base : Vec dim}
    (chartReg : ContDiffAt ℝ 2 chart base) (normalReg : ContDiffAt ℝ 2 normals base)
    (heightReg : ContDiffAt ℝ 2 height base) (force : Vec (dim+2) → ℝ) (clock : ℝ) :
    value force (sampled chart normals clock height base) = graphTrace chart normals height base -
      (1 - clock) * force (normalPoint (chart base) (normals base) (height base)) := by
  rw [value, unpack_sampled chartReg normalReg heightReg]
  congr 1
  simpa only [one_mul] using (graphTrace_eq_H chartReg normalReg heightReg 1).symm

theorem safe_zero {chart normals : Vec dim → Vec (dim+2)} {base : Vec dim}
    (chartReg : ContDiffAt ℝ 2 chart base) (normalReg : ContDiffAt ℝ 2 normals base)
    (rank : Function.Injective (fderiv ℝ chart base)) (unit : NormalAt (⟨chart, base⟩ : Patch dim (dim+2)) (normals base))
    (clock : ℝ) : sampled chart normals clock 0 base ∈ safe dim (dim+2) := by
  change _ ≠ 0 ∧ _ ≠ 0
  rw [unpack_sampled (height := (0 : Vec dim → ℝ)) chartReg normalReg contDiffAt_const clock]
  have zero (idx : Fin dim) : first (0 : Vec dim → ℝ) base idx = 0 := by simp [first]
  have firsts (idx : Fin dim) : (jetsAt chart normals 0 base).A idx 1 = first chart base idx := by
    simp [jetsAt, JetData.A, zero]
  have dir : (jetsAt chart normals 0 base).D 1 = normals base := by simp [JetData.D, jetsAt]
  have gm : (jetsAt chart normals 0 base).gm 1 = metric chart base := by
    ext row col; simp [JetData.gm, firsts, metric]
  have weights : (jetsAt chart normals 0 base).wv 1 = 0 := funext fun idx => by
    simpa only [JetData.wv, firsts, dir, Pi.zero_apply] using unit.2.2 idx
  rw [gm]
  refine ⟨(Angular.metric_det_pos rank).ne', ?_⟩
  simpa [JetData.Pr, dir, weights] using norm_ne_zero_iff.mp (unit.1.trans_ne one_ne_zero)

theorem rank_of_safe {chart normals : Vec dim → Vec (dim+2)} {height : Vec dim → ℝ} {base : Vec dim} {clock : ℝ}
    (chartReg : ContDiffAt ℝ 2 chart base) (normalReg : ContDiffAt ℝ 2 normals base)
    (heightReg : ContDiffAt ℝ 2 height base) (member : sampled chart normals clock height base ∈ safe dim (dim+2)) :
    Function.Injective (fderiv ℝ (graphChart chart normals height) base) := by
  have neq := member.1
  rw [unpack_sampled chartReg normalReg heightReg] at neq
  have firsts (idx : Fin dim) : (jetsAt chart normals height base).A idx 1 = first (graphChart chart normals height) base idx := by
    rw [first_graphChart (chartReg.differentiableAt (by decide)) (normalReg.differentiableAt (by decide))
      (heightReg.differentiableAt (by decide))]
    simp [JetData.A, JetData.D, jetsAt, normalDirection]
  have eq : (jetsAt chart normals height base).gm 1 = Matrix.gram ℝ (first (graphChart chart normals height) base) := by
    ext row col; simp only [JetData.gm, Matrix.of_apply, Matrix.gram_apply, firsts]
  rw [eq] at neq
  have indep := Matrix.det_gram_ne_zero_iff_linearIndependent.mp neq
  apply (injective_iff_map_eq_zero _).mpr
  intro vec mapped
  have vanish := Fintype.linearIndependent_iff.mp indep (fun i => vec i)
    ((derivative_frame_expansion (fderiv ℝ (graphChart chart normals height) base) vec).trans mapped)
  ext idx
  exact vanish idx

end Cartan.NormalGraphHolderTraceKernel
