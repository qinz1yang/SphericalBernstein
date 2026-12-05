import Cartan.Lib.CylinderCellPullback

noncomputable section

namespace Cartan.CylinderFluxInterpolation

open MovingWindowForms CylinderCellPullback CylinderMassTransport

def xFace (param ref upper : ℝ) (flux : Flux) (col : Fin 56) (face : Fin 257) : ℝ :=
  if face = 0 then -tailExponent upper / 4 * radialMass ref (start upper) * timeRate param (start upper) * stepZ
  else if face.val = 256 then 0 else flux.radial face col

def zFace (flux : Flux) (row : Fin 256) (face : Fin 57) : ℝ :=
  if face.val = 0 ∨ face.val = 56 then 0 else flux.angular row face

def rho (col : ℕ) (angle : ℝ) := Real.cos (3 * gridZ col angle)
def bare (ref upper : ℝ) (row : ℕ) (time : ℝ) := radialMass ref (gridX upper row time) * width upper

def zMix (col : Fin 56) (bottom top angle : ℝ) :=
  if col.val + 1 = 56 then (1 - angle) ^ 2 * bottom else bottom + angle * (top - bottom)

def zSlope (col : Fin 56) (bottom top angle : ℝ) :=
  if col.val + 1 = 56 then -2 * (1 - angle) * bottom else top - bottom

def vx (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time angle : ℝ) :=
  let face := xFace param ref upper flux cell.col
  rho cell.col angle * (face cell.row.castSucc + time * (face cell.row.succ - face cell.row.castSucc))

def vxt (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (_time angle : ℝ) :=
  let face := xFace param ref upper flux cell.col
  rho cell.col angle * (face cell.row.succ - face cell.row.castSucc)

def vz (ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time angle : ℝ) :=
  let face := zFace flux cell.row
  bare ref upper cell.row time * zMix cell.col (face cell.col.castSucc) (face cell.col.succ) angle

def vzy (ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time angle : ℝ) :=
  let face := zFace flux cell.row
  bare ref upper cell.row time * zSlope cell.col (face cell.col.castSucc) (face cell.col.succ) angle

theorem eq_adjusted_field (moving : MovingData) (param ref upper shift : ℝ) (flux : Flux)
    (cell : Cell .cylinder) (time angle : ℝ) :
    cylinderCellForm moving param ref upper shift flux true cell time angle =
      let unadj := cylinderCellForm moving param ref upper shift flux false cell time angle
      let weight := cell.weight time angle
      ⟨unadj.principal,
        unadj.linear - ![vx param ref upper flux cell time angle / weight, vz ref upper flux cell time angle / weight],
        unadj.potential + (vxt param ref upper flux cell time angle + vzy ref upper flux cell time angle) / weight⟩ := rfl

theorem vx_cont (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) :
    Continuous (Function.uncurry (vx param ref upper flux cell)) := by
  unfold Function.uncurry vx rho gridZ; fun_prop

theorem vxt_cont (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) :
    Continuous (Function.uncurry (vxt param ref upper flux cell)) := by
  unfold Function.uncurry vxt rho gridZ; fun_prop

theorem vz_cont {ref : ℝ} (hr : 0 ≤ ref) (upper : ℝ) (flux : Flux) (cell : Cell .cylinder) :
    Continuous (Function.uncurry (vz ref upper flux cell)) := by
  have hm := CylinderTailWeight.mass_continuous hr
  unfold Function.uncurry vz bare zMix gridX; split <;> fun_prop

theorem vzy_cont {ref : ℝ} (hr : 0 ≤ ref) (upper : ℝ) (flux : Flux) (cell : Cell .cylinder) :
    Continuous (Function.uncurry (vzy ref upper flux cell)) := by
  have hm := CylinderTailWeight.mass_continuous hr
  unfold Function.uncurry vzy bare zSlope gridX; split <;> fun_prop

theorem hasDerivAt_vx (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time angle : ℝ) :
    HasDerivAt (fun arg => vx param ref upper flux cell arg angle)
      (vxt param ref upper flux cell time angle) time := by
  let face := xFace param ref upper flux cell.col
  have hd := ((((hasDerivAt_id time).mul_const (face cell.row.succ - face cell.row.castSucc)).const_add
    (face cell.row.castSucc)).const_mul (rho cell.col angle))
  simpa only [vx, vxt, face, id_eq, one_mul] using hd

theorem hasDerivAt_vz (ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time angle : ℝ) :
    HasDerivAt (vz ref upper flux cell time) (vzy ref upper flux cell time angle) angle := by
  let face := zFace flux cell.row
  let bot := face cell.col.castSucc
  let top := face cell.col.succ
  unfold vz vzy zMix zSlope
  by_cases focal : cell.col.val + 1 = 56
  · simp only [if_pos focal]
    have hd := (((((hasDerivAt_const angle (1:ℝ)).sub (hasDerivAt_id angle)).pow 2).mul_const bot).const_mul
      (bare ref upper cell.row time))
    convert hd using 1 <;> simp [bot, face, id_eq, Pi.sub_apply] <;> ring
  · simp only [if_neg focal]
    have hd := ((((hasDerivAt_id angle).mul_const (top - bot)).const_add bot).const_mul
      (bare ref upper cell.row time))
    simpa only [id_eq, one_mul] using hd

theorem vx_zero (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (angle : ℝ) :
    vx param ref upper flux cell 0 angle = rho cell.col angle * xFace param ref upper flux cell.col cell.row.castSucc := by
  simp [vx]

theorem vx_one (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (angle : ℝ) :
    vx param ref upper flux cell 1 angle = rho cell.col angle * xFace param ref upper flux cell.col cell.row.succ := by
  simp [vx]

theorem vz_zero (ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time : ℝ) :
    vz ref upper flux cell time 0 = bare ref upper cell.row time * zFace flux cell.row cell.col.castSucc := by
  unfold vz zMix; split <;> simp

theorem vz_one (ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (time : ℝ) :
    vz ref upper flux cell time 1 = bare ref upper cell.row time * zFace flux cell.row cell.col.succ := by
  unfold vz zMix; split
  · rename_i focal; simp [zFace, Fin.val_succ, focal]
  · simp

def xBoundary (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (test : Folded.chamberTests) :=
  let height := cellHeight param ref upper cell test
  ∫ angle in (0:ℝ)..1, vx param ref upper flux cell 1 angle * height 1 angle ^ 2 -
    vx param ref upper flux cell 0 angle * height 0 angle ^ 2

def zBoundary (param ref upper : ℝ) (flux : Flux) (cell : Cell .cylinder) (test : Folded.chamberTests) :=
  let height := cellHeight param ref upper cell test
  ∫ time in (0:ℝ)..1, vz ref upper flux cell time 1 * height time 1 ^ 2 -
    vz ref upper flux cell time 0 * height time 0 ^ 2

end Cartan.CylinderFluxInterpolation
