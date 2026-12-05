import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.FoldedContactFrameCalculus
import Cartan.Lib.FoldedOddChamberTestPath

noncomputable section

open Set Function Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedLogGraphContactGram

open Folded FoldedLogMeridianWeights FoldedLogMeridianModel SharpContinuation FoldedCenterPreparation

private theorem diagonal_deriv {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {func : ℝ × ℝ → target} {height : ℝ → ℝ} {base : ℝ} (diff : DifferentiableAt ℝ func (base,height base))
    (hd : DifferentiableAt ℝ height base) :
    deriv (fun arg => func (arg,height arg)) base = deriv (fun arg => func (arg,height base)) base +
      deriv height base • deriv (fun value => func (base,value)) (height base) := by
  let linear := fderiv ℝ func (base,height base)
  have along : HasDerivAt (fun arg => func (arg,height arg)) (linear (1,deriv height base)) base :=
    diff.hasFDerivAt.comp_hasDerivAt base ((hasDerivAt_id base).prodMk hd.hasDerivAt)
  have radial : HasDerivAt (fun arg => func (arg,height base)) (linear (1,0)) base :=
    diff.hasFDerivAt.comp_hasDerivAt base ((hasDerivAt_id base).prodMk (hasDerivAt_const base _))
  have vertical : HasDerivAt (fun arg => func (base,arg)) (linear (0,1)) (height base) :=
    diff.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  rw [along.deriv,radial.deriv,vertical.deriv,← map_smul,← map_add]
  congr 1; ext <;> simp

theorem ray_smooth {points : Field (Vec 3)} {height : Field ℝ} {site : ℝ × ℝ}
    (pointsReg : ContDiffAt ℝ ∞ (uncurry points) site) (normalReg : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site)
    (hs : ContDiffAt ℝ ∞ (uncurry height) site) : ContDiffAt ℝ ∞ (uncurry (ray points height)) site :=
  (hs.cos.smul pointsReg).add (hs.sin.smul normalReg)

theorem ray_axis {points : Field (Vec 3)} {height : Field ℝ} {site : ℝ × ℝ}
    (pointsReg : ContDiffAt ℝ ∞ (uncurry points) site) (normalReg : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site)
    (hd : DifferentiableAt ℝ (uncurry height) site) (index : Fin 2) :
    let angle := uncurry height site
    derivAxis index (ray points height) site.1 site.2 =
      derivAxis index (fun time label => parallelSlice points time label angle) site.1 site.2 +
      derivAxis index height site.1 site.2 • deriv (parallelSlice points site.1 site.2) angle := by
  let pos := uncurry points
  let normal := uncurry (sliceNormal points)
  fin_cases index
  · let embed := fun pair : ℝ × ℝ => (pair.1,site.2)
    have embedReg : ContDiff ℝ ∞ embed := contDiff_fst.prodMk contDiff_const
    apply diagonal_deriv (func := fun pair => parallelSlice points pair.1 site.2 pair.2)
    · let base := (site.1,uncurry height site)
      exact ((contDiffAt_snd.cos.smul (pointsReg.comp base embedReg.contDiffAt)).add
        (contDiffAt_snd.sin.smul (normalReg.comp base embedReg.contDiffAt))).differentiableAt (by simp)
    · exact hd.comp (f := fun time => (time,site.2)) _ (differentiableAt_id.prodMk (differentiableAt_const _))
  · let embed := fun pair : ℝ × ℝ => (site.1,pair.1)
    have embedReg : ContDiff ℝ ∞ embed := contDiff_const.prodMk contDiff_fst
    apply diagonal_deriv (func := fun pair => parallelSlice points site.1 pair.1 pair.2)
    · let base := (site.2,uncurry height site)
      exact ((contDiffAt_snd.cos.smul (pointsReg.comp base embedReg.contDiffAt)).add
        (contDiffAt_snd.sin.smul (normalReg.comp base embedReg.contDiffAt))).differentiableAt (by simp)
    · exact hd.comp (f := fun label => (site.1,label)) _ ((differentiableAt_const _).prodMk differentiableAt_id)

private theorem lift_axes {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label)) :
    let rad := radius param time
    let axial := axis param time
    derivAxis 0 (lift param angular) time label = insert
      (rad • derivAxis 0 angular time label + (-rad * axial^2) • angular time label,axial * rad^2) ∧
    derivAxis 1 (lift param angular) time label = insert (rad • derivAxis 1 angular time label,0) := by
  have dx : DifferentiableAt ℝ (fun x => angular x label) time :=
    diff.comp (f := fun x => (x,label)) _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have dz : DifferentiableAt ℝ (angular time) label :=
    diff.comp (f := fun z => (time,z)) _ ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ⟨(insert.hasFDerivAt.comp_hasDerivAt _ (((radius_derivative hp time).smul dx.hasDerivAt).prodMk
    (axis_derivative hp time))).deriv, (insert.hasFDerivAt.comp_hasDerivAt _ ((dz.hasDerivAt.const_smul (radius param time)).prodMk
      (hasDerivAt_const label (axis param time)))).deriv⟩

def gram (param time : ℝ) (dx dz : Vec 3) :=
  (1 + ‖timeRate param time • dx‖ ^ 2) * ‖dz‖ ^ 2 - ⟪timeRate param time • dx,dz⟫_ℝ ^ 2

theorem gram_det {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label)) (unit : ∀ᶠ site in 𝓝 (time,label), ‖uncurry angular site‖ = 1) :
    let vel := fun index => derivAxis index (lift param angular) time label
    (Matrix.of fun first second : Fin 2 => ⟪vel first,vel second⟫_ℝ).det =
      (radius param time ^ 2 * axis param time) ^ 2 * gram param time (derivAxis 0 angular time label) (derivAxis 1 angular time label) := by
  let rad := radius param time
  let axial := axis param time
  let rate := timeRate param time
  let point := angular time label
  let dx := derivAxis 0 angular time label
  let dz := derivAxis 1 angular time label
  have ox : ⟪point,dx⟫_ℝ = 0 := FoldedContactFrameCalculus.unit_partial diff unit 0
  have oz : ⟪point,dz⟫_ℝ = 0 := FoldedContactFrameCalculus.unit_partial diff unit 1
  have ox' : ⟪dx,point⟫_ℝ = 0 := (real_inner_comm ..).trans ox
  have oz' : ⟪dz,point⟫_ℝ = 0 := (real_inner_comm ..).trans oz
  have pp : ⟪point,point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖point‖ = 1 from unit.self_of_nhds]; norm_num
  have radial : (-rad * axial^2)^2 + (axial * rad^2)^2 = rad^2*axial^2 := by
    linear_combination rad^2*axial^2*(unit_weights hp time)
  have weights : axial * rate = 1 := inv_mul_cancel₀ (rate_pos hp time).ne'
  have idWeight : axial^2*rate^2 = 1 := by rw [← mul_pow,weights,one_pow]
  obtain ⟨first,second⟩ := lift_axes hp diff
  let dx' := insert (rad • dx + (-rad * axial^2) • point,axial * rad^2)
  let dz' := insert (rad • dz,(0:ℝ))
  have gxx : ⟪dx',dx'⟫_ℝ = rad^2 * (axial^2 + ‖dx‖^2) := by
    dsimp only [dx']; rw [inner_insert]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ox,ox',pp]
    rw [real_inner_self_eq_norm_sq]; linear_combination radial
  have gxz : ⟪dx',dz'⟫_ℝ = rad^2 * ⟪dx,dz⟫_ℝ := by
    simp only [dx',dz',inner_insert,inner_add_left,real_inner_smul_left,real_inner_smul_right,oz]; ring
  have gzz : ⟪dz',dz'⟫_ℝ = rad^2 * ‖dz‖^2 := by
    dsimp only [dz']; rw [inner_insert,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]; ring
  dsimp only
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply,first,second]
  change ⟪dx',dx'⟫_ℝ * ⟪dz',dz'⟫_ℝ - ⟪dx',dz'⟫_ℝ * ⟪dz',dx'⟫_ℝ = (rad^2*axial)^2 * gram param time dx dz
  rw [real_inner_comm dx' dz',gxx,gxz,gzz]
  simp only [gram,norm_smul,Real.norm_eq_abs,abs_of_pos (rate_pos hp time),real_inner_smul_left]
  change _ = (rad^2*axial)^2 * ((1 + (rate * ‖dx‖)^2) * ‖dz‖^2 - (rate * ⟪dx,dz⟫_ℝ)^2)
  linear_combination -rad^4*(‖dx‖^2*‖dz‖^2 - ⟪dx,dz⟫_ℝ^2)*idWeight

theorem density_model {dim : ℕ} (hd : 1 < dim) {points : Field (Vec 3)} {height : Field ℝ} {site : ℝ × ℝ}
    (ps : ContDiffAt ℝ ∞ (uncurry points) site) (ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site)
    (hs : ContDiffAt ℝ ∞ (uncurry height) site) (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry (ray points height) arg‖ = 1) :
    let param := parameter dim
    (physicalGeometry dim (lift param (ray points height)) site.1 site.2).density = (√param)^5 *
      contactDensity points param site.1 site.2 (uncurry height site) (derivAxis 0 height site.1 site.2) (derivAxis 1 height site.1 site.2) := by
  intro param
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hd))
  let angular := ray points height
  let rad := radius param site.1
  let axial := axis param site.1
  have ds := gram_det hp ((ray_smooth ps ns hs).differentiableAt (by simp)) unit
  have gx := ray_axis ps ns (hs.differentiableAt (by simp)) 0
  have gz := ray_axis ps ns (hs.differentiableAt (by simp)) 1
  change √_ * (∏ index, gap (lift param angular site.1 site.2).ofLp index) * axial ^ (dim-1) = _
  rw [ds,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (sq_nonneg _) (axis_pos hp _).le)]
  simp_rw [lift_gap,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  let areaGram := √(gram param site.1 (derivAxis 0 angular site.1 site.2) (derivAxis 1 angular site.1 site.2))
  let gaps := ∏ index, sliceGap (angular site.1 site.2) index
  have contact : contactDensity points param site.1 site.2 (uncurry height site) (derivAxis 0 height site.1 site.2)
      (derivAxis 1 height site.1 site.2) = timeWeight param site.1 * axial * areaGram * gaps := by
    dsimp only [areaGram,gram,angular]; rw [gx,gz]; rfl
  rw [contact]
  change rad^2 * axial * areaGram * (rad^3*gaps) * axial^(dim-1) = _
  have weight : rad^5 * axial^(dim-1) = (√param)^5 * timeWeight param site.1 := weight_factor hd _
  linear_combination axial * areaGram * gaps * weight

end Cartan.FoldedLogGraphContactGram
