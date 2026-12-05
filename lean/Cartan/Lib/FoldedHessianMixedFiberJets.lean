import Cartan.Lib.FoldedHessianCovectorJets
import Cartan.Lib.FoldedHessianRadicalJets

noncomputable section

namespace Cartan.FoldedHessianMixedFiberJets

open Filter Topology FoldedChamberHessianFiber FoldedHessianCovectorJets FoldedHessianStretchJets FoldedHessianRadicalJets

def point (fiber : Fiber) (angle : ℝ) (slope : Vec 2) := offset fiber + (transport fiber angle).val slope

def tangent (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (value : ℝ) (dir : Vec 2) :=
  value • (transport fiber angle).vel slope + (transport fiber angle).val dir

def acceleration (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (value : ℝ) (dir : Vec 2) :=
  value ^ 2 • (transport fiber angle).acc slope + (2 * value) • (transport fiber angle).vel dir

def mixed (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (step : ℝ) (ray : Vec 2) (value : ℝ) (dir : Vec 2) :=
  (value * step) • (transport fiber angle).acc slope + value • (transport fiber angle).vel ray +
    step • (transport fiber angle).vel dir

def mixedAcceleration (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (step : ℝ) (ray : Vec 2) (value : ℝ) (dir : Vec 2) :=
  (value ^ 2 * step) • (transport fiber angle).jerk slope + value ^ 2 • (transport fiber angle).acc ray +
    (2 * value * step) • (transport fiber angle).acc dir

private theorem moving_apply {angle : ℝ → ℝ} {slope : ℝ → Vec 2} {step time : ℝ} {ray : Vec 2} {lin : ℝ → Linear} {next : Linear}
    (base : HasDerivAt lin next (angle time)) (ha : HasDerivAt angle step time) (hs : HasDerivAt slope ray time) :
    HasDerivAt (fun arg => lin (angle arg) (slope arg)) (step • (next (slope time)) + lin (angle time) ray) time :=
  (base.scomp time ha).clm_apply hs

variable {fiber : Fiber} {angle : ℝ → ℝ} {slope : ℝ → Vec 2} {step time : ℝ} {ray : Vec 2}

theorem point_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) : HasDerivAt (fun arg => point fiber (angle arg) (slope arg))
      (tangent fiber (angle time) (slope time) step ray) time := (moving_apply reg.val ha hs).const_add _

theorem tangent_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) (value : ℝ) (dir : Vec 2) : HasDerivAt (fun arg => tangent fiber (angle arg) (slope arg) value dir)
      (mixed fiber (angle time) (slope time) step ray value dir) time := by
  have result := ((moving_apply reg.vel ha hs).const_smul value).add (moving_apply reg.val ha (hasDerivAt_const time dir))
  apply result.congr_deriv
  simp only [mixed,smul_add,smul_smul,map_zero,add_zero,add_assoc]

theorem acceleration_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) (value : ℝ) (dir : Vec 2) : HasDerivAt (fun arg => acceleration fiber (angle arg) (slope arg) value dir)
      (mixedAcceleration fiber (angle time) (slope time) step ray value dir) time := by
  have result := ((moving_apply reg.acc ha hs).const_smul (value ^ 2)).add
    ((moving_apply reg.vel ha (hasDerivAt_const time dir)).const_smul (2 * value))
  apply result.congr_deriv
  simp only [mixedAcceleration,smul_add,smul_smul,map_zero,add_zero,add_assoc]

theorem mixed_self (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (value : ℝ) (dir : Vec 2) :
    mixed fiber angle slope value dir value dir = acceleration fiber angle slope value dir := by
  simp only [mixed,acceleration,pow_two,two_mul,add_smul,add_assoc]

def area (fiber : Fiber) (angle : ℝ) (slope : Vec 2) :=
  (product fiber.curv angle).val * root (point fiber angle slope) / ratio fiber

theorem area_eq (fiber : Fiber) (angle : ℝ) (slope : Vec 2) : area fiber angle slope = fiber.density angle slope := by
  let curv := fiber.curv 0
  have coord₀ : point fiber angle slope 0 = slope 0 / (factor curv angle).val := by
    simp [point,transport,offset,entry_apply,inverseJet,inverse,div_eq_mul_inv,curv,mul_comm]
  have coord₁ : point fiber angle slope 1 = fiber.speed + ratio fiber * slope 1 +
      Real.sin angle * fiber.gradient * (slope 0 / (factor curv angle).val) := by
    simp [point,transport,offset,entry_apply,shearJet,inverse,div_eq_mul_inv,curv]; ring
  unfold area Fiber.density; rw [product_val,root,real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two,coord₀,coord₁]
  rw [← add_assoc]; rfl

def differential (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (value : ℝ) (dir : Vec 2) :=
  let vol := product fiber.curv angle
  let pos := point fiber angle slope
  (vol.vel * value * root pos + vol.val * first pos (tangent fiber angle slope value dir)) / ratio fiber

def quadratic (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (value : ℝ) (dir : Vec 2) :=
  let vol := product fiber.curv angle
  let pos := point fiber angle slope
  let vel := tangent fiber angle slope value dir
  (vol.acc * value ^ 2 * root pos + 2 * vol.vel * value * first pos vel +
    vol.val * (second pos vel vel + first pos (acceleration fiber angle slope value dir))) / ratio fiber

def variation (fiber : Fiber) (angle : ℝ) (slope : Vec 2) (step : ℝ) (ray : Vec 2) (value : ℝ) (dir : Vec 2) :=
  let vol := product fiber.curv angle
  let pos := point fiber angle slope
  let along := tangent fiber angle slope step ray
  let vel := tangent fiber angle slope value dir
  let acc := acceleration fiber angle slope value dir
  let cross := mixed fiber angle slope step ray value dir
  let jerk := mixedAcceleration fiber angle slope step ray value dir
  ((vol.jerk * step * value^2 * root pos + vol.acc * value^2 * first pos along) +
    (2 * (vol.acc * step) * value * first pos vel + 2 * vol.vel * value * (second pos along vel + first pos cross)) +
    (vol.vel * step * (second pos vel vel + first pos acc) + vol.val *
      (third pos along vel vel + second pos cross vel + second pos vel cross + (second pos along acc + first pos jerk)))) / ratio fiber

theorem area_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) : HasDerivAt (fun arg => area fiber (angle arg) (slope arg))
      (differential fiber (angle time) (slope time) step ray) time :=
  (((product_regular _ _).val.comp time ha).mul (root_deriv (point_deriv reg ha hs))).div_const _

theorem differential_self_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) : HasDerivAt (fun arg => differential fiber (angle arg) (slope arg) step ray)
      (quadratic fiber (angle time) (slope time) step ray) time := by
  have vol := product_regular fiber.curv (angle time)
  have pos := point_deriv reg ha hs
  have test := tangent_deriv reg ha hs step ray
  rw [mixed_self] at test
  have result := (((vol.vel.comp time ha).mul_const step).mul (root_deriv pos)).add
    ((vol.val.comp time ha).mul (first_deriv pos test))
  apply (result.div_const (ratio fiber)).congr_deriv
  dsimp only [Function.comp_apply,quadratic,Pi.mul_apply]; ring

theorem quadratic_deriv (reg : LinearRegularAt (transport fiber) (angle time)) (ha : HasDerivAt angle step time)
    (hs : HasDerivAt slope ray time) (value : ℝ) (dir : Vec 2) : HasDerivAt (fun arg => quadratic fiber (angle arg) (slope arg) value dir)
      (variation fiber (angle time) (slope time) step ray value dir) time := by
  have vol := product_regular fiber.curv (angle time)
  have pos := point_deriv reg ha hs
  have vel := tangent_deriv reg ha hs value dir
  have acc := acceleration_deriv reg ha hs value dir
  have hh := ((vol.acc.comp time ha).mul_const (value ^ 2)).mul (root_deriv pos)
  have hz := (((vol.vel.comp time ha).const_mul 2).mul_const value).mul (first_deriv pos vel)
  have zz := (vol.val.comp time ha).mul ((second_deriv pos vel vel).add (first_deriv pos acc))
  exact (((hh.add hz).add zz).div_const _)

theorem hessian_eq {fiber : Fiber} {angle : ℝ} (nz : (factor (fiber.curv 0) angle).val ≠ 0)
    (slope : Vec 2) (value : ℝ) (dir : Vec 2) : fiber.hessian angle slope value dir = quadratic fiber angle slope value dir := by
  let angular := fun amp : ℝ => angle + amp * value
  let cov := fun amp : ℝ => slope + amp • dir
  have ha (amp : ℝ) : HasDerivAt angular value amp := by simpa [angular] using (((hasDerivAt_id' amp).mul_const value).const_add angle)
  have hs (amp : ℝ) : HasDerivAt cov dir amp := by simpa [cov] using (((hasDerivAt_id' amp).smul_const dir).const_add slope)
  have nonzero : ∀ᶠ amp in 𝓝 (0:ℝ), (factor (fiber.curv 0) (angular amp)).val ≠ 0 := by
    apply (((factor_regular _ _).val.comp 0 (ha 0)).continuousAt).eventually_ne
    simpa [angular] using nz
  have germ : deriv (fun amp => area fiber (angular amp) (cov amp)) =ᶠ[𝓝 (0:ℝ)]
      (fun amp => differential fiber (angular amp) (cov amp) value dir) := by
    filter_upwards [nonzero] with amp hyp using (area_deriv (transport_regular hyp) (ha amp) (hs amp)).deriv
  unfold Fiber.hessian
  simp only [← area_eq]
  change deriv (deriv (fun amp => area fiber (angular amp) (cov amp))) 0 = _
  rw [germ.deriv_eq,(differential_self_deriv (transport_regular nonzero.self_of_nhds) (ha 0) (hs 0)).deriv]
  simp [angular,cov]

end Cartan.FoldedHessianMixedFiberJets
