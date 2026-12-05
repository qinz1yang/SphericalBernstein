import Cartan.Lib.FoldedEndpointMeridianRank

noncomputable section

open Function Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedEndpointRadialChartRank

open Folded FoldedCenterPreparation FoldedEndpointRadialWeights FoldedEndpointMeridianRank
open FoldedEndpointGraphChart FoldedEndpointAngularFrame

theorem radial_coordinates_rank {scalar : ℝ × ℝ → ℝ} {site : ℝ × ℝ} (diff : DifferentiableAt ℝ scalar site)
    (negative : deriv (fun arg => scalar (arg,site.2)) site.1 < 0) :
    Injective (fderiv ℝ (fun arg : ℝ × ℝ => (scalar arg,arg.2)) site) := by
  let linear := fderiv ℝ scalar site
  have coord := diff.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have line : HasDerivAt (fun arg => (arg,site.2)) (1,0) site.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have radial : HasDerivAt (fun arg => scalar (arg,site.2)) (linear (1,0)) site.1 := diff.hasFDerivAt.comp_hasDerivAt site.1 line
  have nz : linear (1,0) ≠ 0 := radial.deriv ▸ negative.ne
  change HasFDerivAt (fun arg : ℝ × ℝ => (scalar arg,arg.2)) (linear.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) site at coord
  rw [coord.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro vel zero
  have hz : vel.2 = 0 := congrArg Prod.snd zero
  have hv : linear vel = 0 := congrArg Prod.fst zero
  have eqn : vel = vel.1 • ((1,0) : ℝ × ℝ) := by ext <;> simp [hz]
  rw [eqn,map_smul,smul_eq_zero] at hv
  exact Prod.ext (hv.resolve_right nz) hz

theorem cylindrical_rank {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {curve : ℝ × ℝ → target} {value label : ℝ} (diff : DifferentiableAt ℝ curve (value,label))
    (readout : target →L[ℝ] ℝ) {law : ℝ → ℝ} {rate : ℝ} (hd : HasDerivAt law rate value) (nz : rate ≠ 0)
    (reads : readout ∘ curve =ᶠ[𝓝 (value,label)] law ∘ Prod.fst)
    (angular : deriv (fun arg => curve (value,arg)) label ≠ 0) : Injective (fderiv ℝ curve (value,label)) := by
  let linear := fderiv ℝ curve (value,label)
  have keyed := (readout.hasFDerivAt.comp (value,label) diff.hasFDerivAt).congr_of_eventuallyEq reads.symm
  have model := hd.hasFDerivAt.comp (value,label) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have same := keyed.unique model
  have line : HasDerivAt (fun arg => (value,arg)) (0,1) label := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have axis : HasDerivAt (fun arg => curve (value,arg)) (linear (0,1)) label := diff.hasFDerivAt.comp_hasDerivAt label line
  have speed : linear (0,1) ≠ 0 := axis.deriv ▸ angular
  apply (injective_iff_map_eq_zero _).mpr
  intro vec hz
  have eqn := DFunLike.congr_fun same vec
  change readout (linear vec) = vec.1 • rate at eqn
  change linear vec = 0 at hz
  rw [hz,map_zero,eq_comm,smul_eq_zero] at eqn
  have firstZero := eqn.resolve_right nz
  have expand : vec = vec.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [firstZero]
  rw [expand,map_smul,smul_eq_zero] at hz
  exact Prod.ext firstZero (hz.resolve_right speed)

def graph (param : ℝ) (points : Field (Vec 3)) (height : Field ℝ) (arg : ℝ × ℝ) :=
  let time := logRadius arg.1
  place param arg.1 (parallelSlice points time arg.2 (height time arg.2))

private def readRay (point : Vec 4) : Vec 3 := FoldedSlice.nonaxial point

private theorem read_ray_smooth : ContDiff ℝ ∞ readRay := by
  apply (contDiff_piLp 2).mpr
  intro index; fin_cases index
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff

private theorem read_ray_eq (param value : ℝ) (ray : Vec 3) :
    readRay (place param value ray) = radius param value • ray := by
  ext index; fin_cases index <;> rfl

theorem graph_smooth {param value label : ℝ} {points : Field (Vec 3)} {height : Field ℝ}
    (hp : 0 < param) (inside : value ∈ Ioo (0 : ℝ) 1)
    (ps : ContDiffAt ℝ ∞ (uncurry points) (logRadius value,label))
    (ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (logRadius value,label))
    (hs : ContDiffAt ℝ ∞ (uncurry height) (logRadius value,label)) : ContDiffAt ℝ ∞ (graph param points height) (value,label) := by
  let site := (value,label)
  let coord := fun arg : ℝ × ℝ => (logRadius arg.1,arg.2)
  obtain ⟨ls,asmooth,rs⟩ := smooth_weights hp inside
  have cs : ContDiffAt ℝ ∞ coord site := (ls.comp site contDiffAt_fst).prodMk contDiffAt_snd
  have smoothHeight := hs.comp site cs
  have raySmooth := (smoothHeight.cos.smul (ps.comp site cs)).add (smoothHeight.sin.smul (ns.comp site cs))
  have rad : ContDiffAt ℝ ∞ (radius param ∘ Prod.fst) site := rs.comp site contDiffAt_fst
  have pole : ContDiffAt ℝ ∞ (axial param ∘ Prod.fst) site := asmooth.comp site contDiffAt_fst
  have slot := (contDiffAt_piLp 2).mp raySmooth
  exact MovingFoldedFrameSmooth.vec4 (rad.mul (slot 0)) (rad.mul (slot 1)) pole (rad.mul (slot 2))

theorem graph_rank {param value label : ℝ} {points : Field (Vec 3)} {height : Field ℝ}
    (hp : 0 < param) (inside : value ∈ Ioo (0 : ℝ) 1)
    (diff : DifferentiableAt ℝ (graph param points height) (value,label))
    (imm : let time := logRadius value; deriv (fun arg => parallelSlice points time arg (height time arg)) label ≠ 0) :
    Injective (fderiv ℝ (graph param points height) (value,label)) := by
  obtain ⟨_,wp,_,rp⟩ := entries hp inside
  apply cylindrical_rank diff (EuclideanSpace.proj (2 : Fin 4)) (axial_derivative hp inside)
    (div_pos hp (pow_pos wp 3)).ne' (Eventually.of_forall fun _ => rfl)
  let time := logRadius value
  let ray := fun arg => parallelSlice points time arg (height time arg)
  let lifted := fun arg => graph param points height (value,arg)
  have ld : DifferentiableAt ℝ lifted label := diff.comp label ((differentiableAt_const value).prodMk differentiableAt_id)
  have rd : DifferentiableAt ℝ ray label := differentiableAt_of_deriv_ne_zero imm
  have constWeight := rd.hasDerivAt.const_smul (radius param value)
  have eqn : readRay ∘ lifted = fun arg => radius param value • ray arg := funext fun _ => read_ray_eq ..
  intro zero
  have derivative := (read_ray_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt label ld.hasDerivAt
  rw [eqn] at derivative
  have equal := derivative.unique constWeight
  change deriv lifted label = 0 at zero
  rw [zero,map_zero,eq_comm,smul_eq_zero] at equal
  exact imm (equal.resolve_left rp.ne')

end Cartan.FoldedEndpointRadialChartRank
