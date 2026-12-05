import Cartan.Lib.FoldedBindingSignedSource
import Cartan.Lib.CylinderOpenSliceJets

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedMeridianAngularNormal

open FoldedBindingSignedSource MovingFoldedFrameSmooth

def labelTangent (point : ℝ × ℝ → Vec 3) (p : ℝ × ℝ) := deriv (fun z => point (p.1,z)) p.2

def rawNormal (point : ℝ × ℝ → Vec 3) (p : ℝ × ℝ) := crossVec (point p) (labelTangent point p)

def angularNormal (point : ℝ × ℝ → Vec 3) (p : ℝ × ℝ) := direction (rawNormal point p)

theorem equator_deriv (z : ℝ) : deriv equator z = !₂[-Real.sin z,Real.cos z,0] := by
  have reg : ContDiffAt ℝ ∞ equator z := by
    apply (contDiffAt_piLp 2).mpr
    intro index; fin_cases index
    · exact Real.contDiff_cos.contDiffAt
    · exact Real.contDiff_sin.contDiffAt
    · exact contDiffAt_const
  have coord (index : Fin 3) : HasDerivAt (fun label => equator label index) (deriv equator z index) z :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) index).hasFDerivAt.comp_hasDerivAt z ((reg.differentiableAt (by simp)).hasDerivAt)
  ext index
  fin_cases index
  · exact (coord 0).unique (Real.hasDerivAt_cos z)
  · exact (coord 1).unique (Real.hasDerivAt_sin z)
  · exact (coord 2).unique (hasDerivAt_const z (0 : ℝ))

private theorem raw_regular {point : ℝ × ℝ → Vec 3} {p : ℝ × ℝ} (hs : ContDiffAt ℝ ∞ point p) :
    ContDiffAt ℝ ∞ (rawNormal point) p := by
  have tangent : ContDiffAt ℝ ∞ (labelTangent point) p := by
    apply partial_smooth (family := fun q : ℝ × ℝ => fun z => point (q.1,z)) (input := contDiffAt_snd)
    exact hs.comp (p,p.2) (by fun_prop : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => (arg.1.1,arg.2)) (p,p.2))
  have hcoord := (contDiffAt_piLp 2).mp hs
  have tcoord := (contDiffAt_piLp 2).mp tangent
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index <;> simp [rawNormal,crossVec,cross_apply] <;> fun_prop

theorem normal_extension {point : ℝ × ℝ → Vec 3} {z : ℝ}
    (regular : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ point p)
    (frame : (fun label => point (0,label)) =ᶠ[𝓝 z] equator) :
    angularNormal point (0,z) = !₂[0,0,1] ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ (angularNormal point) p := by
  have ht : labelTangent point (0,z) = !₂[-Real.sin z, Real.cos z, 0] := frame.deriv_eq.trans (equator_deriv z)
  have value : rawNormal point (0,z) = !₂[0,0,1] := by
    unfold rawNormal; rw [show point (0,z) = equator z from frame.eq_of_nhds, ht]
    ext index
    fin_cases index <;> simp [crossVec,cross_apply,equator]
    nlinarith [Real.sin_sq_add_cos_sq z]
  have nz : rawNormal point (0,z) ≠ 0 := by
    intro eqn
    have bad := congrArg (fun v : Vec 3 => v 2) (value.symm.trans eqn)
    norm_num at bad
  refine ⟨?_, ?_⟩
  · simp [angularNormal,value,direction,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  · filter_upwards [regular,(raw_regular regular.self_of_nhds).continuousAt.eventually_ne nz] with p h hn
    exact CylinderOpenSliceJets.direction_regular (raw_regular h) hn

theorem normal_sample {points : Field (Vec 3)} {point : ℝ × ℝ → Vec 3} {logq radial label : ℝ}
    (agree : points logq =ᶠ[𝓝 label] fun z => point (radial,z)) :
    sliceNormal points logq label = angularNormal point (radial,label) := by
  change direction (crossVec _ (deriv (points logq) label)) = direction (crossVec _ (deriv (fun z => point (radial,z)) label))
  rw [agree.deriv_eq, show points logq label = point (radial,label) from agree.eq_of_nhds]

end Cartan.FoldedMeridianAngularNormal
