import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.PhysicalJetLinearization
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.SchauderSupportedJetDerivative

open DivergenceJets PhysicalSchauderVariation

variable {dim : ℕ}

def increment (test : Vec dim → ℝ) (point : Vec dim) : Jet dim :=
  (0, test point, gradient test point)

def pathJet (graph test : Vec dim → ℝ) (pair : ℝ × Vec dim) : Jet dim :=
  firstJet graph pair.2 + pair.1 • increment test pair.2

theorem firstJet_add_line {graph test : Vec dim → ℝ} {point : Vec dim}
    (hg : DifferentiableAt ℝ graph point) (ht : DifferentiableAt ℝ test point) (step : ℝ) :
    firstJet (graph + step • test) point = pathJet graph test (step, point) := by
  have hgrad : gradient (graph + step • test) point = gradient graph point + step • gradient test point := by
    unfold gradient
    rw [(hg.hasFDerivAt.add (ht.hasFDerivAt.const_smul step)).fderiv]
    simp
  simp [firstJet, pathJet, increment, hgrad, Prod.smul_mk]

def rate (density : Jet dim → ℝ) (graph test : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  fderiv ℝ density (firstJet graph point) (increment test point)

theorem rate_eq_partials {density : Jet dim → ℝ} {graph test : Vec dim → ℝ} {point : Vec dim}
    (hd : DifferentiableAt ℝ density (firstJet graph point)) :
    rate density graph test point =
      deriv (fun height => density (point, height, gradient graph point)) (graph point) * test point +
      fderiv ℝ test point (gradient (fun slope => density (point, graph point, slope)) (gradient graph point)) := by
  let value := graph point
  let slope := gradient graph point
  have vertical : HasDerivAt (fun height : ℝ => (point, height, slope)) (0, 1, 0) value :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have horizontal : HasFDerivAt (fun vec : Vec dim => (point, value, vec))
      ((0 : Vec dim →L[ℝ] Vec dim).prod ((0 : Vec dim →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) slope :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv := (hd.hasFDerivAt.comp_hasDerivAt value vertical).deriv
  have hh := (hd.hasFDerivAt.comp slope horizontal).fderiv
  have split : increment test point = test point • ((0, 1, 0) : Jet dim) + (0, 0, gradient test point) := by
    simp [increment, Prod.smul_mk]
  unfold rate
  rw [split, map_add, map_smul]
  change _ = deriv (density ∘ fun height : ℝ => (point, height, slope)) value * test point + _
  rw [hv, ← inner_gradient_left, real_inner_comm, inner_gradient_left]
  change _ = _ + fderiv ℝ (density ∘ fun vec : Vec dim => (point, value, vec)) slope (gradient test point)
  rw [hh]
  simp [smul_eq_mul, mul_comm, firstJet, value, slope]

theorem compact_line_derivative {density : Jet dim → ℝ} {graph test : Vec dim → ℝ}
    {domain support : Set (Vec dim)} (hopen : IsOpen domain) (hk : IsCompact support)
    (hsub : support ⊆ domain) (hg : ContDiffOn ℝ 2 graph domain) (ht : ContDiff ℝ 2 test)
    (hs : ∀ point ∈ support, |graph point| < 1 / 1024)
    (hd : ContDiffOn ℝ 2 density (jetStrip domain)) :
    HasDerivAt (fun step => ∫ point in support, density (pathJet graph test (step, point)))
      (∫ point in support, rate density graph test point) 0 ∧
    IntegrableOn (rate density graph test) support := by
  have stripOpen : IsOpen (jetStrip domain) :=
    (hopen.preimage continuous_fst).inter (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have reg {point} (hp : point ∈ domain) : ContDiffAt ℝ 2 graph point := hg.contDiffAt (hopen.mem_nhds hp)
  have stepCont (point : Vec dim) : ContinuousAt (increment test) point := by
    have gradCont : ContinuousAt (gradient test) point := ((contDiffAt_firstJet (graph := test)
      (order := 1) ht.contDiffAt).continuousAt.snd.snd)
    exact continuousAt_const.prodMk (ht.continuous.continuousAt.prodMk gradCont)
  have pathCont (pair : ℝ × Vec dim) (hp : pair.2 ∈ domain) : ContinuousAt (pathJet graph test) pair :=
    ((contDiffAt_firstJet (order := 1) (reg hp)).continuousAt.comp continuous_snd.continuousAt).add
      (continuous_fst.continuousAt.smul ((stepCont _).comp continuous_snd.continuousAt))
  have near : ∀ᶠ step : ℝ in 𝓝 0, ∀ point ∈ support, pathJet graph test (step, point) ∈ jetStrip domain := by
    apply hk.eventually_forall_of_forall_eventually
    intro point hp
    apply (pathCont (0, point) (hsub hp)).preimage_mem_nhds (stripOpen.mem_nhds ?_)
    simpa [pathJet, firstJet, jetStrip] using And.intro (hsub hp) (hs point hp)
  obtain ⟨times, ⟨htime, compactTimes⟩, valid⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp near
  let speed := fun pair : ℝ × Vec dim => fderiv ℝ density (pathJet graph test pair) (increment test pair.2)
  have localReg {pair : ℝ × Vec dim} (hp : pair ∈ times ×ˢ support) :=
    hd.contDiffAt (stripOpen.mem_nhds (valid hp.1 pair.2 hp.2))
  have cs : ContinuousOn speed (times ×ˢ support) := fun pair hp =>
    ((((localReg hp).continuousAt_fderiv (by decide)).comp (pathCont pair (hsub hp.2))).clm_apply
      ((stepCont _).comp continuous_snd.continuousAt)).continuousWithinAt
  have has := Variation.hasDerivAt_setIntegral_compact (measure := volume) compactTimes hk htime
    (density := fun pair => density (pathJet graph test pair))
    (fun pair hp => ((localReg hp).continuousAt.comp (pathCont pair (hsub hp.2))).continuousWithinAt) cs
    (fun step hstep point hp => by
      have line : HasDerivAt (fun amp => pathJet graph test (amp, point)) (increment test point) step := by
        simpa [pathJet] using (hasDerivAt_id step).smul_const (increment test point) |>.const_add (firstJet graph point)
      exact ((localReg (pair := (step, point)) ⟨hstep, hp⟩).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt step line)
  have ci : ContinuousOn (fun point => speed (0, point)) support :=
    cs.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp => ⟨mem_of_mem_nhds htime, hp⟩
  constructor
  · simpa [speed, pathJet, rate] using has
  · change IntegrableOn (fun point => fderiv ℝ density (firstJet graph point) (increment test point)) support
    simpa [speed, pathJet] using ci.integrableOn_compact hk (μ := volume)

end Cartan.SchauderSupportedJetDerivative
