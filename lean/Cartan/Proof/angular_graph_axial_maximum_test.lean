import Cartan.Defs
import Cartan.Spec.angular_graph_axial_maximum_test
import Cartan.Lib.CylinderRegularLevelMaximum
import Cartan.Lib.AngularRegularLevelCurves

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Cartan.Proof.AngularGraphAxialMaximumTest

open Cartan.AngularCylinder

variable {size : ℕ}

/-- Copied from `Cartan/Lib/CylinderRegularLevelMaximum.lean` (private there). -/
theorem gradOne {field : Point size → ℝ} {point : Point size} (hf : ContDiffAt ℝ 2 field point) :
    ContDiffAt ℝ 1 (grad field) point := by
  have ht := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ((1,0) : Point size)))
  have hs : ContDiffAt ℝ 1 (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 2) _ contDiffAt_snd (by norm_num)
    exact hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg := (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ hs
  exact ht.prodMk (hg.sub ((contDiffAt_snd.inner ℝ hg).smul contDiffAt_snd))

/-- Copied from `Cartan/Lib/CylinderRegularLevelMaximum.lean` (private there). -/
theorem pairDeriv {first second : ℝ → Point size} {dFirst dSecond : Point size} {time : ℝ}
    (hf : HasDerivAt first dFirst time) (hs : HasDerivAt second dSecond time) :
    HasDerivAt (fun value => pairing (first value) (second value))
      (pairing dFirst (second time) + pairing (first time) dSecond) time := by
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hf
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hf
  have hs1 := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hs
  have hs2 := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hs
  convert (hf1.mul hs1).add (hf2.inner ℝ hs2) using 1
  · rfl
  · simp [pairing]; ring

theorem pairingContDiffAt {n : WithTop ℕ∞} {f g : Point size → Point size} {x : Point size}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun q => pairing (f q) (g q)) x :=
  (hf.fst.mul hg.fst).add (hf.snd.inner ℝ hg.snd)

theorem pairingContinuousAt {f g : Point size → Point size} {x : Point size}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun q => pairing (f q) (g q)) x :=
  (hf.fst.mul hg.fst).add (hf.snd.inner hg.snd)

theorem tangentContDiffAt {n : WithTop ℕ∞} {f g : Point size → Point size} {x : Point size}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun q => tangent (f q) (g q)) x :=
  hg.fst.prodMk (hg.snd.sub ((hf.snd.inner ℝ hg.snd).smul hf.snd))

theorem unitNormalContDiffAt {level : Point size → ℝ} {x : Point size}
    (hl : ContDiffAt ℝ ∞ level x) (hne : length (grad level x) ≠ 0) :
    ContDiffAt ℝ ∞ (unitNormal level) x := by
  have hg := gradSmoothAt hl
  have hpos : pairing (grad level x) (grad level x) ≠ 0 := by
    intro h; apply hne; simp [length, h]
  have hlen : ContDiffAt ℝ ∞ (fun q => length (grad level q)) x :=
    (pairingContDiffAt hg hg).sqrt hpos
  exact (hlen.inv hne).smul hg

theorem levelProjectionContDiffAt {n : WithTop ℕ∞} {level : Point size → ℝ}
    {g : Point size → Point size} {x : Point size}
    (hl : ContDiffAt ℝ n (unitNormal level) x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun q => levelProjection level q (g q)) x := by
  have ht := tangentContDiffAt contDiffAt_id hg
  have key := ht.sub ((pairingContDiffAt ht hl).smul hl)
  exact key

theorem surfaceGradContDiffAt {graph : LevelGraph size} {field : Point size → ℝ} {point : Point size}
    (htube : point ∈ graph.tube) (hne : length (grad graph.defining point) ≠ 0)
    (hf : ContDiffAt ℝ 2 field point) :
    ContDiffAt ℝ 1 (graph.surfaceGrad field) point := by
  have hd : ContDiffAt ℝ ∞ graph.defining point :=
    graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds htube)
  have hn := (unitNormalContDiffAt hd hne).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)
  exact levelProjectionContDiffAt hn (gradOne hf)

/-- The second-order condition at a maximum along the graph, for the surface gradient. -/
theorem tangentialHessianNonpos {graph : LevelGraph size} {test : Point size → ℝ} {point : Point size}
    (hp : point ∈ graph.carrier) (hn : graph.positivePairing point)
    (htest : ContDiffAt ℝ 2 test point) (hmax : IsMaxOn test graph.carrier point)
    (hS : DifferentiableAt ℝ (graph.surfaceGrad test) point)
    (hzero : graph.surfaceGrad test point = 0)
    {w : Point size} (hw : IsCylTangent point w) (hwn : pairing w (unitNormal graph.defining point) = 0) :
    pairing (fderiv ℝ (graph.surfaceGrad test) point w) w ≤ 0 := by
  obtain ⟨γ, base, hd, cd, hc⟩ := carrier_curve hp hn hw hwn
  have hγ : Tendsto γ (𝓝 0) (𝓝 point) := base ▸ hd.continuousAt
  have hm : IsLocalMax (test ∘ γ) 0 := by
    filter_upwards [hc] with s hs
    simpa [Function.comp, base] using hmax hs
  have hcont : ContinuousAt (test ∘ γ) 0 := by
    have h0 : ContinuousAt test (γ 0) := by rw [base]; exact htest.continuousAt
    exact h0.comp hd.continuousAt
  have second := Cartan.RegularLevel.second_deriv_nonpos hm hcont
  have regular := cd.eventually (by norm_num)
  have regT := hγ.eventually (htest.eventually (by norm_num))
  have tubeE := hγ.eventually (graph.tube_open.mem_nhds hp.1)
  have hnorm : (fun s => inner ℝ (γ s).2 (γ s).2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [hc] with s hs
    simp [hs.2.1]
  have hflat : graph.defining ∘ γ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := hc.mono (fun _ h => h.2.2)
  have key : deriv (test ∘ γ) =ᶠ[𝓝 0] fun s => pairing (graph.surfaceGrad test (γ s)) (deriv γ s) := by
    filter_upwards [regular, regT, tubeE, hnorm.deriv, hflat.deriv] with s hreg htd htb hen hef
    have hdγ : HasDerivAt γ (deriv γ s) s := (hreg.differentiableAt (by norm_num)).hasDerivAt
    have tan : IsCylTangent (γ s) (deriv γ s) := by
      have hs := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt s hdγ
      have heq := (hs.inner ℝ hs).deriv
      change deriv (fun time => inner ℝ (γ time).2 (γ time).2) s = _ at heq
      simp only [deriv_const] at hen
      change _ = inner ℝ (γ s).2 (deriv γ s).2 + inner ℝ (deriv γ s).2 (γ s).2 at heq
      rw [real_inner_comm (deriv γ s).2] at heq
      unfold IsCylTangent
      rw [real_inner_comm (deriv γ s).2 (γ s).2]
      linarith
    have hdD : DifferentiableAt ℝ graph.defining (γ s) :=
      (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds htb)).differentiableAt (by simp)
    have orth : pairing (unitNormal graph.defining (γ s)) (deriv γ s) = 0 := by
      have h1 : deriv (graph.defining ∘ γ) s = fderiv ℝ graph.defining (γ s) (deriv γ s) :=
        (hdD.hasFDerivAt.comp_hasDerivAt s hdγ).deriv
      have h2 : pairing (grad graph.defining (γ s)) (deriv γ s) = 0 := by
        rw [dot_grad hdD tan, ← h1, hef]; simp
      simp [unitNormal, h2]
    have hdT : DifferentiableAt ℝ test (γ s) := htd.differentiableAt (by norm_num)
    have hchain : deriv (test ∘ γ) s = fderiv ℝ test (γ s) (deriv γ s) :=
      (hdT.hasFDerivAt.comp_hasDerivAt s hdγ).deriv
    rw [hchain, ← dot_grad hdT tan]
    simp only [LevelGraph.surfaceGrad, levelProjection, dot_sub_left, dot_smul_left, pairing_tangent tan]
    simp [orth]
  have hdS : HasDerivAt (fun s => graph.surfaceGrad test (γ s))
      (fderiv ℝ (graph.surfaceGrad test) point w) 0 :=
    hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd base.symm
  have hdc : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    ((cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hpair : HasDerivAt (fun s => pairing (graph.surfaceGrad test (γ s)) (deriv γ s))
      (pairing (fderiv ℝ (graph.surfaceGrad test) point w) (deriv γ 0) +
        pairing (graph.surfaceGrad test (γ 0)) (deriv (deriv γ) 0)) 0 := pairDeriv hdS hdc
  have z : ∀ v : Point size, pairing 0 v = 0 := fun v => by simp [pairing]
  rw [key.deriv_eq, hpair.deriv, base, hzero, hd.deriv, z, add_zero] at second
  exact second

def entryAt (graph : LevelGraph size) (field : Point size → ℝ) (q vec : Point size) : ℝ :=
  pairing (fderiv ℝ (graph.surfaceGrad field) q (levelProjection graph.defining q vec))
    (levelProjection graph.defining q vec)

def traceAt (graph : LevelGraph size) (field : Point size → ℝ) (q : Point size) : ℝ :=
  entryAt graph field q (1, 0) + ∑ index : Fin size, entryAt graph field q (0, EuclideanSpace.single index 1)

theorem driftLaplacianEq (graph : LevelGraph size) (drift : ℝ → ℝ) (field : Point size → ℝ)
    (q : Point size) :
    graph.driftLaplacian drift field q = traceAt graph field q + drift q.1 * (graph.surfaceGrad field q).1 :=
  rfl

theorem entryAtContinuousAt {graph : LevelGraph size} {field : Point size → ℝ} {point : Point size}
    (hS : ContDiffAt ℝ 1 (graph.surfaceGrad field) point)
    (hN : ContDiffAt ℝ 1 (unitNormal graph.defining) point) (vec : Point size) :
    ContinuousAt (fun q => entryAt graph field q vec) point := by
  have hP : ContinuousAt (fun q => levelProjection graph.defining q vec) point :=
    (levelProjectionContDiffAt (g := fun _ => vec) hN contDiffAt_const).continuousAt
  have hF : ContinuousAt (fderiv ℝ (graph.surfaceGrad field)) point :=
    (hS.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact pairingContinuousAt (hF.clm_apply hP) hP

theorem traceAtContinuousAt {graph : LevelGraph size} {field : Point size → ℝ} {point : Point size}
    (hS : ContDiffAt ℝ 1 (graph.surfaceGrad field) point)
    (hN : ContDiffAt ℝ 1 (unitNormal graph.defining) point) :
    ContinuousAt (traceAt graph field) point := by
  have hsum : ContinuousAt (fun q => ∑ index : Fin size,
      entryAt graph field q (0, EuclideanSpace.single index 1)) point :=
    tendsto_finsetSum _ (fun index _ => entryAtContinuousAt hS hN _)
  exact (entryAtContinuousAt hS hN _).add hsum

theorem traceAtNonpos {graph : LevelGraph size} {test : Point size → ℝ} {point : Point size}
    (hp : point ∈ graph.carrier) (hn : graph.positivePairing point)
    (htest : ContDiffAt ℝ 2 test point) (hmax : IsMaxOn test graph.carrier point)
    (hS : DifferentiableAt ℝ (graph.surfaceGrad test) point)
    (hzero : graph.surfaceGrad test point = 0) :
    traceAt graph test point ≤ 0 := by
  have hne := regularLevel_length_ne_zero hn
  have entry (vec : Point size) : entryAt graph test point vec ≤ 0 := by
    obtain ⟨h1, h2⟩ := regularLevel_projection_tangent hp.2.1 hne vec
    exact tangentialHessianNonpos hp hn htest hmax hS hzero h1 h2
  unfold traceAt
  have hsum := Finset.sum_nonpos (s := Finset.univ)
    (fun index (_ : index ∈ Finset.univ) => entry (0, EuclideanSpace.single index 1))
  linarith [entry (1, 0)]

theorem faceLimit {graph : LevelGraph size} {drift : ℝ → ℝ} {test lower : Point size → ℝ}
    {point v : Point size} {γ : ℝ → Point size} {L : ℝ}
    (hlower : ContinuousWithinAt lower graph.carrier point)
    (hbound : ∀ other ∈ graph.carrier, other.1 ≠ 0 → lower other ≤ graph.driftLaplacian drift test other)
    (hT : ContinuousAt (traceAt graph test) point)
    (base : γ 0 = point) (hd : HasDerivAt γ v 0) (hv : v.1 ≠ 0)
    (hc : ∀ᶠ s in 𝓝 0, γ s ∈ graph.carrier)
    (hL : Tendsto (fun s => drift (γ s).1 * (graph.surfaceGrad test (γ s)).1) (𝓝[≠] 0) (𝓝 L)) :
    lower point ≤ traceAt graph test point + L := by
  have hγ : Tendsto γ (𝓝 0) (𝓝 point) := base ▸ hd.continuousAt
  have hfst : HasDerivAt (fun s => (γ s).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (γ s).1 ≠ 0 := hfst.eventually_ne hv
  have hc' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), γ s ∈ graph.carrier := nhdsWithin_le_nhds hc
  have hineq : ∀ᶠ s in 𝓝[≠] (0 : ℝ), lower (γ s) ≤
      traceAt graph test (γ s) + drift (γ s).1 * (graph.surfaceGrad test (γ s)).1 := by
    filter_upwards [hne, hc'] with s h1 h2
    exact (hbound _ h2 h1).trans_eq (driftLaplacianEq _ _ _ _)
  have hlow : Tendsto (fun s => lower (γ s)) (𝓝[≠] 0) (𝓝 (lower point)) := by
    have hw : Tendsto γ (𝓝[≠] 0) (𝓝[graph.carrier] point) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ.mono_left nhdsWithin_le_nhds, hc'⟩
    exact hlower.tendsto.comp hw
  have htr : Tendsto (fun s => traceAt graph test (γ s)) (𝓝[≠] 0) (𝓝 (traceAt graph test point)) :=
    (hT.tendsto.comp hγ).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlow (htr.add hL) hineq

end Cartan.Proof.AngularGraphAxialMaximumTest

namespace Cartan.Proof

open Cartan.AngularCylinder Cartan.Proof.AngularGraphAxialMaximumTest

theorem angular_graph_axial_maximum_test : Cartan.Spec.angular_graph_axial_maximum_test := by
  intro size hsize graph drift test lower point hdrift hp hn hslope htest hlower hmax hbound
  have hne : length (grad graph.defining point) ≠ 0 := regularLevel_length_ne_zero hn
  have hlen : 0 < length (grad graph.defining point) := pairing_pos_regular hn
  have hdef : ContDiffAt ℝ ∞ graph.defining point :=
    graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds hp.1)
  have hN : ContDiffAt ℝ 1 (unitNormal graph.defining) point :=
    (unitNormalContDiffAt hdef hne).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)
  have hS : ContDiffAt ℝ 1 (graph.surfaceGrad test) point := surfaceGradContDiffAt hp.1 hne htest
  have hSd : DifferentiableAt ℝ (graph.surfaceGrad test) point := hS.differentiableAt (by norm_num)
  have hzero : graph.surfaceGrad test point = 0 :=
    (level_maximum_trace (drift := drift) hp hn htest (hmax.filter_mono inf_le_right)).1
  have htrace : traceAt graph test point ≤ 0 := traceAtNonpos hp hn htest hmax hSd hzero
  have hT : ContinuousAt (traceAt graph test) point := traceAtContinuousAt hS hN
  by_cases ht : point.1 = 0
  · rcases hdrift.2 with hreg | ⟨⟨residue, hres, hlim⟩, hrefl⟩
    · -- a drift regular at the face
      have hu : pairing (unitNormal graph.defining point) (unitNormal graph.defining point) = 1 :=
        normal_length_one hlen
      obtain ⟨hV1, hV2⟩ := regularLevel_projection_tangent hp.2.1 hne ((1, 0) : Point size)
      have hVfst : (levelProjection graph.defining point ((1, 0) : Point size)).1 ≠ 0 := by
        intro h0
        have hV : (levelProjection graph.defining point ((1, 0) : Point size)).1 =
            1 - (unitNormal graph.defining point).1 * (unitNormal graph.defining point).1 := by
          simp [levelProjection, tangent, pairing]
        have hν : (unitNormal graph.defining point).1 ^ 2 + ‖(unitNormal graph.defining point).2‖ ^ 2 = 1 := by
          rw [← dot_self]; exact hu
        have hν2 : (unitNormal graph.defining point).2 = 0 := by
          have hsq : ‖(unitNormal graph.defining point).2‖ ^ 2 = 0 := by nlinarith
          exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
        have hproj : (levelProjection graph.defining point (grad graph.distance point)).2 =
            (grad graph.distance point).2 := by
          show (tangent point (grad graph.distance point) -
            pairing (tangent point (grad graph.distance point)) (unitNormal graph.defining point) •
              unitNormal graph.defining point).2 = _
          rw [tangent_fixed (grad_mem hp.2.1 graph.distance)]
          simp [hν2]
        have h1 : ‖(grad graph.distance point).2‖ = 1 := graph.angular_unit point hp.1 hp.2.1
        have h2 := angular_le_length (levelProjection graph.defining point (grad graph.distance point))
        rw [hproj, h1] at h2
        have h3 : graph.slope point =
            length (levelProjection graph.defining point (grad graph.distance point)) := rfl
        linarith
      obtain ⟨γ, base, hd, cd, hc⟩ := carrier_curve hp hn hV1 hV2
      have hγ : Tendsto γ (𝓝 0) (𝓝 point) := base ▸ hd.continuousAt
      have hL : Tendsto (fun s => drift (γ s).1 * (graph.surfaceGrad test (γ s)).1) (𝓝[≠] 0)
          (𝓝 (drift 0 * 0)) := by
        have h1 : Tendsto (fun s => (γ s).1) (𝓝 0) (𝓝 0) := by
          have h := (continuous_fst.tendsto point).comp hγ
          rw [ht] at h
          exact h
        have h2 : Tendsto (fun s => drift (γ s).1) (𝓝 0) (𝓝 (drift 0)) :=
          hreg.continuousAt.tendsto.comp h1
        have h3 : Tendsto (fun s => (graph.surfaceGrad test (γ s)).1) (𝓝 0) (𝓝 0) := by
          have h := (continuous_fst.tendsto _).comp (hS.continuousAt.tendsto.comp hγ)
          rw [hzero, Prod.fst_zero] at h
          exact h
        exact (h2.mul h3).mono_left nhdsWithin_le_nhds
      have key := faceLimit hlower hbound hT base hd hVfst hc hL
      rw [mul_zero, add_zero] at key
      linarith
    · -- a reflected face with nonnegative residue
      have hface : fderiv ℝ graph.defining point (1, 0) = 0 := by
        have hdiff : DifferentiableAt ℝ graph.defining point := hdef.differentiableAt (by simp)
        have hpt : (((0 : ℝ), point.2) : Point size) = point := Prod.ext ht.symm rfl
        have hline : HasDerivAt (fun t : ℝ => ((t, point.2) : Point size)) ((1, 0) : Point size) 0 :=
          (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 point.2)
        have hneg : HasDerivAt (fun t : ℝ => ((-t, point.2) : Point size)) ((-1, 0) : Point size) 0 :=
          (hasDerivAt_neg 0).prodMk (hasDerivAt_const 0 point.2)
        have h1 : HasDerivAt (fun t : ℝ => graph.defining (t, point.2))
            (fderiv ℝ graph.defining point (1, 0)) 0 :=
          hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hpt.symm
        have h2 : HasDerivAt (fun t : ℝ => graph.defining (-t, point.2))
            (fderiv ℝ graph.defining point (-1, 0)) 0 :=
          hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hneg (Prod.ext (by simp [ht]) rfl)
        have hlt : Tendsto (fun t : ℝ => ((t, point.2) : Point size)) (𝓝 0) (𝓝 point) :=
          hpt ▸ hline.continuousAt
        have htube := hlt.eventually (graph.tube_open.mem_nhds hp.1)
        have heq : (fun t : ℝ => graph.defining (t, point.2)) =ᶠ[𝓝 0]
            (fun t => graph.defining (-t, point.2)) := by
          filter_upwards [htube] with t htt
          exact ((hrefl _ htt).2.2).symm
        have h3 := h2.congr_of_eventuallyEq heq
        have h4 := h1.unique h3
        have hm : ((-1, 0) : Point size) = -((1, 0) : Point size) := Prod.ext (by simp) (by simp)
        rw [hm, map_neg] at h4
        linarith
      have hν1 : (unitNormal graph.defining point).1 = 0 := by
        simp [unitNormal, grad, tangent, hface]
      have hw1 : IsCylTangent point ((1, 0) : Point size) := by simp [IsCylTangent]
      have hw2 : pairing ((1, 0) : Point size) (unitNormal graph.defining point) = 0 := by
        simp [pairing, hν1]
      obtain ⟨γ, base, hd, cd, hc⟩ := carrier_curve hp hn hw1 hw2
      have hH : (fderiv ℝ (graph.surfaceGrad test) point (1, 0)).1 ≤ 0 := by
        have h := tangentialHessianNonpos hp hn htest hmax hSd hzero hw1 hw2
        simpa [pairing] using h
      have hτ : HasDerivAt (fun s => (γ s).1) 1 0 := by
        have h : HasDerivAt (fun s => (γ s).1) ((1, 0) : Point size).1 0 :=
          (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt 0 hd
        exact h
      have hτ0 : (γ 0).1 = 0 := by rw [base, ht]
      have hh : HasDerivAt (fun s => (graph.surfaceGrad test (γ s)).1)
          (fderiv ℝ (graph.surfaceGrad test) point (1, 0)).1 0 := by
        have h1 : HasDerivAt (fun s => graph.surfaceGrad test (γ s))
            (fderiv ℝ (graph.surfaceGrad test) point (1, 0)) 0 :=
          hSd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd base.symm
        exact (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt 0 h1
      have hh0 : (graph.surfaceGrad test (γ 0)).1 = 0 := by rw [base, hzero]; rfl
      have hne' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (γ s).1 ≠ 0 := hτ.eventually_ne one_ne_zero
      have hslopeτ : Tendsto (fun s => s⁻¹ * (γ s).1) (𝓝[≠] 0) (𝓝 1) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp hτ
        simpa [hτ0] using h
      have hslopeh : Tendsto (fun s => s⁻¹ * (graph.surfaceGrad test (γ s)).1) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ (graph.surfaceGrad test) point (1, 0)).1) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp hh
        simpa [hh0] using h
      have hquot : Tendsto (fun s => (graph.surfaceGrad test (γ s)).1 / (γ s).1) (𝓝[≠] 0)
          (𝓝 ((fderiv ℝ (graph.surfaceGrad test) point (1, 0)).1 / 1)) := by
        refine (hslopeh.div hslopeτ one_ne_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_div_mul_left _ _ (inv_ne_zero hs)
      have hτlim : Tendsto (fun s => (γ s).1) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, hne'⟩
        have h : Tendsto (fun s => (γ s).1) (𝓝 0) (𝓝 0) := by
          have h' := hτ.continuousAt.tendsto
          rw [hτ0] at h'
          exact h'
        exact h.mono_left nhdsWithin_le_nhds
      have hres' : Tendsto (fun s => (γ s).1 * drift (γ s).1) (𝓝[≠] 0) (𝓝 residue) :=
        hlim.comp hτlim
      have hL : Tendsto (fun s => drift (γ s).1 * (graph.surfaceGrad test (γ s)).1) (𝓝[≠] 0)
          (𝓝 (residue * ((fderiv ℝ (graph.surfaceGrad test) point (1, 0)).1 / 1))) := by
        refine (hres'.mul hquot).congr' ?_
        filter_upwards [hne'] with s hs
        field_simp
      have key := faceLimit hlower hbound hT base hd (by norm_num) hc hL
      rw [div_one] at key
      nlinarith
  · have hdl : graph.driftLaplacian drift test point ≤ 0 := by
      rw [driftLaplacianEq, hzero, Prod.fst_zero, mul_zero, add_zero]
      exact htrace
    exact (hbound point hp ht).trans hdl

end Cartan.Proof
