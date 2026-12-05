import Cartan.Lib.RoundPerturbation
import Cartan.Lib.RoundChartAlgebra

/-!
Smooth families of maps of the round sphere and ambient smooth maps: ambient extension of a
jointly smooth family of sphere maps, and sphere diffeomorphisms induced by norm-preserving
small perturbations of the identity.
-/

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.RoundVar

open Cartan.Round

variable {m : ℕ}

instance factFinrankSpace (m : ℕ) : Fact (Module.finrank ℝ (Space (m + 1)) = m + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Normalization onto the unit sphere (junk value at the origin). -/
def nrm (y : Space (m + 1)) : Cartan.Sphere m :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩

theorem nrm_val_of_ne {y : Space (m + 1)} (h : y ≠ 0) : (nrm y : Space (m + 1)) = ‖y‖⁻¹ • y := by
  simp [nrm, h]

theorem nrm_of_norm_one {y : Space (m + 1)} (h : ‖y‖ = 1) : (nrm y : Space (m + 1)) = y := by
  have hy : y ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  rw [nrm_val_of_ne hy, h, inv_one, one_smul]

theorem nrm_sphere (x : Cartan.Sphere m) : nrm (x : Space (m + 1)) = x := by
  apply Subtype.ext
  exact nrm_of_norm_one (by simpa using x.property)

theorem contDiffAt_sphere_family {Φ : ℝ × Cartan.Sphere m → Cartan.Sphere m}
    (hΦ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (𝓡 m) ∞ Φ) {q : ℝ × Space (m + 1)} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Space (m + 1) => (Φ (q.1, nrm q.2) : Space (m + 1))) q := by
  let U : TopologicalSpace.Opens (ℝ × Space (m + 1)) :=
    ⟨{q | q.2 ≠ 0}, isClosed_singleton.isOpen_compl.preimage continuous_snd⟩
  have hmem : ∀ x : U, ‖x.1.2‖⁻¹ • x.1.2 ∈ sphere (0 : Space (m + 1)) 1 := by
    intro x
    have : x.1.2 ≠ 0 := x.2
    simp [norm_smul, this]
  have hf : ContMDiff 𝓘(ℝ, ℝ × Space (m + 1)) 𝓘(ℝ, Space (m + 1)) ∞
      (fun x : U => ‖x.1.2‖⁻¹ • x.1.2) := by
    intro x
    rw [contMDiffAt_subtype_iff (f := fun q : ℝ × Space (m + 1) => ‖q.2‖⁻¹ • q.2)]
    rw [contMDiffAt_iff_contDiffAt]
    have hx : x.1.2 ≠ 0 := x.2
    exact ((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_snd
  have h2 : ContMDiff 𝓘(ℝ, ℝ × Space (m + 1)) (𝓡 m) ∞
      (Set.codRestrict (fun x : U => ‖x.1.2‖⁻¹ • x.1.2) _ hmem) :=
    hf.codRestrict_sphere hmem
  have h1 : ContMDiff 𝓘(ℝ, ℝ × Space (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun x : U => x.1.1) :=
    (contDiff_fst.contMDiff).comp contMDiff_subtype_val
  have hg := h1.prodMk h2
  have hcomp := contMDiff_coe_sphere.comp (hΦ.comp hg)
  have heq : (fun x : U => (Φ (x.1.1, nrm x.1.2) : Space (m + 1))) =
      ((↑) : Cartan.Sphere m → Space (m + 1)) ∘ Φ ∘
        (fun x : U => (x.1.1, Set.codRestrict (fun x : U => ‖x.1.2‖⁻¹ • x.1.2) _ hmem x)) := by
    funext x
    have hx : x.1.2 ≠ 0 := x.2
    simp only [Function.comp_apply]
    congr 3
    apply Subtype.ext
    simp [nrm_val_of_ne hx]
  have := hcomp (⟨q, hq⟩ : U)
  rw [← heq] at this
  rw [contMDiffAt_subtype_iff (f := fun q : ℝ × Space (m + 1) => (Φ (q.1, nrm q.2) : Space (m + 1)))]
    at this
  exact contMDiffAt_iff_contDiffAt.1 this

end Cartan.RoundVar
