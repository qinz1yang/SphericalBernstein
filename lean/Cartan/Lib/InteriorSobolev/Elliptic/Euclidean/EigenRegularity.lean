import Mathlib
import Cartan.Lib.InteriorSobolev.Integration.Measure.ContinuousRepresentative
import Cartan.Lib.InteriorSobolev.Sobolev.Euclidean.Embedding.Iterated
import Cartan.Lib.InteriorSobolev.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace ContDiff

namespace DeGiorgi
open Cartan.TraceRegularity.Analysis.Sobolev.Euclidean
open Cartan.TraceRegularity.Analysis.Sobolev.EuclideanIteratedEmbedding

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem exists_contDiffOn_rep {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hall : ∀ k : ℕ, ∀ V : Set E, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
      MemWkp k 2 u V) :
    ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  have hlocal : ∀ x ∈ Ω, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f =ᵐ[volume.restrict U] u := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hcl : closure (Metric.ball x (r / 2)) ⊆ Ω :=
      (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by linarith))).trans hsub
    have hcpt : IsCompact (closure (Metric.ball x (r / 2))) :=
      (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨f, hf, huf⟩ :=
      exists_contDiffOn_ae_eq_of_forall_memWkp_two
        Metric.isOpen_ball (fun k => hall k _ Metric.isOpen_ball hcpt hcl)
    exact ⟨Metric.ball x (r / 2), f, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
      (Metric.ball_subset_ball (by linarith)).trans hsub, hf, huf.symm⟩
  obtain ⟨v, hvc, hvu⟩ :=
    MeasureTheory.exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume
      (fun x hx => by
        obtain ⟨U, f, hU, hxU, hUΩ, hf, hfu⟩ := hlocal x hx
        exact ⟨U, f, hU, hxU, hUΩ, hf.continuousOn, hfu⟩)
  refine ⟨v, ?_, hvu.symm⟩
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, f, hU, hxU, hUΩ, hf, hfu⟩ := hlocal x hx
  have hvuU : v =ᵐ[volume.restrict U] u :=
    hvu.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hUΩ le_rfl))
  have heq : EqOn v f U := Measure.eqOn_open_of_ae_eq
    (hvuU.trans hfu.symm) hU
    (hvc.mono hUΩ) hf.continuousOn
  exact ⟨U, hU, hxU, (hf.mono inter_subset_right).congr (fun y hy => heq hy.2)⟩

end DeGiorgi
