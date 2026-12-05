import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Cartan.TraceRegularity
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_finset_sum
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k p (F a) Ω) :
    MemWkp (d := d) k p (fun x => ∑ a ∈ S, F a x) Ω := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := d) hp hΩ
  | insert a S ha ih =>
      have hF_a : MemWkp (d := d) k p (F a) Ω :=
        hF a (Finset.mem_insert_self a S)
      have hF_S : ∀ b ∈ S, MemWkp (d := d) k p (F b) Ω :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have h_sum : MemWkp (d := d) k p (fun x => ∑ b ∈ S, F b x) Ω := ih hF_S
      have h_add := MemWkp.add (d := d) hp hΩ hF_a h_sum
      have h_eq :
          (fun x => F a x + ∑ b ∈ S, F b x) =
            (fun x => ∑ b ∈ insert a S, F b x) := by
        funext x
        rw [Finset.sum_insert ha]
      rwa [h_eq] at h_add

end Euclidean
end Sobolev
end Analysis
end Cartan.TraceRegularity

end
