import Cartan.Lib.RoundNormalAreaCoordinates
import Cartan.Lib.NormalTubeAmbient

noncomputable section

open Set Filter Topology Cartan.Round Cartan.NormalTube
open scoped ContDiff

namespace Cartan.RoundAreaTransport

variable {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
  {normal : Space (dim + 2) → Space (dim + 2)} {height : Space (dim + 2) → ℝ} {radius : ℝ}

def displace {amb : ℕ} (normal : Space amb → Space amb) (height : Space amb → ℝ)
    (point : Space amb) : Space amb := normalPoint point (normal point) (height point)

theorem smoothAlong_displace (hn : UnitNormal dim (inSpace surface) normal)
    (hh : SmoothAlong dim (inSpace surface) height) :
    SmoothAlong dim (inSpace surface) (displace normal height) := by
  intro point patch hp
  have hnormal := hn.1 _ _ hp
  have hheight := hh _ _ hp
  obtain ⟨_, dom, hb, hparam⟩ := hp
  exact contDiffAt_normalPoint (hparam.2.1.contDiffAt (hparam.1.mem_nhds hb)) hnormal hheight

theorem eventually_small_height {speed : Space (dim + 2) → ℝ} (hs : ClosedSurface dim surface)
    (hn : UnitNormal dim (inSpace surface) normal) (hu : SmoothAlong dim (inSpace surface) speed)
    (hr : 0 < radius) : ∀ᶠ time : ℝ in 𝓝 0, ∀ point ∈ inSpace surface, |time * speed point| < radius := by
  have hc : ContinuousOn speed (inSpace surface) := continuousOn_of_chartwise hs.2.2
    (fun _ => sphere_of_mem) hn (fun patch hp => (hu _ patch hp).continuousAt)
  have hcompact : IsCompact (inSpace surface) := hs.2.1.image continuous_subtype_val
  obtain ⟨bound, hb⟩ := hcompact.exists_bound_of_continuousOn (f := speed) hc
  let scale := max bound 1
  have hscale : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hscale)] with time ht point hp
  have ht' : |time| < radius / scale := by simpa [Real.dist_eq] using ht
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((hb point hp).trans (le_max_left _ _)) (abs_nonneg time)).trans_lt
    ((lt_div_iff₀ hscale).mp ht')

theorem displace_closedEmbedding (tube : TubeData surface normal radius) (hs : ClosedSurface dim surface)
    (hn : UnitNormal dim (inSpace surface) normal) (hh : SmoothAlong dim (inSpace surface) height)
    (hsmall : ∀ point ∈ inSpace surface, |height point| < radius) :
    IsClosedEmbedding (fun point : inSpace surface => displace normal height point.val) := by
  let : CompactSpace (inSpace surface) := isCompact_iff_compactSpace.mp tube.compact
  have hc := continuousOn_of_chartwise hs.2.2 tube.sphere hn
    (fun patch hp => (smoothAlong_displace hn hh _ patch hp).continuousAt)
  apply (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
  intro p₁ p₂ heq
  exact Subtype.ext (tube.uniq _ p₁.2 _ p₂.2 _ _ (hsmall _ p₁.2) (hsmall _ p₂.2) heq).1

theorem displace_chart_injective (tube : TubeData surface normal radius)
    (hh : SmoothAlong dim (inSpace surface) height)
    (hsmall : ∀ point ∈ inSpace surface, |height point| < radius)
    {chart : Space dim → Space (dim + 2)} {dom : Set (Space dim)}
    (hc : IsNormalChart (inSpace surface) normal chart dom) {base : Space dim} (hb : base ∈ dom) :
    Function.Injective (fderiv ℝ (displace normal height ∘ chart) base) := by
  let moved := displace normal height ∘ chart
  have hsm := smoothAlong_displace hc.unit hh
  have hm : ContDiffAt ℝ ∞ moved base := hc.contDiffAt_comp hsm hb
  obtain ⟨other, region, hopen, hmem, hinv, hrep⟩ :=
    tube.loc radius tube.pos le_rfl (chart base) (hc.mem hb) _ (hsmall _ (hc.mem hb))
  have hrepAt (val : Space dim) (hv : val ∈ dom) (hmv : moved val ∈ region) :=
    hrep (moved val) hmv (tube.norm_normalPoint (hc.mem hv) _)
  let foot := fun pt => other.X (other.G pt).1
  have hfoot : ContDiffAt ℝ ∞ foot (moved base) :=
    (other.chart.contDiffAt_X (other.ball_sub (hrepAt base hb hmem).1)).comp (moved base)
      (contDiffAt_fst.comp (moved base) (hinv.contDiffAt (hopen.mem_nhds hmem)))
  have heq : (foot ∘ moved) =ᶠ[𝓝 base] chart := by
    filter_upwards [hc.eventually_mem hb, hm.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with val hv hmv
    obtain ⟨hball, hheight, hinverse⟩ := hrepAt val hv hmv
    exact (tube.uniq _ (other.chart.mem (other.ball_sub hball)) _ (hc.mem hv) _ _
      hheight (hsmall _ (hc.mem hv)) hinverse.symm).1
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hfoot.differentiableAt (by simp)) (hm.differentiableAt (by simp))] at hd
  intro vec₁ vec₂ heqv
  apply hc.injective_fderiv hb
  rw [← hd]
  exact congrArg (fderiv ℝ foot (moved base)) heqv

theorem displace_image (tube : TubeData surface normal radius) :
    inSpace (graph surface normal height) = displace normal height '' inSpace surface := by
  ext point
  constructor
  · rintro ⟨curr, hcurr, rfl⟩
    exact hcurr
  · rintro ⟨curr, hcurr, rfl⟩
    have hsph : displace normal height curr ∈ Metric.sphere (0 : Space (dim + 2)) 1 :=
      mem_sphere_zero_iff_norm.mpr (tube.norm_normalPoint hcurr _)
    exact ⟨⟨_, hsph⟩, ⟨curr, hcurr, rfl⟩, rfl⟩

end Cartan.RoundAreaTransport
