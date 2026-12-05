import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.RoundPatchFieldExtension
import Cartan.Lib.LocalHolderJetCalculus

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SignedHolderCutoffRegularity

open SignedNormalHolderChart PhysicalHolderJetBounds DivergenceJets

variable {dim order : ℕ} {surface : Set (Sphere (dim + 5))} (collar : Collar dim surface)

theorem rep_smooth_of_smoothAlong (regular : Round.Regular (dim + 4) (Round.inSpace surface))
    (height : collar.sections order)
    (smooth : Round.SmoothAlong (dim + 4) (Round.inSpace surface) (collar.rep height)) :
    ContDiff ℝ ∞ (collar.rep height) := by
  have fixed := height.property.2
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases member : point ∈ tsupport collar.cutoff
  · have inside := collar.inside member
    have maps : ∀ᶠ loc in 𝓝 point, collar.foot loc ∈ Round.inSpace surface :=
      (collar.openRegion.eventually_mem inside).mono fun _ here => collar.maps here
    have tend : Tendsto collar.foot (𝓝 point) (𝓝[Round.inSpace surface] (collar.foot point)) :=
      tendsto_nhdsWithin_iff.mpr ⟨collar.footSmooth.continuous.continuousAt, maps⟩
    obtain ⟨patch, atFoot⟩ := regular _ (collar.maps inside)
    obtain ⟨extension, extensionReg, agrees⟩ := PatchFieldExtension.exists_smooth_extension atFoot (smooth _ _ atFoot)
    apply (collar.cutoffSmooth.contDiffAt.mul (extensionReg.comp point collar.footSmooth.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [agrees.comp_tendsto tend] with loc same
    exact (fixed loc).trans (congrArg (collar.cutoff loc * ·) same.symm)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with loc zero
    exact (fixed loc).trans (by rw [show collar.cutoff loc = 0 from zero, zero_mul])

theorem rep_comp_localHolder (height : collar.sections order) {size : ℕ}
    {domain : Set (Vec size)} {chart : Vec size → Vec (dim + 6)} (opened : IsOpen domain)
    (chartReg : ContDiffOn ℝ ∞ chart domain) :
    LocalHolder order (1 / 8) (collar.rep height ∘ chart) domain := by
  have bounds := jetBound_norm height.val
  have ambient : LocalHolder order (1 / 8) (collar.rep height) univ :=
    ⟨bounds.regular, fun _ _ sub => ⟨_, fun x hx y hy => bounds.holder x (sub hx) y (sub hy)⟩⟩
  have localChart : LocalHolder order (1 / 8) chart domain :=
    localHolder_of_succ opened (by norm_num) (by norm_num) (chartReg.of_le (by simp))
  exact DifferentialGeometry.Analysis.Schauder.isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _
    (by norm_num) (by norm_num) opened isOpen_univ (mapsTo_univ ..) (Or.inr (Or.inl (chartReg.of_le (by simp))))
    localChart.1 localChart.2 ambient.1 ambient.2

end Cartan.SignedHolderCutoffRegularity
