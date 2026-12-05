import Cartan.Lib.OffBindingGraphBoxes

noncomputable section

open Set Metric Filter Topology Function
open scoped ContDiff

namespace Cartan.OffBindingBoxWindows

open OffBindingGraphBoxes FoldedGateSheetLimits FoldedGateImages

abbrev band := Ioo (-2 : ℝ) 2

structure Chart (dim : ℕ) where
  place : Vec (dim+4) × ℝ → Vec (dim+6)
  read : Vec (dim+6) → Vec (dim+4) × ℝ
  region : Set (Vec (dim+6))
  opened : IsOpen region
  smooth : ∀ site, site.2 ∈ band → ContDiffAt ℝ ∞ place site
  reg : ∀ point ∈ region, ContDiffAt ℝ ∞ read point
  unit : ∀ site, site.2 ∈ band → ‖place site‖ = 1
  left : ∀ site, site.2 ∈ band → place site ∈ region ∧ read (place site) = site
  right : ∀ point : Sphere (dim+5), point.val ∈ region → (read point.val).2 ∈ band ∧ place (read point.val) = point.val

private theorem rank_of_reader {Base Amb : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] {place : Base → Amb} {read : Amb → Base}
    {base : Base} (reg : ContDiffAt ℝ ∞ place base) (reg' : ContDiffAt ℝ ∞ read (place base))
    (left : read ∘ place =ᶠ[𝓝 base] id) : Injective (fderiv ℝ place base) := by
  have eqn := ((reg'.differentiableAt (by simp)).hasFDerivAt.comp base
    (reg.differentiableAt (by simp)).hasFDerivAt).unique ((hasFDerivAt_id base).congr_of_eventuallyEq left)
  intro first second equal
  exact (DFunLike.congr_fun eqn first).symm.trans ((congrArg (fderiv ℝ read (place base)) equal).trans
    (DFunLike.congr_fun eqn second))

def Chart.box {dim : ℕ} (chart : Chart dim) : SphereBox dim where
  place := chart.place
  smooth := fun site hs => (chart.smooth site hs.2).contDiffWithinAt
  unit := fun site hs => chart.unit site hs.2
  rank := by
    intro site hs
    apply rank_of_reader (read := chart.read) (chart.smooth site hs.2) (chart.reg _ (chart.left site hs.2).1)
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hs.2] with other ho
    exact (chart.left other ho).2
  injective := fun first hf second hs equal => (chart.left first hf.2).2.symm.trans
    ((congrArg chart.read equal).trans (chart.left second hs.2).2)

def Chart.neighborhood {dim : ℕ} (chart : Chart dim) (radius : ℝ) : Set (Vec (dim+6)) :=
  {point | point ∈ chart.region ∧ (chart.read point).1 ∈ ball 0 radius}

theorem Chart.neighborhood_open {dim : ℕ} (chart : Chart dim) (radius : ℝ) : IsOpen (chart.neighborhood radius) := by
  apply isOpen_iff_mem_nhds.mpr
  intro point member
  exact inter_mem (chart.opened.mem_nhds member.1)
    ((chart.reg _ member.1).continuousAt.fst.preimage_mem_nhds (isOpen_ball.mem_nhds member.2))

theorem Chart.exists_coordinate {dim : ℕ} (chart : Chart dim) :
    ∃ coordinate : Vec (dim+6) → Vec (dim+4), ContDiff ℝ ∞ coordinate ∧
      ∀ base ∈ closedBall 0 3, ∀ amp : ℝ, |amp| ≤ 1 → coordinate (chart.place (base,amp)) = base := by
  let rectangle := closedBall (0 : Vec (dim+4)) 3 ×ˢ Icc (-1 : ℝ) 1
  let compactSet := chart.place '' rectangle
  have bandMem {site : Vec (dim+4) × ℝ} (member : site ∈ rectangle) : site.2 ∈ band :=
    ⟨lt_of_lt_of_le (by norm_num) member.2.1, lt_of_le_of_lt member.2.2 (by norm_num)⟩
  have compact : IsCompact compactSet := ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (fun site hs => (chart.smooth site (bandMem hs)).continuousAt.continuousWithinAt)
  have inside : compactSet ⊆ chart.region := by
    rintro _ ⟨site, hs, rfl⟩
    exact (chart.left site (bandMem hs)).1
  obtain ⟨hood, opened, covers, sub⟩ := compact.exists_isOpen_closure_subset (chart.opened.mem_nhdsSet.mpr inside)
  obtain ⟨cut, reg, _, supp, ones⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) opened compact.isClosed covers
  refine ⟨fun point => cut point • (chart.read point).1, contDiff_iff_contDiffAt.mpr (fun point => ?_), ?_⟩
  · by_cases member : point ∈ closure hood
    · exact reg.contDiffAt.smul (chart.reg _ (sub member)).fst
    · have outside : point ∉ tsupport cut := by simpa only [tsupport, supp] using member
      apply (contDiffAt_const (c := (0 : Vec (dim+4)))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with other eqn
      simp [eqn]
  · intro base hb amp ha
    have site : (base,amp) ∈ rectangle := ⟨hb, abs_le.mp ha⟩
    simp only [(ones _).mp (mem_image_of_mem _ site), one_smul, (chart.left _ (bandMem site)).2]

theorem Chart.graph_window {dim : ℕ} (chart : Chart dim) : ∃ window : Window dim,
    window.region = chart.neighborhood 1 ∧ ∀ (surface : Surface dim) (height : Vec (dim+4) → ℝ) (bound : ℝ),
      ContDiffOn ℝ ∞ height (ball 0 3) → (∀ base ∈ ball 0 3, |height base| ≤ 1) →
      (∀ base ∈ ball 0 3, ‖gradient height base‖ ≤ bound) →
      (∀ base ∈ ball 0 3, ∀ amp ∈ band, chart.place (base,amp) ∈ Round.inSpace (surface : Set _) ↔ amp = height base) →
      chart.box.GraphOn surface height bound ∧ window.Presents surface (chart.box.sheet height) := by
  obtain ⟨coord, coordReg, reads⟩ := chart.exists_coordinate
  let window : Window dim := ⟨chart.neighborhood 1, chart.neighborhood_open _, coord, coordReg⟩
  refine ⟨window, rfl, ?_⟩
  intro surface height bound smooth size slope graph
  let sheet := chart.box.sheet height
  have bandAt {base} (member : base ∈ ball 0 3) : height base ∈ band := by
    have pair := abs_le.mp (size base member)
    exact ⟨by linarith [pair.1], by linarith [pair.2]⟩
  have reg {base} (member : base ∈ ball 0 3) : ContDiffAt ℝ ∞ sheet base :=
    (chart.smooth (base,height base) (bandAt member)).comp base
      (contDiffAt_id.prodMk (smooth.contDiffAt (isOpen_ball.mem_nhds member)))
  have memberAt {base} (hb : base ∈ ball 0 3) := (graph base hb (height base) (bandAt hb)).mpr rfl
  have readAt {base} (hb : base ∈ ball 0 3) : coord (sheet base) = base :=
    reads base (ball_subset_closedBall hb) (height base) (size base hb)
  have cover {radius : ℝ} (le : radius ≤ 3) {point : Vec (dim+6)}
      (inside : point ∈ Round.inSpace (surface : Set _) ∩ chart.neighborhood radius) :
      point ∈ sheet '' ball 0 radius := by
    obtain ⟨hit, region, hb⟩ := inside
    obtain ⟨query, member, rfl⟩ := hit
    obtain ⟨ha, fixes⟩ := chart.right query region
    have onSurface : chart.place (chart.read query.val) ∈ Round.inSpace (surface : Set _) := ⟨query, member, fixes.symm⟩
    have level := (graph _ (ball_subset_ball le hb) _ ha).mp onSurface
    exact ⟨_, hb, (congrArg (fun amp => chart.place ((chart.read query.val).1, amp)) level.symm).trans fixes⟩
  have patch : Round.ParametrizesOn (Round.inSpace (surface : Set _)) sheet (ball 0 3) := by
    refine ⟨isOpen_ball, fun _ hb => (reg hb).contDiffWithinAt, ?_, ?_, chart.neighborhood 3, chart.neighborhood_open 3, ?_⟩
    · intro base hb
      exact rank_of_reader (read := coord) (reg hb) coordReg.contDiffAt (eventually_of_mem (isOpen_ball.mem_nhds hb) (fun _ => readAt))
    · apply Topology.IsEmbedding.of_comp (continuous_iff_continuousAt.mpr fun base => (reg base.property).continuousAt.comp continuous_subtype_val.continuousAt) coordReg.continuous
      convert (Topology.IsEmbedding.subtypeVal (p := fun base : Vec (dim+4) => base ∈ ball 0 3)) using 1
      exact funext fun base => readAt base.property
    · apply Subset.antisymm _ (fun _ => cover le_rfl)
      rintro _ ⟨base, hb, rfl⟩
      have data := chart.left (base,height base) (bandAt hb)
      exact ⟨memberAt hb, data.1, (congrArg Prod.fst data.2) ▸ hb⟩
  refine ⟨⟨smooth,size,slope,patch,graph⟩, fun _ hb => (reg (ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hb)).contDiffWithinAt, ?_, ?_⟩
  · intro base hb
    have inside := ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hb
    exact ⟨memberAt inside, readAt inside⟩
  · intro point hp
    exact image_mono ball_subset_closedBall (cover (by norm_num : (1:ℝ) ≤ 3) hp)

end Cartan.OffBindingBoxWindows
