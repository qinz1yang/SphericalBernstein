import Cartan.Lib.PhysicalTubeFootDistortion

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace Cartan.PhysicalRayAreaDomination

open PhysicalChordGauge PhysicalDistanceBochnerForms PhysicalDistanceHomotopy
open PhysicalSlabGaugeSamples PhysicalTubeRayVariation PhysicalTubeFootDistortion ChordHeatAreaCalculus

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {distance height : Height dim}

def forward (field offset : Height dim) (base : Vec (dim + 6)) :=
  Round.normalPoint base (gradient field base) (offset base)

theorem forward_regular (coord : TubeCoordinate dim center normal distance) (regular : ContDiff ℝ 2 height) :
    ContDiff ℝ 2 (forward distance height) := (regular.cos.smul contDiff_id).add
      (regular.sin.smul (gradient_regular coord.1))

theorem grad_zero (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    gradient distance base = normal base := by
  simpa [Round.normalPoint, Round.normalDirection] using (coord.2 base member 0 (by norm_num)).2

theorem forward_plot (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)} (member : base ∈ baseSet dim center) :
    forward distance height base = plot normal height base := by simp [forward, plot, grad_zero coord member]

theorem forward_image (tube : PhysicalSignedTube.SignedTube dim center normal) (coord : TubeCoordinate dim center normal distance) :
    forward distance height '' baseSet dim center = graphSet dim center normal height := by
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube height]
  exact image_congr fun _ mem => forward_plot coord mem

theorem foot_maps (tube : PhysicalSignedTube.SignedTube dim center normal) (coord : TubeCoordinate dim center normal distance)
    (short : ∀ base ∈ baseSet dim center, |height base| < 1 / 4096) :
    MapsTo (footMap distance) (graphSet dim center normal height) (baseSet dim center) := by
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube height]
  rintro _ ⟨base, mem, rfl⟩
  rwa [foot_plot coord mem (short base mem)]

theorem local_area (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (coord : TubeCoordinate dim center normal distance) (leaf : LeafBounds dim center normal distance)
    (regular : ContDiff ℝ 2 height) (short : ∀ base ∈ baseSet dim center, |height base| ≤ 1 / 320000)
    {base : Vec (dim+6)} (member : base ∈ baseSet dim center) :
    let point := plot normal height base
    let centerMass := areaMeasure (halfDim dim) (baseSet dim center)
    let graphMass := areaMeasure (halfDim dim) (graphSet dim center normal height)
    ∃ radius > 0, (centerMass.map (forward distance height)).restrict (ball point radius) ≤
      (3 / 2 : ℝ≥0) • graphMass.restrict (ball point radius) := by
  let point := plot normal height base
  let graph := graphSet dim center normal height
  let centerSet := baseSet dim center
  let move := forward distance height
  obtain ⟨radius, pos, lip⟩ := local_lipschitz tube coord leaf member (short base member)
  have inverse (site) (hs : site ∈ centerSet) : extension distance (move site) = site := by
    rw [show move site = _ from forward_plot coord hs]
    exact extension_plot tube coord hs (lt_of_le_of_lt (short site hs) (by norm_num))
  have imageEq : move '' centerSet = graph := forward_image tube coord
  have moveMeas := (forward_regular coord regular).continuous.measurable
  refine ⟨radius, pos, Measure.le_iff.mpr ?_⟩
  intro region measurable
  let piece := (region ∩ ball point radius) ∩ graph
  have footprint : extension distance '' piece = move ⁻¹' (region ∩ ball point radius) ∩ centerSet := by
    ext site
    constructor
    · rintro ⟨target, ⟨inside, onGraph⟩, rfl⟩
      obtain ⟨site, ons, rfl⟩ := imageEq.symm ▸ onGraph
      rw [inverse site ons]
      exact ⟨inside, ons⟩
    · rintro ⟨inside, ons⟩
      exact ⟨move site, ⟨inside, imageEq ▸ mem_image_of_mem move ons⟩, inverse site ons⟩
  let degree := 2 * halfDim dim
  have coeff : ((101 / 100 : ℝ≥0) : ℝ≥0∞) ^ (degree : ℝ) ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.rpow_natCast]
    have realBound : (101 / 100 : ℝ) ^ degree ≤ 3 / 2 := by rcases small with rfl | rfl <;> norm_num [degree, halfDim]
    have bound : (101 / 100 : ℝ≥0) ^ degree ≤ 3 / 2 := by exact_mod_cast realBound
    exact_mod_cast bound
  have distortion := (lip.mono (show piece ⊆ ball point radius from fun _ hs => hs.1.2)).hausdorffMeasure_image_le
    (Nat.cast_nonneg (α := ℝ) degree)
  have measureBound := distortion.trans (mul_le_mul_left coeff (μH[(degree : ℝ)] piece))
  change ((areaMeasure (halfDim dim) centerSet).map move).restrict (ball point radius) region ≤
    ((3 / 2 : ℝ≥0) • (areaMeasure (halfDim dim) graph).restrict (ball point radius)) region
  rw [Measure.restrict_apply measurable, Measure.map_apply moveMeas (measurable.inter isOpen_ball.measurableSet),
    Measure.smul_apply, Measure.restrict_apply measurable]
  simp only [areaMeasure, Measure.smul_apply, Measure.restrict_apply (moveMeas (measurable.inter isOpen_ball.measurableSet)),
    Measure.restrict_apply (measurable.inter isOpen_ball.measurableSet), ENNReal.smul_def, smul_eq_mul]
  rw [footprint] at measureBound
  change _ * μH[(degree : ℝ)] (move ⁻¹' _ ∩ centerSet) ≤ _ * (_ * μH[(degree : ℝ)] piece)
  rw [mul_left_comm]
  exact mul_le_mul_right measureBound _

end Cartan.PhysicalRayAreaDomination
