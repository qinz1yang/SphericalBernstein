import Cartan.Lib.FoldedOuterMeridian

noncomputable section

open Set

namespace Cartan.FoldedOuterRootCalculus

abbrev Point := (ℝ × ℝ) × ℝ

def site (logq label amount : ℝ) : Point := ((Real.exp logq, label), amount)

def rootTrace (zone : Set ℝ) (height : Field ℝ) : Set Point :=
  closure ((fun pair : ℝ × ℝ => site pair.1 pair.2 (height pair.1 pair.2)) ''
    (zone ×ˢ SharpContinuation.labels))

theorem mem_rootTrace {zone : Set ℝ} (height : Field ℝ) {logq label : ℝ}
    (inside : logq ∈ zone) (valid : label ∈ SharpContinuation.labels) :
    site logq label (height logq label) ∈ rootTrace zone height :=
  subset_closure ⟨(logq, label), ⟨inside, valid⟩, rfl⟩

theorem dist_site (logq label amount other : ℝ) :
    dist (site logq label amount) (site logq label other) = |amount - other| := by
  simp [site, Prod.dist_eq, Real.dist_eq]

theorem positive_mem_labels {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    label ∈ SharpContinuation.labels :=
  ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩

theorem open_logZone {dim : ℕ} (large : 8 ≤ dim) (cut : ℝ) :
    IsOpen (FoldedOuterMeridian.logZone dim cut) := by
  have one_lt : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < SharpContinuation.parameter dim := div_pos (by norm_num) (sub_pos.mpr one_lt)
  have denom : ∀ time : ℝ, SharpContinuation.parameter dim + Real.exp (2 * time) ≠ 0 :=
    fun time => (add_pos positive (Real.exp_pos (2 * time))).ne'
  apply isOpen_Ioi.preimage
  unfold FoldedBindingCollar.radiusAt
  fun_prop (disch := assumption)

def vertical {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (field : Point → target) (point : Point) : target := fderiv ℝ field point ((0, 0), 1)

def rootSlope (field : Point → ℝ) (point : Point) (axis : Fin 2) : ℝ :=
  -(fderiv ℝ field point (if axis = 0 then ((1, 0), 0) else ((0, 1), 0))) / vertical field point

def residual {amb : ℕ} (distance : Point → ℝ) (foot : Point → Vec amb)
    (offset : Vec amb → ℝ) (point : Point) : ℝ := distance point - offset (foot point)

structure RayCoordinates (dim : ℕ) (sectionMap : Field (Vec 4)) (axis : Vec dim)
    (ray : Point → Vec (dim + 6)) (source : Set Point) : Prop where
  unitAxis : ‖axis‖ = 1
  openSource : IsOpen source
  covers : ∀ point : Point, point.1.2 ∈ SharpContinuation.labels → |point.2| < 1 / 2 ^ 18 → point ∈ source
  buffered : ∀ point ∈ source, |point.2| < 1 / 2 ^ 18
  smooth : ContDiffOn ℝ Round.smoothOrder ray source
  unitRay : ∀ point ∈ source, ‖ray point‖ = 1
  sample : ∀ logq label, label ∈ SharpContinuation.labels → ∀ amount,
    ray (site logq label amount) = Folded.meridianPoint axis
      (FoldedAngularSpliceAssembly.sample (SharpContinuation.parameter dim) sectionMap logq label amount)
  orbit : ∀ surface : Set (Sphere (dim + 5)), invariant surface →
    ∀ logq label, label ∈ SharpContinuation.labels → ∀ amount,
      (FoldedOuterMeridian.rayOrbit dim sectionMap logq label amount ∩ surface).Nonempty ↔
        ray (site logq label amount) ∈ Round.inSpace surface

structure TubePullback (dim : ℕ) (base : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (ray : Point → Vec (dim + 6))
    (trace source domain : Set Point) (distance : Point → ℝ) (foot : Point → Vec (dim + 6))
    (width : ℝ) : Prop where
  openDomain : IsOpen domain
  covers : trace ⊆ domain
  withinSource : domain ⊆ source
  smoothDistance : ContDiffOn ℝ Round.smoothOrder distance domain
  smoothFoot : ContDiffOn ℝ Round.smoothOrder foot domain
  footMem : ∀ point ∈ domain, foot point ∈ Round.inSpace base
  oldRoot : ∀ point ∈ trace, distance point = 0 ∧ vertical distance point ≠ 0
  graph : ∀ offset : Vec (dim + 6) → ℝ, FoldedGateNormalChart.SmallJet dim base 2 width offset →
    ∀ point ∈ domain, ray point ∈ Round.inSpace (Round.graph base normal offset) ↔
      residual distance foot offset point = 0

def SimpleRootOn (zone labelSet : Set ℝ) (height : Field ℝ) (domain : Set Point)
    (equation : Point → ℝ) : Prop :=
  ∀ logq ∈ zone, ∀ label ∈ labelSet, let point := site logq label (height logq label)
    point ∈ domain ∧ equation point = 0 ∧ vertical equation point ≠ 0

end Cartan.FoldedOuterRootCalculus
