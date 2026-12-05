import Cartan.Lib.OffBindingRayRadial
import Cartan.Lib.OffBindingPhysicalAxes
import Cartan.Lib.FoldedDoubledRaySamples

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.OffBindingPhysicalRays

open AngularCylinder FoldedDoubledRayAtlas OffBindingPhysicalAxes Round Cylinder

variable {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}

def put (ray : RayMap) (site : Vec dim × Vec 5 × ℝ) := pack site.1 (ray (clock site.1, site.2))
def view (point : Vec (dim+6)) : Point 6 := (clock (ratio point), angular point)
def domain (chart : Coordinates ray) (dim : ℕ) : Set (Vec (dim+6)) :=
  {point | nonaxial dim point ≠ 0 ∧ view point ∈ chart.tube}
def matrix (chart : Coordinates ray) (point : Vec (dim+6)) := (chart.foot (view point)).2
def amount (chart : Coordinates ray) (point : Vec (dim+6)) := chart.distance (view point)

theorem put_smooth (positive : 1 ≤ dim) (forward : Forward param sectionMap ray)
    {site : Vec dim × Vec 5 × ℝ} (nz : site.2.1 ≠ 0) : ContDiffAt ℝ ∞ (put ray) site := by
  have reg : ContDiffAt ℝ ∞ (fun arg : Vec dim × Vec 5 × ℝ => ray (clock arg.1, arg.2)) site := by
    apply contDiffAt_euclidean.mpr
    intro idx
    apply OffBindingRayRadial.smooth_clock positive (fun arg => ray arg idx)
    · have opened : IsOpen {arg : ℝ × Vec 5 × ℝ | arg.2.1 ≠ 0} := isOpen_ne_fun continuous_snd.fst continuous_const
      filter_upwards [opened.mem_nhds (x := (clock site.1, site.2)) nz] with other inside
      exact contDiffAt_euclidean.mp (forward.smooth.contDiffAt (opened.mem_nhds inside)) idx
    · exact Eventually.of_forall fun pos => congrArg (fun vec : Vec 6 => vec idx) (forward.even ..)
  have weightReg := (weight_smooth dim).contDiffAt.comp site contDiffAt_fst
  exact (joinL dim 6).contDiff.contDiffAt.comp site ((weightReg.smul contDiffAt_fst).prodMk (weightReg.smul reg))

theorem domain_open (chart : Coordinates ray) (dim : ℕ) : IsOpen (domain chart dim) := by
  apply isOpen_iff_mem_nhds.mpr
  intro point member
  have reg : ContinuousAt (view (dim := dim)) point :=
    (Real.continuous_arsinh.continuousAt.comp (ratio_smooth member.1).continuousAt.norm).prodMk
      (angular_smooth member.1).continuousAt
  exact inter_mem ((isOpen_ne_fun (nonaxialL dim).continuous continuous_const).mem_nhds member.1)
    (reg.preimage_mem_nhds (chart.tube_open.mem_nhds member.2))

theorem readers_smooth (positive : 1 ≤ dim) (chart : Coordinates ray)
    {point : Vec (dim+6)} (member : point ∈ domain chart dim) :
    ContDiffAt ℝ ∞ (matrix chart) point ∧ ContDiffAt ℝ ∞ (amount chart) point := by
  have args := (ratio_smooth member.1).prodMk (angular_smooth member.1)
  have field (reader : Point 6 → ℝ) (reg : ContDiffOn ℝ ∞ reader chart.tube)
      (even : ∀ pos ∈ chart.tube, reader (-pos.1, pos.2) = reader pos) : ContDiffAt ℝ ∞ (reader ∘ view) point := by
    have near : ∀ᶠ pos in 𝓝 (view point), pos ∈ chart.tube := chart.tube_open.mem_nhds member.2
    have lifted := OffBindingRayRadial.smooth_clock positive reader (axis := ratio point) (base := angular point)
      (near.mono fun _ inside => reg.contDiffAt (chart.tube_open.mem_nhds inside)) (near.mono even)
    exact lifted.comp point (f := fun pt => (ratio pt, angular pt)) args
  refine ⟨contDiffAt_euclidean.mpr (fun idx => ?_), field _ chart.smooth_distance (fun pos hp => (chart.reflect pos hp).2.1)⟩
  apply field (fun pos => (chart.foot pos).2 idx)
  · exact (EuclideanSpace.proj idx (𝕜 := ℝ)).contDiff.comp_contDiffOn chart.smooth_foot.snd
  · intro pos hp
    have eqn := congrArg (fun pair : Point 5 => pair.2 idx) (chart.reflect pos hp).2.2
    exact eqn

theorem put_reads (chart : Coordinates ray) (vec : Vec dim) {input : Vec 5} (unit : ‖input‖ = 1)
    {amp : ℝ} (small : |amp| < 1/2^22) :
    let site := (vec,input,amp)
    let point := put ray site
    ‖point‖ = 1 ∧ point ∈ domain chart dim ∧ ratio point = vec ∧ matrix chart point = input ∧
      amount chart point = amp ∧ chart.foot (view point) = (clock vec, input) := by
  let ang := ray (clock vec, input, amp)
  have reads := FoldedLiftedGraphSamples.unit_reads chart unit (clock vec) amp small
  have packData := pack_read vec reads.2.1
  have viewEq : view (pack vec ang) = (clock vec, ang) := Prod.ext (congrArg clock packData.2.1) packData.2.2
  have footEq := viewEq ▸ reads.2.2.2
  exact ⟨pack_unit vec reads.2.1, ⟨packData.1, viewEq ▸ reads.1⟩, packData.2.1,
    congrArg Prod.snd footEq, (congrArg chart.distance viewEq).trans reads.2.2.1, footEq⟩

theorem put_recovers (chart : Coordinates ray) {point : Sphere (dim+5)} (member : point.val ∈ domain chart dim) :
    ‖matrix chart point.val‖ = 1 ∧ |amount chart point.val| < 1/2^22 ∧
      put ray (ratio point.val, matrix chart point.val, amount chart point.val) = point.val := by
  have unit : ‖angular point.val‖ = 1 := NormedSpace.norm_normalize member.1
  obtain ⟨label, valid, rotation, amp, small, eqn⟩ := chart.covers _ member.2 unit
  let input := sourceDirection rotation label
  have onRay : (clock (ratio point.val), ray (clock (ratio point.val),input,amp)) = view point.val := Prod.ext rfl eqn.symm
  obtain ⟨_, _, distEq, footEq⟩ := chart.reads (clock (ratio point.val)) label valid rotation amp small
  rw [onRay] at distEq footEq
  have matrixEq : matrix chart point.val = input := congrArg Prod.snd footEq
  have amountEq : amount chart point.val = amp := distEq
  refine ⟨matrixEq ▸ FoldedDoubledRaySamples.source_unit rotation label, amountEq ▸ small, ?_⟩
  rw [put, matrixEq, show amount chart point.val = amp from distEq]
  exact (congrArg _ eqn.symm).trans (sphere_inverse point (norm_pos_iff.mpr member.1))

end Cartan.OffBindingPhysicalRays
