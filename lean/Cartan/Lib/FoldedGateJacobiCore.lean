import Cartan.Lib.FoldedGateJacobiJets

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedGateJacobiCore

open Folded SharpContinuation FoldedEnergyTesting FoldedGateJacobiJets FoldedChamberHessianFiber

variable {param : ℝ} {sectionMap : Field (Vec 4)} (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap))

def testJet : chamberTests →ₗ[ℝ] Ambient where
  toFun test := (test_memLp hp regular test).toLp _
  map_add' left right := by
    apply Lp.ext
    filter_upwards [CylinderTestJets.ae_mem_strip, (test_memLp hp regular (left + right)).coeFn_toLp,
      Lp.coeFn_add ((test_memLp hp regular left).toLp _) ((test_memLp hp regular right).toLp _),
      (test_memLp hp regular left).coeFn_toLp, (test_memLp hp regular right).coeFn_toLp] with site inside total both first second
    rw [total, both, Pi.add_apply, first, second]
    exact jet_add (left := testField left) (right := testField right) (CylinderChamberDensity.test_properties left).1.contDiffOn
      (CylinderChamberDensity.test_properties right).1.contDiffOn inside
  map_smul' scale test := by
    apply Lp.ext
    filter_upwards [(test_memLp hp regular (scale • test)).coeFn_toLp, Lp.coeFn_smul scale ((test_memLp hp regular test).toLp _),
      (test_memLp hp regular test).coeFn_toLp] with site total scaled base
    simp only [RingHom.id_apply]
    rw [total, scaled, Pi.smul_apply, base]
    exact jet_smul (field := testField test) scale site

def core : Submodule ℝ Ambient := (LinearMap.range (testJet hp regular)).topologicalClosure

def inclusion : chamberTests →ₗ[ℝ] core hp regular :=
  (testJet hp regular).codRestrict _ (fun test => Submodule.le_topologicalClosure _ ⟨test, rfl⟩)

theorem dense_inclusion : DenseRange (inclusion hp regular) := by
  intro point
  have represented : point.val ∈ closure (range (testJet hp regular)) := point.property
  obtain ⟨seq, member, converges⟩ := mem_closure_iff_seq_limit.mp represented
  choose terms equals using member
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun index => inclusion hp regular (terms index), fun index => ⟨_, rfl⟩, ?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun index => testJet hp regular (terms index)) atTop (𝓝 point.val)
  simpa only [equals] using converges

theorem norm_test (test : chamberTests) : ‖inclusion hp regular test‖ ^ 2 = energySq param sectionMap (testField test) :=
  jet_norm_sq hp regular (test_memLp hp regular test)

variable {field : Field ℝ} (smooth : ChamberSmooth field)
  (mem : MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure)

include smooth in
theorem dist_test (test : chamberTests) : dist (mem.toLp _) (testJet hp regular test) =
    energyNorm param sectionMap (field - testField test) := by
  have smoothTest : ChamberSmooth (testField test) := (CylinderChamberDensity.test_properties test).1.contDiffOn
  have negSmooth : ChamberSmooth ((-1 : ℝ) • testField test) := contDiffOn_const.mul smoothTest
  have diff : weightedJet param sectionMap (field - testField test) =ᵐ[CylinderTestJets.stripMeasure]
      weightedJet param sectionMap field - weightedJet param sectionMap (testField test) := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    rw [show field - testField test = field + (-1 : ℝ) • testField test by simp [sub_eq_add_neg],
      jet_add smooth negSmooth inside, jet_smul, neg_one_smul]
    rfl
  have testMem := test_memLp hp regular test
  have diffMem := (mem.sub testMem).ae_eq diff.symm
  rw [dist_eq_norm, energyNorm, ← jet_norm_sq hp regular diffMem, Real.sqrt_sq (norm_nonneg _)]
  change ‖mem.toLp _ - testMem.toLp _‖ = _
  rw [← mem.toLp_sub testMem, MemLp.toLp_congr _ diffMem diff.symm]

include smooth in
theorem mem_core_iff : mem.toLp _ ∈ core hp regular ↔ InTestClosure param sectionMap field := by
  change mem.toLp _ ∈ closure (range (testJet hp regular)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro closure tol pos
    obtain ⟨_, ⟨test, rfl⟩, close⟩ := closure tol pos
    exact ⟨test, (dist_test hp regular smooth mem test) ▸ close⟩
  · intro closure tol pos
    obtain ⟨test, close⟩ := closure tol pos
    exact ⟨_, ⟨test, rfl⟩, (dist_test hp regular smooth mem test).symm ▸ close⟩

end Cartan.FoldedGateJacobiCore
