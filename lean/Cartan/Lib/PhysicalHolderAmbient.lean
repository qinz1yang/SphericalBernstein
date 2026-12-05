import Mathlib
noncomputable section

open Set
open scoped ENNReal NNReal BigOperators Topology

namespace Cartan.PhysicalHolderAmbient

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
def eSupNormOn (s : Set X) (f : X → F) : ENNReal :=
  ⨆ x : s, ENNReal.ofReal ‖f x‖

omit [MetricSpace X] in
theorem eSupNormOn_congr {s : Set X} {f g : X → F}
    (hfg : Set.EqOn f g s) :
    eSupNormOn s f = eSupNormOn s g := by
  unfold eSupNormOn
  congr 1
  funext x
  rw [hfg x.2]

omit [MetricSpace X] in
theorem eSupNormOn_add_le (s : Set X) (f g : X → F) :
    eSupNormOn s (f + g) ≤ eSupNormOn s f + eSupNormOn s g := by
  apply iSup_le
  intro x
  calc
    ENNReal.ofReal ‖f x + g x‖ ≤ ENNReal.ofReal (‖f x‖ + ‖g x‖) :=
      ENNReal.ofReal_le_ofReal (norm_add_le (f x) (g x))
    _ = ENNReal.ofReal ‖f x‖ + ENNReal.ofReal ‖g x‖ := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    _ ≤ eSupNormOn s f + eSupNormOn s g := by
      exact add_le_add (le_iSup (fun y : s ↦ ENNReal.ofReal ‖f y‖) x)
        (le_iSup (fun y : s ↦ ENNReal.ofReal ‖g y‖) x)

omit [MetricSpace X] in
theorem eSupNormOn_sub_le (s : Set X) (f g : X → F) :
    eSupNormOn s (f - g) ≤ eSupNormOn s f + eSupNormOn s g := by
  apply iSup_le
  intro x
  calc
    ENNReal.ofReal ‖f x - g x‖ ≤ ENNReal.ofReal (‖f x‖ + ‖g x‖) :=
      ENNReal.ofReal_le_ofReal (norm_sub_le (f x) (g x))
    _ = ENNReal.ofReal ‖f x‖ + ENNReal.ofReal ‖g x‖ := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    _ ≤ eSupNormOn s f + eSupNormOn s g := by
      exact add_le_add (le_iSup (fun y : s ↦ ENNReal.ofReal ‖f y‖) x)
        (le_iSup (fun y : s ↦ ENNReal.ofReal ‖g y‖) x)

omit [MetricSpace X] in
theorem norm_le_eSupNormOn (s : Set X) (f : X → F) (x : X) (hx : x ∈ s) :
    ENNReal.ofReal ‖f x‖ ≤ eSupNormOn s f :=
  le_iSup (fun y : s => ENNReal.ofReal ‖f y‖) ⟨x, hx⟩

omit [MetricSpace X] in
theorem eSupNormOn_le {s : Set X} {f : X → F} {C : ENNReal} :
    eSupNormOn s f ≤ C ↔ ∀ x ∈ s, ENNReal.ofReal ‖f x‖ ≤ C := by
  simp only [eSupNormOn, iSup_le_iff, Subtype.forall]

def eHolderSeminormOn (alpha : NNReal) (s : Set X) (f : X → F) : ENNReal :=
  eHolderNorm alpha (s.domRestrict f)

theorem eHolderSeminormOn_congr {s : Set X} {f g : X → F}
    (hfg : Set.EqOn f g s) (alpha : NNReal) :
    eHolderSeminormOn alpha s f = eHolderSeminormOn alpha s g := by
  unfold eHolderSeminormOn
  congr 1
  funext x
  exact hfg x.2

theorem holderWith_restrict_of_eHolderSeminormOn_le
    {alpha C : NNReal} {s : Set X} {f : X → F}
    (h : eHolderSeminormOn alpha s f ≤ C) :
    HolderWith C alpha (s.domRestrict f) := by
  let g : s → F := s.domRestrict f
  have he : eHolderNorm alpha g ≤ (C : ENNReal) := by
    simpa only [eHolderSeminormOn, g] using h
  have hmem : MemHolder alpha g :=
    eHolderNorm_lt_top.mp (lt_of_le_of_lt he ENNReal.coe_lt_top)
  have hbase : HolderWith (nnHolderNorm alpha g) alpha g :=
    MemHolder.holderWith hmem
  have hnn : nnHolderNorm alpha g ≤ C :=
    ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans he)
  simpa only [g] using hbase.mono hnn
section Spatial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedSpace Real F]

omit [NormedSpace Real V] [NormedSpace Real F] in
theorem eHolderSeminormOn_add_le
    (alpha : NNReal) (s : Set X) (f g : X → F) :
    eHolderSeminormOn alpha s (f + g) ≤
      eHolderSeminormOn alpha s f + eHolderSeminormOn alpha s g := by
  unfold eHolderSeminormOn
  exact eHolderNorm_add_le

omit [NormedSpace Real V] in
theorem eHolderSeminormOn_sub_le
    (alpha : NNReal) (s : Set X) (f g : X → F) :
    eHolderSeminormOn alpha s (f - g) ≤
      eHolderSeminormOn alpha s f + eHolderSeminormOn alpha s g := by
  have hrestrict : s.domRestrict (f - g) = s.domRestrict f - s.domRestrict g := by
    rfl
  have hneg : eHolderNorm alpha (-s.domRestrict g) =
      eHolderNorm alpha (s.domRestrict g) := by
    have hfun : -s.domRestrict g = (-1 : Real) • s.domRestrict g := by
      ext x
      simp
    rw [hfun, eHolderNorm_smul]
    simp
  unfold eHolderSeminormOn
  rw [hrestrict, sub_eq_add_neg]
  exact eHolderNorm_add_le.trans_eq
    (congrArg (eHolderNorm alpha (s.domRestrict f) + ·) hneg)

def eContDiffHolderGaugeOn (k : Nat) (alpha : NNReal)
    (s : Set V) (f : V → F) : ENNReal :=
  (∑ j ∈ Finset.range (k + 1), eSupNormOn s (iteratedFDeriv Real j f)) +
    eHolderSeminormOn alpha s (iteratedFDeriv Real k f)

theorem eContDiffHolderGaugeOn_add_le
    (k : Nat) (alpha : NNReal) (s : Set V) (f g : V → F)
    (hf : ∀ x ∈ s, ContDiffAt Real k f x)
    (hg : ∀ x ∈ s, ContDiffAt Real k g x) :
    eContDiffHolderGaugeOn k alpha s (f + g) ≤
      eContDiffHolderGaugeOn k alpha s f +
        eContDiffHolderGaugeOn k alpha s g := by
  have hjet : ∀ j ≤ k, Set.EqOn
      (iteratedFDeriv Real j (f + g))
      (iteratedFDeriv Real j f + iteratedFDeriv Real j g) s := by
    intro j hj x hx
    exact iteratedFDeriv_add_apply
      ((hf x hx).of_le (by exact_mod_cast hj))
      ((hg x hx).of_le (by exact_mod_cast hj))
  unfold eContDiffHolderGaugeOn
  calc
    (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (iteratedFDeriv Real j (f + g))) +
        eHolderSeminormOn alpha s (iteratedFDeriv Real k (f + g)) ≤
      (∑ j ∈ Finset.range (k + 1),
        (eSupNormOn s (iteratedFDeriv Real j f) +
          eSupNormOn s (iteratedFDeriv Real j g))) +
        (eHolderSeminormOn alpha s (iteratedFDeriv Real k f) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k g)) := by
      gcongr with j hj
      · exact (eSupNormOn_congr
          (hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).le.trans
            (eSupNormOn_add_le s _ _)
      · exact (eHolderSeminormOn_congr (hjet k le_rfl) alpha).le.trans
          (eHolderSeminormOn_add_le alpha s _ _)
    _ = ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j f)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k f)) +
        ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j g)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k g)) := by
      simp only [Finset.sum_add_distrib, add_assoc, add_left_comm]

theorem eContDiffHolderGaugeOn_sub_le
    (k : Nat) (alpha : NNReal) (s : Set V) (f g : V → F)
    (hf : ∀ x ∈ s, ContDiffAt Real k f x)
    (hg : ∀ x ∈ s, ContDiffAt Real k g x) :
    eContDiffHolderGaugeOn k alpha s (f - g) ≤
      eContDiffHolderGaugeOn k alpha s f +
        eContDiffHolderGaugeOn k alpha s g := by
  have hjet : ∀ j ≤ k, Set.EqOn
      (iteratedFDeriv Real j (f - g))
      (iteratedFDeriv Real j f - iteratedFDeriv Real j g) s := by
    intro j hj x hx
    exact iteratedFDeriv_sub_apply
      ((hf x hx).of_le (by exact_mod_cast hj))
      ((hg x hx).of_le (by exact_mod_cast hj))
  unfold eContDiffHolderGaugeOn
  calc
    (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (iteratedFDeriv Real j (f - g))) +
        eHolderSeminormOn alpha s (iteratedFDeriv Real k (f - g)) ≤
      (∑ j ∈ Finset.range (k + 1),
        (eSupNormOn s (iteratedFDeriv Real j f) +
          eSupNormOn s (iteratedFDeriv Real j g))) +
        (eHolderSeminormOn alpha s (iteratedFDeriv Real k f) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k g)) := by
      gcongr with j hj
      · exact (eSupNormOn_congr
          (hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).le.trans
            (eSupNormOn_sub_le s _ _)
      · exact (eHolderSeminormOn_congr (hjet k le_rfl) alpha).le.trans
          (eHolderSeminormOn_sub_le alpha s _ _)
    _ = ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j f)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k f)) +
        ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j g)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k g)) := by
      simp only [Finset.sum_add_distrib, add_assoc, add_left_comm]

def IsContDiffHolderOn (k : Nat) (alpha : NNReal)
    (s : Set V) (f : V → F) : Prop :=
  (∀ x ∈ s, ContDiffAt Real k f x) ∧
    MemHolder alpha (s.domRestrict (iteratedFDeriv Real k f))

theorem eContDiffHolderGaugeOn_le
    {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (Cspatial : Nat → NNReal) (Cholder : NNReal)
    (hspatial : ∀ j ≤ k, ∀ x ∈ s,
      ‖iteratedFDeriv Real j f x‖ ≤ Cspatial j)
    (hholder : HolderWith Cholder alpha
      (s.domRestrict (iteratedFDeriv Real k f))) :
    eContDiffHolderGaugeOn k alpha s f ≤
      (∑ j ∈ Finset.range (k + 1), (Cspatial j : ENNReal)) + Cholder := by
  have hsup : ∀ j ≤ k,
      eSupNormOn s (iteratedFDeriv Real j f) ≤ Cspatial j := by
    intro j hj
    rw [eSupNormOn_le]
    intro x hx
    rw [ENNReal.ofReal_le_coe]
    exact hspatial j hj x hx
  have hholder' : eHolderSeminormOn alpha s (iteratedFDeriv Real k f) ≤
      Cholder := hholder.eHolderNorm_le
  unfold eContDiffHolderGaugeOn
  gcongr with j hj
  exact hsup j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem spatialJet_le_eContDiffHolderGaugeOn
    (k : Nat) (alpha : NNReal) (s : Set V) (f : V → F)
    {j : Nat} (hj : j ≤ k) (x : V) (hx : x ∈ s) :
    ENNReal.ofReal ‖iteratedFDeriv Real j f x‖ ≤
      eContDiffHolderGaugeOn k alpha s f := by
  have hterm : eSupNormOn s (iteratedFDeriv Real j f) ≤
      ∑ q ∈ Finset.range (k + 1), eSupNormOn s (iteratedFDeriv Real q f) :=
    Finset.single_le_sum
      (fun q _ => (bot_le : (⊥ : ENNReal) ≤
        eSupNormOn s (iteratedFDeriv Real q f)))
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  exact (norm_le_eSupNormOn s (iteratedFDeriv Real j f) x hx).trans
    (hterm.trans (by
      unfold eContDiffHolderGaugeOn
      exact le_add_right le_rfl))

theorem holderSeminorm_le_eContDiffHolderGaugeOn
    (k : Nat) (alpha : NNReal) (s : Set V) (f : V → F) :
    eHolderSeminormOn alpha s (iteratedFDeriv Real k f) ≤
      eContDiffHolderGaugeOn k alpha s f := by
  unfold eContDiffHolderGaugeOn
  exact le_add_left le_rfl

theorem spatialJet_norm_le {k : Nat} {alpha C : NNReal}
    {s : Set V} {f : V → F}
    (h : eContDiffHolderGaugeOn k alpha s f ≤ C)
    {j : Nat} (hj : j ≤ k) {x : V} (hx : x ∈ s) :
    ‖iteratedFDeriv Real j f x‖ ≤ C := by
  rw [← ENNReal.ofReal_le_coe]
  exact (spatialJet_le_eContDiffHolderGaugeOn k alpha s f hj x hx).trans h

theorem topSpatialJet_holderWith_restrict {k : Nat} {alpha C : NNReal}
    {s : Set V} {f : V → F}
    (h : eContDiffHolderGaugeOn k alpha s f ≤ C) :
    HolderWith C alpha (s.domRestrict (iteratedFDeriv Real k f)) :=
  holderWith_restrict_of_eHolderSeminormOn_le
    ((holderSeminorm_le_eContDiffHolderGaugeOn k alpha s f).trans h)

end Spatial
section GaugeAlgebra

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
  [NormedSpace Real F]

omit [MetricSpace X] in
theorem eSupNormOn_smul (s : Set X) (f : X → F) (c : Real) :
    eSupNormOn s (c • f) = (‖c‖₊ : ENNReal) * eSupNormOn s f := by
  unfold eSupNormOn
  simp_rw [Pi.smul_apply, norm_smul, ENNReal.ofReal_mul (norm_nonneg c),
    ofReal_norm, enorm_eq_nnnorm]
  rw [ENNReal.mul_iSup]

theorem eHolderSeminormOn_smul
    (alpha : NNReal) (s : Set X) (f : X → F) (c : Real) :
    eHolderSeminormOn alpha s (c • f) =
      (‖c‖₊ : ENNReal) * eHolderSeminormOn alpha s f := by
  unfold eHolderSeminormOn
  change eHolderNorm alpha (c • s.domRestrict f) = _
  exact eHolderNorm_smul c

end GaugeAlgebra
section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

theorem eContDiffHolderGaugeOn_smul
    (k : Nat) (alpha : NNReal) (s : Set V) (f : V → F) (c : Real)
    (hf : ∀ x ∈ s, ContDiffAt Real k f x) :
    eContDiffHolderGaugeOn k alpha s (c • f) =
      (‖c‖₊ : ENNReal) * eContDiffHolderGaugeOn k alpha s f := by
  have hjet : ∀ j ≤ k, Set.EqOn
      (iteratedFDeriv Real j (c • f))
      (c • iteratedFDeriv Real j f) s := by
    intro j hj x hx
    exact iteratedFDeriv_const_smul_apply
      ((hf x hx).of_le (by exact_mod_cast hj))
  unfold eContDiffHolderGaugeOn
  calc
    (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (iteratedFDeriv Real j (c • f))) +
        eHolderSeminormOn alpha s (iteratedFDeriv Real k (c • f)) =
      (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (c • iteratedFDeriv Real j f)) +
        eHolderSeminormOn alpha s (c • iteratedFDeriv Real k f) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        exact eSupNormOn_congr
          (hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      · exact eHolderSeminormOn_congr (hjet k le_rfl) alpha
    _ = (‖c‖₊ : ENNReal) *
        ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j f)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k f)) := by
      simp_rw [eSupNormOn_smul, eHolderSeminormOn_smul]
      rw [← Finset.mul_sum, ← mul_add]

@[simp]
theorem eContDiffHolderGaugeOn_zero
    (k : Nat) (alpha : NNReal) (s : Set V) :
    eContDiffHolderGaugeOn k alpha s (0 : V → F) = 0 := by
  have h := eContDiffHolderGaugeOn_smul k alpha s (0 : V → F) 0
    (fun _ _ ↦ contDiffAt_const)
  simpa using h

namespace IsContDiffHolderOn

theorem zero (k : Nat) (alpha : NNReal) (s : Set V) :
    IsContDiffHolderOn k alpha s (0 : V → F) := by
  constructor
  · intro x _
    exact contDiffAt_const
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (0 : V → F)) = 0 := by
      funext x
      rw [iteratedFDeriv_zero]
      rfl
    rw [hjet]
    exact memHolder_zero

theorem add {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsContDiffHolderOn k alpha s f)
    (hg : IsContDiffHolderOn k alpha s g) :
    IsContDiffHolderOn k alpha s (f + g) := by
  constructor
  · intro x hx
    exact (hf.1 x hx).add (hg.1 x hx)
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (f + g)) =
          s.domRestrict (iteratedFDeriv Real k f) +
            s.domRestrict (iteratedFDeriv Real k g) := by
      funext x
      exact iteratedFDeriv_add_apply (hf.1 x x.2) (hg.1 x x.2)
    rw [hjet]
    exact hf.2.add hg.2

theorem smul {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsContDiffHolderOn k alpha s f) (c : Real) :
    IsContDiffHolderOn k alpha s (c • f) := by
  constructor
  · intro x hx
    change ContDiffAt Real k (fun y => c • f y) x
    exact (hf.1 x hx).const_smul c
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (c • f)) =
          c • s.domRestrict (iteratedFDeriv Real k f) := by
      funext x
      exact iteratedFDeriv_const_smul_apply (hf.1 x x.2)
    rw [hjet]
    exact hf.2.smul

theorem neg {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsContDiffHolderOn k alpha s f) :
    IsContDiffHolderOn k alpha s (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsContDiffHolderOn k alpha s f)
    (hg : IsContDiffHolderOn k alpha s g) :
    IsContDiffHolderOn k alpha s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsContDiffHolderOn

def contDiffHolderOnSubmodule (k : Nat) (alpha : NNReal) (s : Set V) :
    Submodule Real (V → F) where
  carrier := {f | IsContDiffHolderOn k alpha s f}
  zero_mem' := IsContDiffHolderOn.zero k alpha s
  add_mem' := IsContDiffHolderOn.add
  smul_mem' := fun c _ hf ↦ hf.smul c

@[simp]
theorem mem_contDiffHolderOnSubmodule {k : Nat} {alpha : NNReal}
    {s : Set V} {f : V → F} :
    f ∈ contDiffHolderOnSubmodule k alpha s ↔
      IsContDiffHolderOn k alpha s f :=
  Iff.rfl

def IsBoundedContDiffHolderOn (k : Nat) (alpha : NNReal)
    (s : Set V) (f : V → F) : Prop :=
  IsContDiffHolderOn k alpha s f ∧
    eContDiffHolderGaugeOn k alpha s f ≠ ⊤

namespace IsBoundedContDiffHolderOn

theorem zero (k : Nat) (alpha : NNReal) (s : Set V) :
    IsBoundedContDiffHolderOn k alpha s (0 : V → F) := by
  exact ⟨IsContDiffHolderOn.zero k alpha s, by simp⟩

theorem add {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f)
    (hg : IsBoundedContDiffHolderOn k alpha s g) :
    IsBoundedContDiffHolderOn k alpha s (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩)
    (eContDiffHolderGaugeOn_add_le k alpha s f g hf.1.1 hg.1.1)

theorem smul {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f) (c : Real) :
    IsBoundedContDiffHolderOn k alpha s (c • f) := by
  refine ⟨hf.1.smul c, ?_⟩
  rw [eContDiffHolderGaugeOn_smul k alpha s f c hf.1.1]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2

theorem neg {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f) :
    IsBoundedContDiffHolderOn k alpha s (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f)
    (hg : IsBoundedContDiffHolderOn k alpha s g) :
    IsBoundedContDiffHolderOn k alpha s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsBoundedContDiffHolderOn

def boundedContDiffHolderOnSubmodule
    (k : Nat) (alpha : NNReal) (s : Set V) : Submodule Real (V → F) where
  carrier := {f | IsBoundedContDiffHolderOn k alpha s f}
  zero_mem' := IsBoundedContDiffHolderOn.zero k alpha s
  add_mem' := IsBoundedContDiffHolderOn.add
  smul_mem' := fun c _ hf ↦ hf.smul c

@[simp]
theorem mem_boundedContDiffHolderOnSubmodule
    {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F} :
    f ∈ boundedContDiffHolderOnSubmodule k alpha s ↔
      IsBoundedContDiffHolderOn k alpha s f :=
  Iff.rfl

end Elliptic
section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def ContDiffHolderSpace (k : Nat) (alpha : NNReal) : Type _ :=
  ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
    k alpha Set.univ)

instance (k : Nat) (alpha : NNReal) :
    AddCommGroup (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

instance (k : Nat) (alpha : NNReal) :
    Module Real (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

def contDiffHolderSpaceFun {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) : V → F :=
  f.1

instance {k : Nat} {alpha : NNReal} :
    CoeFun (ContDiffHolderSpace (V := V) (F := F) k alpha)
      (fun _ ↦ V → F) where
  coe := contDiffHolderSpaceFun

@[simp]
theorem contDiffHolderSpace_zero_apply {k : Nat} {alpha : NNReal} (x : V) :
    (0 : ContDiffHolderSpace (V := V) (F := F) k alpha) x = 0 :=
  rfl

@[simp]
theorem contDiffHolderSpace_add_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_neg_apply {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sub_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sum_apply {ι : Type*} {k : Nat} {alpha : NNReal}
    (s : Finset ι)
    (f : ι → ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem contDiffHolderSpace_isBoundedContDiffHolderOn
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    IsBoundedContDiffHolderOn k alpha Set.univ f :=
  f.2

@[ext]
theorem contDiffHolderSpace_ext {k : Nat} {alpha : NNReal}
    {f g : ContDiffHolderSpace (V := V) (F := F) k alpha}
    (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

instance (k : Nat) (alpha : NNReal) :
    Norm (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm f := (eContDiffHolderGaugeOn k alpha Set.univ f).toReal

theorem contDiffHolderSpace_normedSpaceCore (k : Nat) (alpha : NNReal) :
    NormedSpace.Core Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (c • contDiffHolderSpaceFun f)).toReal =
        ‖c‖ * (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal
    rw [eContDiffHolderGaugeOn_smul k alpha Set.univ
      (contDiffHolderSpaceFun f) c f.2.1.1, ENNReal.toReal_mul]
    rfl
  norm_triangle f g := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f + contDiffHolderSpaceFun g)).toReal ≤
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal +
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun g)).toReal
    have hle := eContDiffHolderGaugeOn_add_le k alpha Set.univ
      (contDiffHolderSpaceFun f) (contDiffHolderSpaceFun g)
      f.2.1.1 g.2.1.1
    have hfinite :
        eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) +
          eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun g) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨f.2.2, g.2.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add f.2.2 g.2.2)
  norm_eq_zero_iff f := by
    constructor
    · intro hnorm
      have hgauge :
          eContDiffHolderGaugeOn k alpha Set.univ
            (contDiffHolderSpaceFun f) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.2.2
      apply Subtype.ext
      funext x
      apply norm_eq_zero.mp
      have hx := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
        (contDiffHolderSpaceFun f) (j := 0) (Nat.zero_le k) x (Set.mem_univ x)
      rw [hgauge] at hx
      have hzero :
          ‖iteratedFDeriv Real 0 (contDiffHolderSpaceFun f) x‖ = 0 := by
        apply le_antisymm
        · exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hx)
        · exact norm_nonneg _
      change ‖contDiffHolderSpaceFun f x‖ = 0
      simpa only [norm_iteratedFDeriv_zero] using hzero
    · intro hf
      rw [hf]
      change (eContDiffHolderGaugeOn k alpha Set.univ (0 : V → F)).toReal = 0
      simp

instance (k : Nat) (alpha : NNReal) :
    NormedAddCommGroup
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedAddCommGroup.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

instance (k : Nat) (alpha : NNReal) :
    NormedSpace Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedSpace.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

theorem norm_contDiffHolderSpace_eq {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    ‖f‖ = (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f)).toReal :=
  rfl

theorem eContDiffHolderGaugeOn_eq_ofReal_norm {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) =
      ENNReal.ofReal ‖f‖ := by
  rw [norm_contDiffHolderSpace_eq]
  exact (ENNReal.ofReal_toReal f.2.2).symm

theorem contDiffHolderSpace_iteratedFDeriv_norm_le
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha)
    {j : Nat} (hj : j ≤ k) (x : V) :
    ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤ ‖f‖ := by
  have hle := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
    (contDiffHolderSpaceFun f) (j := j) hj x (Set.mem_univ x)
  have hreal := ENNReal.toReal_mono f.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤
    (eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f)).toReal at hreal
  rw [norm_contDiffHolderSpace_eq]
  exact hreal

theorem norm_contDiffHolderSpace_apply_le {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    ‖f x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_zero] using
    contDiffHolderSpace_iteratedFDeriv_norm_le f (Nat.zero_le k) x

end Elliptic
end Cartan.PhysicalHolderAmbient
