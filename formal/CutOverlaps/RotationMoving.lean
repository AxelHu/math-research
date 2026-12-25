import CutOverlaps.RotationRareEvents
import CutOverlaps.TestUnion

/-! A majority predictor is canonical. It incurs one error on any
answer of probability at most one half. The errors on fixed steps
are therefore bounded directly by their entropy in bits. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def smallChild (P Q : Cells Ω) :=
  {x | μ.real (Q.atPoint x) ≤ μ.real (P.atPoint x) / 2}

def majority (Q : Cells Ω) (D : Set Ω) :=
  {x | x ∈ D ∧ μ.real D / 2 < μ.real (Q.atPoint x)}

omit [IsFiniteMeasure μ] in
theorem smallChild_meas (P Q : Cells Ω) (h : Q.refines P) :
    MeasurableSet (smallChild μ P Q) := by
  apply Angles.cells_measurable Q
  intro x hx y hy
  rw [smallChild,mem_setOf_eq,Q.stable hy,P.stable (h x hy)]
  exact hx

theorem majority_correct (P Q : Cells Ω) (h : Q.refines P) (x : Ω)
    (hx : x ∉ smallChild μ P Q) :
    Q.atPoint x = majority μ Q (P.atPoint x) := by
  have big : μ.real (P.atPoint x) / 2 < μ.real (Q.atPoint x) := lt_of_not_ge hx
  refine Subset.antisymm ?_ ?_
  · intro y hy
    exact ⟨h x hy,by rw [Q.stable hy]; exact big⟩
  intro y hy
  by_contra miss
  have dis : Disjoint (Q.atPoint x) (Q.atPoint y) := by
    refine disjoint_left.mpr fun z hz hz' => miss ?_
    rw [←Q.stable hz,Q.stable hz']
    exact Q.mem y
  have sub : Q.atPoint x ∪ Q.atPoint y ⊆ P.atPoint x := by
    refine union_subset (h x) ?_
    rw [←P.stable hy.1]
    exact h y
  have total := measureReal_mono (μ := μ) sub
  rw [measureReal_union dis (Q.meas y)] at total
  linarith only [big,hy.2,total]

def byHalf (R : ℕ → Cells Ω) (nest : ∀ i, (R (i+1)).refines (R i))
    (width : 0 < b) (list : ∀ i, Lists (R (i+1)) (R i) b) : Tree Ω b where
  R := R
  nest := nest
  width := width
  list := list
  E i := smallChild μ (R i) (R (i+1))
  meas i := smallChild_meas μ _ _ (nest i)
  guess i := majority μ (R (i+1))
  correct i := majority_correct μ _ _ (nest i)

def honest := ∀ i, t.E i ⊆ smallChild μ (t.R i) (t.R (i+1))

theorem honest_byHalf (R : ℕ → Cells Ω) (nest : ∀ i, (R (i+1)).refines (R i))
    (width : 0 < b) (list : ∀ i, Lists (R (i+1)) (R i) b) :
    (byHalf μ R nest width list).honest μ := fun _ => Subset.rfl

theorem fixed (h : t.honest μ) (i : ℕ) :
    μ.real (t.E i) ≤ entropy μ univ (t.R (i+1)) (t.R i) := by
  have eq : μ.real (t.E i) = ∫ x, t.miss i x ∂μ := by
    simpa only [setIntegral_univ,univ_inter] using (t.miss_total μ i univ).symm
  rw [eq,entropy,setIntegral_univ]
  refine integral_mono_ae (t.miss_int μ i) (score_integrable _ _ _ _) ?_
  filter_upwards [Angles.live_ae μ (t.R (i+1)),surprise_ae μ (t.nest i)] with x live nn
  rw [score,Cells.pair_comm (t.R i),absorbed (t.nest i),pointCost,pointCost,univ_inter,
    univ_inter,miss]
  by_cases hx : x ∈ t.E i
  · rw [indicator_of_mem hx]
    have dp := live.trans_le (measureReal_mono (t.nest i x))
    apply (cost_iff live dp 1).mpr
    rw [show tolerance 1 = 1/2 by norm_num [tolerance],one_div,inv_mul_eq_div]
    exact h i hx
  rw [indicator_of_notMem hx]
  exact nn

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A close pair of heavy descendants in distinct children already
pays the whole parent charge. A separate bad-pair cutoff is unnecessary. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

def pairPrice (μ : Measure Ω) (K : Ω × Ω → ℝ) (D : Set Ω) :=
  (∫ p in D ×ˢ D, K p ∂μ.prod μ) / μ.real D

omit [IsFiniteMeasure μ] in
theorem pairPrice_nn {K : Ω × Ω → ℝ} (nn : ∀ p, 0 ≤ K p) (D : Set Ω) :
    0 ≤ pairPrice μ K D := div_nonneg (integral_nonneg nn) measureReal_nonneg

theorem obstruction {K : Ω × Ω → ℝ} (nn : ∀ p, 0 ≤ K p)
    (ok : Integrable K (μ.prod μ)) {V W : Set Ω} (mv : MeasurableSet V)
    (mw : MeasurableSet W) (v : V ⊆ D) (w : W ⊆ D) (live : 0 < μ.real D)
    {a : ℝ} (av : tolerance a * μ.real D ≤ μ.real V)
    (aw : tolerance a * μ.real D ≤ μ.real W)
    (close : ∀ x ∈ V, ∀ y ∈ W, 1 ≤ tolerance (a+a) * K (x,y)) :
    μ.real D ≤ pairPrice μ K D := by
  have pos := tolerance_pos a
  have square : 0 < tolerance (a+a) := tolerance_pos _
  have le : (∫ _ in V ×ˢ W, (1:ℝ) ∂μ.prod μ) ≤
      ∫ p in V ×ˢ W, tolerance (a+a) * K p ∂μ.prod μ := by
    refine integral_mono_ae (integrable_const _) (ok.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem (mv.prod mw)] with p hp
    exact close p.1 hp.1 p.2 hp.2
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_prod_prod,integral_const_mul] at le
  have larger : (∫ p in V ×ˢ W, K p ∂μ.prod μ) ≤ ∫ p in D ×ˢ D, K p ∂μ.prod μ :=
    setIntegral_mono_set ok.integrableOn (Filter.Eventually.of_forall nn)
      (Filter.Eventually.of_forall fun _ h => ⟨v h.1,w h.2⟩)
  have lower := mul_le_mul av aw (mul_nonneg pos.le live.le) measureReal_nonneg
  rw [pairPrice,le_div_iff₀ live]
  apply le_of_mul_le_mul_left _ square
  refine le_trans ?_ (le.trans (mul_le_mul_of_nonneg_left larger square.le))
  rw [Grid.tolerance_add]
  exact le_trans (le_of_eq (by ring)) lower

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Integrate tests on whole descendants. An arbitrary exceptional
set T is omitted. Null descendants require no tests or representatives. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

theorem average (P : Cells Ω) (mB : MeasurableSet B) (mE : MeasurableSet E)
    {T : Set Ω} (mT : MeasurableSet T) {c : ℝ} (pos : 0 ≤ c)
    (inside : ∀ x ∈ B, P.atPoint x ⊆ B)
    (hit : ∀ x ∈ B, x ∉ T → 0 < μ.real (P.atPoint x) →
      c * μ.real (P.atPoint x) ≤ μ.real (P.atPoint x ∩ E)) :
    c * μ.real (B ∩ Tᶜ) ≤ μ.real (B ∩ E) := by
  rw [←P.mass_sum μ (mB.inter mT.compl),←P.mass_sum μ (mB.inter mE),Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  rcases (measureReal_nonneg (μ := μ) (s := (B ∩ Tᶜ) ∩ V)).eq_or_lt with z|live
  · rw [←z,mul_zero]
    exact measureReal_nonneg
  obtain ⟨x,hx⟩ : ((B ∩ Tᶜ) ∩ V).Nonempty := by
    by_contra! e
    rw [e,measureReal_empty] at live
    exact lt_irrefl _ live
  have h := P.eq_of_mem hv hx.2
  have higher := hit x hx.1.1 hx.1.2 (by
    rw [h]
    exact live.trans_le (measureReal_mono inter_subset_right))
  rw [h] at higher
  refine (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) pos).trans
    (higher.trans (measureReal_mono ?_))
  have sub := inside x hx.1.1
  rw [h] at sub
  exact fun _ hy => ⟨⟨sub hy.1,hy.2⟩,hy.1⟩

theorem false_alarm (P : Cells Ω) (mB : MeasurableSet B) (mE : MeasurableSet E)
    {T : Set Ω} (mT : MeasurableSet T) {c : ℝ} (pos : 0 ≤ c) (small : c ≤ 1)
    (inside : ∀ x ∈ B, P.atPoint x ⊆ B)
    (avoid : ∀ x ∈ B, x ∉ T → 0 < μ.real (P.atPoint x) →
      μ.real (P.atPoint x ∩ E) ≤ c * μ.real (P.atPoint x)) :
    μ.real (B ∩ E) ≤ μ.real (B ∩ T) + c * μ.real B := by
  have hit (x : Ω) (hx : x ∈ B) (skip : x ∉ T) (live : 0 < μ.real (P.atPoint x)) :
      (1 - c) * μ.real (P.atPoint x) ≤ μ.real (P.atPoint x ∩ Eᶜ) := by
    linarith only [avoid x hx skip live,cut_mass μ (P.meas x) mE]
  have lower := average μ P mB mE.compl mT (sub_nonneg.mpr small) inside hit
  have cap := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (show B ∩ Tᶜ ⊆ B from inter_subset_left)) pos
  linarith only [lower,cap,cut_mass μ mB mT,cut_mass μ mB mE]

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Two independent draws from a parent disagree with probability at
least half the probability of missing its majority child. The charge
is integrated on rectangles of the actual path law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def detects (Q : Cells Ω) (D : Set Ω) (K : Ω × Ω → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, Q.atPoint x ≠ Q.atPoint y → 1 ≤ K (x,y)

theorem error_block (h : t.honest μ) {i : ℕ} (hd : D ∈ (t.R i).parts)
    {K : Ω × Ω → ℝ} (ok : Integrable K (μ.prod μ)) (cut : detects (t.R (i+1)) D K)
    {V : Set Ω} (hv : V ∈ (t.R (i+1)).parts) :
    μ.real ((D ∩ t.E i) ∩ V) * (μ.real D / 2) ≤
      ∫ p in ((D ∩ t.E i) ∩ V) ×ˢ (D ∩ Vᶜ), K p ∂μ.prod μ := by
  have mD := (t.R i).part_meas hd
  have mV := (t.R (i+1)).part_meas hv
  have m := ((mD.inter (t.meas i)).inter mV).prod (mD.inter mV.compl)
  have one : (∫ _ in ((D ∩ t.E i) ∩ V) ×ˢ (D ∩ Vᶜ), (1:ℝ) ∂μ.prod μ) ≤
      ∫ p in ((D ∩ t.E i) ∩ V) ×ˢ (D ∩ Vᶜ), K p ∂μ.prod μ := by
    refine integral_mono_ae (integrable_const _) ok.integrableOn ?_
    filter_upwards [ae_restrict_mem m] with p hp
    refine cut p.1 hp.1.1.1 p.2 hp.2.1 ?_
    intro eq
    have mem := (t.R (i+1)).mem p.2
    rw [←eq,(t.R (i+1)).eq_of_mem hv hp.1.2] at mem
    exact hp.2.2 mem
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_prod_prod] at one
  refine le_trans ?_ one
  rcases ((D ∩ t.E i) ∩ V).eq_empty_or_nonempty with z|⟨x,hx⟩
  · rw [z,measureReal_empty,zero_mul,zero_mul]
  have cap : μ.real V ≤ μ.real D / 2 := by
    rw [←(t.R (i+1)).eq_of_mem hv hx.2,←(t.R i).eq_of_mem hd hx.1.1]
    exact h i hx.1.2
  have sub := measureReal_mono (μ := μ) (show D ∩ V ⊆ V from inter_subset_right)
  exact mul_le_mul_of_nonneg_left (by linarith only [cap,sub,cut_mass μ mD mV]) measureReal_nonneg

theorem error_parent (h : t.honest μ) {i : ℕ} (hd : D ∈ (t.R i).parts)
    {K : Ω × Ω → ℝ} (nn : ∀ p, 0 ≤ K p) (ok : Integrable K (μ.prod μ))
    (cut : detects (t.R (i+1)) D K) :
    μ.real (D ∩ t.E i) ≤ 2 * pairPrice μ K D := by
  rcases (measureReal_nonneg (μ := μ) (s := D)).eq_or_lt with z|live
  · have le := measureReal_mono (μ := μ) (show D ∩ t.E i ⊆ D from inter_subset_left)
    exact (le.trans_eq z.symm).trans (mul_nonneg (by norm_num) (pairPrice_nn μ nn D))
  let Q := t.R (i+1)
  let A := fun V : Set Ω => ((D ∩ t.E i) ∩ V) ×ˢ (D ∩ Vᶜ)
  have mD := (t.R i).part_meas hd
  have m (V : Set Ω) (hV : V ∈ Q.parts) : MeasurableSet (A V) :=
    (((mD.inter (t.meas i)).inter (Q.part_meas hV))).prod (mD.inter (Q.part_meas hV).compl)
  have dis : PairwiseDisjoint (↑Q.parts : Set (Set Ω)) A := by
    intro V hv W hw ne
    exact disjoint_left.mpr fun _ a b =>
      ne ((Q.eq_of_mem hv a.1.2).symm.trans (Q.eq_of_mem hw b.1.2))
  have inside : (⋃ V ∈ Q.parts, A V) ⊆ D ×ˢ D := by
    intro p hp
    obtain ⟨V,_,hv⟩ := mem_iUnion₂.mp hp
    exact ⟨hv.1.1.1,hv.2.1⟩
  have low : μ.real (D ∩ t.E i) * (μ.real D / 2) ≤
      ∫ p in D ×ˢ D, K p ∂μ.prod μ := by
    refine le_trans ?_ (setIntegral_mono_set ok.integrableOn (Filter.Eventually.of_forall nn)
      (Filter.Eventually.of_forall fun _ h => inside h))
    change _ ≤ ∫ x in (⋃ V ∈ Q.parts, A V), K x ∂μ.prod μ
    rw [integral_biUnion_finset _ m dis (fun _ _ => ok.integrableOn),
      ←Q.mass_sum μ (mD.inter (t.meas i)),Finset.sum_mul]
    exact Finset.sum_le_sum fun V hv => t.error_block μ h hd ok cut hv
  rw [pairPrice,←mul_div_assoc,le_div_iff₀ live]
  linarith only [low]

theorem moving (h : t.honest μ) (i : ℕ) {K : Ω × Ω → ℝ}
    (nn : ∀ p, 0 ≤ K p) (ok : Integrable K (μ.prod μ))
    (cut : ∀ D ∈ (t.R i).parts, detects (t.R (i+1)) D K) :
    μ.real (t.E i) ≤ 2 * ∑ D ∈ (t.R i).parts, pairPrice μ K D := by
  rw [←(t.R i).mass_sum μ (t.meas i),Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  rw [inter_comm]
  exact t.error_parent μ h hd nn ok (cut D hd)

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Select exactly the positive heavy leaves inside one parent.
Their cardinality, unlike the number of spellings, is controlled by
the tail threshold on that parent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

def leaves (P : Cells Ω) (D : Set Ω) (a : ℝ) :=
  P.parts.filter fun V => V ⊆ D ∧ tolerance a * μ.real D < μ.real V

theorem leaf_count (P : Cells Ω) (mD : MeasurableSet D) (live : 0 < μ.real D) (a : ℝ) :
    ((leaves μ P D a).card:ℝ) * tolerance a ≤ 1 := by
  have all := P.mass_sum μ mD
  apply le_of_mul_le_mul_right _ live
  rw [one_mul,mul_assoc,←nsmul_eq_mul,←Finset.sum_const]
  refine (Finset.sum_le_sum (s := leaves μ P D a)
    (g := fun V => μ.real (D ∩ V)) ?_).trans ?_
  · intro V hv
    obtain ⟨_,sub,big⟩ := Finset.mem_filter.mp hv
    dsimp only
    rw [inter_eq_right.mpr sub]
    exact big.le
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => measureReal_nonneg)).trans_eq all

namespace Tree
variable (t : Tree Ω b)

omit [IsFiniteMeasure μ] in
theorem off_tail {i L : ℕ} {κ : ℝ} (hd : D ∈ (t.R i).parts) (live : 0 < μ.real D)
    {x : Ω} (hx : x ∈ D) (skip : x ∉ t.tail μ κ i L)
    (positive : 0 < μ.real ((t.R (i+L)).atPoint x)) :
    (t.R (i+L)).atPoint x ∈ leaves μ (t.R (i+L)) D (κ * L) := by
  have eq := (t.R i).eq_of_mem hd hx
  apply Finset.mem_filter.mpr
  refine ⟨(t.R (i+L)).finite.mem_toFinset.mpr (mem_range_self _),?_,?_⟩
  · rw [←eq]
    exact t.deeper i L x
  apply lt_of_not_ge
  intro bad
  apply skip
  rw [tail,mem_setOf_eq,cost,surprise,eq]
  exact (cost_iff positive live _).mpr bad

theorem deeper_child {i L : ℕ} (pos : 0 < L) : (t.R (i+L)).refines (t.R (i+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show i + n.succ = i + 1 + n by omega]
  exact t.deeper _ _

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! For each heavy descendant inside a child, take one test against
the listed heavy descendants. The union is read by the original
observation. The test events are never added to the history. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

def cross (far : Ω → Ω → Prop) (V W : Set Ω) :=
  ∃ x ∈ V, ∃ y ∈ W, far x y

def probes (O : Cells Ω) (a : ℝ) (L : Finset (Set Ω)) (far : Ω → Ω → Prop) :=
  ∀ V ∈ L, ∃ E : Set Ω, ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧
    1/2 * μ.real V ≤ μ.real (V ∩ E) ∧
    ∀ W ∈ L, cross far V W → μ.real (W ∩ E) ≤ tolerance (a+a) * μ.real W

theorem combine {O : Cells Ω} {a : ℝ} {U : Set Ω} {L : Finset (Set Ω)}
    {far : Ω → Ω → Prop} (cap : (L.card:ℝ) * tolerance a ≤ 1)
    (test : probes μ O a L far)
    (apart : ∀ V ∈ L, V ⊆ U → ∀ W ∈ L, W ⊆ Uᶜ → cross far V W) :
    ∃ E : Set Ω, ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧
      (∀ V ∈ L, V ⊆ U → 1/2 * μ.real V ≤ μ.real (V ∩ E)) ∧
      (∀ W ∈ L, W ⊆ Uᶜ → μ.real (W ∩ E) ≤ tolerance a * μ.real W) := by
  let I := L.filter fun V => V ⊆ U
  have ex (v : I) : ∃ E : Set Ω, ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧
      1/2 * μ.real v.val ≤ μ.real (v.val ∩ E) ∧
      ∀ W ∈ L, cross far v.val W → μ.real (W ∩ E) ≤ tolerance (a+a) * μ.real W :=
    test v.val (Finset.mem_filter.mp v.property).1
  choose E mE read good bad using ex
  refine ⟨⋃ v, E v,MeasurableSet.iUnion mE,Decision.flag_union mE read,?_,?_⟩
  · intro V hv sub
    let v : I := ⟨V,Finset.mem_filter.mpr ⟨hv,sub⟩⟩
    exact (good v).trans (measureReal_mono (inter_subset_inter Subset.rfl (subset_iUnion E v)))
  intro W hw out
  rw [inter_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have each (v : I) : μ.real (W ∩ E v) ≤ tolerance (a+a) * μ.real W := by
    obtain ⟨h,l⟩ := Finset.mem_filter.mp v.property
    exact bad v W hw (apart _ h l _ hw out)
  refine (Finset.sum_le_sum (fun v _ => each v)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    Grid.tolerance_add,←mul_assoc,←mul_assoc]
  have fewer : (I.card:ℝ) ≤ L.card := by
    exact_mod_cast Finset.card_le_card (show I ⊆ L from Finset.filter_subset _ _)
  have bound : (I.card:ℝ) * tolerance a ≤ 1 :=
    (mul_le_mul_of_nonneg_right fewer (tolerance_pos a).le).trans cap
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (tolerance_pos a).le bound) measureReal_nonneg

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Child and parent acceptance probabilities obtained by summing
over all live heavy descendants. The constants are in bits. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem sensitivity {i L : ℕ} (start : 0 < L) {κ : ℝ}
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real D) (mE : MeasurableSet E)
    (hit : ∀ V ∈ leaves μ (t.R (i+L)) D (κ*L), V ⊆ U → 1/2 * μ.real V ≤ μ.real (V ∩ E))
    (light : μ.real ((D ∩ U) ∩ t.tail μ κ i L) ≤ μ.real (D ∩ U) / 8) :
    1/4 * μ.real (D ∩ U) ≤ μ.real ((D ∩ U) ∩ E) := by
  have mC := ((t.R i).part_meas hd).inter ((t.R (i+1)).part_meas hu)
  have mT := t.tail_meas μ κ i L
  have child (x : Ω) (hx : x ∈ U) : (t.R (i+L)).atPoint x ⊆ U := by
    rw [←(t.R (i+1)).eq_of_mem hu hx]
    exact t.deeper_child start x
  have inner (x : Ω) (hx : x ∈ D ∩ U) : (t.R (i+L)).atPoint x ⊆ D ∩ U := by
    refine subset_inter ?_ (child x hx.2)
    rw [←(t.R i).eq_of_mem hd hx.1]
    exact t.deeper i L x
  have lower := average μ (t.R (i+L)) mC mE mT (by norm_num : (0:ℝ) ≤ 1/2) inner
    (fun x hx skip a => hit _ (t.off_tail μ hd live hx.1 skip a) (child _ hx.2))
  linarith only [lower,light,cut_mass μ mC mT,measureReal_nonneg (μ := μ) (s := D ∩ U)]

theorem specificity {i L : ℕ} (start : 0 < L) {κ η : ℝ} (pos : 0 < κ)
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real D) (mE : MeasurableSet E)
    (avoid : ∀ V ∈ leaves μ (t.R (i+L)) D (κ*L), V ⊆ Uᶜ →
      μ.real (V ∩ E) ≤ tolerance (κ*L) * μ.real V)
    (light : μ.real (D ∩ t.tail μ κ i L) ≤ tolerance (η * L) * μ.real D) :
    μ.real (D ∩ E) ≤
      μ.real (D ∩ U) + tolerance (η * L) * μ.real D + tolerance (κ*L) * μ.real D := by
  have mD := (t.R i).part_meas hd
  have mU := (t.R (i+1)).part_meas hu
  have mC := mD.inter mU.compl
  have mT := t.tail_meas μ κ i L
  have child (x : Ω) (hx : x ∈ Uᶜ) : (t.R (i+L)).atPoint x ⊆ Uᶜ := by
    intro y hy mem
    have z := (t.R (i+1)).stable (t.deeper_child start x hy)
    refine hx ?_
    rw [←(t.R (i+1)).eq_of_mem hu mem,z]
    exact (t.R (i+1)).mem x
  have outer (x : Ω) (hx : x ∈ D ∩ Uᶜ) : (t.R (i+L)).atPoint x ⊆ D ∩ Uᶜ := by
    refine subset_inter ?_ (child x hx.2)
    rw [←(t.R i).eq_of_mem hd hx.1]
    exact t.deeper i L x
  have small : tolerance (κ * L) ≤ 1 :=
    (tolerance_anti (mul_nonneg pos.le (Nat.cast_nonneg _))).trans_eq (by simp [tolerance])
  have upper := false_alarm μ (t.R (i+L)) mC mE mT (tolerance_pos _).le small outer
    (fun x hx skip a => avoid _ (t.off_tail μ hd live hx.1 skip a) (child _ hx.2))
  have cut := cut_mass μ (mD.inter mE) mU
  rw [inter_right_comm D E U,inter_right_comm D E Uᶜ] at cut
  have cheap : μ.real ((D ∩ Uᶜ) ∩ t.tail μ κ i L) ≤ tolerance (η * L) * μ.real D :=
    (measureReal_mono (inter_subset_inter inter_subset_left Subset.rfl)).trans light
  have cap := mul_le_mul_of_nonneg_left (measureReal_mono
    (μ := μ) (show D ∩ Uᶜ ⊆ D from inter_subset_left)) (tolerance_pos (κ*L)).le
  have inside := measureReal_mono (μ := μ) (show (D ∩ U) ∩ E ⊆ D ∩ U from inter_subset_left)
  linarith only [cut,upper,cheap,cap,inside]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A dichotomy for one child. Either every heavy descendant
inside it is apart from every heavy descendant outside it, or the
geometric pair price pays the whole edge entropy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

def pays (Q : Cells Ω) (D : Set Ω) (a : ℝ) (far : Ω → Ω → Prop) (K : Ω × Ω → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, Q.atPoint x ≠ Q.atPoint y → ¬ far x y →
    1 ≤ tolerance (a+a) * K (x,y)

theorem paid_or_apart (P : Cells Ω) {U : Set Ω} (hu : U ∈ Q.parts)
    (live : 0 < μ.real D) {a : ℝ} {far : Ω → Ω → Prop} {K : Ω × Ω → ℝ}
    (nn : ∀ p, 0 ≤ K p) (ok : Integrable K (μ.prod μ))
    (test : pays Q D a far K) :
    (∀ V ∈ leaves μ P D a, V ⊆ U → ∀ W ∈ leaves μ P D a, W ⊆ Uᶜ → cross far V W) ∨
      edgeCost μ D (D ∩ U) ≤ (Real.log 2)⁻¹ * pairPrice μ K D := by
  by_cases small : pairPrice μ K D < μ.real D
  · left
    intro V hv inn W hw out
    obtain ⟨v,dv,av⟩ := Finset.mem_filter.mp hv
    obtain ⟨w,dw,aw⟩ := Finset.mem_filter.mp hw
    by_contra bad
    apply not_le.mpr small
    refine obstruction μ nn ok (P.part_meas v) (P.part_meas w) dv dw live av.le aw.le ?_
    intro x hx y hy
    refine test x (dv hx) y (dw hy) ?_ (fun h => bad ⟨x,hx,y,hy,h⟩)
    intro eq
    have mem := Q.mem y
    rw [←eq,Q.eq_of_mem hu (inn hx)] at mem
    exact out hy mem
  right
  have price := gibbs_atom (w := μ.real (D ∩ U)) (a := μ.real D) measureReal_nonneg
    (measureReal_mono inter_subset_left) (q := 1) zero_le_one (fun _ => one_pos)
  rw [show bits 1 = 0 by simp [bits],mul_zero,zero_add,mul_one] at price
  rw [inv_mul_eq_div]
  exact price.trans (div_le_div_of_nonneg_right ((sub_le_self _ measureReal_nonneg).trans
    (le_of_not_gt small)) log_two_pos.le)

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert the three terms in a false positive bound to a fixed
fraction of the actual one-step surprise. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components

theorem threshold {O : Cells Ω} {a c : ℝ} (sub : B ⊆ D) (live : 0 < μ.real B)
    (high : 32 ≤ bits (μ.real B) - bits (μ.real D))
    (large : bits (μ.real B) - bits (μ.real D) ≤ 2*a)
    (long : bits (μ.real B) - bits (μ.real D) ≤ 2*c)
    (mE : MeasurableSet E) (read : O.refines (flag E mE))
    (seen : 1/4 * μ.real B ≤ μ.real (B ∩ E))
    (rare : μ.real (D ∩ E) ≤ μ.real B + tolerance c * μ.real D + tolerance a * μ.real D) :
    Tested μ O (1/4) (1/4) D B := by
  let s := bits (μ.real B) - bits (μ.real D)
  have dp := live.trans_le (measureReal_mono sub)
  have hp : 0 < μ.real (D ∩ E) :=
    (mul_pos (by norm_num) live).trans_le
      (seen.trans (measureReal_mono (inter_subset_inter sub Subset.rfl)))
  refine ⟨E,mE,read,seen,by linarith only [high],?_⟩
  apply (cost_iff hp dp _).mpr
  have inside : μ.real B ≤ tolerance (2 + 1/4 * s) * μ.real D := by
    apply (cost_iff live dp _).mp
    unfold s
    linarith only [high]
  have first : tolerance c * μ.real D ≤ tolerance (2 + 1/4 * s) * μ.real D := by
    apply mul_le_mul_of_nonneg_right _ dp.le
    apply tolerance_anti
    unfold s
    linarith only [long,high]
  have second : tolerance a * μ.real D ≤ tolerance (2 + 1/4 * s) * μ.real D := by
    apply mul_le_mul_of_nonneg_right _ dp.le
    apply tolerance_anti
    unfold s
    linarith only [large,high]
  have le := rare.trans (add_le_add (add_le_add inside first) second)
  rw [Grid.tolerance_add,show tolerance 2 = 1/4 by norm_num [tolerance]] at le
  change _ ≤ tolerance (1/4 * s) * μ.real D
  linarith only [le,mul_pos (tolerance_pos (1/4 * s)) dp]

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! The observation test needed by the entropy layer follows from
a packet test on the heavy descendants. The other case is absorbed
by the actual geometric price on pairs of paths in the parent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem packet_case {O : Cells Ω} {i L : ℕ} (start : 0 < L) {κ η : ℝ} (pos : 0 < κ)
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real (D ∩ U)) (high : 32 ≤ bits (μ.real (D ∩ U)) - bits (μ.real D))
    (large : bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ 2*(κ*L))
    (long : bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ 2*(η*L))
    (tails : t.passes μ κ η i L D (D ∩ U))
    {far : Ω → Ω → Prop} {K : Ω × Ω → ℝ} (nn : ∀ p, 0 ≤ K p)
    (ok : Integrable K (μ.prod μ)) (charge : pays (t.R (i+1)) D (κ*L) far K)
    (test : probes μ O (κ*L) (leaves μ (t.R (i+L)) D (κ*L)) far) :
    Tested μ O (1/4) (1/4) D (D ∩ U) ∨
      edgeCost μ D (D ∩ U) ≤ (Real.log 2)⁻¹ * pairPrice μ K D := by
  have dp := live.trans_le (measureReal_mono inter_subset_left)
  rcases paid_or_apart μ (t.R (i+L)) hu dp nn ok charge with apart|paid
  · have count := leaf_count μ (t.R (i+L)) ((t.R i).part_meas hd) dp (κ*L)
    obtain ⟨E,mE,read,hit,avoid⟩ := combine μ count test apart
    exact Or.inl (threshold μ inter_subset_left live high large long mE read
      (t.sensitivity μ start hd hu dp mE hit tails.1)
      (t.specificity μ start pos hd hu dp mE avoid tails.2))
  exact Or.inr paid

theorem probe_candidate {O : Cells Ω} {κ : ℝ} (pos : 0 < κ) {M : ℕ} (hm : 0 < M)
    (many : 16 ≤ κ * M) {r R : ℝ} (hr : 32 ≤ r) {i : ℕ} (hd : D ∈ (t.R i).parts)
    {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts) (cand : t.Candidate μ κ M r R i D U)
    {L : ℕ} (len : L = M * units μ D (D ∩ U))
    {far : Ω → Ω → Prop} {K : Ω × Ω → ℝ} (nn : ∀ p, 0 ≤ K p)
    (ok : Integrable K (μ.prod μ)) (charge : pays (t.R (i+1)) D (κ*L) far K)
    (test : probes μ O (κ*L) (leaves μ (t.R (i+L)) D (κ*L)) far) :
    Tested μ O (1/4) (1/4) D (D ∩ U) ∨
      edgeCost μ D (D ∩ U) ≤ (Real.log 2)⁻¹ * pairPrice μ K D := by
  have high := hr.trans cand.lower.le
  let u := units μ D (D ∩ U)
  have lower : bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ u := Nat.le_ceil _
  have live : 0 < u := by exact_mod_cast (show (0:ℝ) < u by linarith only [high,lower])
  have start : 0 < L := len.symm ▸ Nat.mul_pos hm live
  have big : (u:ℝ) ≤ 2 * (κ * L) := by
    rw [len,Nat.cast_mul]
    change (u:ℝ) ≤ 2 * (κ * ((M:ℝ)*u))
    have nn := Nat.cast_nonneg u (α := ℝ)
    linarith only [mul_le_mul_of_nonneg_right many nn,nn]
  have exactLen : (u:ℝ) = 2 * (slow M * L) := by
    rw [len,slow_mul hm]
    change (u:ℝ) = 2 * ((u:ℝ)/2)
    ring
  refine t.packet_case μ start pos hd hu cand.live high (lower.trans big)
    (lower.trans_eq exactLen) ?_ nn ok charge test
  rw [len]
  exact cand.tails

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A packet test is stated on the original atom of the target word
at every point. The refinement may be strictly coarser, even after
all products have been determined. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components


def apart (near far : Ω → Ω → Prop) (x y : Ω) :=
  ∃ v w, near x v ∧ near y w ∧ far v w

def packets (W O : Cells Ω) (D : Set Ω) (a : ℝ) (near far : Ω → Ω → Prop) :=
  ∀ s : Finset Ω, (↑s : Set Ω) ⊆ D → (s.card:ℝ) * tolerance a ≤ 1 →
  ∀ x ∈ s, ∃ E : Set Ω, ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧
    (∀ z ∈ D, near x z → 1/2 * μ.real (W.atPoint z) ≤ μ.real (W.atPoint z ∩ E)) ∧
    (∀ y ∈ s, apart near far x y → ∀ z ∈ D, near y z →
      μ.real (W.atPoint z ∩ E) ≤ tolerance (a+a) * μ.real (W.atPoint z))

theorem packets.probes {W O : Cells Ω} {a : ℝ} {near far : Ω → Ω → Prop}
    (h : packets μ W O D a near far) (mD : MeasurableSet D) (dp : 0 < μ.real D)
    (pos : 0 ≤ a) (read : W.refines P) (mesh : ∀ x ∈ D, ∀ y ∈ P.atPoint x, near x y) :
    Rare.probes μ O a (leaves μ P D a) far := by
  let L := leaves μ P D a
  have inside (V : L) : V.val ⊆ D := (Finset.mem_filter.mp V.property).2.1
  have part (V : L) : V.val ∈ P.parts := (Finset.mem_filter.mp V.property).1
  have pick (V : L) : ∃ x, x ∈ V.val := by
    obtain ⟨x,hx⟩ := P.represented (part V)
    exact ⟨x,hx ▸ P.mem x⟩
  choose c mem using pick
  let s := Finset.univ.image c
  have sub : (↑s : Set Ω) ⊆ D := by
    intro x hx
    obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside V (mem V)
  have cap : (s.card:ℝ) * tolerance a ≤ 1 := by
    have bound : s.card ≤ L.card := by
      simpa only [Finset.card_univ,Fintype.card_coe] using
        (Finset.card_image_le (f := c) (s := Finset.univ))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast bound : (s.card:ℝ) ≤ L.card)
      (tolerance_pos _).le).trans (leaf_count μ P mD dp a)
  have center (V : L) : c V ∈ s := Finset.mem_image.mpr ⟨V,Finset.mem_univ _,rfl⟩
  have close (V : L) (x : Ω) (hx : x ∈ V.val) : near (c V) x :=
    mesh _ (inside V (mem V)) _ (by rw [P.eq_of_mem (part V) (mem V)]; exact hx)
  have stable (V : L) (x : Ω) (hx : x ∈ V.val) : W.atPoint x ⊆ V.val := by
    rw [←P.eq_of_mem (part V) hx]
    exact read x
  intro V hv
  let v : L := ⟨V,hv⟩
  obtain ⟨E,mE,r,hit,avoid⟩ := h s sub cap (c v) (center v)
  refine ⟨E,mE,r,?_,?_⟩
  · have good := average μ W (P.part_meas (part v)) mE MeasurableSet.empty
      (by norm_num : (0:ℝ) ≤ 1/2) (stable v)
      (fun x hx _ _ => hit _ (inside v hx) (close v x hx))
    simpa only [compl_empty,inter_univ] using good
  · intro U hu crossVU
    let u : L := ⟨U,hu⟩
    obtain ⟨x,hx,y,hy,z⟩ := crossVU
    have separate : apart near far (c v) (c u) :=
      ⟨x,y,close v x hx,close u y hy,z⟩
    have small : tolerance (a+a) ≤ 1 :=
      (tolerance_anti (add_nonneg pos pos)).trans_eq (by simp [tolerance])
    have bound := false_alarm μ W (P.part_meas (part u)) mE MeasurableSet.empty
      (tolerance_pos _).le small (stable u)
      (fun w hw _ _ => avoid _ (center u) separate _ (inside u hw) (close u w hw))
    simpa only [inter_empty,measureReal_empty,zero_add] using bound

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! One full moving layer. The sole geometric inputs are the
pointwise packet test and the separation charge on pairs. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def supply (W O : Cells Ω) (κ : ℝ) (M : ℕ) (r R : ℝ)
    (i : ℕ) (K : Ω × Ω → ℝ) :=
  ∀ u : ℕ, r < u → u ≤ ⌈R⌉₊ → ∀ D ∈ (t.R i).parts, 0 < μ.real D →
    W.refines (t.R (i+M*u)) ∧
    ∃ near far : Ω → Ω → Prop,
      (∀ x ∈ D, ∀ y ∈ (t.R (i+M*u)).atPoint x, near x y) ∧
      packets μ W O D (κ * (M*u:ℕ)) near far ∧
      pays (t.R (i+1)) D (κ * (M*u:ℕ)) far K

def geometry (K : Ω × Ω → ℝ) (D U : Set Ω) :=
  (Real.log 2)⁻¹ * carry (pairPrice μ K) D U

omit [IsFiniteMeasure μ] in
theorem geometry_nn {K : Ω × Ω → ℝ} (nn : ∀ x, 0 ≤ K x) (D U : Set Ω) :
    0 ≤ geometry μ K D U :=
  mul_nonneg (inv_nonneg.mpr log_two_pos.le) (carry_nonneg (pairPrice_nn μ nn) D U)

omit [IsFiniteMeasure μ] in
theorem geometry_row {K : Ω × Ω → ℝ} (nn : ∀ x, 0 ≤ K x) (i : ℕ) :
    rowFee (t.R i) (t.R (i+1)) (geometry μ K) ≤
      (Real.log 2)⁻¹ * b * ∑ D ∈ (t.R i).parts, pairPrice μ K D := by
  rw [mul_assoc]
  simpa only [rowFee,geometry,←Finset.mul_sum] using mul_le_mul_of_nonneg_left
    (carry_total (t.list i) (pairPrice_nn μ nn)) (inv_nonneg.mpr log_two_pos.le)

theorem supplied_layer {W O : Cells Ω} {κ r R : ℝ} (pos : 0 < κ) {M : ℕ}
    (hm : 0 < M) (many : 16 ≤ κ * M) (hr : 32 ≤ r) {H i : ℕ} (stop : i + M * ⌈R⌉₊ ≤ H)
    {K : Ω × Ω → ℝ} (nn : ∀ x, 0 ≤ K x) (ok : Integrable K (μ.prod μ))
    (ready : t.supply μ W O κ M r R i K) :
    (1/32) * entropy μ univ (t.R (i+1)) (t.R i) ≤
      cmi μ (t.R (i+1)) O (t.R i) + t.totalFee μ κ M r R (1/32) H i (geometry μ K) := by
  rw [show (1/32:ℝ) = 1/4 * (1/4) / 2 by norm_num]
  refine t.candidate_layer μ pos hm many (by linarith) stop O (by norm_num) (by norm_num)
    (geometry μ K) (fun _ _ _ _ => geometry_nn μ nn _ _) ?_
  intro D hd U hu cand
  let u := units μ D (D ∩ U)
  have high : r < u := cand.lower.trans_le (Nat.le_ceil _)
  have cap : u ≤ ⌈R⌉₊ := Nat.ceil_mono cand.upper.le
  have live := cand.live.trans_le (measureReal_mono inter_subset_left)
  obtain ⟨read,near,far,mesh,test,charge⟩ := ready u high cap D hd live
  have localTests := packets.probes μ test ((t.R i).part_meas hd) live
    (mul_nonneg pos.le (Nat.cast_nonneg _)) read mesh
  rw [geometry,carry_eq μ cand.live]
  exact t.probe_candidate μ pos hm many hr hd hu cand rfl nn ok charge localTests

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Only actual moving splits are selected. Unselected steps
are paid by their entropies. Padding beyond the terminal depth
costs zero, no matter how long the future packet tests look ahead. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

structure Schedule (W O : Cells Ω) (I : Finset ℕ) (d M : ℕ) (κ r R : ℝ)
    (K : ℕ → Ω × Ω → ℝ) : Prop where
  positive : 0 < κ
  period : 0 < M
  many : 16 ≤ κ * M
  base : 32 ≤ r
  selected : I ⊆ Finset.range d
  honest : t.honest μ
  padded : ∀ j, d ≤ j → t.R (j+1) = t.R j
  nonnegative : ∀ i ∈ I, ∀ p, 0 ≤ K i p
  integrable : ∀ i ∈ I, Integrable (K i) (μ.prod μ)
  detect : ∀ i ∈ I, ∀ D ∈ (t.R i).parts, detects (t.R (i+1)) D (K i)
  ready : ∀ i ∈ I, t.supply μ W O κ M r R i (K i)

def costAt (I : Finset ℕ) := ∑ i ∈ I, entropy μ univ (t.R (i+1)) (t.R i)

def price (I : Finset ℕ) (K : ℕ → Ω × Ω → ℝ) :=
  ∑ i ∈ I, ∑ D ∈ (t.R i).parts, pairPrice μ (K i) D

variable {W O : Cells Ω} {I : Finset ℕ} {d M : ℕ} {κ r R : ℝ}
    {K : ℕ → Ω × Ω → ℝ}


theorem stopped (plan : t.Schedule μ W O I d M κ r R K) {j : ℕ} (endAt : d ≤ j) :
    μ.real (t.E j) = 0 := by
  have le := t.fixed μ plan.honest j
  simp only [plan.padded j endAt,entropy,score,absorbed
    (show (t.R j).refines (t.R j) from fun _ => Subset.rfl)] at le
  simp only [sub_self,integral_zero] at le
  exact le_antisymm le measureReal_nonneg

theorem errors_budget (plan : t.Schedule μ W O I d M κ r R K)
    {H : ℕ} (le : d ≤ H) :
    (∑ j ∈ Finset.range H, μ.real (t.E j)) ≤
      t.costAt μ (Finset.range d \ I) + 2 * t.price μ I K := by
  rw [←Finset.sum_subset (s₁ := Finset.range d) (s₂ := Finset.range H)
    (f := fun j => μ.real (t.E j)) (Finset.range_mono le)
    (fun j _ hj => t.stopped μ plan (le_of_not_gt (mt Finset.mem_range.mpr hj))),
    ←Finset.sum_sdiff plan.selected,costAt,price,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => t.fixed μ plan.honest i)
    (Finset.sum_le_sum fun i hi => t.moving μ plan.honest i (plan.nonnegative i hi)
      (plan.integrable i hi) (plan.detect i hi))

omit [IsFiniteMeasure μ] in
theorem geometry_budget (plan : t.Schedule μ W O I d M κ r R K) :
    (∑ i ∈ I, rowFee (t.R i) (t.R (i+1)) (geometry μ (K i))) ≤
      (Real.log 2)⁻¹ * b * t.price μ I K := by
  rw [price,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => t.geometry_row μ (plan.nonnegative i hi) i

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! The fee for a trial is explicit. It only involves the fixed
entropy, the geometric charge and the number of actual moving splits.
Neither the physical depth nor the number of possible tests appears. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def weight (b M : ℕ) (κ r : ℝ) :=
  coefficient κ (slow M) b + b * ((Real.log 2)⁻¹ + r)

def expense (I : Finset ℕ) (d M : ℕ) (κ r R : ℝ) (K : ℕ → Ω × Ω → ℝ) :=
  weight b M κ r * (t.costAt μ (Finset.range d \ I) + 2 * t.price μ I K) +
    b * (2 / Real.log 2) * ((I.card:ℝ) * tolerance (R/2)) * μ.real univ +
    (Real.log 2)⁻¹ * b * t.price μ I K

def movingFee (d M : ℕ) (κ r R : ℝ) (K : ℕ → Ω × Ω → ℝ) (i : ℕ) :=
  t.totalFee μ κ M r R (1/32) (d + M * ⌈R⌉₊) i (geometry μ (K i))

def fee (I : Finset ℕ) (d M : ℕ) (κ r R : ℝ) (K : ℕ → Ω × Ω → ℝ) (i : ℕ) :=
  if i ∈ I then t.movingFee μ d M κ r R K i else
    1/32 * entropy μ univ (t.R (i+1)) (t.R i)

variable {W O : Cells Ω} {I : Finset ℕ} {d M : ℕ} {κ r R : ℝ}
    {K : ℕ → Ω × Ω → ℝ}


theorem weight_nn (b : ℕ) (hm : 0 < M) (pos : 0 < κ) (hr : 0 ≤ r) :
    0 ≤ weight b M κ r := by
  have lt : tolerance (slow M) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (slow_pos hm))
  have n := sub_pos.mpr lt
  have h := tariff_pos (κ/4) b
  have a := log_two_pos
  unfold weight coefficient
  positivity

theorem moving_bound (plan : t.Schedule μ W O I d M κ r R K) :
    (∑ i ∈ I, t.movingFee μ d M κ r R K i) ≤
      1/32 * t.expense μ I d M κ r R K := by
  have sub : I ⊆ Finset.range (d + M * ⌈R⌉₊) :=
    plan.selected.trans (Finset.range_mono (Nat.le_add_right d _))
  have h := t.total_bound μ plan.positive plan.period
    (le_trans (by norm_num) plan.base) sub (by norm_num : (0:ℝ) ≤ 1/32)
    R (fun i => geometry μ (K i))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have w := weight_nn b plan.period plan.positive (le_trans (by norm_num) plan.base)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (t.errors_budget μ plan (Nat.le_add_right _ _)) w)
    le_rfl) (t.geometry_budget μ plan)

theorem step_fee (plan : t.Schedule μ W O I d M κ r R K) (i : ℕ) (hi : i < d) :
    1/32 * entropy μ univ (t.R (i+1)) (t.R i) ≤
      cmi μ (t.R (i+1)) O (t.R i) + t.fee μ I d M κ r R K i := by
  rw [fee]
  split
  · rename_i sel
    exact t.supplied_layer μ plan.positive plan.period plan.many plan.base
      (Nat.add_le_add_right hi.le _) (plan.nonnegative _ sel)
      (plan.integrable _ sel) (plan.ready _ sel)
  exact le_add_of_nonneg_left (cmi_nonneg μ _ _ _)

theorem total_fee (plan : t.Schedule μ W O I d M κ r R K) :
    (∑ i ∈ Finset.range d, t.fee μ I d M κ r R K i) ≤
      1/32 * (t.costAt μ (Finset.range d \ I) + t.expense μ I d M κ r R K) := by
  rw [←Finset.sum_sdiff plan.selected,mul_add,costAt,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_
  · rw [fee,if_neg (Finset.mem_sdiff.mp hi).2]
  · exact (Finset.sum_congr rfl (fun i hi => if_pos hi)).le.trans (t.moving_bound μ plan)

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A moving schedule makes an actual trial at one scale in the
normalized finite alphabet system. The resulting fee is exactly
the quantity used in the cofinal-scale criterion. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem moving_trial {V : Plane K} {g : ℕ → ℕ} {D : ℝ} {n : ℕ}
    {keep μ : Measure (Path A)} [IsFiniteMeasure keep] [IsFiniteMeasure μ]
    (sub : keep ≤ p.law) (cover : covers (words A n) keep μ)
    (density : Dominates p.law μ D)
    {O : Cells (Path A)} (capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
      (gap A n (g n))).refines O)
    {b : ℕ} {t : Rare.Tree (Path A) b} {I : Finset ℕ} {d M : ℕ} {κ low high : ℝ}
    {price : ℕ → Path A × Path A → ℝ}
    (plan : t.Schedule μ (words A n) O I d M κ low high price)
    (initial : (words A n).refines (t.R 0))
    (fine : (t.R 0).refines (Natural.word s (offsets c V) n))
    (last : (words A n).refines (t.R d)) (solved : (t.R d).refines (productLabel (induced s c V) n)) :
    ∃ q : Trial r norm p V g D (1/32) n,
      q.initialCost = entropy μ univ (t.R 0) (Natural.word s (offsets c V) n) ∧
      q.rejected ≤ 1/32 * (t.costAt μ (Finset.range d \ I) +
        t.expense μ I d M κ low high price) ∧
      q.lost = (p.law - keep).real univ * (Real.log (Fintype.card A) / Real.log 2) := by
  let q : Trial r norm p V g D (1/32) n := {
    keep := keep
    law := μ
    sub := sub
    cover := cover
    density := density
    observe := O
    capture := capture
    history := t.R
    depth := d
    initial := initial
    fine := fine
    nest := fun i _ => t.nest i
    last := last
    solved := solved
    fee := t.fee μ I d M κ low high price
    step := t.step_fee μ plan }
  exact ⟨q,rfl,t.total_fee μ plan,rfl⟩

end CutOverlaps.Dictionary.MetricCode
end
