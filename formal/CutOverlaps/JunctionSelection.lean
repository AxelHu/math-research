import CutOverlaps.JunctionPacking
import CutOverlaps.RotationWordLaws

/-! Pass between finite atomic weights and measures on the entire
countable space. Testing the discarded tail ensures that every
chosen trial is carried by the same finite set. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {R : Measure X → Prop}

def carried (S : Finset X) (R : Measure X → Prop) (v : S → ℝ) :=
  ∃ q : Measure X, FiniteLaw q ∧ R q ∧ q (↑S : Set X)ᶜ = 0 ∧ v = atoms S q

omit [Countable X] in
theorem restricted {S : Finset X} (small : μ.real (↑S : Set X)ᶜ ≤ 1/16)
    (yes : Flexible μ (1/8) R) : Offer.rich (atoms S μ) (1/16) (carried S R) := by
  intro T cheap
  let U := (↑S : Set X)ᶜ ∪ Subtype.val '' T
  have cap : μ.real U ≤ 1/8 :=
    (measureReal_union_le _ _).trans
      ((add_le_add small ((atoms_cost S T μ).trans cheap)).trans (by norm_num))
  obtain ⟨q,hq,rq,hU⟩ := yes _ cap
  haveI := hq.1
  have z : q (↑S : Set X)ᶜ = 0 := measure_mono_null subset_union_left hU
  refine ⟨atoms S q,atoms_law z,⟨q,hq,rq,z,rfl⟩,?_⟩
  intro x hx
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    (measure_mono_null (singleton_subset_iff.mpr (Or.inr ⟨x,hx,rfl⟩ : x.val ∈ U)) hU)

omit [IsProbabilityMeasure μ] in
theorem by_atoms {ν : Measure X} (h : ∀ x, μ {x} ≤ ν {x}) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro S m
  rw [←Measure.tsum_indicator_apply_singleton μ S m,←Measure.tsum_indicator_apply_singleton ν S m]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ S
  · simpa only [indicator_of_mem hx] using h x
  simp [hx]

theorem carry {S : Finset X} {a : Fin k → ℝ} (ha : Offer.law a)
    {q : Fin k → Measure X} (fq : ∀ i, FiniteLaw (q i))
    (z : ∀ i, q i (↑S : Set X)ᶜ = 0)
    (le : ∀ x, Offer.mix a (fun i => atoms S (q i)) x ≤ 16*atoms S μ x) :
    (∑ i, ENNReal.ofReal (a i) • q i) ≤ (16 : ℝ≥0∞) • μ := by
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fq i).1
  apply by_atoms
  intro x
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  by_cases hx : x ∈ S
  · have h := ENNReal.ofReal_le_ofReal (le ⟨x,hx⟩)
    simp only [Offer.mix,atoms] at h
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha.1 i) measureReal_nonneg),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),ofReal_measureReal] at h
    simp only [ENNReal.ofReal_mul (ha.1 _)] at h
    norm_num at h
    exact h
  have zero (i) : q i {x} = 0 := measure_mono_null
    (singleton_subset_iff.mpr (show x ∈ (↑S : Set X)ᶜ from hx)) (z i)
  simp [zero]

end CutOverlaps.History.Junction.Layer
end

/-! The one-coordinate alternative on a countable space. The
only new laws needed are the finite witnesses and point masses. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {P : Measure X → Prop} {L : ℝ}

def debit (P : Measure X → Prop) (q : Measure X) : ℝ :=
  if P q then 1/2 else 1

def turn (P : Measure X → Prop) (s : ℝ) (q : Measure X) : ℝ :=
  if Flexible q s P then Offer.decay s else 1

def Paid (P : Measure X → Prop) (q : Measure X) :=
  FiniteLaw q ∧ (P q ∨ ∃ x, q = Measure.dirac x)

omit [Countable X] [MeasurableSingletonClass X] in
theorem turn_pos (hs : s ≤ 1) (P : Measure X → Prop) (q : Measure X) :
    0 < turn P s q := by
  unfold turn Offer.decay
  split <;> linarith

omit [Countable X] [MeasurableSingletonClass X] in
theorem debit_pos (P : Measure X → Prop) (q : Measure X) : 0 < debit P q := by
  unfold debit
  split <;> norm_num

omit [Countable X] in
theorem fallback (x : X) (pos : 0 < L) :
    Paid P (Measure.dirac x) ∧
    (∫ y, F y ∂Measure.dirac x) + L*debit P (Measure.dirac x) ≤ F x+L := by
  refine ⟨⟨FiniteLaw.single _,Or.inr ⟨_,rfl⟩⟩,?_⟩
  rw [integral_dirac]
  unfold debit
  split <;> linarith

theorem choice (h : UnitTest F) (pos : 0 < L) (s : ℝ) (P : Measure X → Prop)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ q, Paid P q ∧ (∫ y, F y ∂q) + L*debit P q ≤
      (∫ y, F y ∂μ) + L*turn P s μ := by
  let z := ∫ y, F y ∂μ
  unfold turn
  split
  next yes =>
    by_cases cheap : ∃ x, F x + L ≤ z + L*Offer.decay s
    · obtain ⟨x,hx⟩ := cheap
      exact ⟨_,(fallback (P := P) (F := F) x pos).1,(fallback (P := P) (F := F) x pos).2.trans hx⟩
    push Not at cheap
    let b := z + L*Offer.decay s-L
    let T := {x | b+L/2 < F x}
    have low : μ.real T ≤ s := by
      have u (x) : b + T.indicator (fun _ => L/2) x ≤ F x := by
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]
          exact (show b+L/2 < F x from hx).le
        rw [indicator_of_notMem hx,add_zero]
        exact sub_le_iff_le_add.mpr (cheap x).le
      have a := integral_mono
        ((integrable_const b).add ((integrable_const (L/2)).indicator (measurable T)))
        (h.integrable μ) u
      simp only [Pi.add_apply] at a
      rw [integral_add (integrable_const b) ((integrable_const (L/2)).indicator (measurable T)),
        integral_const,probReal_univ,one_smul,integral_indicator_const _ (measurable T),
        smul_eq_mul] at a
      apply le_of_mul_le_mul_right _ (half_pos pos)
      unfold b z Offer.decay at a
      linarith only [a]
    obtain ⟨q,hq,gq,no⟩ := yes T low
    haveI := hq.1
    have le : ∀ᵐ x ∂q, F x ≤ b+L/2 := ae_iff_of_countable.mpr fun x hx =>
      le_of_not_gt (out_of_null no x hx)
    have u := integral_mono_ae (h.integrable q)
      (integrable_const _ : Integrable (fun _ => b+L/2) q) le
    rw [integral_const,probReal_univ,one_smul] at u
    refine ⟨q,⟨hq,Or.inl gq⟩,?_⟩
    rw [debit,if_pos gq]
    unfold b z at u
    linarith only [u]
  obtain ⟨x,l⟩ := exists_le_integral (h.integrable μ)
  rw [mul_one]
  exact ⟨_,(fallback (P := P) (F := F) x pos).1,(fallback (P := P) (F := F) x pos).2.trans (add_le_add_left l _)⟩

end CutOverlaps.History.Junction.Layer
end

/-! The rich word law has a positive mass of rich edge classes.
Every failed conditional test is charged only on its own fibre. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

def request (r : ℕ) (P : Property A) (n : ℕ) (q : Measure (Word A n)) :=
  Good r q ∧ P n q

def eligible (h : r ≤ n) (s : ℝ) (P : Property A) :=
  ready (source p n) (edge h) s (request r P n)

theorem available (h : r ≤ n) (pt : 0 < t) (yes : Rich p r n t P) :
    t/2 < (source p n).real (eligible p h (t/2) P) := by
  let μ := source p n
  let B : Word A n → Word A r × Word A r := edge h
  let R := request r P n
  let A₀ := ready μ B (t/2) R
  let U := fun e => Flexible (kernel μ B e) (t/2) R
  have bad (e) : ∃ T : Set (Word A n), (kernel μ B e).real T ≤ t/2 ∧
      (¬ U e → ∀ v, FiniteLaw v → R v → v T ≠ 0) := by
    by_cases ok : U e
    · exact ⟨∅,by simpa using (half_pos pt).le,fun no => (no ok).elim⟩
    unfold U Flexible at ok
    push Not at ok
    obtain ⟨T,cost,no⟩ := ok
    exact ⟨T,cost,fun _ => no⟩
  choose T cheap fails using bad
  let F := {x | x ∈ T (B x)}
  have low := collect μ B T cheap
  change t/2 < μ.real A₀
  by_contra! small
  have cost : μ.real (A₀ ∪ F) ≤ t :=
    (measureReal_union_le _ _).trans ((add_le_add small low).trans_eq (add_halves t))
  obtain ⟨q,fq,gq,pq,avoid⟩ := yes _ cost
  haveI := fq.1
  obtain ⟨u,e,same⟩ := gq
  have s (x) (hx : q {x} ≠ 0) : B x = e := same x hx
  have no : ¬U e := by
    obtain ⟨x,hx⟩ := positive_atom q
    intro ok
    apply out_of_null avoid x hx
    exact Or.inl (show U (B x) by rw [s x hx]; exact ok)
  apply fails e no q fq ⟨⟨u,e,same⟩,pq⟩
  apply null_of_out
  intro x hx he
  exact out_of_null avoid x hx (Or.inr (show x ∈ T (B x) by rw [s x hx]; exact he))

end CutOverlaps.History.Junction.Layer
end

/-! Retain only the two outside edges after concatenation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem edge_join (h : r ≤ n) (u : r ≤ (k+1)*n) (w : Fin (k+1) → Word A n) :
    edge u (join w) = ((edge h (w 0)).1,(edge h (w (Fin.last k))).2) := by
  apply Prod.ext
  · funext i
    change join w ⟨i.val,i.isLt.trans_le u⟩ = w 0 ⟨i.val,i.isLt.trans_le h⟩
    rw [←join_at w]
    congr 1
  · funext i
    change join w ⟨(k+1)*n-r+i.val,by omega⟩ =
      w (Fin.last k) ⟨n-r+i.val,by omega⟩
    rw [←join_at w]
    congr 1
    apply Fin.ext
    change (k+1)*n-r+i.val = n-r+i.val + n*k
    rw [Nat.succ_mul,Nat.mul_comm n]
    omega

omit [Countable A] in
theorem Good.dirac (h : r ≤ n) (w : Word A n) : Good r (Measure.dirac w) := by
  refine ⟨h,edge h w,?_⟩
  intro v hv
  by_cases z : w = v
  · rw [z]
  exact False.elim (hv (by simp [z]))

theorem Good.outer (pk : 0 < k) {q : Fin k → Measure (Word A n)}
    (fq : ∀ i, FiniteLaw (q i)) (ok : ∀ i, Good r (q i))
    {v : Measure (Word A (k*n))} (le : v ≤ (2:ℝ≥0∞) • (Measure.pi q).map join) :
    Good r v := by
  cases k with
  | zero => omega
  | succ k =>
    haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fq i).1
    obtain ⟨h,a,ha⟩ := ok 0
    obtain ⟨_,b,hb⟩ := ok (Fin.last k)
    have u : r ≤ (k+1)*n := by rw [Nat.succ_mul]; omega
    refine ⟨u,(a.1,b.2),?_⟩
    intro w hw
    obtain ⟨y,hy,rfl⟩ := map_live (dominated_live le hw)
    rw [edge_join h,ha _ (pi_live q hy _),hb _ (pi_live q hy _)]

end CutOverlaps.History.Junction.Layer
end

/-! Redraw all coordinates independently, each conditional on its
own label. No compatibility between different labels is assumed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable (μ) (B : X → Y)

def lottery (w : Fin k → X) := Measure.pi (fun i => draw μ B (w i))

omit [Countable X] [MeasurableSingletonClass X] in
instance lottery_prob (w : Fin k → X) : IsProbabilityMeasure (lottery μ B w) := by
  unfold lottery
  infer_instance

def redraw (G : (Fin k → X) → ℝ) (w : Fin k → X) := ∫ y, G y ∂lottery μ B w

theorem redraw_unit {G : (Fin k → X) → ℝ} (h : UnitTest G) :
    UnitTest (redraw μ B G) := fun _ => h.mean _

theorem lottery_keeps (w : Fin k → X) :
    ∀ᵐ y ∂lottery μ B w, B ∘ y = B ∘ w := by
  apply ae_iff_of_countable.mpr
  intro y hy
  funext i
  exact ae_iff_of_countable.mp (draw_keeps μ B (w i)) _
    (pi_live (fun j => draw μ B (w j)) hy i)

theorem redraw_cons {G : (Fin (k+1) → X) → ℝ} (h : UnitTest G)
    (x : X) (w : Fin k → X) :
    redraw μ B G (Fin.cons x w) =
      ∫ a, ∫ y, G (Fin.cons a y) ∂lottery μ B w ∂draw μ B x := by
  unfold redraw lottery
  rw [pi_head _ h]
  simp only [Fin.cons_zero,Fin.cons_succ]

end CutOverlaps.History.Junction.Layer
end

/-! Disjoint groups of alternate samples. The number of slots and
the sampling pattern will be fixed before any block length is chosen. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

def blocks (k n : ℕ) (x : Path A) : Fin k → Word A n := fun i => block (i.val*n) n x

def slots (T : Set (Word A n)) (w : Fin k → Word A n) :=
  Finset.univ.filter fun i => w i ∈ T

def failure (T : Set (Word A n)) (m k : ℕ) :=
  {x | (slots T (blocks k n x)).card < m}

omit [Countable A] [MeasurableSingletonClass A] in
theorem blocks_m (k n : ℕ) : Measurable (blocks (A := A) k n) :=
  measurable_pi_lambda _ fun _ => measurable_block _ _

theorem failure_m (T : Set (Word A n)) (m k : ℕ) : MeasurableSet (failure T m k) :=
  (blocks_m k n) (measurable {w | (slots T w).card < m})

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A]

theorem blocks_join (k n : ℕ) (x : Path A) :
    join (blocks k n x) = block 0 (k*n) x := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [join_at]
  change x ((↑(a.val*n : ℕ):ℤ) + b.val) = x ((0:ℤ) + (↑(b.val + n*a.val : ℕ):ℤ))
  congr 1
  push_cast
  ring

variable {d : ℕ}

theorem enough (T : Set (Word A n)) (d m : ℕ) (x : Path A)
    (ok : ∀ i : Fin m, future (shift (↑((2*d*i.val)*n:ℕ)) x) ∉ misses T d) :
    m ≤ (slots T (blocks (m*(2*d)) n x)).card := by
  have find (i : Fin m) : ∃ j : Fin d,
      probe n j.val (future (shift (↑((2*d*i.val)*n:ℕ)) x)) ∈ T := by
    by_contra! bad
    exact ok i fun j hj => bad ⟨j,hj⟩
  choose j good using find
  let f : Fin m → Fin (m*(2*d)) := fun i =>
    finProdFinEquiv (i,⟨2*(j i).val,Nat.mul_lt_mul_of_pos_left (j i).isLt (by decide)⟩)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)
  apply le_trans (le_of_eq ((Finset.card_univ (α := Fin m)).trans (Fintype.card_fin m)).symm)
  apply Finset.card_le_card_of_injOn f _ inj.injOn
  intro i _
  apply Finset.mem_filter.mpr
  have eq : blocks (m*(2*d)) n x (f i) =
      probe n (j i).val (future (shift (↑((2*d*i.val)*n:ℕ)) x)) := by
    funext a
    rw [probe_eq]
    simp only [blocks,block,shift,show (f i).val = 2*(j i).val + 2*d*i.val from rfl]
    congr 1
    push_cast
    ring
  exact ⟨Finset.mem_univ _,eq ▸ good i⟩

end CutOverlaps.History.Junction.Layer
end

/-! A finite ensemble on the original countable alphabet, with
constant 16 independent of all word lengths and collar widths. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

theorem extract (yes : Rich p r n (1/8) P) : Nonempty (Ensemble p n P) := by
  let μ := source p n
  have h : Flexible μ (1/8) (P n) := by
    intro T cheap
    obtain ⟨q,hq,_,good,avoid⟩ := yes T cheap
    exact ⟨q,hq,good,avoid⟩
  obtain ⟨S,small⟩ := cutoff μ
  have offer := restricted small h
  have nn (x) : 0 ≤ atoms S μ x := measureReal_nonneg
  obtain ⟨k,a,v,ha,hv,le⟩ := packing nn offer
  unfold carried at hv
  choose q fq good z eq using hv
  rw [funext eq] at le
  exact ⟨⟨k,a,q,ha,fq,good,carry ha fq z le⟩⟩

end CutOverlaps.History.Junction.Layer
end

/-! Choose the first coordinate at the remaining product budget
and recurse on the tail. No finite truncation of the input
distribution is used here. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {P : Measure X → Prop} {L : ℝ}

theorem selection (P : Measure X → Prop) (hs : s ≤ 1)
    (q : Fin k → Measure X) (prob : ∀ i, IsProbabilityMeasure (q i))
    {G : (Fin k → X) → ℝ} (h : UnitTest G) (pos : 0 < L) :
    ∃ y : Fin k → Measure X, (∀ i, Paid P (y i)) ∧
      (∫ w, G w ∂Measure.pi y) + L * ∏ i, debit P (y i) ≤
      (∫ w, G w ∂Measure.pi q) + L * ∏ i, turn P s (q i) := by
  induction k generalizing L with
  | zero => exact ⟨q,fun i => Fin.elim0 i,by simp⟩
  | succ k ih =>
    let v := fun i : Fin k => q i.succ
    haveI pv : ∀ i, IsProbabilityMeasure (v i) := fun i => prob _
    let B := ∏ i, turn P s (v i)
    have pB : 0 < B := Finset.prod_pos fun _ _ => turn_pos hs P _
    let F x := ∫ w, G (Fin.cons x w) ∂Measure.pi v
    have unit : UnitTest F := fun x =>
      UnitTest.mean (F := fun w => G (Fin.cons x w)) (fun _ => h _) (Measure.pi v)
    obtain ⟨a,ha,price⟩ := choice unit (mul_pos pos pB) s P (q 0)
    haveI := ha.1.1
    let H := fun w : Fin k → X => ∫ x, G (Fin.cons x w) ∂a
    have test : UnitTest H := fun w =>
      UnitTest.mean (F := fun x => G (Fin.cons x w)) (fun _ => h _) a
    obtain ⟨y,hy,le⟩ := ih v pv test (mul_pos pos (debit_pos P a))
    let z : Fin (k+1) → Measure X := Fin.cons a y
    have hz : ∀ i, Paid P (z i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hy i
    haveI : ∀ i, IsProbabilityMeasure (z i) := fun i => (hz i).1.1
    have exchange : (∫ w, H w ∂Measure.pi v) = ∫ x, F x ∂a := by
      have f : UnitTest (fun p : X × (Fin k → X) => G (Fin.cons p.1 p.2)) :=
        fun _ => h _
      exact (integral_integral_swap
        (f := fun x w => G (Fin.cons x w)) (f.integrable _)).symm
    rw [exchange] at le
    refine ⟨z,hz,?_⟩
    rw [pi_head q h,pi_tail z h,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [z,Fin.cons_zero,Fin.cons_succ]
    change (∫ w, H w ∂Measure.pi y) + L*(debit P a * ∏ i, debit P (y i)) ≤
      (∫ x, F x ∂q 0) + L*(turn P s (q 0) * B)
    change (∫ w, H w ∂Measure.pi y) + L*debit P a*(∏ i, debit P (y i)) ≤
      (∫ x, F x ∂a) + L*debit P a*B at le
    linarith only [le,price]

end CutOverlaps.History.Junction.Layer
end

/-! The label need not have a bounded density. All that is used
in passing a label-dependent weight through the tower is its
integrability. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable (μ) (B : X → Y)

omit [Countable X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem integrable_one {u : X → ℝ} (h : (∫ x, u x ∂μ) = 1) : Integrable u μ := by
  by_contra no
  exact one_ne_zero (h.symm.trans (integral_undef no))

omit [IsProbabilityMeasure μ] in
theorem UnitTest.weighted (h : UnitTest F) {u : X → ℝ} (hi : Integrable u μ) :
    Integrable (fun x => u x * F x) μ := by
  apply hi.mul_bdd (c := 1) (measurable_of_countable F).aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2

variable [Countable Y]

theorem weighted_tower {u : Y → ℝ} (hi : Integrable (fun x => u (B x)) μ)
    (h : UnitTest F) :
    (∫ x, u (B x) * (∫ y, F y ∂draw μ B x) ∂μ) = ∫ x, u (B x) * F x ∂μ := by
  have eq (x) : (∫ y, u (B y) * F y ∂draw μ B x) =
      u (B x) * (∫ y, F y ∂draw μ B x) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [draw_keeps μ B x] with y hy
    rw [hy]
  have av : UnitTest (fun x => ∫ y, F y ∂draw μ B x) := fun _ => h.mean _
  have i : Integrable (fun x => ∫ y, u (B y) * F y ∂draw μ B x) μ := by
    simp only [eq]
    exact av.weighted μ hi
  simpa only [eq] using tower μ B _ (h.weighted μ hi) i

end CutOverlaps.History.Junction.Layer
end

/-! Uniform shortage estimate for a fixed positive edge density.
Take the number of blocks first. All sufficiently long blocks
then work, including sets of words varying with their length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

variable {d : ℕ}

theorem short (T : Set (Word A n)) (mix : Mixes p n δ) (nn : 0 ≤ δ)
    (ht : 0 < t) (high : t ≤ (source p n).real T) (d m : ℕ) :
    p.μ.real (failure T m (m*(2*d))) ≤ m*((1-t)^d + d*δ) := by
  let U := future ⁻¹' misses T d
  let V := fun i : Fin m => shift (↑((2*d*i.val)*n:ℕ)) ⁻¹' U
  have sub : failure T m (m*(2*d)) ⊆ ⋃ i ∈ Finset.univ, V i := by
    intro x hx
    by_contra no
    change (slots T (blocks (m*(2*d)) n x)).card < m at hx
    apply (not_le_of_gt hx)
    exact enough T d m x fun i h => no (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,h⟩)
  apply (measureReal_mono (μ := p.μ) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le Finset.univ V).trans
  have eq (i : Fin m) : p.μ.real (V i) = p.μ.real U :=
    (p.moves _).measureReal_preimage (future_m (misses_m T d)).nullMeasurableSet
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (rare_misses p mix nn ht high d) (Nat.cast_nonneg m)

def Plenty (t : ℝ) (m k n : ℕ) :=
  ∀ T : Set (Word A n), t ≤ (source p n).real T → p.μ.real (failure T m k) ≤ 1/16

theorem plan (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (ht : 0 < t) (st : t ≤ 1) (pm : 0 < m) :
    ∃ k, 2 ≤ k ∧ ∀ᶠ n in atTop, Plenty p t m k n := by
  have pM : 0 < (m:ℝ) := Nat.cast_pos.mpr pm
  let η := 1/(32*m:ℝ)
  have pe : 0 < η := by unfold η; positivity
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr st)
    (sub_lt_self 1 ht)
  obtain ⟨d,small,pd⟩ := ((lim.eventually_lt_const pe).and (eventually_gt_atTop 0)).exists
  have dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr pd
  have hd := div_pos pe dpos
  refine ⟨m*(2*d),by nlinarith,?_⟩
  filter_upwards [Bridge.beta tr pos hd] with n hn
  intro T high
  apply (short p T hn hd.le ht high d m).trans
  have e : (d:ℝ)*(η/d) = η := mul_div_cancel₀ _ dpos.ne'
  have f : (m:ℝ)*(η+η) = 1/16 := by unfold η; field_simp; ring
  exact (mul_le_mul_of_nonneg_left (add_le_add small.le e.le) pM.le).trans_eq f

end CutOverlaps.History.Junction.Layer
end

/-! Counting the successful coordinates. The penalty schedule is
the same as for a finite alphabet. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {P : Measure X → Prop} {L : ℝ}

variable {q : Fin k → Measure X} {S : Finset (Fin k)}

omit [Countable X] [MeasurableSingletonClass X] in
theorem turns (ps : 0 < s) (hs : s ≤ 1)
    (ready : ∀ i ∈ S, Flexible (q i) s P) :
    (∏ i, turn P s (q i)) ≤ (Offer.decay s)^S.card := by
  rw [←Offer.turns]
  apply Finset.prod_le_prod (fun _ _ => (turn_pos hs _ _).le)
  intro i _
  unfold Offer.turn turn
  split_ifs with a b c
  · exact le_rfl
  · unfold Offer.decay
    linarith
  · exact False.elim (a (ready i c))
  · exact le_rfl

theorem seats (P : Measure X → Prop) (ps : 0 < s) (hs : s ≤ 1)
    (prob : ∀ i, IsProbabilityMeasure (q i))
    (ready : ∀ i ∈ S, Flexible (q i) s P)
    {G : (Fin k → X) → ℝ} (h : UnitTest G)
    (low : (∫ w, G w ∂Measure.pi q) ≤ 1/4)
    (many : (2:ℝ)^l * Offer.decay s ^ S.card ≤ 1/4) :
    ∃ (y : Fin k → Measure X) (V : Finset (Fin k)), (∀ i, FiniteLaw (y i)) ∧
      (∀ i ∈ V, P (y i)) ∧ (∀ i ∉ V, ∃ x, y i = Measure.dirac x) ∧ l ≤ V.card ∧
      (∫ w, G w ∂Measure.pi y) ≤ 1/2 := by
  have pos : 0 < (2:ℝ)^l := by positivity
  obtain ⟨y,paid,step⟩ := selection P hs q prob h pos
  let V := Finset.univ.filter fun i => P (y i)
  have e (i : Fin k) : debit P (y i) = if i ∈ V then (1:ℝ)/2 else 1 := by
    simp [V,debit]
  simp only [e] at step
  rw [Finset.prod_ite_mem Finset.univ V (fun _ => (1:ℝ)/2),Finset.univ_inter,
    Finset.prod_const] at step
  have le := (mul_le_mul_of_nonneg_left (turns ps hs ready) pos.le).trans many
  have cap : (∫ w, G w ∂Measure.pi y) + 2^l * (1/2:ℝ)^V.card ≤ 1/2 := by
    linarith only [step,le,low]
  refine ⟨y,V,fun i => (paid i).1,fun _ hi => (Finset.mem_filter.mp hi).2,?_,?_,
    (le_add_of_nonneg_right (by positivity)).trans cap⟩
  · intro i hi
    exact (paid i).2.resolve_left (fun v => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩))
  by_contra! small
  have one : (1:ℝ) ≤ 2^l * (1/2:ℝ)^V.card := by
    have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) small.le
    apply le_trans _ (mul_le_mul_of_nonneg_left b pos.le)
    rw [←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow]
  have nn : 0 ≤ (∫ w, G w ∂Measure.pi y) := integral_nonneg fun _ => (h _).1
  linarith only [cap,nn,one]

end CutOverlaps.History.Junction.Layer
end

/-! Integrating out the first block with a label-dependent reverse
kernel commutes with independently redrawing the labelled blocks.
The kernel is normalized for each fixed string of future labels. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable (μ) (B : X → Y)

variable {H : Y → (Fin k → Y) → ℝ} {G : (Fin (k+1) → X) → ℝ}

def strip (H : Y → (Fin k → Y) → ℝ) (G : (Fin (k+1) → X) → ℝ)
    (w : Fin k → X) :=
  ∫ a, H (B a) (B ∘ w) * G (Fin.cons a w) ∂μ

omit [IsProbabilityMeasure μ] in
theorem strip_unit (nn : ∀ y w, 0 ≤ H y w)
    (row : ∀ w, (∫ x, H (B x) w ∂μ) = 1) (g : UnitTest G) :
    UnitTest (strip μ B H G) := by
  intro w
  have f : UnitTest (fun a => G (Fin.cons a w)) := fun _ => g _
  have hi := integrable_one μ (row (B ∘ w))
  refine ⟨integral_nonneg (fun _ => mul_nonneg (nn _ _) (g _).1),?_⟩
  exact (integral_mono (f.weighted μ hi) hi
    (fun _ => mul_le_of_le_one_right (nn _ _) (g _).2)).trans_eq (row _)

variable [Countable Y]

theorem strip_redraw (row : ∀ w, (∫ x, H (B x) w ∂μ) = 1) (g : UnitTest G) :
    strip μ B H (redraw μ B G) = redraw μ B (strip μ B H G) := by
  funext w
  let u := fun y => H y (B ∘ w)
  let ν := lottery μ B w
  have hi : Integrable (fun a => u (B a)) μ := integrable_one μ (row (B ∘ w))
  let f a := ∫ y, G (Fin.cons a y) ∂ν
  have hf : UnitTest f := fun a =>
    UnitTest.mean (F := fun y => G (Fin.cons a y)) (fun _ => g _) ν
  have hp : UnitTest (fun t : X × (Fin k → X) => G (Fin.cons t.1 t.2)) := fun _ => g _
  have it := hp.weighted _ (hi.comp_fst ν)
  calc
    _ = ∫ a, u (B a) * (∫ b, f b ∂draw μ B a) ∂μ := by
      unfold strip
      simp only [redraw_cons μ B g]
      rfl
    _ = ∫ a, u (B a) * f a ∂μ := weighted_tower μ B hi hf
    _ = ∫ a, ∫ y, u (B a) * G (Fin.cons a y) ∂ν ∂μ := by
      simp only [integral_const_mul,f]
    _ = ∫ y, ∫ a, u (B a) * G (Fin.cons a y) ∂μ ∂ν :=
      integral_integral_swap (f := fun a y => u (B a) * G (Fin.cons a y)) it
    _ = redraw μ B (strip μ B H G) w := by
      apply integral_congr_ae
      filter_upwards [lottery_keeps μ B w] with y hy
      unfold strip
      rw [hy]

end CutOverlaps.History.Junction.Layer
end
