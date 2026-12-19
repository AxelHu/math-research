import MultiplicativeConvolutions.BernoulliPrefixLaw
import MultiplicativeConvolutions.FirstClockCut
import Mathlib.Data.List.OfFn

/-! The deterministic first-cut time is a genuine finite partition by
disjoint symbolic prefixes. The same cut holds on every address in a
cell; a tail event inside that cell has exactly the prefix mass times
the original independent tail probability. -/
noncomputable section
namespace MultiplicativeConvolutions.StoppedCylinders
open Set MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.UniformSubsystemLaw
open scoped ENNReal

variable {m : ℕ}

def keyTail (n : ℕ) (x : ℕ→Fin m) (i : ℕ) : Fin m := x (n+i)

theorem prepend_ofFn_apply {n : ℕ} (w : Fin n→Fin m) (y : ℕ→Fin m) (i : ℕ) :
    prependWord (List.ofFn w) y i = if h : i<n then w ⟨i,h⟩ else y (i-n) := by
  induction n generalizing i y with
  | zero => simp [prependWord]
  | succ n ih =>
    rw [List.ofFn_succ,prependWord]
    cases i with
    | zero => simp [prepend]
    | succ i =>
      simpa [prepend,Function.comp_apply,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub] using
        ih (fun j=>w j.succ) y i

def cell {n : ℕ} (w : Fin n→Fin m) : Set (ℕ→Fin m) :=
  prependWord (List.ofFn w) '' Set.univ

theorem mem_cell_iff {n : ℕ} (w : Fin n→Fin m) (x : ℕ→Fin m) :
    x∈cell w ↔ ∀ i : Fin n,x i=w i := by
  constructor
  · rintro ⟨y,_,rfl⟩ i
    rw [prepend_ofFn_apply, dif_pos i.2]
  · intro h
    refine ⟨keyTail n x,Set.mem_univ _,funext fun i=>?_⟩
    rw [prepend_ofFn_apply]
    by_cases hi : i<n
    · rw [dif_pos hi,←h ⟨i,hi⟩]
    · rw [dif_neg hi]
      dsimp [keyTail]
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem prepend_ofFn_image {n : ℕ} (w : Fin n→Fin m) (A : Set (ℕ→Fin m)) :
    prependWord (List.ofFn w) '' A=cell w ∩ (keyTail n ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,Set.mem_univ _,rfl⟩,?_⟩
    have H : keyTail n (prependWord (List.ofFn w) y)=y := by
      funext i
      unfold keyTail
      rw [prepend_ofFn_apply,dif_neg (by omega),Nat.add_sub_cancel_left]
    rwa [show (prependWord (List.ofFn w) y) ∈ keyTail n ⁻¹' A ↔
      keyTail n (prependWord (List.ofFn w) y)∈A from Iff.rfl,H]
  · intro h
    refine ⟨keyTail n x,h.2,funext fun i=>?_⟩
    rw [prepend_ofFn_apply]
    by_cases hi : i<n
    · rw [dif_pos hi,←(mem_cell_iff w x).mp h.1 ⟨i,hi⟩]
    · rw [dif_neg hi]
      dsimp [keyTail]
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem stopped_cell_tail_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    {n : ℕ} (w : Fin n→Fin m) {A : Set (ℕ→Fin m)} (hA : MeasurableSet A) :
    law μ (cell w ∩ (keyTail n ⁻¹' A))=law μ (cell w)*law μ A := by
  rw [←prepend_ofFn_image,mass_prependWord_image μ _ hA,cell,
    mass_prependWord_image μ _ MeasurableSet.univ,measure_univ,mul_one]

abbrev Key (m K : ℕ) := Σ n : Fin (K+1),Fin n.1→Fin m

variable [NeZero m]

def extend {K : ℕ} (w : Key m K) (i : ℕ) : Fin m :=
  if h : i<w.1.1 then w.2 ⟨i,h⟩ else 0

def goodKeys (duration : Fin m→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤duration j)
    (t : ℝ) (K : ℕ) : Finset (Key m K) := by
  classical
  exact Finset.univ.filter (fun w=>firstCut duration ha hA (extend w) t=w.1.1)

theorem cell_cut_eq (duration : Fin m→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤duration j)
    {t : ℝ} {K : ℕ} {w : Key m K}
    (hw : w∈goodKeys duration ha hA t K) {x : ℕ→Fin m} (hx : x∈cell w.2) :
    firstCut duration ha hA x t=w.1.1 := by
  have hW : firstCut duration ha hA (extend w) t=w.1.1 := (Finset.mem_filter.mp hw).2
  refine (firstCut_prefix_invariant duration ha hA t (x:=extend w) (y:=x) (fun i hi=>?_)).trans hW
  rw [hW] at hi
  exact (dif_pos hi).trans ((mem_cell_iff w.2 x).mp hx ⟨i,hi⟩).symm

theorem stopped_partition (duration : Fin m→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤duration j)
    {t : ℝ} {K : ℕ} (hK : t≤(K:ℝ)*a) :
    (⋃ w∈goodKeys duration ha hA t K,cell w.2)=Set.univ ∧
      Set.PairwiseDisjoint (goodKeys duration ha hA t K : Set (Key m K)) (fun w=>cell w.2) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    let n := firstCut duration ha hA x t
    have hn : n≤K := firstCut_bound duration ha hA x t K hK
    let w : Key m K := ⟨⟨n,Nat.lt_succ_of_le hn⟩,fun i=>x i⟩
    have H : firstCut duration ha hA (extend w) t=n :=
      firstCut_prefix_invariant duration ha hA t (x:=x) (y:=extend w) (fun i hi=>by
        change x i=(if h : i<n then x i else 0)
        rw [dif_pos hi])
    have hw : w∈goodKeys duration ha hA t K := Finset.mem_filter.mpr ⟨Finset.mem_univ w,H⟩
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,(mem_cell_iff w.2 x).mpr (fun _=>rfl)⟩⟩
  · intro v hv w hw hn
    apply Set.disjoint_left.mpr
    intro x hvx hwx
    have hLen : v.1=w.1 := Fin.ext ((cell_cut_eq duration ha hA hv hvx).symm.trans
      (cell_cut_eq duration ha hA hw hwx))
    cases v with
    | mk n v =>
      cases w with
      | mk k w =>
        dsimp at hLen
        subst k
        have he : v=w := funext fun i=>((mem_cell_iff v x).mp hvx i).symm.trans ((mem_cell_iff w x).mp hwx i)
        exact hn (by rw [he])


end MultiplicativeConvolutions.StoppedCylinders
