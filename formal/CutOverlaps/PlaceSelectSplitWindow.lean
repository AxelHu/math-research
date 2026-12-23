import CutOverlaps.PlaceSelectSplitSlot

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

theorem Tape.bound (h : Tape d n a k c T) {g : List A → ℝ}
    (cap : ∀ U, k*(n:ℝ) ≤ loss φ I U → loss φ I U ≤ k*n+c → g U ≤ b) : T g ≤ b := by
  induction h generalizing g with
  | nil nn =>
    apply cap
    · simp [empty d]
    simpa [empty d] using nn
  | @put s k c e S tail rest ih =>
    refine S.average (fun i => ih i ?_)
    intro U low high
    refine cap ((S.word i) ++ U) ?_ ?_
    · rw [Nat.cast_add]
      linarith only [low,S.deep i,cost_lower d (S.word i) U]
    have top := S.width i
    unfold fee tax at top
    rw [Nat.cast_add]
    linarith only [top,high,cost_upper d (S.word i) U,toll_nn d]

theorem Tape.le (h : Tape d n a k c T) {g : List A → ℝ} (cap : ∀ U, g U ≤ b) :
    T g ≤ b := h.bound (fun U _ _ => cap U)

def Narrow (S : Set K) (t : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ tolerance t

def hits (c : Core F K) (P : List A) (S : Set K) := ∃ x, act c P x ∈ S

theorem Slot.unique (L : Slot d n a 1 c) (P : List A) {S : Set K}
    (narrow : Narrow S t) (room : fee d P + n+c < t)
    {i j : L.X} (hi : hits d.base.core (P ++ (L.word i)) S) (hj : hits d.base.core (P ++ (L.word j)) S) :
    i = j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  by_contra ne
  have far := (mul_le_mul_of_nonneg_left (L.gap rfl i j ne _ (interior_subset (d.base.sub x.property)) _ (interior_subset (d.base.sub y.property)))
    (tolerance_pos (fee d P)).le).trans (expand d P
      (interior_subset (d.base.sub (d.base.core.stable (L.word i) x.property)))
      (interior_subset (d.base.sub (d.base.core.stable (L.word j) y.property))))
  rw [← Grid.tolerance_add,← add_assoc] at far
  have lt : tolerance t < tolerance (fee d P + n+c) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg room)
  rw [act_append,Function.comp_apply] at hx hy
  exact lt.not_ge (far.trans (narrow _ hx _ hy))

theorem Slot.price (L : Slot d n a 1 c) (P : List A) {S : Set K}
    (narrow : Narrow S t) (room : fee d P + n+c < t) {f : L.X → ℝ}
    (miss : ∀ i, ¬ hits d.base.core (P ++ (L.word i)) S → f i ≤ 0)
    (bound : ∀ i, f i ≤ tolerance b) :
    ∑ i, L.w i * f i ≤ tolerance (a+b) := by
  by_cases live : ∃ i, hits d.base.core (P ++ (L.word i)) S
  · obtain ⟨i,hi⟩ := live
    calc
      _ ≤ ∑ j, if j = i then L.w j * f j else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · exact le_rfl
        rename_i ne
        exact mul_nonpos_of_nonneg_of_nonpos (L.nn j)
          (miss j (fun h => ne (L.unique P narrow room h hi)))
      _ = L.w i * f i := by simp
      _ ≤ _ := by
        rw [Grid.tolerance_add]
        exact (mul_le_mul_of_nonneg_left (bound i) (L.nn i)).trans
          (mul_le_mul_of_nonneg_right (L.light rfl i) (tolerance_pos _).le)
  exact (L.average fun i => miss i (fun h => live ⟨i,h⟩)).trans (tolerance_pos _).le

variable {S : Set K} {g : List A → ℝ}

theorem Tape.window (h : Tape d n a k c T) (P : List A) (narrow : Narrow S t)
    (cap : ∀ U, g U ≤ 1) (miss : ∀ U, ¬ hits d.base.core U S → g U ≤ 0)
    (enough : l ≤ k) (room : fee d P + l*n + c < t) :
    T (fun V => g (P ++ V)) ≤ tolerance (l*a) := by
  induction h generalizing P l with
  | nil nn =>
    obtain rfl := Nat.eq_zero_of_le_zero enough
    simpa [pure,tolerance] using cap P
  | @put s k c e L tail rest ih =>
    by_cases empty : l = 0
    · subst l
      simp only [Nat.cast_zero,zero_mul,tolerance,neg_zero,Real.rpow_zero]
      exact L.average (fun i => (rest i).le (fun _ => cap _))
    have step : s ≤ 1 := L.single
    have cut : fee d P + n + c < t := by
      have depth : 1 ≤ (l:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr empty
      have nn := (rest (Classical.arbitrary _)).extra
      linarith only [room,nn,le_mul_of_one_le_left (Nat.cast_nonneg n) depth]
    let F := fun i => tail i (fun V => g (P ++ ((L.word i) ++ V)))
    have next (i : L.X) : F i ≤ tolerance (((l-s:ℕ):ℝ)*a) := by
      have width := L.width i
      have deeper : fee d (P ++ (L.word i)) + ((l-s:ℕ):ℝ)*n + e < t := by
        rw [Nat.cast_sub (by omega)]
        linarith only [room,width,fee_join d P (L.word i)]
      have res := ih i (P ++ (L.word i)) (by omega : l-s ≤ k) deeper
      simpa only [F,List.append_assoc] using res
    have out (i : L.X) (outside : ¬ hits d.base.core (P ++ (L.word i)) S) : F i ≤ 0 := by
      refine (rest i).le (fun V => miss _ ?_)
      rintro ⟨x,hx⟩
      rw [←List.append_assoc,act_append,Function.comp_apply] at hx
      exact outside ⟨act d.base.core V x,hx⟩
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact L.average next
    have eq : (l:ℝ)*a = a+((l-1:ℕ):ℝ)*a := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [eq]
    exact L.price P narrow cut out next

end Split

end CutOverlaps.History.Sets
