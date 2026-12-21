import CutOverlaps.UnmarkedTransfer

/-! Deterministic changes between absolute time and time since the
observed prefix. There is no union bound over possible prefix clocks,
and an interval of length at most k has no valid k-window. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)


theorem row_room (j : Fin m) (x : Samples q) :
    a.tickAt s c q (j.val+1) x ≤ a.tickAt s c q j.val x + r.horizon (a.len j) := by
  let v := fun i => Rectangle.value q i x
  have b := (a.interval s v (Nat.le_succ j.val) j.isLt r.lower r.upper).2
  rw [a.next j,Nat.cast_add,add_sub_cancel_left] at b
  change ⌈a.elapsed s v (j.val+1)⌉₊ ≤ ⌈a.elapsed s v j.val⌉₊ + ⌈r.hi*a.len j⌉₊
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  exact b.trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

theorem row_sum_room :
    (∑ j, (r.horizon (a.len j):ℝ)) ≤ r.hi*N + m := by
  refine (sum_le_sum fun j _ => r.upper_bound (a.len j)).trans_eq ?_
  rw [sum_add_distrib,←mul_sum,←Nat.cast_sum,a.total,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem sum_padded {f : ℕ → ℝ} {l L : ℕ} (le : l ≤ L) (tail : ∀ t ≥ l, f t = 0) :
    ∑ t ∈ range L, f t = ∑ t ∈ range l, f t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [sum_range_add,sum_eq_zero (s := range d) (fun i _ => tail _ (Nat.le_add_right _ _)),add_zero]

theorem row_reindex (j : Fin m) (x : Samples q) (f : ℕ → ℝ) :
    (∑ t ∈ range (r.horizon N), if a.current s c q x k t j then f t else 0) =
      ∑ h ∈ range (r.horizon (a.len j)), if a.activeRow s c q k j h x then
        f (a.localTime s c q j h x) else 0 := by
  let J := a.tickAt s c q j.val x
  let R := r.horizon (a.len j)
  let F t := if a.current s c q x k t j then f t else 0
  let l := a.tickAt s c q (j.val+1) x
  have sl : l ≤ J+R := a.row_room r c q j x
  have su : l ≤ r.horizon N := (a.tick_mono s c q x j.isLt).trans
    (a.room r (fun i => Rectangle.value q i x))
  have tail (t) (ht : l ≤ t) : F t = 0 :=
    if_neg fun h => (not_lt_of_ge (ht.trans (Nat.le_add_right _ _))) h.2
  have head : ∑ t ∈ range J, F t = 0 := sum_eq_zero fun t ht =>
    if_neg (fun h => (not_le_of_gt (mem_range.mp ht)) h.1)
  change (∑ t ∈ range (r.horizon N), F t) = ∑ t ∈ range R, F (J+t)
  rw [sum_padded su tail,←sum_padded sl tail,sum_range_add,head,zero_add]

variable (s) in
def validLength (j : Fin m) (x : Samples q) :=
  a.tickAt s c q (j.val+1) x - (a.tickAt s c q j.val x+k)

theorem unit_price (j : Fin m) (x : Samples q) (v : ℝ) :
    (∑ h ∈ range (r.horizon (a.len j)), a.rowTarget s c q k j v h x) =
      a.validLength s c q k j x * v := by
  let L := a.validLength s c q k j x
  have g (h) : a.activeRow s c q k j h x ↔ h < L := by
    unfold activeRow current localTime L validLength
    omega
  have le : L ≤ r.horizon (a.len j) := by
    have b := a.row_room r c q j x
    unfold L validLength
    omega
  simp only [rowTarget,g]
  rw [sum_padded (f := fun h => if h < L then v else 0) le
      (fun t ht => if_neg (not_lt_of_ge ht))]
  rw [sum_congr rfl (g := fun _ => v) (fun i hi => if_pos (mem_range.mp hi)),
    sum_const,card_range,nsmul_eq_mul]

end CutOverlaps.Dictionary.Layout
