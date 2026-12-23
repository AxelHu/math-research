import CutOverlaps.HistoryTailSlot

/-! A small target can be hit through at most one branch of each
revealed separated draw. No separation is required at auxiliary steps. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

theorem Tape.bound (h : Tape D n a k c T) {g : Piece G → ℝ}
    (cap : ∀ U, k*(n:ℝ) ≤ U.cost → U.cost ≤ k*n+c → g U ≤ b) : T g ≤ b := by
  induction h generalizing g with
  | nil nn =>
    apply cap
    · simp [empty_cost]
    simpa [empty_cost] using nn
  | @put s k c e S tail rest ih =>
    refine S.average (fun i => ih i ?_)
    intro U low high
    refine cap ((S.piece i).join U) ?_ ?_
    · rw [Nat.cast_add]
      linarith only [low,S.deep i,Piece.cost_lower (S.piece i) U]
    have top := S.width i
    unfold charge toll at top
    rw [Nat.cast_add]
    linarith only [top,high,Piece.cost_upper D (S.piece i) U]

theorem Tape.le (h : Tape D n a k c T) {g : Piece G → ℝ} (cap : ∀ U, g U ≤ b) :
    T g ≤ b := h.bound (fun U _ _ => cap U)

def Narrow (S : Set unitInterval) (t : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ tolerance t

def hits (P : Piece G) (S : Set unitInterval) := ∃ x, P.act x ∈ S

theorem Slot.unique (L : Slot D n a 1 c) (P : Piece G) {S : Set unitInterval}
    (narrow : Narrow S t) (room : charge D P + n+c < t)
    {i j : L.A} (hi : hits (P.join (L.piece i)) S) (hj : hits (P.join (L.piece j)) S) :
    i = j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  by_contra ne
  have far := (mul_le_mul_of_nonneg_left (L.gap rfl i j ne x y)
    (tolerance_pos (charge D P)).le).trans (inverse D P _ _)
  rw [← Grid.tolerance_add,← add_assoc] at far
  have lt : tolerance t < tolerance (charge D P + n+c) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg room)
  exact lt.not_ge (far.trans (narrow _ hx _ hy))

theorem Slot.price (L : Slot D n a 1 c) (P : Piece G) {S : Set unitInterval}
    (narrow : Narrow S t) (room : charge D P + n+c < t) {f : L.A → ℝ}
    (miss : ∀ i, ¬ hits (P.join (L.piece i)) S → f i ≤ 0)
    (bound : ∀ i, f i ≤ tolerance b) :
    ∑ i, L.w i * f i ≤ tolerance (a+b) := by
  by_cases live : ∃ i, hits (P.join (L.piece i)) S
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

variable {S : Set unitInterval} {g : Piece G → ℝ}

theorem Tape.window (h : Tape D n a k c T) (P : Piece G) (narrow : Narrow S t)
    (cap : ∀ U, g U ≤ 1) (miss : ∀ U, ¬ hits U S → g U ≤ 0)
    (enough : l ≤ k) (room : charge D P + l*n + c < t) :
    T (fun V => g (P.join V)) ≤ tolerance (l*a) := by
  induction h generalizing P l with
  | nil nn =>
    obtain rfl := Nat.eq_zero_of_le_zero enough
    simpa [pure,tolerance] using cap (P.join (Piece.empty G))
  | @put s k c e L tail rest ih =>
    by_cases empty : l = 0
    · subst l
      simp only [Nat.cast_zero,zero_mul,tolerance,neg_zero,Real.rpow_zero]
      exact L.average (fun i => (rest i).le (fun _ => cap _))
    have step : s ≤ 1 := L.single
    have cut : charge D P + n + c < t := by
      have depth : 1 ≤ (l:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr empty
      have nn := (rest (Classical.arbitrary _)).extra
      linarith only [room,nn,le_mul_of_one_le_left (Nat.cast_nonneg n) depth]
    let F := fun i => tail i (fun V => g (P.join ((L.piece i).join V)))
    have next (i : L.A) : F i ≤ tolerance (((l-s:ℕ):ℝ)*a) := by
      have fee := L.width i
      have deeper : charge D (P.join (L.piece i)) + ((l-s:ℕ):ℝ)*n + e < t := by
        rw [Nat.cast_sub (by omega)]
        linarith only [room,fee,charge_join D P (L.piece i)]
      have res := ih i (P.join (L.piece i)) (by omega : l-s ≤ k) deeper
      simpa only [F,Piece.join_assoc] using res
    have out (i : L.A) (outside : ¬ hits (P.join (L.piece i)) S) : F i ≤ 0 := by
      refine (rest i).le (fun V => miss _ ?_)
      rintro ⟨x,hx⟩
      exact outside ⟨V.act x,hx⟩
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact L.average next
    have eq : (l:ℝ)*a = a+((l-1:ℕ):ℝ)*a := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [eq]
    exact L.price P narrow cut out next

end CutOverlaps.History.Tail
