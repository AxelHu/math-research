import SharpChain.ProfileTiling

/-! At the exceptional parameters every degree is five. Both virtual
vertices have an old neighbor with a further old neighbor. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {R : X → Y → Prop}

theorem edges_flip (R : X → Y → Prop) :
    edgeCount (fun y x => R x y) = edgeCount R := by
  unfold edgeCount
  rw [Finset.sum_comm]

theorem degree_five (h : FourFree R) (hx : Fintype.card X = 21)
    (hy : Fintype.card Y = 21) (he : edgeCount R = 105) (y : Y) :
    ∑ x, cell (R x y) = 5 := by
  let d := fun z => ∑ x, cell (R x z)
  have h1 : ∑ z, d z = 105 := by
    unfold d
    rw [Finset.sum_comm, ← count_cast, he]
    norm_num
  have h2 : ∑ z, (d z)^2 ≤ 525 := by
    have hc := h.column_squares
    rw [hx, he] at hc
    norm_num at hc
    exact hc
  have h0 : (d y-5)^2 ≤ ∑ z, (d z-5)^2 :=
    Finset.single_le_sum (f := fun z => (d z-5)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have hs : ∑ z, (d z-5)^2 = (∑ z, (d z)^2) - 10*(∑ z, d z) + 525 := by
    calc
      _ = ∑ z, ((d z)^2 - 10*d z + 25) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, hy]
        norm_num
  have hz : (d y-5)^2 = 0 := le_antisymm (by linarith only [h0,hs,h1,h2]) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem old_neighbor {F : Option X → Y → Prop} (h : FourFree F) (hx : Fintype.card X = 20)
    (hy : Fintype.card Y = 21) (he : edgeCount F = 105) (y : Y) :
    ∃ x, F (some x) y := by
  by_contra! hn
  have hd := degree_five h (by simp [hx]) hy he y
  rw [Fintype.sum_option] at hd
  by_cases hc : F none y <;> simp [cell,hn,hc] at hd

theorem light_edge {L : X → Prop} {U : Y → Prop} (h : FourFree (augment R L U))
    (hx : Fintype.card X = 20) (hy : Fintype.card Y = 20)
    (he : edgeCount (augment R L U) = 105) :
    (∃ x y, R x y ∧ L x) ∧ (∃ x y, R x y ∧ U y) := by
  have left := old_neighbor h hx (by simp [hy]) he
  have right := old_neighbor h.flip hy (by simp [hx]) ((edges_flip _).trans he)
  constructor
  · obtain ⟨x,hx'⟩ := left none
    obtain ⟨y,hy'⟩ := right (some x)
    exact ⟨x,y,hy',hx'⟩
  obtain ⟨y,hy'⟩ := right none
  obtain ⟨x,hx'⟩ := left (some y)
  exact ⟨x,y,hx',hy'⟩

/-- The edge-gap estimate with no clipping of the diagonal kernel. -/
theorem narrow_deficit (h : FourFree R) {n m : ℕ} (hn : Fintype.card X = n+1)
    (hm : Fintype.card Y = m+1)
    (hc : n = 20 → m = 20 → edgeCount R = 105 → False) (hl : n ≤ m) :
    57/64 * n * m - (n : ℝ) ≤ (missingCount R : ℝ) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have he := h.quadratic
  rw [hn,hm] at he
  rcases edge_gap (by omega : 2 ≤ n+1) (by omega : n+1 ≤ m+1) he with h1|⟨a,b,c⟩
  · have hb : (edgeCount R : ℝ) + missingCount R =
        (Fintype.card X : ℝ) * Fintype.card Y := by exact_mod_cast count_complement R
    rw [hn,hm] at hb
    simp only [Nat.cast_add,Nat.cast_one] at h1 hb
    linarith only [h1,hb]
  exact (hc (by omega) (by omega) c).elim

theorem narrow_kernel (h : FourFree R) {n m : ℕ} (hn : Fintype.card X = n+1)
    (hm : Fintype.card Y = m+1)
    (hc : n = 20 → m = 20 → edgeCount R = 105 → False) :
    57/64 * n * m - min (n : ℝ) m ≤ (missingCount R : ℝ) := by
  rcases le_total n m with hl|hl
  · rw [min_eq_left (Nat.cast_le.mpr hl)]
    exact narrow_deficit h hn hm hc hl
  rw [min_eq_right (Nat.cast_le.mpr hl)]
  have hb := narrow_deficit h.flip hm hn
    (fun a b c => hc b a ((edges_flip _).symm.trans c)) hl
  have he : missingCount (fun y x => R x y) = missingCount R := by
    unfold missingCount outsideCount
    rw [Finset.sum_comm]
  rw [he] at hb
  linarith only [hb]

end SharpChain.Profile
