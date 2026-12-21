import ReflectedPins.Parity

/-! Maximal deficit forces a dense supply of distinct even shifts in an initial range. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n b u v k d : ℕ} {p q E C : ℝ} (R : Rows n p q E)

def Peak (C : ℝ) (b : ℕ) :=
  b ∈ R.S ∧ ∀ i ∈ R.S, R.loss C i ≤ R.loss C b

def Dense (C : ℝ) (b d : ℕ) :=
  ∀ k < d, rate p q*k ≤ 2*C*(R.stations b k).card+8*E

theorem right_count (hb : b ∈ R.S) :
    ((R.S.filter (fun i => i ≤ b)).card:ℝ) = R.M b+1 := by
  have hs : R.S.filter (fun i => i ≤ b) = insert b (R.S.filter fun i => i < b) := by
    ext i
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hi,hi'⟩
      exact hi'.eq_or_lt.imp_right (fun h => ⟨hi,h⟩)
    · rintro (rfl|⟨hi,hi'⟩)
      · exact ⟨hb,le_rfl⟩
      · exact ⟨hi,hi'.le⟩
  rw [hs,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one,M]

theorem station_count (hb : b ∈ R.S) (hu : u ∈ R.S)
    (last : ∀ i ∈ R.S, u < i → i ≤ b → shift b i ≤ k) :
    R.M b-R.M u ≤ (R.stations b k).card := by
  have hh : R.S.filter (fun i => i ≤ b) ⊆
      R.S.filter (fun i => i ≤ u) ∪ R.stations b k := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    apply mem_union.mpr
    rcases le_or_gt i u with h|h
    · exact .inl (mem_filter.mpr ⟨hi,h⟩)
    · exact .inr (mem_filter.mpr ⟨hi,hi',last i hi h hi'⟩)
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [R.right_count hb,Nat.cast_add,R.right_count hu] at he
  linarith only [he]

theorem dense_of (hb : b ∈ R.S) (hc : 0 ≤ C) (hq : 0 ≤ rate p q)
    (hv : v ∈ R.S) (hvb : v ≤ b) (hd : d ≤ shift b v)
    (paid : ∀ i ∈ R.S, v ≤ i → i ≤ b →
      R.z i+rate p q*((b:ℝ)-i) ≤ R.z b+4*E)
    (peak : R.Peak C b) : R.Dense C b d := by
  intro k hk
  let s := R.S.filter fun i => v ≤ i ∧ i ≤ b ∧ k < shift b i
  have hs : s.Nonempty := ⟨v,mem_filter.mpr ⟨hv,le_rfl,hvb,hk.trans_le hd⟩⟩
  let u := s.max' hs
  obtain ⟨hu,hvu,hbu,hk'⟩ := mem_filter.mp (max'_mem s hs)
  have hh : R.M b-R.M u ≤ (R.stations b k).card := by
    apply R.station_count hb hu
    intro i hi h hi'
    exact le_of_not_gt fun hh => h.not_ge
      (le_max' s i (mem_filter.mpr ⟨hi,hvu.trans h.le,hi',hh⟩))
  have he := peak.2 _ hu
  unfold loss at he
  have h : (k:ℝ) ≤ 2*((b:ℝ)-u) := by
    have hx : (k:ℝ) ≤ shift b u := Nat.cast_le.mpr hk'.le
    rwa [shift,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hbu] at hx
  linarith only [mul_le_mul_of_nonneg_left h hq,mul_le_mul_of_nonneg_left hh hc,he,
    paid _ hu hvu hbu]

end Rows

end ReflectedPins
