import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact arithmetic of coincident cells and aligned grid boundaries. -/

namespace OptimalGrids

theorem double_cell {h s r j : ℕ} (hs : 0 < s) (hh : r+s=h) (hj : j<h) :
    r*j/h = r*(j+1)/h ↔ ∃ l < s, h*l/s = j := by
  have hp : 0 < h := by omega
  constructor
  · intro he
    let b := r*j/h
    have hb₀ : b*h ≤ r*j := (Nat.le_div_iff_mul_le hp).mp (le_refl b)
    have hb₁ : r*(j+1) < (b+1)*h :=
      (Nat.div_lt_iff_lt_mul hp).mp (by rw [← he]; exact Nat.lt_succ_self _)
    have hb : b ≤ j := le_of_mul_le_mul_right
      (by linarith [Nat.mul_le_mul_right j (show r ≤ h by omega)]) hp
    let l := j-b
    have heq : l+b = j := Nat.sub_add_cancel hb
    have ha : j*s ≤ h*l := by
      linarith [congrArg (· * j) hh, congrArg (· * h) heq]
    have hc : h*l < (j+1)*s := by
      linarith [congrArg (· * (j+1)) hh, congrArg (· * h) heq]
    have hl : l < s := lt_of_mul_lt_mul_left
      (hc.trans_le (Nat.mul_le_mul_right s hj)) hp.le
    exact ⟨l, hl, Nat.div_eq_of_lt_le ha hc⟩
  · rintro ⟨l, _, hl⟩
    have ha : j*s ≤ h*l := (Nat.le_div_iff_mul_le hs).mp hl.ge
    have hc : h*l < (j+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (by rw [hl]; omega)
    have hlj : l < j+1 := lt_of_mul_lt_mul_left (a := h) (by
      linarith [Nat.mul_le_mul_left (j+1) (show s ≤ h by omega)]) hp.le
    let b := j-l
    have heq : b+l=j := Nat.sub_add_cancel (Nat.le_of_lt_succ hlj)
    have h₀ : b*h ≤ r*j := by
      linarith [congrArg (· * j) hh, congrArg (· * h) heq]
    have h₁ : r*(j+1) < (b+1)*h := by
      linarith [congrArg (· * (j+1)) hh, congrArg (· * h) heq]
    have hmono := Nat.mul_le_mul_left r (Nat.le_succ j)
    exact (Nat.div_eq_of_lt_le h₀ (hmono.trans_lt h₁)).trans
      (Nat.div_eq_of_lt_le (h₀.trans hmono) h₁).symm

theorem separated_pairs {h s : ℕ} (hs : 0 < s) (hr : 2*s ≤ h)
    {i j : ℕ} (hij : i < j) : h*i/s+2 ≤ h*j/s := by
  have h₀ : h*i/s *s ≤ h*i := (Nat.le_div_iff_mul_le hs).mp (le_refl _)
  apply (Nat.le_div_iff_mul_le hs).mpr
  linarith [Nat.mul_le_mul_left h hij]

theorem rational_limit {p n : ℕ} (hn : 0 < n) (hp : n < p)
    (hm : n*p ≤ n*n+n) : p = n+1 := by
  have hu : p ≤ n+1 := le_of_mul_le_mul_left (by nlinarith) hn
  omega

theorem aligned_count {r m n : ℕ} (hm : 0 < m) (he : n*r = (n+1)*m) :
    n ∣ m ∧ r=m+m/n := by
  have hs : m ≤ r := by
    by_contra h
    have hcap := Nat.mul_le_mul_left n (le_of_not_ge h)
    nlinarith
  have hn : 0 < n := by
    by_contra h
    have hn' : n = 0 := by omega
    rw [hn'] at he
    simp at he
    omega
  have hc : n*(r-m)=m := by rw [Nat.mul_sub, he, add_mul, one_mul, Nat.add_sub_cancel_left]
  refine ⟨⟨r-m,hc.symm⟩, ?_⟩
  have hdiv : m / n = r-m := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  omega

theorem aligned_label {r m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : n*r=(n+1)*m) (j : ℕ) :
    r*j/m=j+j/n := by
  have h₀ : j/n*n ≤ j := (Nat.le_div_iff_mul_le hn).mp (le_refl _)
  have h₁ : j < (j/n+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  refine Nat.div_eq_of_lt_le ?_ ?_
  · apply le_of_mul_le_mul_left _ hn
    linarith [Nat.mul_le_mul_right m h₀, congrArg (· * j) he]
  · refine lt_of_mul_lt_mul_left (a := n) ?_ hn.le
    linarith [Nat.mul_lt_mul_of_pos_right h₁ hm, congrArg (· * j) he]

theorem aligned_node {r m n : ℕ} (hm : 0 < m)
    (he : n*r=(n+1)*m) (j : ℕ) : m ∣ r*j ↔ n ∣ j := by
  constructor
  · rintro ⟨k,hk⟩
    have h : n*k=(n+1)*j := by
      apply mul_left_cancel₀ hm.ne'
      linarith [congrArg (· * j) he, congrArg (n * ·) hk]
    refine ⟨k-j, ?_⟩
    rw [Nat.mul_sub, h, add_mul, one_mul, Nat.add_sub_cancel_left]
  · rintro ⟨k,rfl⟩
    exact ⟨(n+1)*k, by linarith [congrArg (· * k) he]⟩

end OptimalGrids
