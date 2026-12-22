import CutOverlaps.HistorySlots

/-! Every unselected interval reads fixed letters on both sides.
On the first side one uses the anchor. On the other side one uses
the prescribed alternative at a target and the first side in a guard. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {A : Type*} {m ℓ r q j i : ℕ} {x y z : Path A}

theorem divide {d b : ℕ} (hd : 0 < d) (h : i < b*d) :
    ∃ a : Fin b, ∃ v : Fin d, i = a.val*d+v.val := by
  refine ⟨⟨i/d,(Nat.div_lt_iff_lt_mul hd).mpr h⟩,⟨i%d,Nat.mod_lt _ hd⟩,?_⟩
  exact (Nat.div_add_mod' i d).symm

theorem letter {b d : ℕ} (h : block b d x = block b d y) (lo : b ≤ i) (hi : i < b+d) :
    x i = y i := by
  have e := congrFun h ⟨i-b,by omega⟩
  simp only [block,Nat.cast_sub lo] at e
  rwa [show (b : ℤ) + (i-b : ℤ) = i by omega] at e

theorem spelling (h : ∀ i : ℕ, j ≤ i → i < j+q → x i = y i) :
    block j q x = block j q y := by
  funext t
  simpa only [block,Nat.cast_add] using h (j+t.val) (by omega) (by omega)

theorem physical_index (hℓ : 0 < ℓ) (h : i < m * rawLength ℓ r) :
    ∃ a : Fin m, ∃ b < 2*r+1, a.val * rawLength ℓ r + b*ℓ ≤ i ∧
      i < a.val * rawLength ℓ r + b*ℓ+ℓ := by
  obtain ⟨a,v,e⟩ := divide (show 0 < rawLength ℓ r by unfold rawLength; positivity) h
  obtain ⟨b,w,e'⟩ := divide hℓ (show v.val < (2*r+1)*ℓ from v.isLt)
  exact ⟨a,b.val,b.isLt,by omega,by omega⟩

theorem anchored {S : Finset (Fin m)} (hℓ : 0 < ℓ)
    (fixed : Fixed ℓ r S x z) (hi : i < m * rawLength ℓ r)
    (outside : ∀ a : ↥S, i < offset ℓ r a.val ∨ offset ℓ r a.val + ℓ ≤ i) :
    x i = z i := by
  obtain ⟨a,b,hb,lo,lt⟩ := physical_index hℓ hi
  refine letter (fixed a b hb ?_) lo lt
  by_cases h : a ∈ S
  · right
    intro eq
    subst b
    have dis := outside ⟨a,h⟩
    simp only [offset] at dis
    omega
  exact Or.inl h

variable {n s t : ℕ} {w : Alternatives A n t} {x' y' : Path A}

theorem paired (hs : n ≤ s) (hi : i < spanLength n s (t+2))
    (p : alternatives n s 0 t y = w) (q : alternatives n s 0 t y' = w)
    (g : ∀ j < t+1, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y)
    (h : ∀ j < t+1, block (j*s+n) (s-n) x' = block (j*s+n) (s-n) y')
    (same : x i = x' i) : y i = y' i := by
  have ht : i < n+(t+1)*s := by simpa [spanLength] using hi
  have hpos : 0 < s := by
    by_contra! hn
    have h₀ : s = 0 := by omega
    rw [h₀,Nat.mul_zero] at ht
    omega
  have hj : i/s < t+2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.succ_mul]; omega)
  let a := i/s
  have low : a*s ≤ i := Nat.div_mul_le_self _ _
  have high : i < (a+1)*s := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
  by_cases htarg : i < a*s+n
  · have eq := congrFun (p.trans q.symm) ⟨a,hj⟩
    simp only [alternatives,zero_add] at eq
    exact letter eq low htarg
  · have small : a < t+1 := by
      by_contra! hbig
      have := Nat.mul_le_mul_right s hbig
      omega
    rw [Nat.succ_mul] at high
    have len : i < a*s+n+(s-n) := by omega
    exact (letter (g a small) (by omega) len).symm.trans
      (same.trans (letter (h a small) (by omega) len))

end CutOverlaps.History
