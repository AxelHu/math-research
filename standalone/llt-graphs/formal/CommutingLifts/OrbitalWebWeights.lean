module
public import CommutingLifts.OrbitalWebLocal

/-!
# Right endpoints, web reconnection and cancellation of grading shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Weights

theorem disjoint (a b i : ℕ)
    {S T : ℕ} (hs : S = i + a + b) (ht : T = i+1+a+b) :
    2*0 + T = 1 + S := by omega

theorem starts {i j k h b S T : ℕ}
    (hk : k+1 = i+1+2*b)
    (hs : S = j+k+h) (ht : T = j+(i+1)+h) :
    2*b + T = 1 + S := by omega

theorem ends {i j h a S T : ℕ}
    (hj : i+1 = j+2*a) (hs : S = i+(i+1)+h) (ht : T = j+(i+1)+h) :
    2*a + T = 1 + S := by omega

theorem telescope {n : ℕ} (S : ℕ → ℕ) (w : ℕ → ℕ)
    (hw : ∀ i < n, 2*w i + S (i+1) = 1 + S i) :
    2 * (∑ i ∈ range n, w i) + S n = n + S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => hw i (by omega))
    have h2 := hw n (by omega)
    rw [sum_range_succ, Nat.mul_add]
    omega

/-- The beginning of a non-adjacent portion forces an arc of even start. -/
theorem parity {n : ℕ} (M : ℕ → ℕ)
    (hp : ∀ i < 2*n, M i < 2*n ∧ M (M i) = i ∧ M i % 2 ≠ i % 2)
    (hv : ∀ i < 2*n, i < M i → i%2 = 0) :
    ∀ i < n, M (2*i) = 2*i+1 ∧ M (2*i+1) = 2*i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨ha,hb,hc⟩ := hp (2*i+1) (by omega)
    have hd := hv (2*i+1) (by omega)
    have hle : M (2*i+1) ≤ 2*i := by omega
    have he : M (2*i+1) = 2*i := by
      by_contra h
      have hf := (ih (M (2*i+1)/2) (by omega) (by omega)).1
      have hg : 2*(M (2*i+1)/2) = M (2*i+1) := by omega
      rw [hg, hb] at hf
      omega
    rw [he] at hb
    exact ⟨hb, he⟩

def rise (m : ℕ) := (m+1)/2

theorem flat {i : ℕ} (hi : i % 2 = 0) (h : ℕ) (hh : 0 < h) :
    rise (i+2*h-1) = rise i + h := by
  unfold rise
  omega

theorem adjacent (a : ℕ) :
    rise (2*a+1) = rise (2*a) + 1 ∧ rise (2*a+2) = rise (2*a+1) := by
  unfold rise
  omega

end Weights

end OrbitalWeb

end
end CommutingLifts
