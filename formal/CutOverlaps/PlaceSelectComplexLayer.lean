import CutOverlaps.PlaceSelectComplexShift

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

open scoped Pointwise

abbrev Layer (G : Finset Mat) (n : ℕ) : Finset Mat := G^n

variable {G D : Finset Mat} {A B : Mat} {n m : ℕ}

theorem plus (x : A ∈ Layer G n) (y : B ∈ Layer G m) :
    A*B ∈ Layer G (n+m) := by
  rw [Layer,pow_add]
  exact Finset.mul_mem_mul x y

theorem times (x : A ∈ Layer G n) (k : ℕ) : A^k ∈ Layer G (n*k) := by
  induction k with
  | zero => simp [Layer]
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact plus ih x

theorem read_layer (x : A ∈ Layer G n) : Short G n A := by
  obtain ⟨f,h⟩ := Finset.mem_pow.mp x
  refine ⟨_,?_,?_,h⟩
  · intro M hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact (f i).property
  simp

theorem find_layer (x : A ∈ words G) : ∃ n, A ∈ Layer G n := by
  induction x using Submonoid.closure_induction with
  | mem W h => exact ⟨1,by simpa [Layer] using h⟩
  | one => exact ⟨0,by simp [Layer]⟩
  | mul _ _ _ _ h k =>
    obtain ⟨n,x⟩ := h
    obtain ⟨m,y⟩ := k
    exact ⟨n+m,plus x y⟩

theorem packet_layer (x : A ∈ Layer G n) (y : B ∈ Layer G m)
    {k i j : ℕ} (hk : k ≤ 1) (hi : i < 9) (hj : j < 45) :
    packet A B k i j ∈ Layer G (n*54+3*m) := by
  have t := plus (plus (plus (plus (plus (plus (times x i) y) (times x j)) y)
    (times x (54-k-(i+j)))) y) (times x k)
  have u : 54 = i+j+(54-k-(i+j))+k := by omega
  have e : n*i+m+n*j+m+n*(54-k-(i+j))+m+n*k = n*54+3*m := by
    have t := congrArg (fun z => n*z) u
    simp only [Nat.mul_add] at t
    omega
  rw [e] at t
  exact t

end Twist

end CutOverlaps.PlaceSelect
