module

public import PricePlane.Radix

/-!
# Explicit near-full sets for the three-point copy operation

The square powers n = k² suffice for the price inequality. The loss in
logarithmic size is at most 4 k log q. No asymptotic counting result is
needed for these powers.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Radix

structure Sparse (Q : ℕ) where
  size : ℕ
  val : Fin size → ℕ
  lt : ∀ i, val i < Q
  unique : Function.Injective val
  noAP : ∀ i j l, val i + val l = val j + val j → i = l

namespace Sparse
variable {Q k b : ℕ}

theorem from_shell (hb : 0 < b) (hQ : (2*b)^k ≤ Q) :
    ∃ D : Sparse Q, b^k ≤ (k*b^2+1)*D.size := by
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨r,hr⟩ := large_fiber (Radix.norm (k := k) (b := b))
  let H := Slots (Radix.norm (k := k) (b := b)) r
  let e := (equivFin H).symm
  let v := fun i => (e i).val
  let f := fun i => pack (2*b) (fun j => (v i j).val)
  have hv (i j) : (v i j).val < 2*b := by have := (v i j).isLt; omega
  have hf (i) : f i < Q := (Radix.lt _ (hv i)).trans_le hQ
  have hi : Function.Injective f := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact funext fun a => Fin.ext (congrFun (Radix.inject (hv i) (hv j) hij) a)
  have h0 (i j l) (h : f i + f l = f j + f j) : i = l := by
    apply e.injective
    exact Subtype.ext (Radix.sphere ((e i).property.trans (e j).property.symm)
      ((e l).property.trans (e j).property.symm) h)
  exact ⟨⟨card H,f,hf,hi,h0⟩,by simpa only [card_fun,card_fin] using hr⟩

theorem dense {q : ℕ} (hq : 2 ≤ q) (hk : 0 < k) :
    ∃ D : Sparse (q^(k*k)), q^(k*k) ≤ q^(4*k)*D.size := by
  let b := q^(k-1)
  have hp : 0 < q := by omega
  have hb : 0 < b := pow_pos hp _
  have he : q*b = q^k := by rw [show b = q^(k-1) from rfl,← pow_succ',Nat.sub_add_cancel hk]
  have h0 : 2*b ≤ q^k := (Nat.mul_le_mul_right _ hq).trans_eq he
  have h1 : (2*b)^k ≤ q^(k*k) := (Nat.pow_le_pow_left h0 _).trans_eq (pow_mul _ _ _).symm
  obtain ⟨D,hD⟩ := from_shell hb h1
  have hs : k*b^2+1 ≤ q^(3*k) := by
    have ht : k+1 ≤ q^k := Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hq k)
    calc
      _ ≤ (k+1) * b^2 := by rw [Nat.succ_mul]; exact Nat.add_le_add_left (pow_pos hb _) _
      _ ≤ q^k * (q^k)^2 := Nat.mul_le_mul ht (Nat.pow_le_pow_left (by omega : b ≤ q^k) _)
      _ = _ := by rw [← pow_mul,← pow_add,show k+k*2=3*k by omega]
  refine ⟨D,?_⟩
  calc
    q^(k*k) = q^k * b^k := by rw [pow_mul,← he,mul_pow,he]
    _ ≤ _ := Nat.mul_le_mul_left _ hD
    _ ≤ q^k * (q^(3*k)*D.size) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = _ := by rw [← mul_assoc,← pow_add,show k + 3*k = 4*k by omega]

theorem upper (D : Sparse Q) : D.size ≤ Q := by
  simpa using card_le_of_injective (fun i => (⟨D.val i,D.lt i⟩ : Fin Q))
    (fun _ _ h => D.unique (congrArg Fin.val h))

end Sparse
end PhasePrices.Plane
