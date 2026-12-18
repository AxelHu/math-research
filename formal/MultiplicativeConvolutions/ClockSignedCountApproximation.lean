import MultiplicativeConvolutions.ClockPositiveEvenReturns
import MultiplicativeConvolutions.SignedClockGroup

/-! Any integer combination of signed letter increments can be
approximated modulo diagonal elapsed time using arbitrarily large
positive letter counts. Their signs agree exactly. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockSignedCountApproximation

open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockPositiveEvenReturns
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

def countVector (s : ∀ i,Fin (n i)→ℝ) (z : ∀ i,Fin (n i)→ℤ) : ClockGroup I :=
  fun i=>(∑ j,(z i j:ℝ)*clockDuration (s i) j,
    ∑ j,(z i j:ZMod 2)*signBit (s i j))

theorem even_cast_zmod_zero {k : ℕ} (hk : Even k) : (k:ZMod 2)=0 := by
  obtain ⟨r,hr⟩ := hk
  have ht : (2:ZMod 2)=0 := ZMod.natCast_self 2
  rw [hr,Nat.cast_add,←two_mul,ht,zero_mul]

theorem positive_counts_approximate (s : ∀ i,Fin (n i)→ℝ)
    (hs : ∀ i j,0<clockDuration (s i) j) (z : ∀ i,Fin (n i)→ℤ)
    {ε : ℝ} (hε : 0<ε) (B : ℕ) :
    ∃ m : ℕ,B≤m ∧ ∃ q : ∀ i,Fin (n i)→ℕ,
      (∀ i j,B≤q i j) ∧
      ∀ i, |(countVector s (fun i j=>(q i j:ℤ)) i).1-(m:ℝ)-(countVector s z i).1|≤
        ε*(∑ j,clockDuration (s i) j) ∧
        (countVector s (fun i j=>(q i j:ℤ)) i).2=(countVector s z i).2 := by
  let A := B + Finset.univ.sup (fun j : Σ i,Fin (n i)=> (z j.1 j.2).natAbs)
  obtain ⟨m,hm,k,hk,hout⟩ := positive_even_common_returns (fun i=>clockDuration (s i)) hs hε A
  have hA (i : I) (j : Fin (n i)) : B+(z i j).natAbs≤k i j :=
    (Nat.add_le_add_left (Finset.le_sup (f:=fun j : Σ i,Fin (n i)=>(z j.1 j.2).natAbs)
      (Finset.mem_univ ⟨i,j⟩)) B).trans (hk i j).1
  let q (i : I) (j : Fin (n i)) : ℕ := ((k i j:ℤ)+z i j).toNat
  have hq (i : I) (j : Fin (n i)) : (q i j:ℤ)=(k i j:ℤ)+z i j := by
    have hb := hA i j
    exact Int.toNat_of_nonneg (by omega)
  have hb (i : I) (j : Fin (n i)) : B≤q i j := by
    have he := hq i j
    have hd := hA i j
    omega
  refine ⟨m,(Nat.le_add_right _ _).trans hm,q,hb,fun i=>⟨?_,?_⟩⟩
  · simp only [countVector,hq,Int.cast_add,Int.cast_natCast,add_mul,Finset.sum_add_distrib]
    convert hout i using 2; ring
  · simp only [countVector,hq,Int.cast_add,Int.cast_natCast]
    exact Finset.sum_congr rfl fun j _=>by rw [even_cast_zmod_zero (hk i j).2,zero_add]

end MultiplicativeConvolutions.ClockSignedCountApproximation
