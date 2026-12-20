import ConditionalPowers.OriginalDustDimension
import ConditionalPowers.OriginalDustIFS
import ConditionalPowers.OriginalSharpInteger
import ConditionalPowers.OriginalSharpStar
import ConditionalPowers.OriginalSharpIndices
import ConditionalPowers.OriginalSharpIntervalLaw
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustSharp
open OriginalDustSource OriginalSharpPlaneObstruction OriginalSharpModel OriginalMixedStarEdges FibreMeasure
/-- Simultaneous integer sharpness for the original set and probability, without the external GP all-directions formula. This alternative uses only a projection of the actual four-corner dust. -/
theorem integer {m k n:ℕ} (hk:0<k) (kn:k<n) (nm:n≤m):OriginalSharpIndices.Sharp m k (n:ℝ):=by
  let a:=k-1;let c:=n-k;let d:=m-n
  have ha:a+1=k:=by dsimp [a];omega
  have hc:a+c+1=n:=by dsimp [a,c];omega
  have hm:a+1+c+d=m:=by dsimp [a,c,d];omega
  suffices out:OriginalSharpIndices.Sharp (a+1+c+d) (a+1) ((a+c+1:ℕ):ℝ) by rwa [hm,ha,hc] at out
  obtain ⟨t,_,nul,dim⟩:=OriginalDustDimension.exists_scalar
  obtain ⟨cp,prob,car,ed,hd,V,rk,size,bad⟩:=OriginalSharpInteger.from_scalar a c d (K t) (law t) (compact t) (carried t) nul dim
  refine ⟨_,_,V,cp,prob,car,ed,?_,?_,?_,?_⟩
  · simpa only [ENNReal.ofReal_natCast] using hd
  · simpa only [Nat.ceil_natCast,Nat.add_sub_cancel] using rk
  · rw [Nat.ceil_natCast]
    simpa [show a+1+c+d-(a+1)=c+d by omega,show a+c+1-(a+1)=c by omega] using size
  · simpa using bad
theorem projection {m k:ℕ} {t:ℝ} (hk:0<k) (kt:(k:ℝ)<t) (tm:t≤m):OriginalSharpIndices.Sharp m k t:=by
  by_cases e:t=(⌈t⌉₊:ℝ)
  · have out:OriginalSharpIndices.Sharp m k (⌈t⌉₊:ℝ):=integer hk (Nat.lt_ceil.mpr kt) (Nat.ceil_le.mpr tm)
    exact e.symm ▸ out
  · exact OriginalSharpIndices.noninteger hk kt tm (lt_of_le_of_ne (Nat.le_ceil t) e)
/-- The equality threshold fails for every pin tuple and every mixed norm / inner-product choice at once. The scalar law comes from the original four similarities of ratio 1/4. -/
theorem star (a:ℕ):
    ∃ t∈Ioo (1:ℝ) 2,
    let S:=OriginalSharpStar.set a (K t)
    let ρ:=OriginalSharpStar.m a (law t)
    IsCompact S ∧ (∀ᵐ x ∂ρ,x∈S) ∧ exactLocal ρ (a+1:ℕ) ∧ dimH S=((a+1:ℕ):ℝ≥0∞) ∧ volume S=0 ∧
      ∀ (edge:Fin (a+1) → Edge (E (a+1))) (p:Fin (a+1) → E (a+1)),
      let f:=actual edge p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' S)=0 ∧ ¬ρ.map f≪volume:=by
  obtain ⟨t,ht,nul,dim⟩:=OriginalDustDimension.exists_scalar
  exact ⟨t,ht,OriginalSharpStar.endpoint a _ _ (compact t) (carried t) nul dim⟩
#print axioms OriginalDustIFS.system
#print axioms OriginalSharpIntervalLaw.uniform_split
#print axioms integer
#print axioms projection
#print axioms star
end ConditionalPowers.OriginalDustSharp
