import ConditionalPowers.OriginalSharpGP
import ConditionalPowers.OriginalSharpStar
import ConditionalPowers.OriginalSharpIndices
import ConditionalPowers.OriginalSharpIntervalLaw
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpEndpoints
open OriginalSharpGP OriginalSharpPlaneObstruction OriginalSharpModel OriginalMixedStarEdges FibreMeasure
/-- Integer sharpness uses the compact zero-length GP projection and only its cited projection-dimension input. Expressed in the original m,k,t variables. -/
theorem integer {m k n:ℕ} (hk:0<k) (kn:k<n) (nm:n≤m) (HS:∀ v:Circle,exactLocal (sigma v) 1):OriginalSharpIndices.Sharp m k (n:ℝ):=by
  let a:=k-1;let c:=n-k;let d:=m-n
  have ha:a+1=k:=by dsimp [a];omega
  have hc:a+c+1=n:=by dsimp [a,c];omega
  have hm:a+1+c+d=m:=by dsimp [a,c,d];omega
  suffices out:OriginalSharpIndices.Sharp (a+1+c+d) (a+1) ((a+c+1:ℕ):ℝ) by rwa [hm,ha,hc] at out
  obtain ⟨v,_,cp,prob,car,ed,dim,V,rk,size,bad⟩:=OriginalSharpGP.integer a c d HS
  refine ⟨_,_,V,cp,prob,car,ed,?_,?_,?_,?_⟩
  · simpa only [ENNReal.ofReal_natCast] using dim
  · simpa only [Nat.ceil_natCast,Nat.add_sub_cancel] using rk
  · rw [Nat.ceil_natCast]
    simpa [show a+1+c+d-(a+1)=c+d by omega,show a+c+1-(a+1)=c by omega] using size
  · simpa using bad
/-- A real k-dimensional source of zero k-volume whose mixed k-arm star fails for every tuple of pins, even though the normalized conditional threshold holds strictly above k. -/
theorem star (a:ℕ) (HS:∀ v:Circle,exactLocal (sigma v) 1):
    ∃ v:Circle,
    let K:=OriginalSharpStar.set a (N v)
    let ρ:=OriginalSharpStar.m a (sigma v)
    IsCompact K ∧ (∀ᵐ x ∂ρ,x∈K) ∧ exactLocal ρ (a+1:ℕ) ∧ dimH K=((a+1:ℕ):ℝ≥0∞) ∧ volume K=0 ∧
      ∀ (edge:Fin (a+1)→Edge (E (a+1))) (p:Fin (a+1)→E (a+1)),
      let f:=actual edge p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' K)=0 ∧ ¬ρ.map f≪volume:=by
  obtain ⟨_,_,v,cp,car,z⟩:=concrete
  exact ⟨v,OriginalSharpStar.endpoint a _ _ cp car z (HS v)⟩
#print axioms OriginalSharpIntervalLaw.uniform_split
#print axioms integer
#print axioms star
end ConditionalPowers.OriginalSharpEndpoints
