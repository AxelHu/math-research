import ConditionalPowers.OriginalSharpProductSource
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpIndices
open OriginalSharpModel OriginalSharpPlaneObstruction FibreMeasure
/-- Exactly the set and measure counterexamples jointly, stated with the paper's m,k,t rather than chart dimensions. The source-producing lemmas exhibit the natural product probabilities separately. -/
def Sharp (m k:ℕ) (t:ℝ):Prop:=
  ∃ (B:Set (E m)) (ρ:Measure (E m)) (V:Submodule ℝ (E m)),IsCompact B ∧ IsProbabilityMeasure ρ ∧
    (∀ᵐ x ∂ρ,x∈B) ∧ exactLocal ρ t ∧ dimH B=ENNReal.ofReal t ∧ Module.finrank ℝ V=⌈t⌉₊-1 ∧
    dimH (OriginalGlobalSchubert.variety k V (k-1))=((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧
    ∀ P∈OriginalGlobalSchubert.variety k V (k-1),∃ K:Submodule ℝ (E m),
      Module.finrank ℝ K=k ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ
theorem special (a c d:ℕ) {s:ℝ} (hs:0<s) (hl:s<1):Sharp (a+1+c+d) (a+1) ((a+c:ℕ)+s):=by
  obtain ⟨r,_,_,_,comp,prob,car,ed,dim,V,rk,vh,bad⟩:=OriginalSharpProductSource.noninteger a c d hs hl
  have ceil:⌈((a+c:ℕ):ℝ)+s⌉₊=a+c+1:=by
    apply le_antisymm
    · apply Nat.ceil_le.mpr;push_cast;linarith
    · apply Nat.succ_le_of_lt;apply Nat.lt_ceil.mpr;linarith
  refine ⟨_,_,V,comp,prob,car,ed,dim,?_,?_,?_⟩
  · rw [ceil,Nat.add_sub_cancel];exact rk
  · rw [ceil];simpa [show a+1+c+d-(a+1)=c+d by omega,show a+c+1-(a+1)=c by omega] using vh
  · simpa using bad
/-- Unconditional noninteger sharpness of both claims in Theorem 1.1: all dimensions t between k and m, not only a sequence of examples. -/
theorem noninteger {m k:ℕ} {t:ℝ} (hk:0<k) (kt:(k:ℝ)<t) (tm:t≤m) (ni:t<(⌈t⌉₊:ℝ)):Sharp m k t:=by
  let q:=⌈t⌉₊
  let a:=k-1;let c:=q-k;let d:=m-q
  let s:=t-((a+c:ℕ):ℝ)
  have tq:q≤m:=Nat.ceil_le.mpr tm
  have kq:k<q:=Nat.lt_ceil.mpr kt
  have ha:a+1=k:=by dsimp [a];omega
  have hm:a+1+c+d=m:=by dsimp [a,c,d];omega
  have hq:a+c+1=q:=by dsimp [a,c];omega
  have qr:((a+c:ℕ):ℝ)+1=q:=by exact_mod_cast hq
  have z:0≤t:=(Nat.cast_nonneg k).trans kt.le
  have less:(q:ℝ)<t+1:=Nat.ceil_lt_add_one z
  have hs:0<s:=by dsimp [s];linarith
  have hl:s<1:=by change t<(q:ℝ) at ni;dsimp [s];linarith
  have ht:((a+c:ℕ):ℝ)+s=t:=by dsimp [s];ring
  have out:=special a c d hs hl
  rwa [hm,ha,ht] at out
#print axioms noninteger
end ConditionalPowers.OriginalSharpIndices
