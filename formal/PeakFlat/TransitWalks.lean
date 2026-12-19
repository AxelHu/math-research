import PeakFlat.TransitMarkovKernel
import PeakFlat.PositiveMarkovPowers

/-! Individual labels produce genuine positive walks of their exact
durations. All transit positions are accessible from the launching
base, and lead back to the intended arrival base. -/
noncomputable section
namespace PeakFlat.TransitWalks
open Finset PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
variable {I K : Type*} [Fintype I]

theorem kernel_launch_pos (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (hp : ∀ i,0<p i) (i : I) (k : K) :
    0<kernel d R p (Sum.inl k) (launch d R k i) := by
  classical
  change 0 < ∑ j,(if launch d R k j=launch d R k i then p j else 0)
  have H : 0<(if launch d R k i=launch d R k i then p i else 0) := by simpa using hp i
  exact H.trans_le (single_le_sum (f:=fun j => if launch d R k j=launch d R k i then p j else 0)
    (fun j _=>by
      change 0≤(if launch d R k j=launch d R k i then p j else 0)
      split <;> simp [(hp j).le]) (mem_univ i))

theorem kernel_advance_pos (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (t : Σ i : I, K×Fin (d i-1)) :
    0<kernel d R p (Sum.inr t) (advance d R t) := by
  classical
  simp [kernel]

theorem transit_to_base (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (i : I) (k : K)
    (t : Fin (d i-1)) :
    Walk (kernel d R p) (t.val+1) (Sum.inr ⟨i,k,t⟩) (Sum.inl (R i k)) := by
  by_cases h : 0<t.val
  · let t' : Fin (d i-1) := ⟨t.val-1,by have := t.isLt; omega⟩
    have hEdge : 0<kernel d R p (Sum.inr ⟨i,k,t⟩) (Sum.inr ⟨i,k,t'⟩) := by
      simpa only [advance, dif_pos h] using kernel_advance_pos d R p ⟨i,k,t⟩
    have hRec := transit_to_base d R p i k t'
    have J : t'.val+1+1=t.val+1 := by dsimp [t']; omega
    exact J ▸ Walk.cons hEdge hRec
  · have hEdge : 0<kernel d R p (Sum.inr ⟨i,k,t⟩) (Sum.inl (R i k)) := by
      simpa only [advance, dif_neg h] using kernel_advance_pos d R p ⟨i,k,t⟩
    have H : t.val=0 := by omega
    simpa only [H,zero_add] using Walk.cons hEdge (Walk.zero (Sum.inl (R i k)))
termination_by t.val
decreasing_by omega

theorem transit_descend (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (i : I) (k : K)
    (t s : Fin (d i-1)) (h : s.val≤t.val) :
    Walk (kernel d R p) (t.val-s.val) (Sum.inr ⟨i,k,t⟩) (Sum.inr ⟨i,k,s⟩) := by
  by_cases he : t.val=s.val
  · have e : t=s := Fin.ext he
    subst s
    simpa only [Nat.sub_self] using Walk.zero (P:=kernel d R p) (Sum.inr ⟨i,k,t⟩)
  · have hp : 0<t.val := by omega
    let t' : Fin (d i-1) := ⟨t.val-1,by have := t.isLt; omega⟩
    have hEdge : 0<kernel d R p (Sum.inr ⟨i,k,t⟩) (Sum.inr ⟨i,k,t'⟩) := by
      simpa only [advance,dif_pos hp] using kernel_advance_pos d R p ⟨i,k,t⟩
    have hs : s.val≤t'.val := by dsimp [t']; omega
    have hRec := transit_descend d R p i k t' s hs
    have J : t'.val-s.val+1=t.val-s.val := by dsimp [t']; omega
    exact J ▸ Walk.cons hEdge hRec
termination_by t.val
decreasing_by omega

theorem base_to_transit (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (hp : ∀ i,0<p i)
    (i : I) (k : K) (t : Fin (d i-1)) :
    Walk (kernel d R p) (d i-1-t.val) (Sum.inl k) (Sum.inr ⟨i,k,t⟩) := by
  have ht := t.isLt
  have hd : 2≤d i := by omega
  let start : Fin (d i-1) := ⟨d i-2,by omega⟩
  have hEdge : 0<kernel d R p (Sum.inl k) (Sum.inr ⟨i,k,start⟩) := by
    simpa only [launch,dif_pos hd] using kernel_launch_pos d R p hp i k
  have hPath := transit_descend d R p i k start t (by dsimp [start]; omega)
  have J : start.val-t.val+1=d i-1-t.val := by dsimp [start]; omega
  exact J ▸ Walk.cons hEdge hPath

theorem letter_base_walk (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (hp : ∀ i,0<p i) (hd : ∀ i,0<d i) (i : I) (k : K) :
    Walk (kernel d R p) (d i) (Sum.inl k) (Sum.inl (R i k)) := by
  by_cases h : 2≤d i
  · let s : Fin (d i-1) := ⟨d i-2,by omega⟩
    have H := (base_to_transit d R p hp i k s).append (transit_to_base d R p i k s)
    have he : (d i-1-s.val)+(s.val+1)=d i := by dsimp [s]; omega
    exact he ▸ H
  · have hEdge : 0<kernel d R p (Sum.inl k) (Sum.inl (R i k)) := by
      simpa only [launch,dif_neg h] using kernel_launch_pos d R p hp i k
    have he : d i=1 := by have := hd i; omega
    rw [he]
    exact Walk.cons hEdge (Walk.zero _)

#print axioms letter_base_walk
#print axioms base_to_transit
end PeakFlat.TransitWalks
