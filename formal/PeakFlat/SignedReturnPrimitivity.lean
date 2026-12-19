import PeakFlat.PositiveMarkovPowers

/-! A signed unit return in an accessible positive-edge graph yields
two genuine positive return lengths differing by one. This avoids
assuming aperiodicity as an extra unverified graph fact. -/
noncomputable section
namespace PeakFlat.SignedReturnPrimitivity
open PeakFlat.PositiveMarkovPowers
variable {S : Type*}

inductive Signed (P : S→S→ℝ) : ℤ→S→S→Prop
  | zero (s : S) : Signed P 0 s s
  | fwd {n : ℤ} {i j k : S} : Signed P n i j → 0<P j k → Signed P (n+1) i k
  | bwd {n : ℤ} {i j k : S} : Signed P n i j → 0<P k j → Signed P (n-1) i k

theorem Signed.return_length_difference {P : S→S→ℝ} (a : S) (u v : S→ℕ)
    (hU : ∀ i,Walk P (u i) i a) (hV : ∀ i,Walk P (v i) a i)
    {n : ℤ} {i j : S} (h : Signed P n i j) :
    ∃ m l : ℕ, Walk P m a a ∧ Walk P l a a ∧
      (m:ℤ)-(l:ℤ)=n+(v i:ℤ)-(v j:ℤ) := by
  induction h with
  | zero i => exact ⟨0,0,Walk.zero a,Walk.zero a,by omega⟩
  | @fwd n i j k h e ih =>
      obtain ⟨m,l,hm,hl,hD⟩ := ih
      have w : Walk P 1 j k := Walk.cons e (Walk.zero k)
      have h₁ := hm.append (((hV j).append w).append (hU k))
      have h₂ := hl.append ((hV k).append (hU k))
      exact ⟨_,_,h₁,h₂,by omega⟩
  | @bwd n i j k h e ih =>
      obtain ⟨m,l,hm,hl,hD⟩ := ih
      have w : Walk P 1 k j := Walk.cons e (Walk.zero j)
      have h₁ := hm.append ((hV j).append (hU j))
      have h₂ := hl.append (((hV k).append w).append (hU j))
      exact ⟨_,_,h₁,h₂,by omega⟩

theorem consecutive_returns_of_signed_unit {P : S→S→ℝ} (a : S)
    (u v : S→ℕ) (hU : ∀ i,Walk P (u i) i a) (hV : ∀ i,Walk P (v i) a i)
    (h : Signed P 1 a a) :
    ∃ L : ℕ,0<L ∧ Walk P L a a ∧ Walk P (L+1) a a := by
  obtain ⟨m,l,hm,hl,he⟩ := h.return_length_difference a u v hU hV
  have H : m+m=l+m+1 := by omega
  refine ⟨l+m,by omega,hl.append hm,?_⟩
  rw [←H]
  exact hm.append hm

theorem positive_power_of_signed_unit [Fintype S] (P : S→S→ℝ) (hP : ∀ i j,0≤P i j)
    (a : S) (u v : S→ℕ) (hU : ∀ i,Walk P (u i) i a) (hV : ∀ j,Walk P (v j) a j)
    (h : Signed P 1 a a) :
    ∃ D : ℕ,0<D ∧ ∀ n≥D,∀ i j,0<power P n i j := by
  obtain ⟨L,hL,w₀,w₁⟩ := consecutive_returns_of_signed_unit a u v hU hV h
  exact accessible_consecutive_returns_positive_power P hP a u v hU hV L hL w₀ w₁

#print axioms positive_power_of_signed_unit
end PeakFlat.SignedReturnPrimitivity
