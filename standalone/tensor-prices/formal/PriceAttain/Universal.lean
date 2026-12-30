module

public import PriceAttain.Merge

/-! A single readout list for every admissible pair of alphabet size and degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {Y : Type*} [Fintype Y]

open PhasePrices.Spectrum
variable [Fintype K] [hp : Fact p.Prime] [CharP K p]

theorem simultaneous (hr : 2 ≤ r) (R : Finset (ℕ × ℕ))
    (hR : ∀ t ∈ R, Realized K p t.1 r t.2) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Fintype.card Y ∧ Frame S ∧ ∀ t ∈ R, Displays S p t.1 r t.2 := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨Y,hY,S,_,hy,hs,_⟩ := equal_orders (K := K) (p := p) (m := 1) hr
    exact ⟨Y,hY,S,hy,hs,by simp⟩
  | insert t R _ ih =>
    obtain ⟨Y,hY,S,hy,hs,hd⟩ := ih (fun v hv => hR v (mem_insert_of_mem hv))
    obtain ⟨Z,hZ,T,f,_,ht,hf⟩ := hR t (mem_insert_self _ _)
    obtain ⟨U,hu,⟨h₁⟩,⟨h₂⟩⟩ := merge hs ht
    refine ⟨Y ⊕ Z,inferInstance,U,by rw [Fintype.card_sum]; omega,hu,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact h₂.displays ⟨f,hf⟩
    exact h₁.displays (hd v hv)

variable [NeZero a]

/-- Sufficiency in the exact degree spectrum. Once K and r are fixed, one
projective readout system simultaneously works at every positive alphabet
dimension. The phase chosen for each degree has p-torsion values. -/
theorem universal (ha : Fintype.card K = p^a) (hr : 2 ≤ r) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Fintype.card Y ∧ Frame S ∧
        ∀ (m n : ℕ), 0 < m → Possible p a m r n → Displays S p m r n := by
  let B := max (upper p a r) (r+p^a-1)
  let R := ((range 3) ×ˢ (range (B+1))).filter
    (fun t => 0 < t.1 ∧ Possible p a t.1 r t.2)
  have hh (t : ℕ × ℕ) (ht : t ∈ R) : Realized K p t.1 r t.2 := by
    obtain ⟨hm,h⟩ := (mem_filter.mp ht).2
    have : NeZero t.1 := ⟨hm.ne'⟩
    exact realize ha h
  obtain ⟨Y,hY,S,hy,hs,hS⟩ := simultaneous hr R hh
  refine ⟨Y,hY,S,hy,hs,fun m n hm h => ?_⟩
  have hp' : 0 < min m 2 := by omega
  have : NeZero (min m 2) := ⟨hp'.ne'⟩
  refine (hS (min m 2,n) ?_).increase (min_le_left _ _)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_range.mpr (Nat.lt_succ_of_le h.bound)⟩,hp',h.clip⟩

end PhasePrices.Attain
