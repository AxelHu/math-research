import OrbitImages.Flags.Faces
import Mathlib.Data.Set.Card

/-! The set of extreme optimizers is finite, including at slopes
where the maximizing face contains infinitely many distinct subspaces. -/

open Set

namespace OrbitFlags

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
    {s : Sym r ι} {v : L} {t : ℝ}

theorem vertex_count (s : Sym r ι) (v : L) :
    {x | Vertex s v x}.Finite ∧ {x | Vertex s v x}.ncard ≤ r.val ⊤ + 1 := by
  have inj : InjOn r.val {x | Vertex s v x} := by
    intro x hx y hy he
    rcases comparable hx hy with h|h
    · exact r.eq_of_le h he.ge
    · exact (r.eq_of_le h he.le).symm
  let B := (Finset.Iic (r.val ⊤) : Set ℕ)
  have hB : B.Finite := Finset.finite_toSet _
  have hm : MapsTo r.val {x | Vertex s v x} B := by
    intro x _
    exact Finset.mem_Iic.2 (r.strict.monotone le_top)
  refine ⟨hB.of_injOn hm inj, ?_⟩
  have ht := Set.ncard_le_ncard_of_injOn r.val (fun _ h => hm h) inj hB
  simpa only [B,Set.ncard_coe_finset,Nat.card_Iic] using ht

structure Ends (s : Sym r ι) (v : L) (t : ℝ) (a b : L) : Prop where
  low : Best s v t a
  high : Best s v t b
  least : ∀ z, Best s v t z → a ≤ z
  greatest : ∀ z, Best s v t z → z ≤ b

theorem extremities (hne : ∃ z, Best s v t z) : ∃ a b, Ends s v t a b := by
  let S := {n : ℕ | ∃ x, Best s v t x ∧ n = r.val x}
  have hs : S.Finite := by
    apply (finite_Iic (r.val ⊤)).subset
    rintro _ ⟨x,_,rfl⟩
    exact r.strict.monotone le_top
  obtain ⟨z,hz⟩ := hne
  have hne' : S.Nonempty := ⟨_,z,hz,rfl⟩
  obtain ⟨_,⟨a,ha,rfl⟩,hl⟩ := Set.exists_min_image S id hs hne'
  obtain ⟨_,⟨b,hb,rfl⟩,hu⟩ := Set.exists_max_image S id hs hne'
  refine ⟨a,b,ha,hb,?_,?_⟩
  · intro x hx
    apply inf_eq_left.mp
    exact r.eq_of_le inf_le_left (hl _ ⟨_,ha.meet hx,rfl⟩)
  · intro x hx
    apply sup_eq_right.mp
    exact (r.eq_of_le le_sup_right (hu _ ⟨_,hx.join hb,rfl⟩)).symm

omit [BoundedOrder L] in
theorem Ends.adjacent {a b : L} (h : Ends s v t a b) :
    Vertex s v a ∧ Vertex s v b ∧ ∀ z, Vertex s v z → z ≤ a ∨ b ≤ z := by
  refine ⟨⟨t,h.low,Or.inl h.least⟩,⟨t,h.high,Or.inr h.greatest⟩,?_⟩
  rintro z ⟨u,hz,hez⟩
  rcases lt_trichotomy t u with ht|ht|ht
  · exact Or.inl (hz.ordered h.low ht)
  · subst u
    exact hez.imp (fun he => he _ h.low) (fun he => he _ h.high)
  · exact Or.inr (h.high.ordered hz ht)

end OrbitFlags
