module

public import OrderedPhases.Iteration

@[expose] public section

/-!
# Splitting the dual into evaluation coordinates

No basis, commutativity or scalar action on the input group is needed.
Subtract one normalized functional to remove a coordinate. The new
coordinate maps are themselves single evaluations on the original dual.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p : ℕ}

def Param : List (X × Dual X p) → Dual X p → Dual X p
  | [], _ => 0
  | (x,v)::tail, ℓ => scale (ℓ x) v + Param tail ℓ

theorem scale_add (t s : ZMod p) (v : Dual X p) :
    scale (t+s) v = scale t v + scale s v := by
  ext
  simp [scale,add_mul]

theorem scale_nat (m : ℕ) (v : Dual X p) : scale m v = m • v := by
  induction m with
  | zero => ext; simp [scale]
  | succ m ih =>
    rw [Nat.cast_succ,scale_add,ih,add_smul,one_smul]
    congr 1
    ext
    simp [scale]

theorem param_on [Fact p.Prime] (S : Finset X) :
    ∃ xs : List (X × Dual X p), ∀ ℓ x, x ∈ S → Param xs ℓ x = ℓ x := by
  classical
  suffices aux : ∀ T : Finset X, ∀ F : Dual X p → Dual X p,
      (∀ x, ∃ y, ∀ ℓ, F ℓ x = ℓ y) →
      ∃ xs, ∀ ℓ x, x ∈ T ∨ (∀ k, F k x = 0) → Param xs ℓ x = F ℓ x by
    obtain ⟨xs,hxs⟩ := aux S id (fun x => ⟨x,fun _ => rfl⟩)
    exact ⟨xs,fun ℓ x hx => hxs ℓ x (Or.inl hx)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro F _
    exact ⟨[],fun ℓ x hx => ((hx.resolve_left (Finset.notMem_empty _)) ℓ).symm⟩
  | @insert x T _ ih =>
    intro F he
    by_cases hn : ∀ ℓ, F ℓ x = 0
    · obtain ⟨xs,hxs⟩ := ih F he
      refine ⟨xs,fun ℓ z hz => hxs ℓ z ?_⟩
      rcases hz with hz|hz
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact Or.inr hn
        exact Or.inl hz
      exact Or.inr hz
    obtain ⟨a,ha⟩ := not_forall.mp hn
    let v := scale (F a x)⁻¹ (F a)
    obtain ⟨y,hy⟩ := he x
    let f (ℓ : Dual X p) := F ℓ - scale (ℓ y) v
    have hf (z : X) : ∃ u, ∀ ℓ, f ℓ z = ℓ u := by
      obtain ⟨u,hu⟩ := he z
      refine ⟨u - (v z).val • y,fun ℓ => ?_⟩
      change F ℓ z - ℓ y * v z = _
      rw [hu,map_sub,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
    obtain ⟨xs,hxs⟩ := ih f hf
    refine ⟨(y,v)::xs,fun ℓ z hz => ?_⟩
    have hor : z ∈ T ∨ ∀ k, f k z = 0 := by
      rcases hz with hz|hz
      · rcases Finset.mem_insert.mp hz with hz|hz
        · subst z
          right
          intro k
          change F k x - k y * v x = 0
          rw [← hy,show v x = 1 by simp [v,scale,ha],mul_one,sub_self]
        exact Or.inl hz
      right
      intro k
      change F k z - k y * v z = 0
      rw [hz,show v z = 0 by simp [v,scale,hz],mul_zero,sub_self]
    rw [Param,AddMonoidHom.add_apply,hxs _ _ hor]
    change (scale (ℓ y) v) z + (F ℓ z - scale (ℓ y) v z) = _
    exact add_sub_cancel _ _

theorem param_identity [Fintype X] [Fact p.Prime] :
    ∃ xs : List (X × Dual X p), ∀ ℓ, Param xs ℓ = ℓ := by
  obtain ⟨xs,hxs⟩ := param_on (p := p) (Finset.univ : Finset X)
  exact ⟨xs,fun ℓ => AddMonoidHom.ext (fun x => hxs ℓ x (Finset.mem_univ x))⟩

end OrderedPhases.Translation
