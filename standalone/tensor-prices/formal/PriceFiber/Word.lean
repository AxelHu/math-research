module

public import PriceSpectrum.Path

/-! Monomials indexed by their multiset of cyclic positions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum

variable {a : ℕ} {R : Type*} [CommMonoid R] {F : Fin a → R → Prop}
variable {M N : Marks a} {x y : R}

/-- Each occurrence has a position and is allowed a separate generator. -/
inductive Word (F : Fin a → R → Prop) : Marks a → R → Prop where
  | nil : Word F 0 1
  | snoc {M : Marks a} {x y : R} {i : Fin a} (w : Word F M x) (e : F i y) :
      Word F (M + mark i 1) (x*y)

theorem atom {i : Fin a} (h : F i x) : Word F (mark i 1) x := by
  simpa using Word.snoc .nil h

theorem Word.mul (u : Word F M x) (v : Word F N y) : Word F (M+N) (x*y) := by
  induction v with
  | nil => simpa using u
  | snoc _ e ih => simpa only [add_assoc,mul_assoc] using ih.snoc e

theorem Word.empty (h : Word F M x) (hz : size M = 0) : x = 1 := by
  cases h with
  | nil => rfl
  | snoc _ _ => simp at hz

theorem Word.cut {U V : Marks a} (h : Word F M x) (hm : M = U+V) :
    ∃ u v, x = u*v ∧ Word F U u ∧ Word F V v := by
  induction h generalizing U V with
  | nil =>
    have hz := congrArg size hm
    rw [size_add,size_zero] at hz
    rw [eq_zero_of_size (by omega : size U = 0),
        eq_zero_of_size (by omega : size V = 0)]
    exact ⟨1,1,(one_mul _).symm,.nil,.nil⟩
  | snoc _ e ih =>
    rcases split_entry hm with ⟨W,rfl,hw⟩ | ⟨W,rfl,hw⟩
    · obtain ⟨u,v,rfl,hu,hv⟩ := ih hw
      exact ⟨_,v,mul_right_comm _ _ _,hu.snoc e,hv⟩
    · obtain ⟨u,v,rfl,hu,hv⟩ := ih hw
      exact ⟨u,_,mul_assoc _ _ _,hu,hv.snoc e⟩

theorem Word.single {i : Fin a} (h : Word F (mark i 1) x) : F i x := by
  have h' : ∀ (M : Marks a) (x : R), Word F M x → M = mark i 1 → F i x := by
    rintro M x w he
    cases w with
    | nil => have := congrArg size he; simp at this
    | @snoc M x y j h e =>
      have hs := congrArg size he
      simp only [size_add,size_mark] at hs
      have hz : size M = 0 := by omega
      rw [eq_zero_of_size hz,zero_add] at he
      have : j = i := by
        by_contra hc
        have := congrFun he j
        simp [mark,hc] at this
      rwa [h.empty hz,one_mul,← this]
  exact h' _ _ h rfl

end PhasePrices.Fiber
