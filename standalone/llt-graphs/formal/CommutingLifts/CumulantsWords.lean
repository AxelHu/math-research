module
public import CommutingLifts.CumulantsPacking

/-!
# Arbitrary inventories of words and the actual source spline modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

open Equiv MvPolynomial
open scoped Classical

/-- Any collection of words closed under rearranging its positions. -/
structure Stock (V L : Type*) where
  accepts : (V → L) → Prop
  stable : ∀ w, accepts w → ∀ τ : Perm V, accepts (w ∘ τ)

namespace Stock
variable {V L : Type*} (A : Stock V L)

abbrev Word := {w : Lex (V → L) // A.accepts (ofLex w)}
def read (w : A.Word) : V → L := ofLex w.val
def act (w : A.Word) (τ : Perm V) : A.Word :=
  ⟨toLex (A.read w ∘ τ), A.stable _ w.property τ⟩

@[simp] theorem read_act (w : A.Word) (τ : Perm V) (i : V) :
    A.read (A.act w τ) i = A.read w (τ i) := rfl

@[simp] theorem act_one (w : A.Word) : A.act w 1 = w := rfl

theorem act_mul (w : A.Word) (σ τ : Perm V) :
    A.act w (σ * τ) = A.act (A.act w σ) τ := rfl

def all (V L : Type*) : Stock V L := ⟨fun _ => True, by simp⟩

def content [Fintype V] (m : Multiset L) : Stock V L where
  accepts w := Finset.univ.val.map w = m
  stable w h τ := by
    rw [← h, ← Multiset.map_map]
    congr 1
    have he : Finset.univ.map τ.toEmbedding = Finset.univ := by
      ext x
      simp
    exact congrArg Finset.val he

variable [LinearOrder V] [LinearOrder L]

theorem before {v w : A.Word} (i : V)
    (hp : ∀ j, j < i → A.read v j = A.read w j)
    (hlt : A.read v i < A.read w i) : v < w := ⟨i,hp,hlt⟩

theorem swap_lt {w : A.Word} {i j : V} (h : i < j)
    (hlt : A.read w j < A.read w i) : A.act w (swap i j) < w := by
  apply A.before i
  · intro k hk
    rw [read_act, swap_apply_of_ne_of_ne hk.ne (hk.trans h).ne]
  · rwa [read_act, swap_apply_left]

variable {K : Type*} [CommRing K]

def Spl (E : V → V → Prop) (f : A.Word → MvPolynomial V K) :=
  ∀ i j, E i j → ∀ w, X i - X j ∣ f w - f (A.act w (swap i j))

def space (K : Type*) [CommRing K] (E : V → V → Prop) :
    Submodule (MvPolynomial V K) (A.Word → MvPolynomial V K) where
  carrier := {f | A.Spl E f}
  zero_mem' := by simp [Spl]
  add_mem' := by
    intro f k hf hk i j h w
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact dvd_add (hf i j h w) (hk i j h w)
  smul_mem' := by
    intro r f hf i j h w
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact dvd_mul_of_dvd_right (hf i j h w) r

end Stock

end Cumulants

end
end CommutingLifts
