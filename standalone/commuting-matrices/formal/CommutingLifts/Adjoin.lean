module
public import CommutingLifts.Extension
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.CharP.Algebra

/-!
# Descent after adjoining a square root
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K R I : Type*} [Field K] [CommRing R] {f : R →+* K}

namespace Adjoin

open QuadraticAlgebra

/-- Adjoin a root of t²−a, and keep a concrete two-term basis. -/
abbrev Root {T : Type*} [CommRing T] (a : T) := QuadraticAlgebra T a 0

def includeRoot {T : Type*} [CommRing T] (a : T) : T →+* Root a :=
  algebraMap T (Root a)

def reduction (f : R →+* K) (a : R) : Root a →+* Root (f a) where
  toFun z := ⟨f z.re,f z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

lemma extension (hf : Thickening f) (a : R) [Fact (¬IsSquare (f a))] :
    Thickening (reduction f a) where
  onto z := by
    obtain ⟨x,hx⟩ := hf.onto z.re
    obtain ⟨y,hy⟩ := hf.onto z.im
    exact ⟨⟨x,y⟩, QuadraticAlgebra.ext hx hy⟩
  sqzero z w hz hw := by
    have zr : f z.re = 0 := congrArg re hz
    have zi : f z.im = 0 := congrArg im hz
    have wr : f w.re = 0 := congrArg re hw
    have wi : f w.im = 0 := congrArg im hw
    ext
    · simp only [re_mul,re_zero,mul_assoc,hf.sqzero _ _ zr wr,hf.sqzero _ _ zi wi,
        mul_zero,add_zero]
    · simp only [im_mul,im_zero,hf.sqzero _ _ zr wi,hf.sqzero _ _ zi wr,zero_mul,add_zero]

def constant (a : R) : Root a →+ R where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

def Pending {T : Type*} [CommRing T] (s : List T) (z : T) : Prop := IsSquare z ∨ z ∈ s

lemma head_is_square (z : K) : IsSquare (includeRoot z z) :=
  ⟨QuadraticAlgebra.omega, QuadraticAlgebra.omega_mul_omega_eq_mk.symm⟩

lemma remove_head (x : K) (s : List K) (z : K) (h : Pending (x::s) z) :
    Pending (s.map (includeRoot x)) (includeRoot x z) := by
  rcases h with h|h
  · exact Or.inl (IsSquare.map _ h)
  · rcases List.mem_cons.mp h with rfl|hz
    · exact Or.inl (head_is_square _)
    · exact Or.inr (List.mem_map_of_mem hz)

variable {a : R}

def AboveBase (f : R →+* K) (B : Matrix I I (Root a)) : Prop :=
  ∀ i j, f (B i j).im = 0

lemma above {B : Matrix I I (Root a)} {A : Matrix I I K}
    (h : B.map (reduction f a) = A.map (includeRoot (f a))) :
    (B.map (constant a)).map f = A ∧ AboveBase f B := by
  have e (i j) := congrArg (fun M => M i j) h
  exact ⟨Matrix.ext (fun i j => congrArg re (e i j)), fun i j => congrArg im (e i j)⟩

variable [Fintype I]

/-- Constant term is not multiplicative in general. Here the two
nonconstant coefficients have product zero, even after summation. -/
lemma product (hf : Thickening f) {B C : Matrix I I (Root a)}
    (hb : AboveBase f B) (hc : AboveBase f C) :
    (B * C).map (constant a) = B.map (constant a) * C.map (constant a) := by
  ext i j
  rw [Matrix.map_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (B i k * C k j).re = (B i k).re * (C k j).re
  rw [re_mul,mul_assoc,hf.sqzero _ _ (hb i k) (hc k j),mul_zero,add_zero]

lemma commutes (hf : Thickening f) {B C : Matrix I I (Root a)}
    (hb : AboveBase f B) (hc : AboveBase f C) (h : Commute B C) :
    Commute (B.map (constant a)) (C.map (constant a)) := by
  change B.map (constant a) * C.map (constant a) = C.map (constant a) * B.map (constant a)
  rw [← product hf hb hc,← product hf hc hb,h.eq]

theorem descend (hf : Thickening f) (a : R) [Fact (¬IsSquare (f a))] {A : Triple I K}
    (h : HasLift (reduction f a) (project (includeRoot (f a)) A)) : HasLift f A := by
  obtain ⟨B,hb,hc⟩ := h
  obtain ⟨e1,h1⟩ := above (B := B.1) (A := A.1) (f := f) (congrArg Prod.fst hb)
  obtain ⟨e2,h2⟩ := above (B := B.2.1) (A := A.2.1) (f := f) (congrArg (fun u => u.2.1) hb)
  obtain ⟨e3,h3⟩ := above (B := B.2.2) (A := A.2.2) (f := f) (congrArg (fun u => u.2.2) hb)
  exact ⟨project (constant a) B, Prod.ext e1 (Prod.ext e2 e3),
    commutes hf h2 h3 hc.1, commutes hf h3 h1 hc.2.1, commutes hf h1 h2 hc.2.2⟩

end Adjoin

end
end CommutingLifts
