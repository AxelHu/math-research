module
public import CommutingLifts.Families

/-!
# Square-zero extensions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K R I : Type*} [Field K] [CommRing R] {f : R →+* K}

/-- A surjective ring homomorphism with square-zero kernel. -/
structure Thickening (f : R →+* K) : Prop where
  onto : Function.Surjective f
  sqzero : ∀ a b : R, f a = 0 → f b = 0 → a * b = 0

def project {S T : Type*} (g : S → T) (A : Triple I S) : Triple I T :=
  (A.1.map g,A.2.1.map g,A.2.2.map g)

def HasLift [Fintype I] (f : R →+* K) (A : Triple I K) : Prop :=
  ∃ B : Triple I R, project f B = A ∧ IsCommuting B

lemma project_commuting {S T : Type*} [CommRing S] [CommRing T] [Fintype I]
    (g : S →+* T) {A : Triple I S} (h : IsCommuting A) : IsCommuting (project g A) := by
  have hg {B C : Matrix I I S} (hc : Commute B C) : Commute (B.map g) (C.map g) := by
    change B.map g * C.map g = C.map g * B.map g
    rw [← Matrix.map_mul,← Matrix.map_mul,hc.eq]
  exact ⟨hg h.1,hg h.2.1,hg h.2.2⟩

namespace Thickening

lemma matrix_onto (hf : Thickening f) (A : Matrix I I K) : ∃ B : Matrix I I R, B.map f = A := by
  choose g hg using hf.onto
  exact ⟨A.map g,Matrix.ext fun i j => hg _⟩

lemma triple_onto (hf : Thickening f) (A : Triple I K) : ∃ B, project f B = A := by
  obtain ⟨a,ha⟩ := hf.matrix_onto A.1
  obtain ⟨b,hb⟩ := hf.matrix_onto A.2.1
  obtain ⟨c,hc⟩ := hf.matrix_onto A.2.2
  exact ⟨(a,b,c),by simp [project,ha,hb,hc]⟩

variable [CharP K 2]

lemma two (hf : Thickening f) {x : R} (h : f x = 0) : 2 * x = 0 :=
  hf.sqzero 2 x (by rw [map_ofNat,CharTwo.two_eq_zero]) h

lemma four (hf : Thickening f) : (2 : R) * 2 = 0 :=
  hf.two (by rw [map_ofNat,CharTwo.two_eq_zero])

lemma eq_sq (hf : Thickening f) {x y : R} (h : f x = f y) : x ^ 2 = y ^ 2 := by
  have he : f (x-y) = 0 := by rw [map_sub,h,sub_self]
  have hs := hf.sqzero _ _ he he
  have hd := hf.two he
  calc
    _ = y^2 + (x-y)*(x-y) + (2*(x-y))*y := by ring
    _ = _ := by rw [hs,hd,zero_mul,add_zero,add_zero]

lemma eq_double (hf : Thickening f) {A B : Matrix I I R} (h : A.map f = B.map f) :
    (2 : R) • A = (2 : R) • B := by
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← sub_eq_zero,← mul_sub]
  apply hf.two
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun M => M i j) h

lemma eq_square (hf : Thickening f) {A B : Matrix I I R} (h : A.map f = B.map f) :
    sqEntries A = sqEntries B := by
  ext i j
  exact hf.eq_sq (congrArg (fun M => M i j) h)

end Thickening

end
end CommutingLifts
