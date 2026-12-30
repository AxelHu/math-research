module
public import CommutingLifts.DoublePassBoard

/-!
# Constructing the four-summand transition as a quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open Finset
open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

abbrev Four (V : Type*) := V × V × V × V

def nulls : Submodule K (Four V) :=
  (⊥ : Submodule K V).prod ((range (A.x^R)).prod ((range (A.y^R)).prod A.lose))

abbrev Next := Four V ⧸ A.nulls

def p (a b c d : V) : A.Next := A.nulls.mkQ (a, b, c, d)

theorem p_surj (z : A.Next) : ∃ a b c d, A.p a b c d = z := by
  obtain ⟨⟨a,b,c,d⟩, rfl⟩ := A.nulls.mkQ_surjective z
  exact ⟨a,b,c,d,rfl⟩

theorem p_add (a b c d i j k l : V) :
    A.p a b c d + A.p i j k l = A.p (a+i) (b+j) (c+k) (d+l) :=
  (map_add A.nulls.mkQ _ _).symm

theorem p_neg (a b c d : V) : -A.p a b c d = A.p (-a) (-b) (-c) (-d) :=
  (map_neg A.nulls.mkQ _).symm

theorem p_sub (a b c d i j k l : V) :
    A.p a b c d - A.p i j k l = A.p (a-i) (b-j) (c-k) (d-l) :=
  (map_sub A.nulls.mkQ _ _).symm

theorem p_smul (t : K) (a b c d : V) :
    t • A.p a b c d = A.p (t • a) (t • b) (t • c) (t • d) :=
  (map_smul A.nulls.mkQ _ _).symm

@[simp] theorem p0 : A.p 0 0 0 0 = 0 := map_zero A.nulls.mkQ

theorem null_iff (a b c d : V) :
    (a,b,c,d) ∈ A.nulls ↔
      a = 0 ∧ b ∈ range (A.x^R) ∧ c ∈ range (A.y^R) ∧ d ∈ A.lose := by
  simp [nulls, Submodule.mem_prod]

theorem p_zero (a b c d : V) :
    A.p a b c d = 0 ↔
      a = 0 ∧ b ∈ range (A.x^R) ∧ c ∈ range (A.y^R) ∧ d ∈ A.lose :=
  (Submodule.Quotient.mk_eq_zero A.nulls).trans (A.null_iff _ _ _ _)

theorem p_eq (a b c d i j k l : V) :
    A.p a b c d = A.p i j k l ↔
    a = i ∧ b-j ∈ range (A.x^R) ∧ c-k ∈ range (A.y^R) ∧ d-l ∈ A.lose := by
  rw [← sub_eq_zero, A.p_sub, A.p_zero, sub_eq_zero]

theorem toLose {m : V} (h : m ∈ A.box R R) : m ∈ A.lose :=
  (show A.box R R ≤ A.lose from le_sup_right) h

theorem negLose {m : V} (h : m ∈ A.neg) : m ∈ A.lose :=
  (show A.neg ≤ A.lose from le_sup_left) h

def xRaw : End K (Four V) where
  toFun v := (A.x v.1, v.1, A.x v.2.2.1, v.2.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def sRaw : End K (Four V) where
  toFun v := (A.s v.1, A.s v.2.2.1, A.s v.2.1, v.2.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def newX : End K A.Next := A.nulls.mapQ A.nulls A.xRaw (by
  rintro ⟨a,b,c,d⟩ h
  obtain ⟨rfl, _, hc, _⟩ := (A.null_iff _ _ _ _).mp h
  apply (A.null_iff _ _ _ _).mpr
  exact ⟨map_zero _, zero_mem _, imApply A.xy hc, A.toLose (Submodule.mem_sup_right hc)⟩)

def newS : End K A.Next := A.nulls.mapQ A.nulls A.sRaw (by
  rintro ⟨a,b,c,d⟩ h
  obtain ⟨rfl, hb, hc, hd⟩ := (A.null_iff _ _ _ _).mp h
  apply (A.null_iff _ _ _ _).mpr
  exact ⟨map_zero _, A.flipped hc, A.flipped' hb, hd⟩)

def newY : End K A.Next := A.newS * A.newX * A.newS

theorem newX_p (a b c d : V) : A.newX (A.p a b c d) = A.p (A.x a) a (A.x c) c := rfl
theorem newS_p (a b c d : V) :
    A.newS (A.p a b c d) = A.p (A.s a) (A.s c) (A.s b) d := rfl

theorem newY_p (a b c d : V) : A.newY (A.p a b c d) = A.p (A.y a) (A.y b) a b := by
  rw [newY, mul_apply_eq_comp, mul_apply_eq_comp, A.newS_p, A.newX_p, A.newS_p,
    A.sx, A.sx, A.ss, A.ss]
  apply (A.p_eq ..).mpr
  refine ⟨rfl, by simp, by simp, A.negLose ?_⟩
  rw [A.mem_neg, map_sub, A.ss, neg_sub]

theorem newX_pow (i : ℕ) (a b c d : V) :
    (A.newX^(i+1)) (A.p a b c d) =
    A.p ((A.x^(i+1)) a) ((A.x^i) a) ((A.x^(i+1)) c) ((A.x^i) c) := by
  induction i with
  | zero => simp [newX_p]
  | succ i ih =>
    rw [pow_succ' A.newX, mul_apply_eq_comp, ih, A.newX_p,
      pow_succ' A.x (i+1), mul_apply_eq_comp, mul_apply_eq_comp]

def step : Board K A.Next R where
  x := A.newX
  y := A.newY
  s := A.newS
  xy := by
    change A.newX * A.newY = A.newY * A.newX
    apply LinearMap.ext
    intro z
    obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
    simp only [mul_apply_eq_comp, newX_p, newY_p, commuteAt A.xy]
  ss := by
    intro z
    obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
    simp only [newS_p, A.ss]
  sx := by
    intro z
    obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
    rw [newX_p, newS_p, newS_p, newY_p, A.sx, A.sx]
    refine (A.p_eq ..).mpr ⟨rfl, by simp, by simp, A.negLose ?_⟩
    rw [A.mem_neg, map_sub, A.ss, neg_sub]
  xn := by
    apply LinearMap.ext
    intro z
    obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
    rw [LinearMap.zero_apply, newX_pow, A.xn, LinearMap.zero_apply,
      LinearMap.zero_apply, p_zero]
    exact ⟨rfl, ⟨_,rfl⟩, zero_mem _, A.toLose (Submodule.mem_sup_left ⟨_,rfl⟩)⟩

end Board

end DoublePass

end
end CommutingLifts
