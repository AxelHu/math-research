module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Module

/-!
# Three layers over a local ring without a coefficient field
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- Minimal ring assumptions for three independent residue layers.
We use no additive or multiplicative section. -/
structure RingData (R k : Type*) [CommRing R] [Field k] where
  π : R
  red : R →+* k
  onto : Function.Surjective red
  ker : ∀ a, red a = 0 ↔ π ∣ a
  cube : π ^ 3 = 0
  soc : ∀ a, π ^ 2 * a = 0 ↔ red a = 0

variable (D : RingData R k)

def bar (x : I → R) : I → k := fun i => D.red (x i)

lemma bar_surj (x : I → k) : ∃ y, bar D y = x := by
  choose y hy using fun i => D.onto (x i)
  exact ⟨y,funext hy⟩

@[simp] lemma bar_zero : bar D (0 : I → R) = 0 := by
  ext i
  exact map_zero _

@[simp] lemma bar_add (x y : I → R) : bar D (x+y) = bar D x + bar D y := by
  ext i
  exact map_add _ _ _

@[simp] lemma bar_sub (x y : I → R) : bar D (x-y) = bar D x - bar D y := by
  ext i
  exact map_sub _ _ _

@[simp] lemma bar_smul (r : R) (x : I → R) : bar D (r • x) = D.red r • bar D x := by
  ext i
  exact map_mul _ _ _

@[simp] lemma red_pi : D.red D.π = 0 := (D.ker _).mpr dvd_rfl

lemma bar_ker {x : I → R} : bar D x = 0 ↔ ∃ y, x = D.π • y := by
  constructor
  · intro h
    choose y hy using fun i => (D.ker (x i)).mp (congrFun h i)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    simp

lemma soc_eq {x y : R} : D.π ^ 2 * x = D.π ^ 2 * y ↔ D.red x = D.red y := by
  rw [← sub_eq_zero,← mul_sub,D.soc,map_sub,sub_eq_zero]

lemma soc_smul {x y : I → R} : D.π ^ 2 • x = D.π ^ 2 • y ↔ bar D x = bar D y := by
  simp only [funext_iff,Pi.smul_apply,smul_eq_mul,soc_eq,bar]

lemma pi_cancel {x y : R} (h : D.π * x = D.π * y) : D.red x = D.red y := by
  apply (soc_eq D).mp
  rw [sq,mul_assoc,mul_assoc,h]

lemma cube_smul (x : I → R) : D.π • (D.π ^ 2 • x) = 0 := by
  rw [smul_smul,← pow_succ',D.cube,zero_smul]

/-- Three columns over the coefficient ring. -/
def pack (a b c : I → R) : I → R := a + D.π • b + D.π ^ 2 • c

@[simp] lemma bar_pack (a b c : I → R) : bar D (pack D a b c) = bar D a := by
  simp [pack]

lemma pack_apply (a b c : I → R) (i : I) :
    pack D a b c i = a i + D.π * b i + D.π ^ 2 * c i := rfl

lemma pack_add (a b c x y z : I → R) :
    pack D (a+x) (b+y) (c+z) = pack D a b c + pack D x y z := by
  simp only [pack,smul_add]
  abel

lemma pack_sub (a b c x y z : I → R) :
    pack D (a-x) (b-y) (c-z) = pack D a b c - pack D x y z := by
  simp only [pack,smul_sub]
  abel

lemma pack_smul (r : R) (a b c : I → R) :
    pack D (r • a) (r • b) (r • c) = r • pack D a b c := by
  simp only [pack,smul_add]
  rw [smul_comm D.π r,smul_comm (D.π ^ 2) r]

lemma pi_pack (a b c : I → R) :
    D.π • pack D a b c = D.π • a + D.π ^ 2 • b := by
  rw [pack,smul_add,cube_smul,add_zero,smul_add,smul_smul,sq]

lemma pi_eq_leading {b c v w : R}
    (h : D.π * b + D.π ^ 2 * c = D.π * v + D.π ^ 2 * w) :
    D.red b = D.red v := by
  have he := congrArg (D.π * ·) h
  simp only [mul_add,← mul_assoc,← pow_succ',D.cube,zero_mul,add_zero] at he
  rw [← sq] at he
  exact (soc_eq D).mp he

end Triple

end
end PhasePrices.ChainComparison
