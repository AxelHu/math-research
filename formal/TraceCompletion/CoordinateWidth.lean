import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic

/-! The two exact width comparisons in §1. Restriction to the
opposite axes forces an injective linear map from each chosen
nonzero input. The one-extra-coordinate construction is the explicit
quadratic-extension multiplication in the original coordinates. -/

namespace TraceCompletion.CoordinateWidth

section Lower

variable {F H L : Type*} [Field F] [AddCommGroup H] [Module F H]
  [AddCommGroup L] [Module F L] [FiniteDimensional F L]

/-- An opposite-axis nonsingular product forces at least as many
scalar coordinates as the dimension of the axis. -/
theorem lowerWidth (B : H →ₗ[F] H →ₗ[F] L) (a : H) (ha : a ≠ 0)
    (ns : ∀ x y, B x y=0 → x=0 ∨ y=0) :
    Module.finrank F H ≤ Module.finrank F L := by
  apply LinearMap.finrank_le_finrank_of_injective (f := B a)
  intro y z hy
  have ev : B a (y-z)=0 := by rw [map_sub,hy,sub_self]
  exact sub_eq_zero.mp ((ns a (y-z) ev).resolve_left ha)


/-- Restriction to ((x,0),(0,z)) in the paper's displayed map. -/
theorem displayedMapWidth {M : Type*} [Field M] (inc : H → M) (i0 : inc 0=0)
    (κ : M) (C D B : H →ₗ[F] H →ₗ[F] L) (a : H) (ha : a≠0)
    (ns : ∀ u v : H×H,
      (inc u.1 * inc v.1-κ*inc u.2*inc v.2,
        C u.1 v.1+D u.2 v.2+B u.1 v.2+B v.1 u.2)=0 → u=0 ∨ v=0) :
    Module.finrank F H ≤ Module.finrank F L := by
  apply lowerWidth B a ha
  intro x z e
  rcases ns (x,0) (0,z) (by simp [i0,e]) with q|q
  · exact Or.inl (congrArg Prod.fst q)
  · exact Or.inr (congrArg Prod.snd q)

end Lower

section Upper

variable {M : Type*} [Field M]

def multiply (κ : M) (a b : M × M) : M × M :=
  (a.1*b.1-κ*a.2*b.2,a.1*b.2+a.2*b.1)

/-- Explicit field-domain calculation; no field extension API is
needed for the nonsingularity of the two displayed coordinates. -/
theorem multiply_nonsingular (κ : M) (nonsquare : ∀ t : M, t^2 ≠ -κ)
    (a b : M × M) (h : multiply κ a b=0) :
    a=0 ∨ b=0 := by
  by_cases za : a=0
  · exact Or.inl za
  right
  have norm : a.1^2+κ*a.2^2≠0 := by
    intro hh
    by_cases y : a.2=0
    · simp [y] at hh
      exact za (Prod.ext hh y)
    · have eq : (a.1/a.2)^2= -κ := by
        rw [div_pow,div_eq_iff (pow_ne_zero 2 y)]
        linear_combination hh
      exact nonsquare (a.1/a.2) eq
  have first : a.1*b.1-κ*a.2*b.2=0 := congrArg Prod.fst h
  have second : a.1*b.2+a.2*b.1=0 := congrArg Prod.snd h
  have u : (a.1^2+κ*a.2^2)*b.1=0 := by linear_combination a.1*first+κ*a.2*second
  have v : (a.1^2+κ*a.2^2)*b.2=0 := by linear_combination a.1*second-a.2*first
  exact Prod.ext ((mul_eq_zero.mp u).resolve_left norm) ((mul_eq_zero.mp v).resolve_left norm)

def squareCoordinates (κ : M) (u : M × M) : M × M :=
  (u.1^2-κ*u.2^2,2*u.1*u.2)

/-- A collision of pairs with equal first-coordinate sums is a
parallelogram. Its mixed square difference is exactly twice the
explicit extension product. -/
theorem mixedSquare (κ : M) (u a b : M × M) :
    squareCoordinates κ (u+a+b)-squareCoordinates κ (u+a)-
      squareCoordinates κ (u+b)+squareCoordinates κ u =
    (2*(multiply κ a b).1,2*(multiply κ a b).2) := by
  apply Prod.ext <;> simp [squareCoordinates,multiply] <;> ring

/-- The full quadratic graph is Sidon when -κ is nonsquare and the
characteristic is not two. In particular this holds on the prescribed
trace-zero subspace, since it holds on all pairs over M. -/
theorem quadraticGraphSidon (κ : M) (nonsquare : ∀ t : M, t^2≠-κ)
    (two : (2:M)≠0) (u v x y : M × M)
    (hs : u+v=x+y)
    (hq : squareCoordinates κ u+squareCoordinates κ v =
      squareCoordinates κ x+squareCoordinates κ y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  let a := x-u
  let b := y-u
  have xa : u+a=x := by dsimp [a]; abel
  have yb : u+b=y := by dsimp [b]; abel
  have wab : u+a+b=v := by
    have e : u+a+b = x+y-u := by dsimp [a,b]; abel
    rw [e,←hs]; abel
  have z := mixedSquare κ u a b
  rw [wab,xa,yb] at z
  have z' : squareCoordinates κ v-squareCoordinates κ x-squareCoordinates κ y+
      squareCoordinates κ u=0 := by
    calc
      _ = (squareCoordinates κ u+squareCoordinates κ v)-
        (squareCoordinates κ x+squareCoordinates κ y) := by abel
      _=0 := sub_eq_zero.mpr hq
  rw [z'] at z
  have c1 : 2*(multiply κ a b).1=0 := congrArg Prod.fst z.symm
  have c2 : 2*(multiply κ a b).2=0 := congrArg Prod.snd z.symm
  have zm : multiply κ a b=0 :=
    Prod.ext ((mul_eq_zero.mp c1).resolve_left two) ((mul_eq_zero.mp c2).resolve_left two)
  rcases multiply_nonsingular κ nonsquare a b zm with aa|bb
  · left
    have ux : u=x := by rwa [aa,add_zero] at xa
    exact ⟨ux,add_left_cancel (ux ▸ hs)⟩
  · right
    have uy : u=y := by rwa [bb,add_zero] at yb
    rw [uy,add_comm y v] at hs
    exact ⟨uy,add_right_cancel hs⟩

/-- The opposite sign fails already in the explicit coordinates.
Taking the two vectors on the distinct isotropic lines gives a
pair-sum collision. For κ = −1 one may use t = 1, so both
vectors also lie in any nontrivial linear trace-zero subspace. -/
theorem signCollision (κ t y : M) (ht : t^2= -κ) (hy : y≠0) :
    let a : M×M := (t*y,y)
    let b : M×M := (-(t*y),y)
    (0:M×M)+(a+b)=a+b ∧
    squareCoordinates κ 0 + squareCoordinates κ (a+b) =
      squareCoordinates κ a + squareCoordinates κ b ∧
    ¬ ((0:M×M)=a ∧ a+b=b) ∧ ¬ ((0:M×M)=b ∧ a+b=a) := by
  dsimp only
  refine ⟨zero_add _,?_,?_,?_⟩
  · apply Prod.ext
    · simp [squareCoordinates,mul_add,mul_pow,ht]
      ring
    · simp [squareCoordinates]
  · intro eq
    exact hy (congrArg Prod.snd eq.1.symm)
  · intro eq
    exact hy (congrArg Prod.snd eq.1.symm)

end Upper
section Hyperplane

variable {F M : Type*} [Field F] [Field M] [Algebra F M]

/-- Two scalar linear constraints leave a nonzero common solution when
the ambient dimension exceeds two. No separability hypothesis is used. -/
theorem commonZero (f g : M →ₗ[F] F) (dim : 2 < Module.finrank F M) :
    ∃ y : M, y ≠ 0 ∧ f y = 0 ∧ g y = 0 := by
  by_contra h
  have inj : Function.Injective (f.prod g) := by
    intro y z eq
    have diff : (f.prod g) (y - z) = 0 := by rw [map_sub, eq, sub_self]
    by_contra ne
    exact h ⟨y - z, sub_ne_zero.mpr ne, congrArg Prod.fst diff, congrArg Prod.snd diff⟩
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  exact dim.not_ge (by simpa [Module.finrank_prod] using bound)

/-- On the square of a hyperplane of dimension at least two the
quadratic graph is Sidon exactly for the nonsquare sign. The two
equations in the converse are f(y) = f(t*y) = 0. -/
theorem hyperplaneSidon_iff (f : M →ₗ[F] F) (κ : M)
    (dim : 2 < Module.finrank F M) (two : (2 : M) ≠ 0) :
    (∀ u v x y : M × M, u ∈ f.ker.prod f.ker → v ∈ f.ker.prod f.ker →
      x ∈ f.ker.prod f.ker → y ∈ f.ker.prod f.ker → u + v = x + y →
      squareCoordinates κ u + squareCoordinates κ v =
        squareCoordinates κ x + squareCoordinates κ y →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ∀ t : M, t ^ 2 ≠ -κ := by
  constructor
  · intro sidon t ht
    obtain ⟨y, hy, fy, fty⟩ := commonZero f (f.comp (LinearMap.mulLeft F t)) dim
    change f (t * y) = 0 at fty
    let a : M × M := (t * y, y)
    let b : M × M := (-(t * y), y)
    let V := f.ker.prod f.ker
    have ha : a ∈ V := Submodule.mem_prod.mpr ⟨fty, fy⟩
    have hb : b ∈ V := Submodule.mem_prod.mpr ⟨f.ker.neg_mem fty, fy⟩
    obtain ⟨hs, hq, h₁, h₂⟩ := signCollision κ t y ht hy
    exact (sidon 0 (a + b) a b V.zero_mem (V.add_mem ha hb) ha hb hs hq).elim h₁ h₂
  · intro ns u v x y _ _ _ _
    exact quadraticGraphSidon κ ns two u v x y

end Hyperplane
end TraceCompletion.CoordinateWidth
