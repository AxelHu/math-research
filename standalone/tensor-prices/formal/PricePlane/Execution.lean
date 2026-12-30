module

public import PricePlane.Bills

/-!
# Lifting a table certificate to an array-valued split tree

Gross prices carry all EPR credits during descent. Each branch has
its own auxiliary array and precisely that array is the input of its
subtree. Recombination loses one addition charge and removes the local
EPR credit. The terminal stage can choose a different packet at each
corner, since it computes a bound on one placement at a time.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

universe u

variable {I : Type*} [DecidableEq I]

structure Packet (G : Geometry I) (n : ℕ) {A : Type u} (X : G.Signal n A)
    (i : I) (k : ℕ) : Prop where
  valid : k+2 ≤ G.d i ^ n
  norm : ∀ a x, ∑ s, ∑ t, ‖G.tag n i k X (a,s,t) x‖ ^ 2 = ‖X a x‖ ^ 2
  identity : G.part n i k false X + G.part n i k true X = G.tag n i k X

inductive Interpolate (G : Geometry I) (n : ℕ) (t : I → ℝ) (lam merge : ℝ)
    {A : Type u} (X : G.Signal n A) : Table I → List I → ℝ → Prop
  | done (T : Table I) : Interpolate G n t lam merge X T [] (T (fun _ => false))
  | step {T T' : Table I} {l : List I} {i : I} {z : ℝ}
      (k : Corner I → ℕ) (packets : ∀ x, Packet G n X i (k x))
      (prices : ∀ x, G.blendBill (n := n) lam merge t i (k x) T x ≤ T' x)
      (subtree : Interpolate G n t lam merge X T' l z) :
      Interpolate G n t lam merge X T (i :: l) z

variable {G : Geometry I} {n : ℕ} {t : I → ℝ} {lam merge : ℝ}
    {T : Table I} {l : List I} {z : ℝ}

theorem packet (G : Geometry I) (n : ℕ) {A : Type u} (X : G.Signal n A)
    {i : I} {k : ℕ} (hk : k+2 ≤ G.d i ^ n) : Packet G n X i k :=
  ⟨hk,G.tag_energy n hk X,G.reassemble n i k X⟩

theorem Terminal.expand (hn : 0 < n)
    (h : Terminal G n t (fun i => G.fee lam i + merge/n) T l z)
    {A : Type u} (X : G.Signal n A) (a : ℝ) :
    Interpolate G n t lam merge X (gross n T a) l (n*z+a) := by
  induction h generalizing a with
  | done T => exact Interpolate.done _
  | @step T i l u k valid bound _ ih =>
    have hp : (n : ℝ) ≠ 0 := by positivity
    rw [show n*(u+(G.fee lam i + merge/n))+a =
      n*u+(a+G.normalize n lam i+merge) by
        rw [G.normalize_eq,mul_add,mul_add,mul_div_cancel₀ _ hp]; ring]
    refine Interpolate.step k (fun x => packet G n X (valid x)) ?_
      (ih (a+G.normalize n lam i+merge))
    intro x
    rw [G.blend_eq hn]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound x) (Nat.cast_nonneg _)) le_rfl

variable [Fintype I]

inductive Execution (G : Geometry I) (n : ℕ) (t : I → ℝ) (lam merge : ℝ) :
    {A : Type u} → G.Signal n A → Table I → List I → ℝ → Prop
  | finish {A : Type u} {X : G.Signal n A} {T : Table I} {z : ℝ}
      (terminal : Interpolate G n t lam merge X T Finset.univ.toList z) :
      Execution G n t lam merge X T [] z
  | fork {A : Type u} {X : G.Signal n A} {T L R : Table I} {i : I} {l : List I}
      {u v : ℝ} {k : ℕ} (proof : Packet G n X i k)
      (first : G.forkBill (n := n) lam i k false T ≤ L)
      (second : G.forkBill (n := n) lam i k true T ≤ R)
      (left : Execution G n t lam merge (G.part n i k false X) L l u)
      (right : Execution G n t lam merge (G.part n i k true X) R l v) :
      Execution G n t lam merge X T (i :: l) (max u v + merge - G.credit n i k)

theorem Runs.expand (hn : 0 < n)
    (h : Runs G n t (fun i => G.fee lam i + merge/n) T l z)
    {A : Type u} (X : G.Signal n A) (a : ℝ) :
    Execution G n t lam merge X (gross n T a) l (n*z+a) := by
  induction h generalizing A a with
  | finish h => exact Execution.finish (h.expand hn X a)
  | @fork T L R i l u v k valid first second _ _ left right =>
    let b := a + G.normalize n lam i + G.credit n i k
    have hp : (n : ℝ) ≠ 0 := by positivity
    rw [show n*(max u v+(G.fee lam i + merge/n))+a =
        max (n*u+b) (n*v+b) + merge - G.credit n i k by
      rw [mul_add,mul_add,mul_div_cancel₀ _ hp,max_add_add_right,
        mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
      unfold b
      rw [G.normalize_eq]
      ring]
    refine Execution.fork (packet G n X valid) ?_ ?_
      (left (G.part n i k false X) b) (right (G.part n i k true X) b)
    · rw [G.fork_eq hn]
      intro x
      exact add_le_add (mul_le_mul_of_nonneg_left (first x) (Nat.cast_nonneg _)) le_rfl
    · rw [G.fork_eq hn]
      intro x
      exact add_le_add (mul_le_mul_of_nonneg_left (second x) (Nat.cast_nonneg _)) le_rfl

end PhasePrices.Plane
