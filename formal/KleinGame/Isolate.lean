import KleinGame.Tensor

/-!
# Consequences of the signed row equations for any local rank
-/

noncomputable section
namespace KleinGame.Lower

variable {X : Q → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (A : (i : Q) → Q → Mat (X i)) (ψ : Labels X → ℂ)

/-- The eight winning equations, allowing different site dimensions. -/
def Wins : Prop :=
  ∀ x : Row, (joint fun i => A i (ask x i)).mulVec ψ = target x • ψ

def actions (w : List Row) : Tuple X :=
  fun i => read (A i) (w.map (fun x => ask x i))

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem read_all (h : Wins A ψ) (w : List Row) :
    (joint (actions A w)).mulVec ψ = sign (oddBit w) • ψ := by
  induction w with
  | nil =>
    have he : actions A [] = fun _ => 1 := rfl
    rw [he, joint_one, Matrix.one_mulVec]
    simp [sign, oddBit]
  | cons x w ih =>
    have he : actions A (x :: w) = fun i => A i (ask x i) * actions A w i := rfl
    rw [he, joint_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      h x, smul_smul]
    have hs : sign (oddBit w) * target x = sign (oddBit (x::w)) := by
      by_cases e : x = (true,0) <;> cases ho : oddBit w <;> simp [target, oddBit, sign, e, ho]
    rw [hs]

end KleinGame.Lower
