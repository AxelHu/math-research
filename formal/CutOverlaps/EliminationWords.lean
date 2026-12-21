import CutOverlaps.EliminationLayer

/-! Every word graph and every equal-length difference
has at most exponential algebraic complexity. Only the
single-letter equations are given. -/

noncomputable section
open MvPolynomial Set MobiusOverlaps.Cuts
namespace CutOverlaps.Elimination
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J U : Set ℂ} {m : ℕ}

def Letters (g : A → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ i, ∃ d : ℕ, Graph d (g i) U

theorem Letters.uniform [Finite A] (h : Letters g U) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, Graph m (g i) U := by
  choose d eq using h
  obtain ⟨k,upper⟩ := (Set.finite_range d).bddAbove
  exact ⟨k+1,Nat.succ_pos _,fun i => (eq i).more
    ((upper (Set.mem_range_self i)).trans (Nat.le_succ _))⟩

theorem identity (U : Set ℂ) : Graph 1 id U := by
  let p : Poly := X 0-X 1
  have bound (i) : degreeOf i p ≤ max (degreeOf i (X 0 : Poly)) (degreeOf i (X 1 : Poly)) :=
    degreeOf_sub_le i _ _
  refine ⟨p,?_,inside.mpr ?_,fun x _ => by simp [p]⟩
  · intro zero
    have eq := congrArg (eval ![0,1,0]) zero
    simp [p] at eq
  exact ⟨(bound 0).trans (by simp [degreeOf_X]),(bound 1).trans (by simp [degreeOf_X]),
    (bound 2).trans (by simp [degreeOf_X])⟩

theorem word (r : RegularSystem g I J)
    (op : IsOpen U) (inside : I ⊆ U) (sub : U ⊆ J)
    (pos : 0 < m) (letters : ∀ i, Graph m (g i) U) (n : ℕ) (u : Path A) :
    Graph ((8*m)^n) (composeMaps g n u) U := by
  induction n with
  | zero =>
    rw [pow_zero,composeMaps]
    exact identity _
  | succ n ih =>
    rw [pow_succ',composeMaps]
    exact ih.compose (letters (u n)) (by positivity) pos op
      (fun _ hz => (r.word_diff _ _ (sub hz)).continuousAt.continuousWithinAt)
      ((r.continuous _).mono sub) (fun _ hz => inside (r.forward _ (sub hz)))
      ((r.injective _).mono sub)

theorem Letters.differences [Finite A] (h : Letters g U) (r : RegularSystem g I J)
    (op : IsOpen U) (inside : I ⊆ U) (sub : U ⊆ J) : Barrier.Differences g U := by
  obtain ⟨m,pos,letters⟩ := h.uniform
  refine ⟨16*(8*m)^2,fun n hn u v => ?_⟩
  have eq := word r op inside sub pos letters n
  have cont (w : Path A) : ContinuousOn (composeMaps g n w) U :=
    fun _ hz => (r.word_diff _ _ (sub hz)).continuousAt.continuousWithinAt
  apply ((eq u).difference (eq v) (by positivity) (by positivity) op (cont u) (cont v)).equation
  calc
    _ = 16*((8*m)^2)^n := by rw [←pow_mul,Nat.mul_comm 2 n,pow_mul]; ring
    _ ≤ 16^n*((8*m)^2)^n := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) hn)
    _ = (16*(8*m)^2)^n := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

end CutOverlaps.Elimination
