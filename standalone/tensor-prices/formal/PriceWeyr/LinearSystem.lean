module

public import PriceWeyr.System

/-!
# The polynomial constraint matrix

Write y as a baseline plus deviations. Its common baseline cancels in
every difference. Each nonbaseline y column has degree at most one,
and all the x columns have degree zero, giving total degree at most
the number of rows minus one.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Matrix Polynomial

variable {H : Type} [DecidableEq H]

/-- Coefficients of x and y for each of the four linear readouts. -/
def cx : Channel → Bit[X]
  | .y => 0
  | _ => 1

def cy : Channel → Bit[X]
  | .x => 0
  | .twist => X
  | _ => 1

def xrow (c : Channel) (i : H) : H ⊕ H → Bit[X] := Pi.single (.inl i) (cx c)

def yrow (b : H) (c : Channel) (i : H) : H ⊕ H → Bit[X] :=
  if i = b then 0 else Pi.single (.inr i) (cy c)

def constraints (b : H) (σ : System H) : Matrix (Reader × H) (H ⊕ H) Bit[X] :=
  Matrix.of fun p =>
    (xrow p.1.1 (σ p.1 p.2) + yrow b p.1.1 (σ p.1 p.2)) -
    (xrow p.1.1 (σ (.x,false) p.2) + yrow b p.1.1 (σ (.y,false) p.2))

def degrees (b : H) : H ⊕ H → ℕ
  | .inl _ => 0
  | .inr i => if i = b then 0 else 1

private theorem degree_x (b : H) (c : Channel) (i : H) (j : H ⊕ H) :
    (xrow c i j).natDegree ≤ degrees b j := by
  rw [xrow, Pi.single_apply]
  split
  · cases c <;> simp [cx]
  · simp

private theorem degree_y (b : H) (c : Channel) (i : H) (j : H ⊕ H) :
    (yrow b c i j).natDegree ≤ degrees b j := by
  unfold yrow
  split
  · simp
  · rename_i hi
    rw [Pi.single_apply]
    split
    · subst j
      cases c <;> simp [cy, degrees, hi]
    · simp

theorem constraint_degree (b : H) (σ : System H) (i : Reader × H) (j : H ⊕ H) :
    ((constraints b σ) i j).natDegree ≤ degrees b j := by
  simp only [constraints, Matrix.of_apply, Pi.sub_apply, Pi.add_apply]
  have hs (c : Channel) (u v : H) :
      (xrow c u j + yrow b c v j).natDegree ≤ degrees b j :=
    (natDegree_add_le _ _).trans (max_le (degree_x _ _ _ _) (degree_y _ _ _ _))
  exact (natDegree_sub_le _ _).trans (max_le (hs _ _ _) (hs _ _ _))

theorem degree_sum [Fintype H] (b : H) : (∑ j, degrees b j) + 1 = Fintype.card H := by
  rw [Fintype.sum_sum_type]
  simp only [degrees, Finset.sum_const_zero, zero_add]
  have hsum : ∑ i : H, ((if i = b then 0 else 1) + (if i = b then 1 else 0) : ℕ) =
      Fintype.card H := by
    have he (i : H) : ((if i = b then 0 else 1) + (if i = b then 1 else 0) : ℕ) = 1 := by
      split <;> decide
    simp [he]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hsum
  exact hsum

/-- Subtract the common y translation, storing it in its original slot. -/
def rowsEquiv (b : H) (V : Type*) [AddCommGroup V] : (H ⊕ H → V) ≃ (H → V × V) where
  toFun v i := (v (.inl i), v (.inr b) + if i = b then 0 else v (.inr i))
  invFun r := Sum.elim (fun i => (r i).1)
    (fun i => if i = b then (r b).2 else (r i).2 - (r b).2)
  left_inv v := by
    funext i
    cases i with
    | inl => rfl
    | inr i => by_cases hi : i = b <;> simp [hi]
  right_inv r := by
    funext i
    by_cases hi : i = b <;> simp [hi]

variable [Fintype H] {P : Bit[X]}

def test (P : Bit[X]) (v : H ⊕ H → AdjoinRoot P) (row : H ⊕ H → Bit[X]) :=
  (fun j => AdjoinRoot.mk P (row j)) ⬝ᵥ v

private theorem test_single (v : H ⊕ H → AdjoinRoot P) (i : H ⊕ H) (a : Bit[X]) :
    test P v (Pi.single i a) = AdjoinRoot.mk P a * v i := by
  have he : (fun j => AdjoinRoot.mk P ((Pi.single i a : H ⊕ H → Bit[X]) j)) =
      Pi.single i (AdjoinRoot.mk P a) := by
    funext j
    by_cases hij : j = i <;> simp [hij]
  rw [test,he,single_dotProduct]

omit [DecidableEq H] in
private theorem test_sub (v : H ⊕ H → AdjoinRoot P) (f g : H ⊕ H → Bit[X]) :
    test P v (f - g) = test P v f - test P v g := by
  unfold test dotProduct
  simp [sub_mul,Finset.sum_sub_distrib]

omit [DecidableEq H] in
private theorem test_add (v : H ⊕ H → AdjoinRoot P) (f g : H ⊕ H → Bit[X]) :
    test P v (f + g) = test P v f + test P v g := by
  unfold test dotProduct
  simp [add_mul,Finset.sum_add_distrib]

private theorem test_y (b : H) (v : H ⊕ H → AdjoinRoot P) (c : Channel) (i : H) :
    test P v (yrow b c i) =
      AdjoinRoot.mk P (cy c) * (if i = b then 0 else v (.inr i)) := by
  unfold yrow
  split
  · simp [test, dotProduct]
  · exact test_single _ _ _

private theorem test_pair (b : H) (v : H ⊕ H → AdjoinRoot P) (c : Channel) (i j : H) :
    test P v (xrow c i + yrow b c j) =
      letter (cyclic P) c (((rowsEquiv b _ v) i).1, ((rowsEquiv b _ v) j).2) -
      AdjoinRoot.mk P (cy c) * v (.inr b) := by
  rw [test_add,xrow,test_single,test_y]
  have hmul (x : AdjoinRoot P) : cyclic P x = AdjoinRoot.root P * x := rfl
  cases c <;> simp [cx,cy,letter,hmul,rowsEquiv,mul_add] <;> abel

theorem constraints_iff (b : H) (σ : System H) (v : H ⊕ H → AdjoinRoot P) :
    (constraints b σ).map (AdjoinRoot.mk P) *ᵥ v = 0 ↔
      Good (cyclic P) σ (rowsEquiv b _ v) := by
  rw [funext_iff]
  unfold Good Matched
  rw [Prod.forall]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro i
  change test P v ((xrow a.1 (σ a i) + yrow b a.1 (σ a i)) -
    (xrow a.1 (σ (.x,false) i) + yrow b a.1 (σ (.y,false) i))) = 0 ↔ _
  rw [test_sub,test_pair,test_pair,sub_eq_zero, sub_left_inj]
  rfl

end PhasePrices.Weyr.Probe
