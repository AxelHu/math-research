module
public import CommutingLifts.ModularDefectBijection

/-!
# The precise reversed descent statistic on actual standard tableaux
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


open Polynomial

variable (T : SYT lam n)

/-- One-based label k is a descent when k+1 lies strictly lower. -/
def descent (k : ℕ) : Prop :=
  ∃ i j : Fin n, i.val+1 = k ∧ j.val = k ∧ row T i < row T j

/-- The zero-based vertex j uses the one-based label n-j. -/
def statistic (d : ℕ → ℕ) :=
  ∑ j : Fin n, if descent T (n-j.val) then d j.val else 0

theorem reverse_descent (x y : Fin n) (h : x.val+1 = y.val) :
    descent T (n-y.val) ↔ reading T y < reading T x := by
  simp only [reading,reverse_at]
  have hx := Fin.val_rev x
  have hy := Fin.val_rev y
  constructor
  · rintro ⟨i,j,hi,hj,e⟩
    have ei : i = y.rev := by omega
    have ej : j = x.rev := by omega
    rwa [ei,ej] at e
  exact fun he => ⟨y.rev,x.rev,by omega,by omega,he⟩

variable (d : ℕ → ℕ)

theorem adjacent_score (y : Fin n) :
    (∑ x : Fin n, if x < y ∧ reading T y < reading T x then
      ModularDefect.Board.consecutive n d x y else 0) =
    if descent T (n-y.val) then d y.val else 0 := by
  by_cases h : y.val = 0
  · have hn : ¬descent T (n-y.val) := by
      rintro ⟨i,j,_,hj,_⟩
      omega
    rw [ite_eq_right hn]
    exact sum_eq_zero fun x _ => ite_eq_right (by omega)
  let x : Fin n := ⟨y.val-1,by omega⟩
  have he : x.val+1 = y.val := by simp only [x];omega
  have hxy : x < y := by omega
  rw [sum_eq_single_of_mem x (mem_univ _),reverse_descent T x y he]
  · simp [ModularDefect.Board.consecutive,hxy,he]
  intro i _ hi
  have : i.val+1 ≠ y.val := by omega
  simp [ModularDefect.Board.consecutive,this]

theorem as_inversions :
    (ModularDefect.Board.consecutive n d).inversions (reading T) = statistic T d := by
  rw [ModularDefect.Board.inversions,Fintype.sum_prod_type,sum_comm,statistic]
  exact sum_congr rfl fun i _ => adjacent_score T d i

theorem marking_path (w : Fin n → Fin m) :
    marking (fun e : Fin n × Fin n => (X : ℤ[X])^d e.2.val) w =
    X^(ModularDefect.Board.consecutive n d).inversions w := by
  rw [marking,ModularDefect.Board.inversions, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro e _
  unfold chosen ModularDefect.Board.consecutive
  split_ifs <;> first | rfl | omega

theorem as_collect {V : Type*} [LinearOrder V] [Fintype V] (W : ModularDefect.Board V) :
    (W.words : (V → Fin m) → ℤ[X]) = collect (fun w => (X : ℤ[X])^W.inversions w) := by
  funext u
  unfold ModularDefect.Board.words collect weights ModularDefect.Board.deg
  exact sum_congr (univ_eq _ _) fun _ _ => rfl

theorem word_formula (ha : Antitone lam) :
    (ModularDefect.Board.consecutive n d).schur lam =
      ∑ T : SYT lam n, (X : ℤ[X])^statistic T d := by
  have h := descent_formula (n := n) (fun e => (X : ℤ[X])^d e.2.val) ha
  rw [coefficient,funext (marking_path (m := m) (n := n) d)] at h
  simp_rw [as_inversions] at h
  rw [ModularDefect.Board.schur,as_collect]
  exact h

end Tableau

end ModularDefect

end
end CommutingLifts
