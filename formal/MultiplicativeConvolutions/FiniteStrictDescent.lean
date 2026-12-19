import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! Exact one-unit entropy drops have finite length. This applies before any
choice of coordinates on the successive image spaces. -/
namespace MultiplicativeConvolutions.FiniteStrictDescent

variable {X Z : Type*} (E : X→Z→X) (valid : Z→Prop) (D : X→ℝ)

def strict (x : X) : Prop := ∀ z,valid z→D x-1<D (E x z)

inductive Chain : ℕ→X→X→Prop where
  | nil (x : X) : Chain 0 x x
  | cons {n : ℕ} {x y : X} {z : Z} : valid z→D (E x z)=D x-1→
      Chain n (E x z) y→Chain (n+1) x y

theorem chain_rate {n : ℕ} {x y : X} (h : Chain E valid D n x y) : D y+(n:ℝ)=D x := by
  induction h with
  | nil x => simp
  | cons _ hd _ ih => push_cast;linarith

theorem descent (hD : ∀ x,0≤D x) (hLoss : ∀ x z,valid z→D x-1≤D (E x z)) (x : X) :
    ∃ l : ℕ,∃ y : X, Chain E valid D l x y ∧ strict E valid D y ∧ (l:ℝ)≤D x ∧ D y+(l:ℝ)=D x := by
  have aux (N : ℕ) : ∀ a : X,D a<(N:ℝ)→∃ l : ℕ,∃ y : X,Chain E valid D l a y ∧ strict E valid D y := by
    induction N with
    | zero => intro a ha;exfalso;simpa using (not_lt_of_ge (hD a) (by simpa using ha))
    | succ N ih =>
      intro a ha
      by_cases hs : strict E valid D a
      · exact ⟨0,a,.nil a,hs⟩
      · unfold strict at hs
        push Not at hs
        obtain ⟨z,hz,he⟩ := hs
        have hh : D (E a z)=D a-1 := le_antisymm he (hLoss a z hz)
        obtain ⟨l,y,hY,hS⟩ := ih (E a z) (by rw [Nat.cast_succ] at ha; linarith only [ha,hh])
        exact ⟨l+1,y,.cons hz hh hY,hS⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (D x)
  obtain ⟨l,y,hY,hS⟩ := aux N x hN
  have h := chain_rate E valid D hY
  exact ⟨l,y,hY,hS,by linarith only [h,hD y],h⟩

end MultiplicativeConvolutions.FiniteStrictDescent
