import ConditionalPowers.RealStopTree
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace ConditionalPowers.RealPathWeights
open RealStopTree
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

def parent (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (j : Live μ W (n+1)) : Live μ W n :=
  ⟨par n j,live_parent μ W hw par hp n j⟩

theorem positive_parent (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (i : Live μ W n) (j : Live μ W (n+1)) :
    prob μ W par n i j≠0 ↔ parent μ W hw par hp n j=i := by
  constructor
  · intro h
    apply Subtype.ext
    by_contra hn
    exact h (if_neg hn)
  · rintro rfl
    exact (if_pos rfl : prob μ W par n (parent μ W hw par hp n j) j=_).trans_ne
      (div_ne_zero j.2.ne' (parent μ W hw par hp n j).2.ne')

theorem mass_recurrence (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (j : Live μ W (n+1)) :
    weight μ W (n+1) j.val=∑ i : Live μ W n,weight μ W n i.val*prob μ W par n i j := by
  let i := parent μ W hw par hp n j
  rw [sum_eq_single i]
  · change _=weight μ W n i.val*(if par n j.val=i.val then _ else _)
    have hi : par n j.val=i.val := rfl
    rw [if_pos hi]
    field_simp [i.2.ne']
  · intro k _ hk
    have hq : prob μ W par n k j=0 := by
      by_contra hn
      exact hk ((positive_parent μ W hw par hp n k j).mp hn).symm
    simp [hq]
  · simp

/-- All cumulative surprises, predictable means and admissible flags can
be read from the current word alone by following its true parent. -/
def total {A : ℕ→Type*} (father : ∀ n,A (n+1)→A n) (inc : ∀ n,A n→A (n+1)→ℝ) :
    ∀ n,A n→ℝ
  | 0,_=>0
  | n+1,j=>total father inc n (father n j)+inc n (father n j) j

theorem increment (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x)
    (inc : ∀ n,Live μ W n→Live μ W (n+1)→ℝ) (n : ℕ) (i : Live μ W n) (j : Live μ W (n+1))
    (h : prob μ W par n i j≠0) :
    let tot := total (parent μ W hw par hp) inc
    tot (n+1) j-tot n i=inc n i j := by
  intro tot
  change total _ _ n (parent μ W hw par hp n j)+inc n (parent μ W hw par hp n j) j-tot n i=_
  rw [(positive_parent μ W hw par hp n i j).mp h]
  exact add_sub_cancel_left _ _
#print axioms mass_recurrence
end ConditionalPowers.RealPathWeights
