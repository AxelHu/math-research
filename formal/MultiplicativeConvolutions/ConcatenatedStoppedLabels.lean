import MultiplicativeConvolutions.DependentStoppedCalendarLaw

/-! The finite alphabet for a longer stopped observation is just the
concatenated shorter prefix and the new finite suffix prefix, with no
additional label or assumption about equal coordinate lengths. -/
noncomputable section
namespace MultiplicativeConvolutions.ConcatenatedStoppedLabels

open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open scoped Classical

variable {I : Type*} {X : I→Type*}

def splitWord (k l : I→ℕ) : Prefix (fun i=>k i+l i) X→Prefix k X×Prefix l X :=
  fun w=>(fun p=>w ⟨p.1,⟨p.2.val,p.2.isLt.trans_le (Nat.le_add_right _ _)⟩⟩,
    fun p=>w ⟨p.1,⟨k p.1+p.2.val,Nat.add_lt_add_left p.2.isLt _⟩⟩)

theorem splitWord_injective (k l : I→ℕ) : Function.Injective (splitWord (X:=X) k l) := by
  intro a b h
  funext p
  rcases p with ⟨i,⟨j,hj⟩⟩
  change j<k i+l i at hj
  by_cases hk : j<k i
  · exact congrFun (congrArg Prod.fst h) ⟨i,⟨j,hk⟩⟩
  · have hj' : j-k i<l i := by omega
    have he := congrFun (congrArg Prod.snd h) ⟨i,⟨j-k i,hj'⟩⟩
    change a ⟨i,⟨k i+(j-k i),_⟩⟩=b ⟨i,⟨k i+(j-k i),_⟩⟩ at he
    have hw : (⟨i,⟨k i+(j-k i),Nat.add_lt_add_left hj' _⟩⟩ : Σ i,Fin (k i+l i)) =
        ⟨i,⟨j,hj⟩⟩ := by
      have hEq : (⟨k i+(j-k i),Nat.add_lt_add_left hj' _⟩ : Fin (k i+l i))=⟨j,hj⟩ :=
        Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk))
      rw [hEq]
    rwa [hw] at he

theorem pre_splitWord (k l : I→ℕ) (x : Flat X) :
    splitWord k l (pre (fun i=>k i+l i) x)=(pre k x,pre l (rest k x)) := rfl

end MultiplicativeConvolutions.ConcatenatedStoppedLabels
