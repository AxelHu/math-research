import PenultimateEven.SingleLine
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option

/-!
A bridge from the center-swap orders in Section 4 to the
hypothesis of the single-line theorem. Position none denotes the center.
The potential records the order for three fixed actual lines none, u, v.
-/

open Finset LineArrangementCutoff PlaneDiagonals PenultimateEven

namespace PenultimateEven.CenterOrders

variable {ι : Type*} [DecidableEq ι]

abbrev Label (ι : Type*) := Equiv.Perm (Option ι)

def swapCenter (i : ι) (σ : Label ι) : Label ι :=
  (Equiv.swap none (some i)).trans σ

def marked (u v j k : ι) (σ : Label ι) : Prop :=
  ({σ none, σ (some j), σ (some k)} : Finset (Option ι)) = {none, some u, some v}

abbrev Fiber (u v j k : ι) := {σ : Label ι // marked u v j k σ}

variable {u v i j k : ι} {σ : Label ι}

theorem occupied (huv : u ≠ v) (hjk : j ≠ k) : Nonempty (Fiber u v j k) := by
  let α := Equiv.swap (some j) (some u)
  let β := Equiv.swap (α (some k)) (some v)
  have a0 : α none = none := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have aj : α (some j) = some u := Equiv.swap_apply_left _ _
  have b0 : β none = none := by
    apply Equiv.swap_apply_of_ne_of_ne _ (by simp)
    rw [← a0]
    exact α.injective.ne (by simp)
  have bj : β (some u) = some u := by
    apply Equiv.swap_apply_of_ne_of_ne _ (by simpa using huv)
    rw [← aj]
    exact α.injective.ne (by simpa using hjk)
  have bk : β (α (some k)) = some v := Equiv.swap_apply_left _ _
  exact ⟨α.trans β, by simp only [marked,Equiv.trans_apply,a0,aj,b0,bj,bk]⟩

theorem cancel (i : ι) (σ : Label ι) : swapCenter i (swapCenter i σ) = σ := by
  ext x
  simp [swapCenter]

theorem twice (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : marked u v j k σ) : marked u v i k (swapCenter j (swapCenter i σ)) := by
  have fixed {p q : ι} (hne : p ≠ q) :
      Equiv.swap none (some p) (some q) = some q :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne.symm)
  unfold marked at h ⊢
  rw [← h]
  simp only [swapCenter,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    fixed hij,fixed hij.symm,fixed hik,fixed hjk]
  exact Finset.insert_comm _ _ _

def transport (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fiber u v j k ≃ Fiber u v i k where
  toFun x := ⟨_,twice hij hik hjk x.property⟩
  invFun x := ⟨_,twice hij.symm hjk hik x.property⟩
  left_inv x := Subtype.ext (by change swapCenter i (swapCenter j
    (swapCenter j (swapCenter i x.val))) = x.val; rw [cancel,cancel])
  right_inv x := Subtype.ext (by change swapCenter j (swapCenter i
    (swapCenter i (swapCenter j x.val))) = x.val; rw [cancel,cancel])

def BracketInput (g : Graph ι) : Prop :=
  ∃ u v : ι, u ≠ v ∧ ∃ ord : Label ι → ℤ,
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ σ, marked u v j k σ →
      ord (swapCenter i σ) = ord σ + weight g i j k

variable [Fintype ι]

theorem from_swaps {g : Graph ι} (B : BracketInput g) : ∃ c, OrderEquation g c := by
  classical
  obtain ⟨u,v,huv,ord,step⟩ := B
  let F := Fiber u v
  letI : ∀ j k, Fintype (F j k) := fun j k => by
    unfold F Fiber
    infer_instance
  let w : ∀ j k, F j k → ℤ := fun _ _ x => ord x.val
  have nonempty : ∀ j k, j ≠ k → Nonempty (F j k) := fun _ _ h => occupied huv h
  refine ⟨_,sum_orders F w nonempty ?_⟩
  intro i j k hij hik hjk
  refine ⟨transport hij hik hjk, ?_⟩
  intro x
  change ord x.val + weight g i j k =
    ord (swapCenter j (swapCenter i x.val)) + weight g j i k
  rw [← step i j k hij hik hjk x.val x.property,
    ← step j i k hij.symm hjk hik _ (twice hij hik hjk x.property),cancel]

end PenultimateEven.CenterOrders
