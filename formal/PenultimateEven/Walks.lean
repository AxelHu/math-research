import PenultimateEven.Labels

/-! Vanishing of one bracket order on closed walks suffices.
Only swaps moving a marked line out of the center and their inverses
are needed. Each component admits a potential separately. -/

open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven.CenterOrders

variable {ι : Type*} [DecidableEq ι]

inductive Walk (g : Graph ι) (u v : ι) : Label ι → Label ι → ℤ → Prop
  | nil (x) : Walk g u v x x 0
  | step {i j k : ι} {σ : Label ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : marked u v j k σ) : Walk g u v σ (swapCenter i σ) (weight g i j k)
  | reverse {x y w} (p : Walk g u v x y w) : Walk g u v y x (-w)
  | join {x y z w t} (p : Walk g u v x y w) (q : Walk g u v y z t) :
      Walk g u v x z (w + t)

def WalkInput (g : Graph ι) : Prop :=
  ∃ u v : ι, u ≠ v ∧ ∀ σ w, Walk g u v σ σ w → w = 0

theorem potential {g : Graph ι} (H : WalkInput g) : BracketInput g := by
  obtain ⟨u,v,huv,zero⟩ := H
  let R : Setoid (Label ι) :=
    { r := fun x y => ∃ w, Walk g u v x y w
      iseqv := by
        constructor
        · exact fun x => ⟨0,Walk.nil x⟩
        · rintro x y ⟨w,p⟩
          exact ⟨-w,p.reverse⟩
        · rintro x y z ⟨w,p⟩ ⟨t,q⟩
          exact ⟨w+t,p.join q⟩ }
  let root (x : Label ι) := (Quotient.mk R x).out
  have reaches (x) : ∃ w, Walk g u v (root x) x w :=
    Quotient.exact (Quotient.out_eq (Quotient.mk R x))
  choose ord paths using reaches
  refine ⟨u,v,huv,ord,?_⟩
  intro i j k hij hik hjk σ h
  have p := Walk.step (g := g) hij hik hjk h
  have same : Quotient.mk R σ = Quotient.mk R (swapCenter i σ) :=
    Quotient.sound ⟨_,p⟩
  have eq : root (swapCenter i σ) = root σ :=
    congrArg Quotient.out same.symm
  have back := (paths (swapCenter i σ)).reverse
  rw [eq] at back
  have closed := zero _ _ (((paths σ).join p).join back)
  omega

variable [Fintype ι]

theorem support {a : ι → ℕ} {P : Graph ι → Prop} {t h : ℕ}
    (R : Rules (2*h+4) a P) (T : Total a P (totalValue (Fintype.card ι) t))
    (he : Fintype.card ι = t+h+4) (ht : 2 ≤ t)
    (orders : (∀ i, a i = 0) → ∀ H : Finset ι, H.card = h → ∀ g, P g →
      (∀ i ∈ H, ∀ j, j ≠ i → j ∈ g i) → ∀ c, Universal (induced H g) c →
        WalkInput (induced {c} (induced H g))) :
    ∃ g i, P g ∧ a i = 0 ∧ (univ.erase i \ g i).card = t+1 := by
  apply block_size R T he ht
  intro zero H hh g hg frozen c hc
  exact from_swaps (potential (orders zero H hh g hg frozen c hc))

end PenultimateEven.CenterOrders
