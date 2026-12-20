import SharpChain.Unrestricted
import Mathlib.Order.Antichain

/-! The stronger condition on the width of the whole lattice, including
all points outside the weighted support. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

variable {α : Type} [PartialOrder α] {N : ℕ}

/-- The standard finite-width condition, valid also for infinite orders. -/
def AmbientWidth (α : Type) [PartialOrder α] (N : ℕ) : Prop :=
  ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ N

def ChainLabels (α : Type) [PartialOrder α] (N : ℕ) : Prop :=
  ∃ f : α → ℕ, (∀ x, f x < N) ∧ ∀ x y, f x = f y → x ≤ y ∨ y ≤ x

theorem ChainLabels.width (h : ChainLabels α N) : AmbientWidth α N := by
  intro A hA
  obtain ⟨f,hf,hc⟩ := h
  have hi : Set.InjOn f (A : Set α) := fun x hx y hy he =>
    (hc x y he).elim (hA.eq hx hy) (hA.eq' hx hy)
  have hs : A.image f ⊆ Finset.range N := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hf x)
  have hn := Finset.card_le_card hs
  rwa [Finset.card_image_iff.mpr hi,Finset.card_range] at hn

theorem AmbientWidth.positive (h : AmbientWidth α N) {r : α → ℕ}
    (hr : StrictMono r) (S : Finset α) (w : α → ℝ) (j : ℕ) :
    (positiveLevel S r w j).card ≤ N := by
  apply h
  intro x hx y hy hne hxy
  have h1 := (mem_level.mp (Finset.mem_filter.mp hx).1).2
  have h2 := (mem_level.mp (Finset.mem_filter.mp hy).1).2
  exact (hr (lt_of_le_of_ne hxy hne)).ne (h1.trans h2.symm)

namespace Incidence

variable {X Y : Type} {R : X → Y → Prop}

def code (f : X → ℕ) (g : Y → ℕ) : Incidence R → ℕ
  | base => 0
  | pt x => f x
  | ln y => g y
  | apex => 0

theorem chain_labels (hN : 0 < N) (f : X → ℕ) (g : Y → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf' : ∀ x, f x < N) (hg' : ∀ y, g y < N)
    (h : ∀ x y, f x = g y → R x y) : ChainLabels (Incidence R) N := by
  refine ⟨code f g, ?_, ?_⟩
  · rintro (_|x|y|_)
    · exact hN
    · exact hf' x
    · exact hg' y
    exact hN
  intro a b he
  change below a b ∨ below b a
  cases a <;> cases b <;> simp only [below,code,or_true,false_or,or_false] at he ⊢
  all_goals first | trivial | exact Or.inl (hf he) | exact Or.inl (hg he) |
    exact h _ _ he | exact h _ _ he.symm

end Incidence

theorem plane_labels (hN : 21 ≤ N) :
    ChainLabels (Incidence Plane.incidence) N := by
  refine Incidence.chain_labels (by omega) ZMod.val ZMod.val
    (ZMod.val_injective 21) (ZMod.val_injective 21)
    (fun x => (ZMod.val_lt x).trans_le hN) (fun y => (ZMod.val_lt y).trans_le hN) ?_
  intro x y he
  have h := ZMod.val_injective 21 he
  simp [Plane.incidence,h,Plane.differences]

theorem singleton_labels (W : ℕ → ℕ) (hN : 0 < N) :
    ChainLabels (Witness.singleton W).carrier N := by
  refine ⟨fun _ => 0,fun _ => hN,fun x y _ => Or.inl ?_⟩
  exact (Subsingleton.elim (α := Unit) x y).le

theorem antichain_labels (W : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hw : m ≤ W 1) (hN : m ≤ N) : ChainLabels (Witness.antichain W m hm hw).carrier N := by
  let R := fun (_ : Fin m) (_ : Empty) => False
  change ChainLabels (Incidence R) N
  exact Incidence.chain_labels (hm.trans_le hN) Fin.val (fun _ => 0)
    Fin.val_injective (fun x => nomatch x) (fun x => x.isLt.trans_le hN)
    (fun y => nomatch y) (fun _ y => nomatch y)

end SharpChain.Profile
