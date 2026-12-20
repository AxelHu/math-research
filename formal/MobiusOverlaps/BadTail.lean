import MobiusOverlaps.Positivity

/-! Prefixes where one prescribed continuation has small
conditional probability. Cross multiplication avoids all
division on exceptional null fibres. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  (p : Process A) {a b : ℕ}

theorem prefix_sum (f : Word A b → Prop) {S : Set (Path A)} (hs : MeasurableSet S) :
    ∑ u ∈ Finset.univ.filter f, p.law.real (cylinder 0 u ∩ S) =
      p.law.real (prefixEvent f ∩ S) := by
  have e : prefixEvent f ∩ S = ⋃ u ∈ Finset.univ.filter f, cylinder 0 u ∩ S := by
    ext x
    simp only [mem_inter_iff,prefixEvent,mem_setOf_eq,mem_iUnion,Finset.mem_filter,
      Finset.mem_univ,true_and,cylinder]
    constructor
    · exact fun ⟨h,hx⟩ => ⟨_,h,rfl,hx⟩
    · rintro ⟨u,hu,e,hx⟩
      exact ⟨e.symm ▸ hu,hx⟩
  rw [e]
  symm
  refine measureReal_biUnion_finset ?_ (fun i _ => (cylinder_measurable _ i).inter hs)
  intro u _ v _ huv
  exact disjoint_left.mpr fun _ hu hv => huv ((Eq.symm hu.1).trans hv.1)

def rare (κ : ℝ) (v : Word A a) (u : Word A b) :=
  p.law.real (cylinder 0 u ∩ cylinder b v) < κ * p.law.real (cylinder 0 u)

def good (a : ℕ) (κ : ℝ) (u : Word A b) :=
  ∀ v : Word A a, κ * p.law.real (cylinder 0 u) ≤ p.law.real (cylinder 0 u ∩ cylinder b v)

theorem rare_small {κ : ℝ} (hκ : 0 ≤ κ) (v : Word A a) (b : ℕ) :
    p.law.real (prefixEvent (b := b) (p.rare κ v) ∩ cylinder b v) ≤ κ := by
  let f := fun u : Word A b => p.rare κ v u
  have tot := p.prefix_sum f MeasurableSet.univ
  simp only [inter_univ] at tot
  rw [←p.prefix_sum f (cylinder_measurable b v)]
  refine le_trans (b := ∑ u ∈ Finset.univ.filter f, κ * p.law.real (cylinder 0 u)) ?_ ?_
  · exact Finset.sum_le_sum fun _ hu => (Finset.mem_filter.mp hu).2.le
  rw [←Finset.mul_sum,tot]
  have h : p.law.real (prefixEvent f) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact mul_le_of_le_one_right hκ h

end MobiusOverlaps.Cuts.Process
