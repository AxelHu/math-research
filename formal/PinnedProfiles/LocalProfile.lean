import PinnedProfiles.Aggregate
import PinnedProfiles.Profile

/-! Lift local microcovers to the root-dependent profiles used by the finite probability proof. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I : Type*} [Fintype Ω] [Fintype I] {n D₀ c m J : ℕ}

def labels (f : ℕ → Ω → I) (A : Ω → Prop) (ok : ℕ → Ω → Prop)
    (t : I) (j : ℕ) (i : I) :=
  reached (f (j+1)) (fun x => (f 0 x = t ∧ A x) ∧ f j x = i ∧ ok j x)

/-- The actual representatives of an eligible child need not themselves
witness eligibility. They need only furnish the local covers. -/
def RootCovers (f : ℕ → Ω → I) (A : Ω → Prop) (ok : ℕ → Ω → Prop)
    (n D₀ c m J : ℕ) (d κ v e : ℝ) : Prop :=
  ∀ t, (∃ x, f 0 x = t ∧ A x) →
    ∃ (p : ℕ → ℝ) (bad : ℕ → Prop), (∀ i < n, 1+p i ≤ d) ∧
      v*n ≤ ∑ i ∈ range n, p i ∧ count (range n) bad ≤ e ∧
      ∀ j < J, ∀ i, Micro (labels f A ok t j i) c m d κ (savings n D₀ c m p bad j)

omit [Fintype I] in
theorem empty_micro (c m : ℕ) (d κ : ℝ) (w : ℕ → ℕ → ℝ) :
    Micro (∅ : Finset I) c m d κ w := by
  intro h _
  refine ⟨fun _ _ => ∅,⟨∅,empty_subset _,?_,empty_subset _⟩,?_,?_⟩
  · simpa using (two_pos (κ+d*m)).le
  · exact fun _ _ _ hi => absurd hi (notMem_empty _)
  · exact fun _ hi => absurd hi (notMem_empty _)

omit [Fintype Ω] in
theorem root_profile {f : ℕ → Ω → I} {A : Ω → Prop} {ok : ℕ → Ω → Prop}
    {d κ v e : ℝ} (W : Window n D₀ c m J) (hd : 0 ≤ d) (hk : 0 ≤ κ) (he : 0 ≤ e)
    (hr : v ≤ d-1) (hc : RootCovers f A ok n D₀ c m J d κ v e) (t : I) :
    ∃ P : ℕ → ℝ, (∀ j < J, 1 ≤ P j) ∧
      (∀ j < J, ∀ i, ((labels f A ok t j i).card : ℝ) ≤ P j) ∧
      (∏ j ∈ range J, P j) ≤ two (logProduct n c m J d κ v e) := by
  by_cases ht : ∃ x, f 0 x = t ∧ A x
  · obtain ⟨p,bad,hp,hv,hbad,hcov⟩ := hc t ht
    refine ⟨fun j => two (logCap c m d κ (savings n D₀ c m p bad j)),?_,?_,
      W.macro_product κ hd hp hv hbad⟩
    · exact fun j hj => two_one (logCap_nonneg hd hk (W.savings_upper hd hp hj))
    · exact fun j hj i => micro_bound W.positive (hcov j hj i)
  · have hp := product_one (n:=n) (J:=J) (c:=c) (m:=m) hd hk he hr
    refine ⟨fun _ => 1,fun _ _ => le_rfl,?_,by simpa using hp⟩
    intro j _ i
    have hs : labels f A ok t j i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨x,hx,_⟩ := mem_reached.mp ha
      exact ht ⟨x,hx.1⟩
    simp [hs]

theorem profiles (μ : Law Ω) {f : ℕ → Ω → I} {A : Ω → Prop} {ok : ℕ → Ω → Prop}
    {d κ v e : ℝ} (W : Window n D₀ c m J) (hd : 0 ≤ d) (hk : 0 ≤ κ) (he : 0 ≤ e)
    (hr : v ≤ d-1) (hc : RootCovers f A ok n D₀ c m J d κ v e) :
    ∃ P, Profile μ f A ok J (two (logProduct n c m J d κ v e)) P := by
  choose P hp hq hs using root_profile W hd hk he hr hc
  exact ⟨P,fun t _ => hp t, fun t _ => hq t, fun t _ => hs t⟩

end PinnedProfiles
