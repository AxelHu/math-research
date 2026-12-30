module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Three supports suffice, including two copies at arbitrary intersecting chords. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

abbrev Plane := ℝ × ℝ

variable {W I : Type*}


/-- Copied coordinates, one set of locations per symbol. -/
def hull (pos : I → Set Plane) (live : W → I → Prop) (w : W) : Set Plane :=
  convexHull ℝ {x | ∃ i, live w i ∧ x ∈ pos i}

/-- The finite family need not be indexed by all words. -/
theorem helly_triples {F : W → Set Plane} (s : Finset W)
    (hc : ∀ i ∈ s, Convex ℝ (F i))
    (ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∃ x, x ∈ F i ∧ x ∈ F j ∧ x ∈ F k) :
    ∃ x, ∀ i ∈ s, x ∈ F i := by
  classical
  suffices (⋂ i ∈ s, F i).Nonempty by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,mem_iInter₂.mp hx⟩
  apply Convex.helly_theorem' hc
  intro t hs hn
  simp only [Plane, Module.finrank_prod,Module.finrank_self] at hn
  change t.card ≤ 3 at hn
  by_cases h0 : t.card = 0
  · simp [Finset.card_eq_zero.mp h0]
  by_cases h1 : t.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    have ha := hs (Finset.mem_singleton_self a)
    obtain ⟨x,hx,_⟩ := ht a ha a ha a ha
    exact ⟨x,by simpa using hx⟩
  by_cases h2 : t.card = 2
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h2
    have ha : a ∈ s := hs (by simp)
    have hb : b ∈ s := hs (by simp)
    obtain ⟨x,hx,hy,_⟩ := ht a ha b hb a ha
    exact ⟨x,by simp [hx,hy]⟩
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp (show t.card = 3 by omega)
  obtain ⟨x,hx,hy,hz⟩ := ht a (hs (by simp)) b (hs (by simp)) c (hs (by simp))
  exact ⟨x,by simp [hx,hy,hz]⟩

variable {pos : I → Set Plane} {live : W → I → Prop}

theorem copy_subset {i : I} {w : W} (hi : live w i) :
    convexHull ℝ (pos i) ⊆ hull pos live w :=
  convexHull_mono (fun _ hx => ⟨i,hi,hx⟩)

theorem crossing_center (s : Finset W)
    (hp : ∀ u ∈ s, ∀ v ∈ s, ∃ i, live u i ∧ live v i)
    (meet : ∀ i j, ∃ x, x ∈ convexHull ℝ (pos i) ∧ x ∈ convexHull ℝ (pos j)) :
    ∃ x, ∀ w ∈ s, x ∈ hull pos live w := by
  apply helly_triples s (fun _ _ => convex_convexHull _ _)
  intro u hu v hv w hw
  obtain ⟨i,hi,hj⟩ := hp u hu v hv
  obtain ⟨j,hk,_⟩ := hp w hw w hw
  obtain ⟨x,hx,hy⟩ := meet i j
  exact ⟨x,copy_subset hi hx,copy_subset hj hx,copy_subset hk hy⟩

theorem unrestricted_center (s : Finset W)
    (hp : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, ∃ i, live u i ∧ live v i ∧ live w i)
    (hne : ∀ i, (pos i).Nonempty) :
    ∃ x, ∀ w ∈ s, x ∈ hull pos live w := by
  apply helly_triples s (fun _ _ => convex_convexHull _ _)
  intro u hu v hv w hw
  obtain ⟨i,hi,hj,hk⟩ := hp u hu v hv w hw
  obtain ⟨x,hx⟩ := hne i
  have hm := subset_convexHull ℝ (pos i) hx
  exact ⟨x,copy_subset hi hm,copy_subset hj hm,copy_subset hk hm⟩

end Reading
end PhasePrices
