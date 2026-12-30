module

public import PriceDescent.Split
public import PriceDescent.ColorDifference

/-! The two-color degree range, including joint locality for the full
projective list. The proof includes q = 2 without a separate branch. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open PhasePrices.Witt Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p a n d : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- One representative of every projective row suffices, with redundant
or additional observations allowed. -/
def FullRows (c : J → I → K) : Prop :=
  ∀ v : I → K, ∃ j : J, ∃ z : K, v = z • c j

namespace Full
variable {A : Type*} [AddCommGroup A]

omit [Fintype K] [CharP K p] hp in
theorem collect (c : I → K) (z : K) (x : Fin d → (I → K) × (I → K)) :
    joint (coord K) (z • c) (flatten x) =
      fun t : Bool × Fin d => z *
        (if t.1 then (axes d (twoReadout c) x t.2).2 else (axes d (twoReadout c) x t.2).1) := by
  funext ⟨b,j⟩
  cases b
  · change (∑ i, z * c i * (x j).1 i) = z * ∑ i, c i * (x j).1 i
    simp only [mul_assoc,mul_sum]
  · change (∑ i, z * c i * (x j).2 i) = z * ∑ i, c i * (x j).2 i
    simp only [mul_assoc,mul_sum]

omit hp [CharP K p] in
theorem pullback {c : J → I → K} (hc : FullRows c)
    {f : (Bool × Fin d → I → K) → A} (h : Local (joint (coord K)) f) :
    Local (fun j => axes d (twoReadout (c j))) (fun x => f (flatten x)) := by
  obtain ⟨g,hg⟩ := h
  let L := fun j => axes d (twoReadout (c j))
  let term := fun v (x : Fin d → (I → K) × (I → K)) => g v (joint (coord K) v (flatten x))
  have ht (v : I → K) : Local L (term v) := by
    obtain ⟨j,z,rfl⟩ := hc v
    unfold term
    simp_rw [collect]
    exact Local.single (L := L) j (fun y => g (z • c j) (fun t => z * (if t.1 then (y t.2).2 else (y t.2).1)))
  choose g' hg' using ht
  refine ⟨fun j y => ∑ v, g' v j y,fun x => ?_⟩
  dsimp only
  rw [hg,sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun v _ => hg' v x

end Full

/-- Joint locality for the two-color polynomial whenever the total
weight leaves at most q−1 for a single occupied column. -/
theorem color_local [DecidableEq I] (ha : Fintype.card K = p^a)
    (w : I → ℕ) (hw : ∀ i, w i < a)
    (ht : (∑ i, p ^ w i) + 2 ≤ Fintype.card K + d)
    (c : J → I → K) (hc : FullRows c) (ψ : K →+ UnitAddCircle) :
    Local (fun j => axes d (twoReadout (c j))) (dd d (ψ ∘ colorValue p w)) := by
  have he (x : Fin d → (I → K) × (I → K)) :
      dd d (ψ ∘ colorValue p w) x =
        ψ (∑ v ∈ Full.assignments p w (Fin d), Witt.Path.term p w v (Full.flatten x)) := by
    rw [dd,eval_character,Full.color_difference]
  rw [funext he]
  exact Full.pullback hc (Full.family_local ha hw _ (Full.assignments_closed (by
    rw [Fintype.card_fin]; exact ht)) ψ)

/-- Realize a degree in the two-color range. The upper bound on the
order of nonlocal differences is d. The least representative degree
is exactly n, for every nontrivial additive character. -/
theorem color_attain [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1)
    (c : J → Fin n → K) (hc : FullRows c) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ∃ w : Fin n → ℕ,
      Local (fun j => axes (d+1) (twoReadout (c j))) (dd (d+1) (ψ ∘ colorValue p w)) ∧
      DegreeLT (n+1) (ψ ∘ colorValue p w) ∧
      ¬ ∃ g, Local (fun j => twoReadout (c j)) g ∧
        DegreeLT n ((ψ ∘ colorValue p w)-g) := by
  obtain ⟨w,hw,ht,h⟩ := color_degree_range ha hd hl hm hu
  refine ⟨w,color_local ha w hw ?_ c hc ψ,h c ψ hψ⟩
  rw [ht,ha]
  omega

end PhasePrices.Polar
