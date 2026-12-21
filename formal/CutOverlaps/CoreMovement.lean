import CutOverlaps.SlopeBands

/-! A fixed point in the enlarged domain must lie in every
nonempty compact invariant set, including the original interval. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Components.RegularSystem

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J K : Set 𝕜} (r : RegularSystem g I J)

include r in
theorem fixed_mem (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ J)
    (forward : ∀ a, MapsTo (g a) K K) {x : 𝕜} (hx : x ∈ J)
    {b : A} (fixed : g b x = x) : x ∈ K := by
  by_contra outside
  have avoids : K ⊆ interior ({x}ᶜ) := by
    rw [isClosed_singleton.isOpen_compl.interior_eq]
    rintro y hy (rfl : y = x)
    exact outside hy
  obtain ⟨n,entry⟩ := (r.uniform_entry compact live sub forward avoids).exists
  have same : composeMaps g n (fun _ => b) x = x := by
    clear entry
    induction n with
    | zero => rfl
    | succ n ih => rw [composeMaps,Function.comp_apply,fixed,ih]
  exact entry (fun _ => b) hx same

include r in
theorem moves_of_core (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ J)
    (forward : ∀ a, MapsTo (g a) K K)
    (moves : ¬ ∃ x ∈ K, ∀ a, g a x = x) : ¬ ∃ x ∈ I, ∀ a, g a x = x := by
  rintro ⟨x,hx,fixed⟩
  exact moves ⟨x,r.fixed_mem compact live sub forward (r.sub hx) (fixed (Classical.arbitrary A)),
    fixed⟩

end CutOverlaps.Components.RegularSystem
