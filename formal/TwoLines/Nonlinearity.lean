import TwoLines.Fixed
import TwoLines.Rigidity
import TwoLines.Multipliers

/-!
# Exclusion of a common affine coordinate

The argument uses two fixed points and one period-two orbit.
It applies to the two distinguished branches of every system.
-/

namespace TwoLines

noncomputable section

theorem no_affine_pair (N : ℕ) [NeZero N] {g : ℂ → ℂ}
    (hg : RegularChart g U) {A B : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (hn : AffineIn (f (minus N)) g U A a)
    (hp : AffineIn (f (plus N)) g U B b) : False := by
  obtain ⟨x, hx, he⟩ := exists_fixed (minus N)
  obtain ⟨y, hy, hf⟩ := exists_fixed (plus N)
  obtain ⟨z, hz, hm⟩ := exists_fixed_pair (minus N) (plus N)
  have hmap : Set.MapsTo (f (plus N)) U U :=
    fun _ hw => f_mem_U (plus N) (U_subset_box hw)
  have h := ratio_on_two_cycle isOpen_U hg hn hp hmap hx hy hz he hf hm
    (f_hasDerivAt _ (U_subset_box hx)) (f_hasDerivAt _ (U_subset_box hy))
    (f_hasDerivAt _ (U_subset_box (hmap hz))) (f_hasDerivAt _ (U_subset_box hz))
  exact (unequal_multipliers N (U_subset_box hx) (U_subset_box hy)
    (U_subset_box hz) he hf hm).ne h.symm

theorem no_affine_chart (N : ℕ) [NeZero N] {g : ℂ → ℂ}
    (hg : RegularChart g U) :
    ¬ ∀ i : Letter N, ∃ (A : ℂ →L[ℝ] ℂ) (a : ℂ), AffineIn (f i) g U A a := by
  intro he
  obtain ⟨_, _, hn⟩ := he (minus N)
  obtain ⟨_, _, hp⟩ := he (plus N)
  exact no_affine_pair N hg hn hp

end
end TwoLines
