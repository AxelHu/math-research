module

public import PriceAtoms.Extension

/-!
# Passing from the overlap price bound to an atomic extension

The first lemma uses only the one-copy upper estimate for the distance.
The second specializes it to the infimum over positive powers. It needs
no separate convergence argument or symmetry assumption.
-/

@[expose] public section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T] {S : Model T} {M : Submonoid T}
variable {f : M → ℝ} {L : M → T → ℝ} {α d : M → M → ℝ}

theorem AtomComparison.of_gap
    (hL : ∀ u v : M, L u v ≤ α u v)
    (hd : ∀ u v : M, d u v ≤ -log (α u v))
    (hf : ∀ u v : M, f u - f v ≤ d u v) :
    AtomComparison f L := by
  intro u v
  refine (hL u v).trans ?_
  rcases le_or_gt (α u v) 0 with h|h
  · exact h.trans (exp_pos _).le
  · apply (log_le_iff_le_exp h).mp
    linarith [(hf u v).trans (hd u v)]

/-- The count starts at one, and u is the target in the overlap with v. -/
noncomputable def atomRate (α : M → M → ℝ) (u v : M) : ℝ :=
  sInf (Set.range (fun n : ℕ => -log (α (u^(n+1)) (v^(n+1))) / ((n : ℝ) + 1)))

theorem atomRate_le (hα : ∀ u v : M, 0 < α u v ∧ α u v ≤ 1) (u v : M) :
    atomRate α u v ≤ -log (α u v) := by
  unfold atomRate
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨hp,hl⟩ := hα (u^(n+1)) (v^(n+1))
    exact div_nonneg (neg_nonneg.mpr (log_nonpos hp.le hl)) (by positivity)
  · exact ⟨0,by simp⟩

theorem AtomComparison.of_rate
    (hL : ∀ u v : M, L u v ≤ α u v)
    (hα : ∀ u v : M, 0 < α u v ∧ α u v ≤ 1)
    (hlip : ∀ u v : M, |f u - f v| ≤ atomRate α u v) :
    AtomComparison f L :=
  .of_gap hL (atomRate_le hα) (fun u v => (le_abs_self _).trans (hlip u v))

theorem exists_gauge_of_atomRate (hf : AdditivePrice f)
    (ha : AtomicCover S M f) (hs : AtomSupport S M L)
    (hL : ∀ u v : M, L u v ≤ α u v)
    (hα : ∀ u v : M, 0 < α u v ∧ α u v ≤ 1)
    (hlip : ∀ u v : M, |f u - f v| ≤ atomRate α u v) :
    ∃ g : T → ℝ, Gauge S g ∧ ∀ u : M, g u = f u :=
  exists_atomicGauge hf ha hs (.of_rate hL hα hlip)

end PhasePrices
