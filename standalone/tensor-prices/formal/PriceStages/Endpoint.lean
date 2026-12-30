module

public import PriceStages.Product

/-! The bound after varying the order of the test, including all gaps. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m


/-- This hypothesis bounds the degree of a possible representative.
The input itself may have much higher or infinite degree. -/
def Pair {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (J : ι → G →+ H) (u : G → UnitAddCircle) (r n : ℕ) : Prop :=
  Joint J (r+1) u ∧ (∀ d, Joint J (d+1) u → r ≤ d) ∧ Height J u n

theorem possible_of_pair (ha : Fintype.card K = p^a) (hr : 2 ≤ r) (hf : Pair U f r n) :
    Possible p a m r n := by
  have hlo : r ≤ n := hf.2.1 n (joint_terminal (Nat.succ_pos n) le_rfl
    (original_to_joint (n+1) hf.2.2.1))
  have hn : 0 < n := by omega
  by_contra he
  obtain ⟨g,hg,hd⟩ := degree_gap L f ha hn
    (long_of_missing hp.out.one_lt hr hlo he) hf.1 hf.2.2.1
  have := hf.2.2.2.2 (n-1) g hg (by rwa [Nat.sub_add_cancel hn])
  omega

omit [Fintype K] [Fintype V] [Nonempty ι] hp [CharP K p] in
theorem of_orders (hn : 0 < n) (hf : Orders L f r n) : Pair U f r n :=
  ⟨hf.1,hf.2.1,⟨0,local_zero _,by rw [sub_zero]; exact hf.2.2.1⟩,
    fun he => (hn.ne' he).elim,hf.2.2.2⟩

end PhasePrices.Stages
