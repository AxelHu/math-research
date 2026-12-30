module

public import PricePrimary.Projection

/-! Adding the new block without changing earlier degrees. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Primary

open Finset PhasePrices.Polar PhasePrices.Attain PhasePrices.Depth PhasePrices.Stages
open scoped Classical

variable {p a m k n : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {X : Type*} [Fintype X]
variable {S : Finset (X → K)} {T : Finset (X ⊕ Fin 2 → K)}
local notation "G" => Fin m → X ⊕ Fin 2 → K
local notation "U" => readings m T
local notation "d" => 2 + k * (p-1)
variable [NeZero m]

local notation "A₀" => axes m (restrictLeft (X:=X) (K:=K) 2)
local notation "A₁" => axes m (extendLeft (X:=X) (K:=K) 2)
variable {g : (Fin m → X → K) → UnitAddCircle} {h : ℕ → ℕ}
variable {w : (ZMod p × ZMod p) → UnitAddCircle} {u : K →+ ZMod p}
local notation "R₀" => paired (m:=m) (X:=X) u


omit [Fintype K] [CharP K p] in
theorem adjoin [Nonempty T]
    (hc : ∀ v ∈ T, Compatible S v) (hv : ∀ v ∈ S, Available T (leftOnly 2 v))
    (hg : Profile (readings m S) g h)
    (hw : DegreeLT (d+1) w) (ht : ∀ j, 0 < j → j ≤ d → d ≤ h j) :
    Profile U (g ∘ A₀ + w ∘ R₀) h := by
  have hl := hg.pull A₀ A₁ (read_left hv) (read_extend hc) (fun _ => rfl)
  have hdeg := degree_pull R₀ hw
  intro j hj
  have hright : AtMost (fun i => axes j (U i)) (dd j (w ∘ R₀)) (h j) := by
    by_cases hb : j ≤ d
    · exact original_to_joint _ ⟨0,local_zero _,by
        rw [sub_zero]; exact degree_mono hdeg (ht j hj hb)⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ⟨_,(Joint.of_degree U hdeg).mono (n:=r) (by omega),by rw [sub_self]; exact zero_degree _⟩
  have hb : AtMost (fun i => axes j (U i)) (dd j (g ∘ A₀ + w ∘ R₀)) (h j) := by
    rw [dd_sum_pair]
    exact (max_self (h j)) ▸ AtMost.add (hl j hj).1 hright
  refine ⟨hb,fun hz => zero_iff (hz ▸ hb),?_⟩
  intro n t hloc ht'
  refine hg.restrict A₁ (read_extend hc) hj ?_ ⟨t,hloc,ht'⟩
  exact dd_section A₀ A₁ (fun _ => rfl) (fun _ => rfl) hj

end PhasePrices.Primary
