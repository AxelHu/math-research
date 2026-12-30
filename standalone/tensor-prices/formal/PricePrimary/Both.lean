module

public import PricePrimary.Witness
public import PriceLow.Main

/-! The exact order restriction on the last nonzero entry. -/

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


variable {h : ℕ → ℕ} {R : ℕ}

def AvailableOrder (p a m R : ℕ) [NeZero a] (h : ℕ → ℕ) (k : ℕ) : Prop :=
  Through p a m R h ∧ 0 < h (2+k*(p-1))

def WithOrder (S : Finset (X → K)) (p m k : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ g, p^(k+1) • g = 0 ∧ ¬ Local (readings m S) (p^k • g) ∧ Profile (readings m S) g h

theorem required (ha : Fintype.card K = p^a) (hS : Frame S)
    (hf : WithOrder S p m k h) (he : ∀ j, R < j → h j = 0) :
    AvailableOrder p a m R h k := by
  obtain ⟨g,_,hn,hg⟩ := hf
  obtain ⟨o,ho⟩ := hS.2
  let _ : Nonempty S := ho.nonempty.to_subtype
  have hi := separates hS
  have h₁ := necessary (m:=m) ha hi hg
  refine ⟨⟨h₁.1,h₁.2.1,he⟩,Nat.pos_of_ne_zero (fun hz => ?_)⟩
  exact depth_floor _ ha hi k hn ((hg _ (by omega : 0 < d)).2.1 hz)

theorem simultaneous (ha : Fintype.card K = p^a) (R : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (T : Finset (Y → K)), 2 ≤ Fintype.card Y ∧ Frame T ∧
    ∀ m h k, 0 < m → (AvailableOrder p a m R h k ↔
      WithOrder T p m k h ∧ ∀ j, R < j → h j = 0) := by
  obtain ⟨Y,hY,S,_,hS,hSeed⟩ := staircase_universal ha R
  obtain ⟨o,ho⟩ := hS.2
  obtain ⟨T,hT,hc,hv⟩ := enlarge (r:=2) ho
  refine ⟨Y ⊕ Fin 2,inferInstance,T,by simp,hT,fun m h k hm => ⟨?_,?_⟩⟩
  · rintro ⟨hh,ht⟩
    let _ : NeZero m := ⟨hm.ne'⟩
    let _ : Nonempty T := hT.2.choose_spec.nonempty.to_subtype
    obtain ⟨u,hu⟩ := choose_scalar (K:=K) (p:=p)
    obtain ⟨g,hg,hg'⟩ := hSeed m h hm hh
    exact ⟨⟨_,point_bound (u:=u) hg (Low.phase_torsion p k),survives hc hu (Low.phase_test p k),
      adjoin hc hv hg' (Low.phase_degree p k) (fun j hj he =>
        (hh.nonzero_ge (by omega) ht).trans (hh.mono hj he))⟩,hh.2.2⟩
  exact fun ht => required ha hT ht.1 ht.2

end PhasePrices.Primary
