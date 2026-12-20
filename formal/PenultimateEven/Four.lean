import PlaneDiagonals.Reduction
import Mathlib.Data.Fintype.Prod

/-! The graph after freezing h vertices has degree parameter four.
The extra lower bound follows from excluding saturated lines. -/
open Finset PlaneDiagonals LineArrangementCutoff

namespace PenultimateEven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Four (a : ι → ℕ) (P : Graph ι → Prop) : Prop where
  rules : Rules 4 a P
  total : Total a P (4 * (Fintype.card ι : ℤ) - 4)
  lower : ∀ {g}, P g → ∀ i, 3 ≤ (g i).card

structure Peak (a : ι → ℕ) (P : Graph ι → Prop) (g : Graph ι) (v : ι) : Prop where
  mem : P g
  empty : a v = 0
  bound : ∀ y, P y → ∀ i, a i = 0 → (y i).card ≤ (g v).card

variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {i j k v : ι}

theorem Four.choose (R : Four a P) : ∃ g v, Peak a P g v := by
  classical
  obtain ⟨H, hs, C⟩ := R.rules.clique R.total 1 (by
    intro x hx
    have hx' : x = 0 := by omega
    rw [hx', balance]
    push_cast
    omega)
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  let feasible := fun t : Graph ι × ι => P t.1 ∧ a t.2 = 0
  let candidates := univ.filter feasible
  obtain ⟨z, hz⟩ := R.rules.nonempty
  have he : candidates.Nonempty := ⟨(z,i),mem_filter.mpr
    ⟨mem_univ _,hz,C.1 i (mem_singleton_self _)⟩⟩
  obtain ⟨⟨g,v⟩,hm,maxim⟩ :=
    exists_max_image candidates (fun t => (t.1 t.2).card) he
  obtain ⟨hg,hv⟩ := (mem_filter.mp hm).2
  exact ⟨g,v,hg,hv,fun y hy k hk =>
    maxim (y,k) (mem_filter.mpr ⟨mem_univ _,hy,hk⟩)⟩

theorem Peak.three (M : Peak a P g v) (R : Four a P) (hi : i ∈ g v) :
    (g i).card = 3 := by
  have Z : Best P {v} g := by
    refine ⟨M.mem, singleton_full _ _, ?_⟩
    intro z hz _
    simpa [score] using M.bound z hz v M.empty
  have C : Clique a P {v} :=
    ⟨by simpa using M.empty, g, M.mem, Z.full⟩
  let f : ι → ℤ := fun j => 4 - degree a g j - (g j ∩ {v}).card
  have eq : ∑ j ∈ univ \ {v}, f j = 0 := by
    rw [show (∑ j ∈ univ \ {v}, f j) = _ from balance_eq R.rules R.total C M.mem Z.full]
    rw [balance, card_singleton]
    push_cast
    ring
  have le (j : ι) (hj : j ∈ univ \ {v}) : f j ≤ 0 := by
    by_contra! h
    dsimp [f] at h
    obtain ⟨ha, hs⟩ := Z.forced R.rules (mem_sdiff.mp hj).2 (by omega)
    rw [degree, ha, inter_eq_right.mpr hs, card_singleton] at h
    have := R.lower M.mem j
    omega
  have hi' : i ∈ univ \ {v} :=
    mem_sdiff.mpr ⟨mem_univ _, fun he => R.rules.loopless M.mem v (mem_singleton.mp he ▸ hi)⟩
  have zero : f i = 0 := by
    by_contra hn
    have : ∑ j ∈ univ \ {v}, f j < ∑ _j ∈ (univ \ {v} : Finset ι), (0 : ℤ) :=
      sum_lt_sum le ⟨i,hi',(le i hi').lt_of_ne hn⟩
    simp [eq] at this
  have hs : {v} ⊆ g i := singleton_subset_iff.mpr (R.rules.symm M.mem _ _ hi)
  dsimp [f] at zero
  rw [degree, inter_eq_right.mpr hs, card_singleton] at zero
  have hp := R.rules.positive M.mem i
  omega

theorem Four.move (R : Four a P) (hg : P g) (hi : (g i).card = 3)
    (hij : i ≠ j) (hn : j ∉ g i) :
    ∃ y k, P y ∧ Exchange g y i j k := by
  have ha : a i = 0 := by have := R.rules.positive hg i; omega
  obtain ⟨z,k,hz,_,ex⟩ := R.rules.move hg ha hij hn ∅ (by simp [hi])
  exact ⟨z,k,hz,ex⟩

theorem Four.removed (R : Four a P) (hg : P g) (hy : P y)
    (ex : Exchange g y i j k) : 4 ≤ (g k).card := by
  have ht := R.lower hy k
  rw [ex.at_old, card_erase_of_mem (R.rules.symm hg _ _ ex.remove)] at ht
  omega

theorem Four.keep (R : Four a P) (hg : P g) (hy : P y)
    (ex : Exchange g y i j k) (hn : j ∉ g i)
    (hv : (g v).card = 3) (hne : v ≠ j) : (y v).card = 3 := by
  by_cases h : v = i
  · subst v
    have miss : j ∉ (g i).erase k := fun hm => hn (mem_of_mem_erase hm)
    rw [ex.at_source, card_insert_of_notMem miss, card_erase_of_mem ex.remove]
    omega
  have hvk : v ≠ k := by
    intro he
    rw [he] at hv
    have := R.removed hg hy ex
    omega
  rwa [ex.away v h hne hvk]

end PenultimateEven
