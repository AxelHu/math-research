import PenultimateEven.Attach

/-! The seven-row test applies to all windows, because internal
exchanges and relabelings preserve the conditions on external vertices. -/

open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven
open Seven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {G : State}
variable {f : V → ι} {i j k : V}

omit [Fintype ι] in
theorem Window.exchange (W : Window P f G g) (hy : P y)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (E : Exchange g y (f i) (f j) (f k)) : Window P f (Seven.exchange G i j k) y := by
  refine ⟨W.inj,hy,?_,?_⟩
  · intro u v
    by_cases h : u = i
    · subst u
      simp [E.at_source,W.inj.eq_iff,W.edge,Seven.exchange,Seven.edge,hij,hik,and_comm]
    by_cases h' : u = j
    · subst u
      simp [E.at_target,W.inj.eq_iff,W.edge,Seven.exchange,Seven.edge,h,hjk]
    by_cases h'' : u = k
    · subst u
      simp [E.at_old,W.inj.eq_iff,W.edge,Seven.exchange,Seven.edge,h,h',and_comm]
    rw [E.away _ (W.inj.ne h) (W.inj.ne h') (W.inj.ne h'')]
    simp [W.edge,Seven.exchange,Seven.edge,h,h',h'']
  intro x hx
  rw [E.away _ (outside_ne hx i) (outside_ne hx j) (outside_ne hx k)]
  exact W.outer x hx

theorem Window.full (W : Window P f G g) (R : Four a P)
    (A : AllAt g f 0) (hd : Seven.degree G 0 = 6) :
    ∀ x, x ≠ f 0 → x ∈ g (f 0) := by
  intro x hx
  by_cases h : x ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    have hi : i ≠ 0 := fun e => hx (congrArg f e)
    let B := univ.filter fun j => G 0 j = true
    have sub : B ⊆ univ.erase 0 := by
      intro j hj
      have hm := (W.edge _ _).mpr (mem_filter.mp hj).2
      exact mem_erase.mpr ⟨fun e => R.rules.loopless W.mem _ (e ▸ hm),mem_univ _⟩
    have eq : B = univ.erase 0 := by
      apply eq_of_subset_of_card_le sub
      change (univ.erase (0 : V)).card ≤ Seven.degree G 0
      rw [hd]
      decide
    have hm : i ∈ B := by rw [eq]; exact mem_erase.mpr ⟨hi,mem_univ _⟩
    exact (W.edge _ _).mpr (mem_filter.mp hm).2
  exact R.rules.symm W.mem _ _ (A x h)

/-- A universal center leaves a union of triangles. Here the property
is stated only for distinct leaf positions that are used in the proof. -/
def Closed (P : Graph ι → Prop) : Prop :=
  ∀ {g}, P g → ∀ c, (∀ x, x ≠ c → x ∈ g c) →
  ∀ u v w, u ≠ c → v ≠ c → w ≠ c → v ≠ w →
  v ∈ g u → w ∈ g u → w ∈ g v

theorem projection (R : Four a P) (T : Closed P) : Projected (Occurs P) := by
  constructor
  · rintro G ⟨f,g,W⟩ i
    let t : V := if i = 0 then 1 else 0
    have hi : i ≠ t := by dsimp [t]; split <;> simp_all
    obtain ⟨y,Y,A⟩ := W.adjust R t
    rw [← Y.count R A hi]
    exact R.lower Y.mem _
  · rintro G i j ⟨f,g,W⟩ hd hij hn
    obtain ⟨z,Z,A⟩ := W.adjust R j
    have low := (Z.count R A hij).trans hd
    have miss : f j ∉ z (f i) := fun h => Bool.noConfusion (hn.symm.trans ((Z.edge i j).mp h))
    obtain ⟨y,t,hy,ex⟩ := R.move Z.mem low (Z.inj.ne hij) miss
    obtain ⟨k,rfl⟩ := Z.internal R A hij ex.remove
    have hik : i ≠ k := by
      intro h
      exact R.rules.loopless Z.mem _ (h.symm ▸ ex.remove)
    have hjk : j ≠ k := fun h => miss (h.symm ▸ ex.remove)
    exact ⟨k,(Z.edge i k).mp ex.remove,f,y,Z.exchange hy hij hik hjk ex⟩
  · rintro G ⟨f,g,W⟩ hd h2 h3
    obtain ⟨z,Z,A⟩ := W.adjust R 0
    exact (Z.edge 2 3).mp (T Z.mem (f 0) (Z.full R A hd) (f 1) (f 2) (f 3)
      (Z.inj.ne (by decide)) (Z.inj.ne (by decide)) (Z.inj.ne (by decide))
      (Z.inj.ne (by decide)) ((Z.edge 1 2).mpr h2) ((Z.edge 1 3).mpr h3))
  rintro G ⟨f,g,W⟩ π
  exact ⟨_,g,W.numbering π⟩

end PenultimateEven
