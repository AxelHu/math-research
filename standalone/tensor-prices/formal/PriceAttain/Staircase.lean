module

public import PriceAttain.Library

/-! Finite nonincreasing profiles of the joint representative degrees. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

open PhasePrices.Spectrum



variable [NeZero a] {h : ℕ → ℕ} {R : ℕ}

/-- A finite staircase supported through order R. Only positive orders
enter the definition. The terminal descent to zero counts as a drop. -/
def Through (p a m R : ℕ) [NeZero a] (h : ℕ → ℕ) : Prop :=
  (∀ j, 0 < j → h (j+1) ≤ h j) ∧
  (∀ j, 0 < j → h (j+1) < h j → Allowed p a m j (h j)) ∧
  (∀ j, R < j → h j = 0)

def Staircase (p a m : ℕ) [NeZero a] (h : ℕ → ℕ) : Prop :=
  ∃ R, Through p a m R h

theorem Through.mono (hh : Through p a m R h) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    h j ≤ h i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (hh.1 j (hi.trans_le hj)).trans ih

/-- Every positive level ends at a strict drop with that same value. -/
theorem Through.last (hh : Through p a m R h) {i : ℕ} (hi : 0 < i) (hpos : 0 < h i) :
    ∃ j, i ≤ j ∧ j ≤ R ∧ h (j+1) < h j ∧ h j = h i := by
  have hle : i ≤ R := by
    by_contra! ht
    exact hpos.ne' (hh.2.2 i ht)
  induction hle using Nat.decreasingInduction with
  | self => exact ⟨R,le_rfl,le_rfl,by rw [hh.2.2 _ (Nat.lt_succ_self R)]; exact hpos,rfl⟩
  | of_succ i hiR ih =>
    rcases (hh.1 i hi).eq_or_lt with he|he
    · obtain ⟨j,hj,hjR,hdrop,hval⟩ := ih (by omega) (by omega)
      exact ⟨j,by omega,hjR,hdrop,hval.trans he⟩
    exact ⟨i,le_rfl,hiR.le,he,rfl⟩

theorem Through.nonzero_ge (hh : Through p a m R h) {i : ℕ}
    (hi : 0 < i) (hpos : 0 < h i) : i ≤ h i := by
  obtain ⟨j,hj,_,hd,he⟩ := hh.last hi hpos
  rw [← he]
  exact hj.trans (hh.2.1 j (hi.trans_le hj) hd).2.1

/-- Activate exactly the plateaux indexed by the strict drops. -/
def active (m R : ℕ) (h : ℕ → ℕ) : Finset Choice :=
  ((range (R+1)).filter fun j => 0 < j ∧ h (j+1) < h j).image
    fun j => (min m 2, j, h j)

theorem Through.envelope (hh : Through p a m R h) {i : ℕ} (hi : 0 < i) :
    Attain.envelope (active m R h) i = h i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    change plateau j (h j) i ≤ h i
    unfold plateau
    split
    · exact hh.mono hi ‹_›
    exact Nat.zero_le _
  by_cases hz : h i = 0
  · rw [hz]
    exact Nat.zero_le _
  obtain ⟨j,hj,hjR,hd,he⟩ := hh.last hi (Nat.pos_of_ne_zero hz)
  have ht : (min m 2,j,h j) ∈ active m R h :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hi.trans_le hj,hd⟩,rfl⟩
  have hc : h i = plateau j (h j) i := by rw [plateau,ite_eq_left hj,he]
  rw [hc]
  exact le_sup (f := fun t : Choice => plateau t.2.1 t.2.2 i) ht

variable [hp : Fact p.Prime] [Fintype K] [CharP K p]

/-- For fixed field and cutoff a single system works for all alphabet
sizes and all staircases, including the identically zero staircase. -/
theorem staircase_universal (ha : Fintype.card K = p^a) (R : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Fintype.card Y ∧ Frame S ∧
      ∀ (m : ℕ) (h : ℕ → ℕ), 0 < m → Through p a m R h → Supports S p m h := by
  let B := max (upper p a R) (R+p^a-1)
  let E : Finset Choice := ((range 3) ×ˢ ((range (R+1)) ×ˢ (range (B+1)))).filter
    fun t => 0 < t.1 ∧ Allowed p a t.1 t.2.1 t.2.2
  have he (t : Choice) (ht : t ∈ E) :
      0 < t.1 ∧ Model K p t.1 (plateau t.2.1 t.2.2) := by
    obtain ⟨hm,hh⟩ := (mem_filter.mp ht).2
    have : NeZero t.1 := ⟨hm.ne'⟩
    exact ⟨hm,plateau_model ha hh⟩
  obtain ⟨Y,hY,S,hy,hs,hS⟩ := library E he
  refine ⟨Y,hY,S,hy,hs,fun m h hm hh => ?_⟩
  refine (hS m (active m R h) ?_ ?_).congr (fun _ hj => hh.envelope hj)
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hjR,hj,hd⟩ := mem_filter.mp hj
    have hle := Nat.le_of_lt_succ (mem_range.mp hjR)
    have hj' := hh.2.1 j hj hd
    have hb : h j ≤ B :=
      hj'.possible.bound.trans (max_le_max ((strict_upper hp.out.pos a).monotone hle)
        (by omega))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_product.mpr ⟨hjR,mem_range.mpr (Nat.lt_succ_of_le hb)⟩⟩,
      by dsimp; omega,hj'.clip⟩
  intro t ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact min_le_left _ _

/-- A linear-map version with the readout and alphabet conventions of
the joint-degree statement. Every height is the actual minimum over
arbitrary local corrections, and zero is witnessed by locality. -/
theorem staircase_attainment (ha : Fintype.card K = p^a) (R : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Module.finrank K (Y → K) ∧
      (∀ j : S, row j.val ≠ 0) ∧
      (∀ i j : S, ∀ z : K, row i.val = z • row j.val → i = j) ∧
      Submodule.span K (Set.range (fun i : S => row i.val)) = ⊤ ∧
      Frame S ∧ Connected S ∧ FullField S ∧
      ∀ (m : ℕ) (h : ℕ → ℕ), 0 < m → Through p a m R h →
        ∃ f : (Fin m → Y → K) → UnitAddCircle,
          (∀ x, p • f x = 0) ∧
            Profile (fun j : S => axes m (row j.val).toAddMonoidHom) f h := by
  obtain ⟨Y,hY,S,hy,hs,h⟩ := staircase_universal ha R
  exact ⟨Y,hY,S,by rwa [Module.finrank_pi],hs.nonzero,hs.distinct,hs.span,hs,
    hs.connected,hs.fullField hy,h⟩

theorem staircase_realize (ha : Fintype.card K = p^a) (hm : 0 < m)
    (hh : Staircase p a m h) : Model K p m h := by
  obtain ⟨R,hR⟩ := hh
  obtain ⟨Y,hY,S,hy,hs,hS⟩ := staircase_universal ha R
  exact ⟨Y,hY,S,hy,hs,hS m h hm hR⟩

end PhasePrices.Attain
