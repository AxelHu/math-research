import PlaneDiagonals.Balance

/-! Freeze all edges incident to a maximizing clique, then keep only
the outside graph. Missing incident edges increase its labels. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι]

abbrev Outside (H : Finset ι) := {i // i ∉ H}

def induced (H : Finset ι) (g : Graph ι) : Graph (Outside H) :=
  fun i => (g i.val).subtype (fun j => j ∉ H)

def shifted (a : ι → ℕ) (H : Finset ι) (z : Graph ι) (i : Outside H) :=
  a i.val + (H.card - (z i.val ∩ H).card)

structure Frozen (P : Graph ι → Prop) (H : Finset ι) (z g : Graph ι) : Prop where
  mem : P g
  same : ∀ j ∈ H, g j = z j

def fiber (P : Graph ι → Prop) (H : Finset ι) (z : Graph ι) (x : Graph (Outside H)) :=
  ∃ g, Frozen P H z g ∧ induced H g = x

variable {D s : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {g y z : Graph ι} {H : Finset ι}

@[simp] theorem mem_induced {i j : Outside H} :
    j ∈ induced H g i ↔ j.val ∈ g i.val := mem_subtype

theorem card_induced (H : Finset ι) (g : Graph ι) (i : Outside H) :
    (induced H g i).card + (g i.val ∩ H).card = (g i.val).card := by
  have hf : ((g i.val).filter fun j => j ∉ H) = g i.val \ H := by ext; simp
  rw [induced, card_subtype, hf]
  exact card_sdiff_add_card_inter _ _

theorem induced_exchange {i j v : Outside H} (ex : Exchange g y i.val j.val v.val) :
    Exchange (induced H g) (induced H y) i j v := by
  refine ⟨mem_induced.mpr ex.remove, ?_, ?_, ?_, ?_⟩
  · ext k
    simp only [mem_induced, ex.at_source, mem_insert, mem_erase, Subtype.ext_iff, ne_eq]
  · ext k
    simp only [mem_induced, ex.at_target, mem_insert, Subtype.ext_iff]
  · ext k
    simp only [mem_induced, ex.at_old, mem_erase, Subtype.ext_iff, ne_eq]
  intro k hi hj hv
  have eq := ex.away k.val (fun h => hi (Subtype.ext h))
    (fun h => hj (Subtype.ext h)) (fun h => hv (Subtype.ext h))
  ext l
  rw [mem_induced, eq, mem_induced]

omit [DecidableEq ι] in
theorem Frozen.best (F : Frozen P H z g) (Z : Best P H z) : Best P H g := by
  refine ⟨F.mem, ?_, ?_⟩
  · intro i hi j hj h
    rw [F.same i hi]
    exact Z.full i hi j hj h
  have he : score H g = score H z := sum_congr rfl fun i hi => by rw [F.same i hi]
  intro y hy h
  rw [he]
  exact Z.optimal y hy h

theorem Frozen.cross (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P) (i : ι) :
    g i ∩ H = z i ∩ H := by
  ext j
  rw [mem_inter, mem_inter]
  constructor
  · rintro ⟨hm, hj⟩
    have := R.symm F.mem _ _ hm
    rw [F.same j hj] at this
    exact ⟨R.symm Z.mem _ _ this, hj⟩
  · rintro ⟨hm, hj⟩
    have := R.symm Z.mem _ _ hm
    rw [← F.same j hj] at this
    exact ⟨R.symm F.mem _ _ this, hj⟩

theorem Frozen.degree_shift (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P)
    (i : Outside H) : degree (shifted a H z) (induced H g) i =
      degree a g i.val + (g i.val ∩ H).card - 2 * (H.card : ℤ) := by
  have hc := card_induced H g i
  have hl := card_le_card (inter_subset_right (s₁ := g i.val) (s₂ := H))
  unfold degree shifted
  rw [← F.cross Z R]
  omega

theorem Frozen.low (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P)
    (hd : D = 2 * H.card + s) (i : Outside H)
    (hl : degree (shifted a H z) (induced H g) i < (s : ℤ)) :
    shifted a H z i = 0 ∧ s ≤ 2 * (induced H g i).card := by
  rw [F.degree_shift Z R] at hl
  obtain ⟨ha, he⟩ := (F.best Z).forced R i.property (by omega)
  have hb := R.lower F.mem i.val
  have hc := card_induced H g i
  rw [inter_eq_right.mpr he] at hc
  rw [shifted, ha, ← F.cross Z R, inter_eq_right.mpr he]
  omega

theorem Frozen.lower (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P)
    (hd : D = 2 * H.card + s) (i : Outside H) :
    s ≤ 2 * (induced H g i).card := by
  by_cases h : degree (shifted a H z) (induced H g) i < (s : ℤ)
  · exact (F.low Z R hd i h).2
  unfold degree at h
  omega

theorem Frozen.move (F : Frozen P H z g) (Z : Best P H z) (R : Rules D a P)
    (hd : D = 2 * H.card + s) {i j : Outside H} (hij : i ≠ j)
    (hn : j ∉ induced H g i) (hl : (induced H g i).card < s) :
    ∃ y v, Frozen P H z y ∧ Exchange (induced H g) (induced H y) i j v := by
  have hi := (F.best Z).forced R i.property
  have ht := card_induced H g i
  have hu : (g i.val ∩ H).card ≤ H.card := card_le_card inter_subset_right
  have ha : a i.val = 0 := (hi (by unfold degree; omega)).1
  obtain ⟨y, v, hy, hv, ex⟩ :=
    R.move F.mem ha (fun h => hij (Subtype.ext h)) (fun h => hn (mem_induced.mpr h)) H (by omega)
  refine ⟨y, ⟨v, hv⟩, ⟨hy, ?_⟩, induced_exchange ex⟩
  intro l hl'
  exact (ex.away l (ne_of_mem_of_not_mem hl' i.property) (ne_of_mem_of_not_mem hl' j.property)
      (ne_of_mem_of_not_mem hl' hv)).trans (F.same _ hl')

end PlaneDiagonals
