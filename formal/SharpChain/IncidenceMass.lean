import SharpChain.Incidence

/-! Uniform masses on the interior of an incidence lattice. -/

noncomputable section
namespace SharpChain.Profile.Incidence

open scoped Classical
variable {X Y : Type} {R : X → Y → Prop}

def points (R : X → Y → Prop) : X ↪ Incidence R :=
  ⟨pt,fun _ _ h => pt.inj h⟩

def lines (R : X → Y → Prop) : Y ↪ Incidence R :=
  ⟨ln,fun _ _ h => ln.inj h⟩

theorem pt_le (R : X → Y → Prop) (x z : X) :
    points R x ≤ points R z ↔ x = z := Iff.rfl

theorem ln_le (R : X → Y → Prop) (y z : Y) :
    lines R y ≤ lines R z ↔ y = z := Iff.rfl

variable [Fintype X] [Fintype Y]

def interior (R : X → Y → Prop) : Finset (Incidence R) :=
  Finset.univ.map (points R) ∪ Finset.univ.map (lines R)

theorem disjoint_levels (R : X → Y → Prop) :
    Disjoint (Finset.univ.map (points R)) (Finset.univ.map (lines R)) := by
  refine Finset.disjoint_left.mpr ?_
  intro t ht hu
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨y,_,he⟩ := Finset.mem_map.mp hu
  exact (show ln (R := R) y ≠ pt x by nofun) he

theorem interior_card (R : X → Y → Prop) :
    (interior R).card = Fintype.card X + Fintype.card Y := by
  rw [interior,Finset.card_union_of_disjoint (disjoint_levels R)]
  simp

theorem interior_ranks {t : Incidence R} (ht : t ∈ interior R) (d : ℕ) :
    rank d t = 1 ∨ rank d t = 2 := by
  rcases Finset.mem_union.mp ht with hx|hy
  · obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
    exact Or.inl rfl
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
  exact Or.inr rfl

theorem rank_width (R : X → Y → Prop) (d j : ℕ) :
    (level (interior R) (rank d) j).card ≤ max (Fintype.card X) (Fintype.card Y) := by
  by_cases h : j = 1
  · have hsub : level (interior R) (rank d) j ⊆ Finset.univ.map (points R) := by
      intro t ht
      obtain ⟨hi,hj⟩ := mem_level.mp ht
      rcases Finset.mem_union.mp hi with hx|hy
      · exact hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
      change 2 = j at hj
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsub : level (interior R) (rank d) j ⊆ Finset.univ.map (lines R) := by
    intro t ht
    obtain ⟨hi,hj⟩ := mem_level.mp ht
    rcases Finset.mem_union.mp hi with hx|hy
    · obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
      exact (h hj.symm).elim
    exact hy
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem diagonal {α : Type} [PartialOrder α] (f : X ↪ α)
    (hf : ∀ x y, f x ≤ f y ↔ x = y) (a : ℝ) :
    crossMass (Finset.univ.map f) (Finset.univ.map f) (fun _ => a) =
      (Fintype.card X : ℝ) * (Fintype.card X - 1) * a^2 := by
  rw [crossMass_eq,Finset.sum_map]
  simp only [Finset.sum_map]
  have he (x y) : pairTerm (fun _ => a) (f x) (f y) = a^2 - if x = y then a^2 else 0 := by
    by_cases h : x = y
    · simp [pairTerm,h]
    simp [pairTerm,hf,h,Ne.symm h,pow_two]
  simp only [he,Finset.sum_sub_distrib, Fintype.sum_ite_eq,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem point_line (R : X → Y → Prop) (a : ℝ) :
    crossMass (Finset.univ.map (points R)) (Finset.univ.map (lines R)) (fun _ => a) =
      (missingCount R:ℝ) * a^2 := by
  rw [crossMass_eq, Finset.sum_map, missingCount, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_map,outsideCount_cast,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ¬ lines R y ≤ points R x := id
  have h2 : points R x ≤ lines R y ↔ R x y := Iff.rfl
  by_cases he : R x y <;> simp [pairTerm,cell,h1,h2,he,pow_two]

theorem interior_cross (R : X → Y → Prop) (a : ℝ) :
    crossMass (interior R) (interior R) (fun _ => a) =
      ((Fintype.card X:ℝ) * (Fintype.card X - 1) +
       (Fintype.card Y:ℝ) * (Fintype.card Y - 1) + 2 * missingCount R) * a^2 := by
  let A := Finset.univ.map (points R)
  let B := Finset.univ.map (lines R)
  have h := disjoint_levels R
  change Disjoint A B at h
  unfold interior
  rw [crossMass_union h, crossMass_comm A (A ∪ B), crossMass_union h,
    crossMass_comm B (A ∪ B), crossMass_union h, crossMass_comm B A,
    diagonal _ (pt_le R), diagonal _ (ln_le R), point_line]
  ring

end SharpChain.Profile.Incidence
