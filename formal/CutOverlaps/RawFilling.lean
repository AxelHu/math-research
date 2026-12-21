import CutOverlaps.RawUniform

/-! Replacing actual subwords. A filling fixes every other
length-ℓ subword of the segment. It counts replacements, not the
number of paths or alternative words certifying an event. -/

noncomputable section
open MobiusOverlaps.Cuts DependentOverlaps.Reveal
open scoped Classical
namespace CutOverlaps.Slots

variable {A : Type*} {ℓ n m : ℕ} {x y : Path A}

def physical (ℓ n : ℕ) (x : Path A) (j : Fin m) (u : ℕ) :=
  block (j.val * rawLength ℓ n + u*ℓ) ℓ x

def Fixed (ℓ n : ℕ) (S : Finset (Fin m)) (x y : Path A) : Prop :=
  ∀ (j : Fin m) (u : ℕ), u < 2*n+1 → (j ∉ S ∨ u ≠ n) →
    physical ℓ n x j u = physical ℓ n y j u

def hidden (ℓ n m : ℕ) (x : Path A) :=
  window (shift (rawLength ℓ n)) (chosen ℓ n) m x

def seen (ℓ n m : ℕ) (x : Path A) :=
  window (shift (rawLength ℓ n)) (surroundings ℓ n) m x

theorem physical_eq (ℓ n : ℕ) (x : Path A) (j : Fin m) (u : ℕ) :
    physical ℓ n x j u =
      centerMap ℓ n ((shift (rawLength ℓ n))^[j.val] x) ((u:ℤ)-n) := by
  funext i
  rw [shift_iterate]
  simp only [physical,block,centerMap,Function.comp_apply,shift,groupWords,sub_add_cancel]
  push_cast
  congr 1
  ring

theorem center_eq (ℓ n : ℕ) (x : Path A) (j : Fin m) :
    physical ℓ n x j n = hidden ℓ n m x j := by
  rw [physical_eq,sub_self]
  rfl

theorem fixed_of_reads {S : Finset (Fin m)}
    (h : Agrees S (hidden ℓ n m x) (hidden ℓ n m y))
    (v : seen ℓ n m x = seen ℓ n m y) : Fixed ℓ n S x y := by
  intro j u hu either
  by_cases eq : u = n
  · rw [eq,center_eq,center_eq]
    exact h j (either.resolve_right (not_not.mpr eq))
  · have mem := position.mpr (show (u:ℤ)-n ≠ 0 ∧ -(n:ℤ) ≤ (u:ℤ)-n ∧ (u:ℤ)-n ≤ n by omega)
    rw [physical_eq,physical_eq]
    exact congrFun (congrFun v j) ⟨_,mem⟩

variable [Fintype A]

def fillings (ℓ n : ℕ) (S : Finset (Fin m)) (anchor : Path A) (E : Set (Path A)) :=
  Finset.univ.filter fun w : ↥S → Word A ℓ =>
    ∃ x ∈ E, Fixed ℓ n S x anchor ∧ ∀ j : ↥S, physical ℓ n x j.val n = w j

def attainable (ℓ n m : ℕ) (E : Set (Path A))
    (v : Fin m → ↥(positions n) → Word A ℓ) :=
  Finset.univ.filter fun u : Fin m → Word A ℓ =>
    ∃ x ∈ E, seen ℓ n m x = v ∧ hidden ℓ n m x = u

theorem attained {E : Set (Path A)} {v : Fin m → ↥(positions n) → Word A ℓ}
    {u : Fin m → Word A ℓ} :
    u ∈ attainable ℓ n m E v ↔ ∃ x ∈ E, seen ℓ n m x = v ∧ hidden ℓ n m x = u := by
  simp [attainable]

theorem count_fiber (E : Set (Path A)) (v : Fin m → ↥(positions n) → Word A ℓ)
    (S : Finset (Fin m)) (u : Fin m → Word A ℓ)
    (nonempty : (fiber (attainable ℓ n m E v) S u).Nonempty) :
    ∃ anchor, (fiber (attainable ℓ n m E v) S u).card ≤ (fillings ℓ n S anchor E).card := by
  obtain ⟨u₀,hu₀⟩ := nonempty
  obtain ⟨anchor,_,eqV,eqU⟩ := attained.mp (mem_fiber.mp hu₀).1
  refine ⟨anchor,Finset.card_le_card_of_injOn (fun w j => w j.val) ?_ ?_⟩
  · intro w hw
    obtain ⟨z,hz,hv,hu⟩ := attained.mp (mem_fiber.mp hw).1
    have agree := (mem_fiber.mp hw).2.trans (mem_fiber.mp hu₀).2.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,
      fixed_of_reads (by rwa [hu,eqU]) (hv.trans eqV.symm),?_⟩
    intro j
    rw [center_eq,hu]
  · intro a ha b hb e
    funext j
    by_cases hj : j ∈ S
    · exact congrFun e ⟨j,hj⟩
    · exact ((mem_fiber.mp ha).2 j hj).trans ((mem_fiber.mp hb).2 j hj).symm

theorem from_fillings {E : Set (Path A)} {marked : Finset (Fin m)} {c₀ : ℝ}
    (count : ∀ S ⊆ marked, ∀ anchor,
      ((fillings ℓ n S anchor E).card:ℝ) / ((Fintype.card A:ℝ)^ℓ)^S.card ≤
        (2:ℝ)^(-c₀ * S.card)) (v : Fin m → ↥(positions n) → Word A ℓ) :
    Tested (attainable ℓ n m E v) marked (fair A ℓ) (attenuation c₀) := by
  rw [fair_tested_iff]
  intro S hs u
  rcases (fiber (attainable ℓ n m E v) S u).eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity
  · obtain ⟨anchor,small⟩ := count_fiber E v S u h
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr small) (by positivity)).trans
      (count S hs anchor)

end CutOverlaps.Slots
