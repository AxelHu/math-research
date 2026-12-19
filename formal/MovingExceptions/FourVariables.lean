import MovingExceptions.MonomialSystems
import MovingExceptions.Profile
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-! The k=3, p=1 example. Its 49 terms are the constant, twenty
positive powers of each x, and yᵢ times the first four powers of x₁. -/
namespace MovingExceptions.FourVariables

open Module Submodule

abbrev Term := Unit ⊕ (Fin 2 × Fin 20) ⊕ (Fin 2 × Fin 4)

def x (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩
def y (i : Fin 2) : Fin 4 := ⟨i.val+2,by omega⟩

def exponents : Term → Fin 4 → Fin 21
  | .inl _, _ => 0
  | .inr (.inl (i,d)), j => if j = x i then ⟨d.val+1,by omega⟩ else 0
  | .inr (.inr (i,d)), j =>
      if j = y i then 1 else if j = 0 then ⟨d.val,by omega⟩ else 0

theorem injective : Function.Injective exponents := by
  have h : ∀ a b : Term, (∀ i, exponents a i = exponents b i) → a = b := by
    decide +kernel
  exact fun a b e => h a b (congrFun e)

noncomputable def family := systemSpan exponents

theorem dim : finrank ℝ family = 49 := by
  have h : Fintype.card Term = finrank ℝ family :=
    linearIndependent_iff_card_eq_finrank_span.mp (mon_independent exponents injective)
  rw [← h]
  simp [Term]

theorem closed : FreezingClosed family := by
  classical
  apply mon_closed
  rintro (u|⟨i,d⟩|⟨i,d⟩) I
  · exact ⟨.inl u,fun j => by simp [exponents]⟩
  · by_cases h : x i ∈ I
    · refine ⟨.inr (.inl (i,d)),fun j => ?_⟩
      by_cases e : j = x i
      · subst j; simp [h]
      · simp [Set.indicator,exponents,e]
    · refine ⟨.inl (),fun j => ?_⟩
      by_cases e : j = x i
      · subst j; simp [exponents,h]
      · simp [Set.indicator,exponents,e]
  · by_cases hy : y i ∈ I
    · by_cases h : (0 : Fin 4) ∈ I
      · refine ⟨.inr (.inr (i,d)),fun j => ?_⟩
        by_cases e : j = y i
        · subst j; simp [hy]
        by_cases z : j = 0
        · subst j; simp [h]
        · simp [Set.indicator,exponents,e,z]
      · refine ⟨.inr (.inr (i,0)),fun j => ?_⟩
        by_cases e : j = y i
        · subst j; simp [exponents,hy]
        by_cases z : j = 0
        · subst j; simp [exponents,h,e]
        · simp [Set.indicator,exponents,e,z]
    · have hn : (0 : Fin 4) ≠ y i := by fin_cases i <;> decide
      by_cases h : (0 : Fin 4) ∈ I ∧ d.val ≠ 0
      · refine ⟨.inr (.inl (0,⟨d.val-1,by omega⟩)),fun j => ?_⟩
        by_cases e : j = y i
        · subst j; simp [exponents,hy,show x 0 = 0 from rfl,Ne.symm hn]
        by_cases z : j = 0
        · subst j
          simp [exponents,h.1,hn,show x 0 = 0 from rfl]
          omega
        · simp [Set.indicator,exponents,e,z,show x 0 = 0 from rfl]
      · refine ⟨.inl (),fun j => ?_⟩
        by_cases e : j = y i
        · subst j; simp [exponents,hy]
        by_cases z : j = 0
        · subst j
          by_cases h₀ : (0 : Fin 4) ∈ I
          · simp [exponents,hn,h₀,not_not.mp (fun hd => h ⟨h₀,hd⟩)]
          · simp [exponents,h₀]
        · simp [Set.indicator,exponents,e,z]

def retained (I : Finset (Fin 4)) :=
  Finset.univ.filter (fun b : Term => ∀ i, (exponents b i).val ≠ 0 → i ∈ I)

def drop (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 4 else if j = 2 then 8 else if j = 3 then 28 else 48

theorem monotone_drop : Monotone drop := by
  intro i j h
  unfold drop
  split_ifs <;> omega

theorem retained_dimension (I : Finset (Fin 4)) :
    finrank ℝ (part family (I : Set (Fin 4))) = (retained I).card := by
  classical
  rw [family,mon_subspace exponents injective]
  apply Fintype.card_of_subtype
  intro b
  simp only [retained,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h _ hi => h _ hi,fun h _ hi => h hi⟩

theorem retained_sizes :
    (∀ I : Finset (Fin 4), drop (4-I.card) + (retained I).card ≤ 49) ∧
    (∀ j : Fin 5, ∃ I : Finset (Fin 4),
      I.card = 4-j.val ∧ drop j.val + (retained I).card = 49) := by
  decide +kernel

theorem size_bound (q : ℕ) (c : Fin q ↪ Fin 4) :
    drop (4-q) + finrank ℝ (part family (Set.range c)) ≤ finrank ℝ family := by
  let I := Finset.univ.image c
  have hI : (I : Set _) = Set.range c := by simp [I]
  have hc : I.card = q := by simp [I,Finset.card_image_of_injective _ c.injective]
  rw [← hI,retained_dimension,dim]
  exact hc ▸ retained_sizes.1 I

theorem attained (j : Fin 5) :
    ∃ I : Finset (Fin 4), I.card = 4-j.val ∧
      drop j.val + finrank ℝ (part family (I : Set _)) = finrank ℝ family := by
  obtain ⟨I,hi,h⟩ := retained_sizes.2 j
  exact ⟨I,hi,by rw [retained_dimension,dim];exact h⟩

theorem charge_eleven : ProfileBound drop 4 3 11 := by
  intro p hp
  have h : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

theorem charge_best {b : ℕ} (h : ProfileBound drop 4 3 b) : b ≤ 11 := by
  have hh := h 1 (by decide)
  change b + 1 ≤ 12 at hh
  omega

theorem quotient_cost :
    (∀ p : Fin 3, 12 ≤ (3-p.val) * (drop (1+p.val) - p.val)) ∧
    (3-0) * (drop (1+0) - 0) = 12 := by
  decide

end MovingExceptions.FourVariables
