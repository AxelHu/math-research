module

public import PriceDescent.FullRows
public import PricePolar.Differences

/-! Unions of complete assignment classes. Support matters at zero,
and exact column sums can be recovered whenever all are below q. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar.Full

open PhasePrices.Witt PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p a : ℕ} [hp : Fact p.Prime] {w : I → ℕ}

/-- Column totals for an assignment of the given rows. -/
def column (p : ℕ) (w : I → ℕ) (u : I → J) (j : J) : ℕ :=
  ∑ i, if u i = j then p ^ w i else 0

def Closed (K : Type*) [Field K] (p : ℕ) (w : I → ℕ) (s : Finset (I → J)) : Prop :=
  ∀ u ∈ s, ∀ v, (∀ j, ExponentsEq K (column p w u j) (column p w v j)) → v ∈ s

/-- Summing a closed collection of assignment classes preserves locality. -/
theorem family_local [CharP K p] {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (ha : Fintype.card K = p^a) (hw : ∀ i, w i < a)
    (s : Finset (I → J)) (hc : Closed K p w s) (φ : K →+ A) :
    Local (joint (coord K)) (fun x => φ (∑ u ∈ s, term p w u x)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨u,hu⟩
    · exact ⟨0,fun _ => by simp [h]⟩
    let r := univ.filter (Fits K p w (column p w u))
    have hr : r ⊆ s := by
      intro v hv
      exact hc u hu v (fun j z => ((mem_filter.mp hv).2 j z).symm)
    have ht : s \ r ⊂ s := by
      refine ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hu)).2 ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
    have hcl : Closed K p w (s \ r) := by
      intro v hv y hy
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨hc v hv y hy,fun h => hv' ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,fun j z => (hy j z).trans ((mem_filter.mp h).2 j z)⟩
    have eq (x : J → I → K) :
        φ (∑ v ∈ s, term p w v x) =
          φ (∑ v ∈ s \ r, term p w v x) + φ (slice p w (column p w u) x) := by
      rw [← sum_sdiff hr,map_add]
      rfl
    rw [funext eq]
    exact (ih _ ht hcl).add (slice_local ha hw (column p w u) φ)

omit [Fintype J] in
theorem column_pos (w : I → ℕ) (u : I → J) (j : J) :
    0 < column p w u j ↔ ∃ i, u i = j := by
  constructor
  · intro h
    by_contra! hn
    simp [column,hn] at h
  · rintro ⟨i,hi⟩
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i,mem_univ _,by rw [ite_eq_left hi]; exact pow_pos hp.out.pos _⟩

omit hp in
theorem column_total (w : I → ℕ) (u : I → J) :
    (∑ j, column p w u j) = ∑ i, p ^ w i := by
  unfold column
  rw [sum_comm]
  simp

variable {u v : I → Bool × J}

omit [Fintype K] [Fintype J] in
theorem onto_of_equal (hu : Function.Surjective (fun i => (u i).2))
    (he : ∀ j, ExponentsEq K (column p w u j) (column p w v j)) :
    Function.Surjective (fun i => (v i).2) := by
  intro j
  obtain ⟨i,hi⟩ := hu j
  have hp' := (column_pos (p := p) w u (u i)).mpr ⟨i,rfl⟩
  have hv := Nat.pos_of_ne_zero (mt (he (u i)).zero.mpr hp'.ne')
  obtain ⟨t,ht⟩ := (column_pos _ _ _).mp hv
  exact ⟨t,(congrArg Prod.snd ht).trans hi⟩

omit [Field K] in
/-- When the total weight is small, every occupied argument forces an
upper bound on the weight that can remain in any other argument. -/
theorem column_lt (ht : (∑ i, p ^ w i) + 2 ≤ Fintype.card K + Fintype.card J)
    (hu : Function.Surjective (fun i => (u i).2)) (t : Bool × J) :
    column p w u t < Fintype.card K := by
  let cost := fun j : J => ∑ b, column p w u (b,j)
  have hc (j : J) : 1 ≤ cost j := by
    obtain ⟨i,hi⟩ := hu j
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨(u i).1,mem_univ _,by
      apply (column_pos w u _).mpr
      exact ⟨i,Prod.ext rfl hi⟩⟩
  have hs : (∑ j, cost j) = ∑ i, p ^ w i := by
    rw [← column_total w u,Fintype.sum_prod_type,sum_comm]
  have hlo : Fintype.card J - 1 ≤ ∑ j ∈ univ.erase t.2, cost j := by
    have h := sum_le_sum (s := univ.erase t.2) (fun j _ => hc j)
    simpa [card_erase_of_mem (mem_univ _)] using h
  have hle : column p w u t ≤ cost t.2 :=
    single_le_sum (f := fun b => column p w u (b,t.2))
      (fun _ _ => Nat.zero_le _) (mem_univ t.1)
  rw [← sum_erase_add _ _ (mem_univ t.2)] at hs
  omega

omit hp in
theorem second_weight (w : I → ℕ) (u : I → Bool × J) :
    (∑ j, column p w u (true,j)) =
      ∑ i, if (u i).1 then p ^ w i else 0 := by
  unfold column
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rcases hu : u i with ⟨b,j⟩
  cases b <;> simp

/-- Exactly one y-letter of weight one, and every argument appears. -/
def assignments (p : ℕ) (w : I → ℕ) (J : Type*) [Fintype J] : Finset (I → Bool × J) :=
  univ.filter fun u => Function.Surjective (fun i => (u i).2) ∧
    (∑ i, if (u i).1 then p ^ w i else 0) = 1

theorem assignments_closed
    (ht : (∑ i, p ^ w i) + 2 ≤ Fintype.card K + Fintype.card J) :
    Closed K p w (assignments p w J) := by
  intro u hu v he
  obtain ⟨hu,hw⟩ := (mem_filter.mp hu).2
  have hv := onto_of_equal hu he
  refine mem_filter.mpr ⟨mem_univ _,hv,?_⟩
  rw [← second_weight,← hw,← second_weight]
  exact sum_congr rfl fun j _ =>
    (small_exponents (column_lt ht hu (true,j)) (column_lt ht hv (true,j)) (he _)).symm

end PhasePrices.Polar.Full
