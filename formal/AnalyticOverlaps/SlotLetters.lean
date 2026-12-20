import AnalyticOverlaps.SlotLayout

/-! The entire experiment as a function of one word of independent
letters. Each target is then sent to its actual product. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset
open scoped Classical

variable {Λ A C Y Z : Type*} {n K k : ℕ}

def letterAt (r : Packet Λ n K k) : Location n K k → Λ
  | .inl (i,j) => r.1 i j
  | .inr (i,j) => r.2 i j

def readRow (Λ : Type*) (n K k : ℕ) :
    Row Λ (lengthRow n K k) ≃ Packet Λ n K k where
  toFun v := (fun i j => v (layout n K k (.inl (i,j))),
              fun i j => v (layout n K k (.inr (i,j))))
  invFun r j := letterAt r ((layout n K k).symm j)
  left_inv := by
    intro v
    funext j
    obtain ⟨s, rfl⟩ := (layout n K k).surjective j
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases s with ⟨i,j⟩|⟨i,j⟩ <;> rfl
  right_inv := by
    intro r
    apply Prod.ext <;> funext i j <;> simp [letterAt]

variable [Fintype Λ]

theorem readRow_law (p : Λ → ℝ) (n K k : ℕ) :
    push (readRow Λ n K k) (wordLaw p (lengthRow n K k)) = packetLaw p n K k := by
  apply push_equiv
  intro v
  rw [wordLaw, ← Equiv.prod_comp (layout n K k) (fun i => p (v i)),
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  rfl

lemma push_test {X B : Type*} [Fintype X] (f : X → B) (w : X → ℝ) (u : B) :
    push f w u = ∑ x, w x * hit (f x = u) := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = u <;> simp [hit, h]

/-- The exact joint law of the row of products and the guard spellings
when the input consists of independent consecutive letters. -/
theorem letters_joint (π : Row Λ n → A) (p : Λ → ℝ) (K k : ℕ) :
    push (products π ∘ readRow Λ n K k) (wordLaw p (lengthRow n K k)) =
      productLaw π p K k := by
  rw [productLaw_push, ← readRow_law]
  funext v
  let test := fun x : Packet Λ n K k => hit (products π x = v)
  rw [push_test, push_test (products π)]
  exact (push_mean (readRow Λ n K k) (wordLaw p (lengthRow n K k)) test).symm

variable [Nonempty Λ] [Fintype A]
variable {π : Row Λ n → A} {p : Λ → ℝ} {γ : ℝ}
variable {b : A → Y} {c : A → C} {z : ProductPacket Λ A n K k → Z}
    {T : LocalTest A (Row Λ (K*n))}

omit [Nonempty Λ] [Fintype A] in
/-- A local estimate for every prescribed pair of lists of spellings
also applies to lists of the actual products. -/
theorem localBound_of_spellings (hπ : Function.Surjective π) {cost : ℕ → ℝ}
    (hf : ∀ (L : ℕ), 2 ≤ L → L ≤ k → ∀ u v : Row (Row Λ n) L,
      (∀ j, c (π (v j)) = c (π (u j))) →
      prob (wordLaw p ((L-1)*(K*n)))
        (LocalFirst T L (π ∘ u) (π ∘ v) ∘ blocks Λ (L-1) (K*n)) ≤ cost L) :
    LocalBound T (wordLaw p (K*n)) c cost k := by
  let lift (a : A) := (hπ a).choose
  have hlift (a : A) : π (lift a) = a := (hπ a).choose_spec
  apply localBound_of_letters
  intro L hL hfit u v hc
  have hu : π ∘ (lift ∘ u) = u := funext fun j => hlift (u j)
  have hv : π ∘ (lift ∘ v) = v := funext fun j => hlift (v j)
  have h := hf L hL hfit (lift ∘ u) (lift ∘ v)
    (fun j => by simp only [Function.comp_apply, hlift, hc j])
  rwa [hu, hv] at h

/-- Both the one-pair probability input and the row observation use
ordinary words of independent letters in their actual order. -/
theorem letters_entropy (hπ : Function.Surjective π)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : ∀ (L : ℕ), 2 ≤ L → L ≤ k → ∀ u v : Row (Row Λ n) L,
      (∀ j, c (π (v j)) = c (π (u j))) →
      prob (wordLaw p ((L-1)*(K*n)))
        (LocalFirst T L (π ∘ u) (π ∘ v) ∘ blocks Λ (L-1) (K*n)) ≤
        returnCost (γ*K) n L) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (wordLaw p n) (b ∘ π) (c ∘ π) ≤
      entropy (wordLaw p (lengthRow n K k))
        (z ∘ products π ∘ readRow Λ n K k) (report c ∘ products π ∘ readRow Λ n K k) := by
  have h := product_entropy hπ hp hp1 hn hrate he (localBound_of_spellings hπ hf)
  rw [push_entropy, ← letters_joint, push_entropy] at h
  exact h

end AnalyticOverlaps.Slot
