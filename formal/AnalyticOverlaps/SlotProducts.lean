import AnalyticOverlaps.SlotPush

/-! True targets can be the distinct products themselves. The surjection
π sends each spelling to its product. Neither freeness nor an arbitrary
choice of a preferred spelling is needed. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset

variable {Λ A C Y Z : Type*} {n K k : ℕ}
variable [Fintype Λ] [Nonempty Λ] [Fintype A]
variable {π : Row Λ n → A} {p : Λ → ℝ} {γ : ℝ}

abbrev ProductPacket (Λ A : Type*) (n K k : ℕ) :=
  Sample A (Row (Row Λ (K*n)) (k-1)) k

def productLaw (π : Row Λ n → A) (p : Λ → ℝ) (K k : ℕ) :
    ProductPacket Λ A n K k → ℝ :=
  law (push π (wordLaw p n)) (wordLaw (wordLaw p (K*n)) (k-1)) k

omit [Nonempty Λ] [Fintype A] in
lemma productLaw_push (π : Row Λ n → A) (p : Λ → ℝ) (K k : ℕ) :
    productLaw π p K k = push (products π) (packetLaw p n K k) :=
  (push_joint π (wordLaw p n) (wordLaw (wordLaw p (K*n)) (k-1)) k).symm

omit [Nonempty Λ] in
lemma productLaw_total (π : Row Λ n → A) (hp1 : ∑ a, p a = 1) (K k : ℕ) :
    ∑ x, productLaw π p K k x = 1 := by
  rw [productLaw_push]
  exact push_total _ (packetLaw_total hp1 n K k)

omit [Nonempty Λ] in
lemma product_count (hπ : Function.Surjective π) :
    (Fintype.card A : ℝ) ≤ (Fintype.card Λ : ℝ)^n := by
  have h := Fintype.card_le_of_surjective π hπ
  simp only [Row, Fintype.card_fun, Fintype.card_fin] at h
  exact_mod_cast h

omit [Fintype A] in
lemma product_min (hπ : Function.Surjective π) (hp : ∀ a, 0 < p a) (a : A) :
    (leastMass p)^n ≤ push π (wordLaw p n) a :=
  push_min (wordLaw_pos hp n) (wordLaw_min (leastMass_pos hp).le (leastMass_le p) n) hπ a

variable {b : A → Y} {c : A → C} {z : ProductPacket Λ A n K k → Z}
    {T : LocalTest A (Row Λ (K*n))}

theorem product_class_price (hπ : Function.Surjective π)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) {x : A} (hx : Ambiguous b c x) :
    (leastMass p)^n ≤ classEntropy (push π (wordLaw p n)) b c x :=
  nontrivial_class (push_pos (wordLaw_pos hp n) hπ)
    (push_total π (wordLaw_total hp1 n)) (pow_pos (leastMass_pos hp) n).le (product_min hπ hp) hx

theorem product_ambiguity (hπ : Function.Surjective π)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : LocalBound T (wordLaw p (K*n)) c (returnCost (γ*K) n) k)
    (r : Row A k) (i : Fin k) :
    prob (wordLaw (wordLaw p (K*n)) (k-1)) (Collision c b z r i) ≤ (leastMass p/4)^n := by
  have hq := wordLaw_pos hp (K*n)
  have hq1 := wordLaw_total hp1 (K*n)
  exact collision_small hn (alphabet_one Λ) (leastMass_pos hp) (leastMass_le_one hp hp1)
    hrate (product_count hπ) (wordLaw_pos hq (k-1)) he.lift (hf.lift hq hq1) r i

/-- The posterior entropy when the exact earlier products are revealed.
The earlier target spellings need not be revealed. -/
theorem product_posterior (hπ : Function.Surjective π)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : LocalBound T (wordLaw p (K*n)) c (returnCost (γ*K) n) k)
    (i : Fin k) :
    entropy (productLaw π p K k) (b ∘ target i) (view c z i.val) ≤
      relativeLoss (Fintype.card Λ) n * entropy (push π (wordLaw p n)) b c := by
  have hq := wordLaw_pos hp (K*n)
  have hq1 := wordLaw_total hp1 (K*n)
  exact posterior_of_first_return hn (alphabet_one Λ) (leastMass_pos hp)
    (leastMass_le_one hp hp1) hrate (product_count hπ) (push_pos (wordLaw_pos hp n) hπ)
    (push_total π (wordLaw_total hp1 n)) (product_min hπ hp)
    (wordLaw_pos hq (k-1)) (wordLaw_total hq1 (k-1)) he.lift (hf.lift hq hq1) i

/-- The full row lower bound, with target products sampled according
to their accumulated masses and with all guard spellings public. -/
theorem product_entropy (hπ : Function.Surjective π)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : LocalBound T (wordLaw p (K*n)) c (returnCost (γ*K) n) k) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (push π (wordLaw p n)) b c ≤
      entropy (productLaw π p K k) z (report c) :=
  combine_posteriors (push_pos (wordLaw_pos hp n) hπ)
    (push_total π (wordLaw_total hp1 n))
    (wordLaw_pos (wordLaw_pos hp (K*n)) (k-1))
    (wordLaw_total (wordLaw_total hp1 (K*n)) (k-1))
    (product_posterior hπ hp hp1 hn hrate he hf)

end AnalyticOverlaps.Slot
