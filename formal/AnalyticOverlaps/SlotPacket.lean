import AnalyticOverlaps.SlotClasses

/-! Section 9. Each guard has K n letters, independently sampled as are
the n-letter targets. The only stochastic premise about the comparisons
concerns one prescribed pair at a time and its own intervening guards. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset

variable {A G C Y Z : Type*} {k n K : ℕ}

def tailRow (r : Row A k) (i : Fin k) :=
  window r i (k - i.val) (by omega)

def tailGuards (g : Row G (k-1)) (i : Fin k) :=
  select (guardIndex i (k - i.val) (by omega)) g

/-- The deterministic consequences of the two endpoint estimates.
No condition is imposed on the unobserved intermediate target pairs. -/
structure LocalEndpoints (T : LocalTest A G) (b : A → Y) (c : A → C)
    (z : Sample A (Row G (k-1)) k → Z) : Prop where
  separated : ∀ (x y : A) (g : Row G 0), c y = c x → b y ≠ b x →
    ¬T 1 (fun _ => x) (fun _ => y) g
  terminal : ∀ (i : Fin k) (r s : Row A k) (g : Row G (k-1)),
    (∀ j, c (s j) = c (r j)) → z (s,g) = z (r,g) →
    (∀ j : Fin k, j < i → s j = r j) → b (s i) ≠ b (r i) →
    T (k - i.val) (tailRow r i) (tailRow s i) (tailGuards g i)

theorem LocalEndpoints.lift {T : LocalTest A G} {b : A → Y} {c : A → C}
    {z : Sample A (Row G (k-1)) k → Z} (he : LocalEndpoints T b c z) :
    Endpoints (liftTest T k) b c z where
  separated := by
    rintro i x y g hc hb ⟨_, h⟩
    exact he.separated x y _ hc hb h
  terminal := by
    intro i r s g hc hz hp hb
    exact ⟨by omega, he.terminal i r s g hc hz hp hb⟩

/-- Raw spellings are retained even if some products coincide. The
observable and both labels may factor through any map of the spellings. -/
abbrev Packet (Λ : Type*) (n K k : ℕ) :=
  Sample (Row Λ n) (Row (Row Λ (K*n)) (k-1)) k

variable {Λ : Type*} {p : Λ → ℝ} {γ : ℝ}

def packetLaw (p : Λ → ℝ) (n K k : ℕ) : Packet Λ n K k → ℝ :=
  law (wordLaw p n) (wordLaw (wordLaw p (K*n)) (k-1)) k

variable [Fintype Λ] [Nonempty Λ]

omit [Nonempty Λ] in
lemma packetLaw_total (hp1 : ∑ a, p a = 1) (n K k : ℕ) :
    ∑ x, packetLaw p n K k x = 1 :=
  law_total (wordLaw_total hp1 n) (wordLaw_total (wordLaw_total hp1 (K*n)) (k-1)) k

variable {b : Row Λ n → Y} {c : Row Λ n → C} {z : Packet Λ n K k → Z}
    {T : LocalTest (Row Λ n) (Row Λ (K*n))}

/-- A uniform ambiguity bound for every actual list and prescribed slot,
given all exact earlier target spellings. -/
theorem packet_ambiguity (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : LocalBound T (wordLaw p (K*n)) c (returnCost (γ*K) n) k)
    (r : Row (Row Λ n) k) (i : Fin k) :
    prob (wordLaw (wordLaw p (K*n)) (k-1)) (Collision c b z r i) ≤ (leastMass p/4)^n := by
  have hq := wordLaw_pos hp (K*n)
  have hq1 := wordLaw_total hp1 (K*n)
  exact collision_small hn (alphabet_one Λ) (leastMass_pos hp) (leastMass_le_one hp hp1)
    hrate (by simp [Row]) (wordLaw_pos hq (k-1)) he.lift (hf.lift hq hq1) r i

/-- Entropy of the observed row conditioned on all coarse labels and all
guard spellings. The error is n log₂(card Λ) / 4ⁿ, uniformly in k. -/
theorem packet_entropy (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : LocalBound T (wordLaw p (K*n)) c (returnCost (γ*K) n) k) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (wordLaw p n) b c ≤
      entropy (packetLaw p n K k) z (report c) := by
  have hq := wordLaw_pos hp (K*n)
  have hq1 := wordLaw_total hp1 (K*n)
  exact entropy_words hp hp1 hn hrate (wordLaw_pos hq (k-1))
    (wordLaw_total hq1 (k-1)) he.lift (hf.lift hq hq1)

end AnalyticOverlaps.Slot
