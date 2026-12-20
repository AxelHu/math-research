import AnalyticOverlaps.FieldWalk

/-!
# One common length for a finite family of comparisons

Adding the same outer positive word preserves the branch equations.
Both original-letter walks, including all inverse-letter domains, are
then reconstructed from these equations.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ} {ε κ : ℝ}
variable {A B : ℂ → ℂ} {m : ℕ} {s : List (ℂ → ℂ)}

structure Padded (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ) (ε : ℝ)
    (m : ℕ) (A : ℂ → ℂ) (p q : List ι) (B : ℂ → ℂ) : Prop where
  denominator : p.length = m
  numerator : q.length = m
  analytic : AnalyticOnNhd ℂ A K
  reverse : AnalyticOnNhd ℂ B K
  injective : InjOn A K
  injectiveRev : InjOn B K
  left : LeftInvOn B A K
  right : LeftInvOn A B K
  small : ∀ z ∈ K, ‖A z - z‖ ≤ ε
  smallRev : ∀ z ∈ K, ‖B z - z‖ ≤ ε
  identity : ∀ z ∈ K, word φ p (A z) = word φ q z
  identityRev : ∀ z ∈ K, word φ q (B z) = word φ p z
  walk : ∀ z ∈ K, Walk Ω φ (expanded p q) z (A z)
  walkRev : ∀ z ∈ K, Walk Ω φ (expanded q p) z (B z)

theorem Letter.pad (h : Letter Ω φ K ε A) (hk : K ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω) (i : ι) :
    ∀ᶠ m : ℕ in atTop, ∃ p q B, Padded Ω φ K ε m A p q B := by
  obtain ⟨p, q, B, hlen, ha, hb, hm, hm', hl, hr, he, he', hs, hs'⟩ := h.data
  filter_upwards [eventually_ge_atTop p.length] with m hlarge
  let u := List.replicate (m - p.length) i
  have h₁ (z : ℂ) (hz : z ∈ K) :
      word φ (p ++ u) (A z) = word φ (q ++ u) z := by
    rw [word_append, word_append, Function.comp_apply, Function.comp_apply, he _ hz]
  have h₂ (z : ℂ) (hz : z ∈ K) :
      word φ (q ++ u) (B z) = word φ (p ++ u) z := by
    rw [word_append, word_append, Function.comp_apply, Function.comp_apply, he' _ hz]
  have hu : u.length = m - p.length := List.length_replicate
  exact ⟨p ++ u, q ++ u, B, by rw [List.length_append, hu]; omega,
    by rw [List.length_append, hu]; omega, ha, hb, hl.injOn, hr.injOn, hl, hr, hs, hs',
    h₁, h₂, fun z hz => expanded_walk hφ hi (hk hz) (hm hz) (h₁ z hz),
    fun z hz => expanded_walk hφ hi (hk hz) (hm' hz) (h₂ z hz)⟩

theorem pad_finite (h : ∀ A ∈ s, Letter Ω φ K ε A) (hk : K ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω) (i : ι) :
    ∀ᶠ m : ℕ in atTop, ∀ A ∈ s, ∃ p q B, Padded Ω φ K ε m A p q B := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h₁ := (h a List.mem_cons_self).pad hk hφ hi i
    have h₂ := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    filter_upwards [h₁, h₂] with m hm hm' A hA
    rcases List.mem_cons.mp hA with rfl | hs
    · exact hm
    · exact hm' A hs

end AnalyticOverlaps.Field
