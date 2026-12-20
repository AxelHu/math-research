import HolomorphicOverlaps.PlaneQuotient
import AnalyticOverlaps.FieldProgram

/-!
# Padding without any real-axis requirement

The walking and padding arguments of AnalyticOverlaps.FieldWalk and
FieldPad are stated here for injective self-maps only. We use their
definitions of Walk, expanded and Padded throughout.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ} {ε : ℝ}
variable {x y : ℂ} {p q : List ι} {A : ℂ → ℂ} {s : List (ℂ → ℂ)}

lemma walk_positive (hφ : ∀ i, MapsTo (φ i) Ω Ω) (p : List ι) (hx : x ∈ Ω) :
    Walk Ω φ (forwardLetters p) x (word φ p x) := by
  induction p generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i p ih =>
    exact ⟨hx, fun h => Bool.noConfusion h, ih (hφ i hx)⟩

lemma walk_inverse (hφ : ∀ i, MapsTo (φ i) Ω Ω) (hi : ∀ i, InjOn (φ i) Ω)
    (p : List ι) (hx : x ∈ Ω) : Walk Ω φ (inverseLetters p) (word φ p x) x := by
  induction p generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i p ih =>
    rw [inverseLetters, List.reverse_cons, List.map_append, word, Function.comp_apply]
    apply (ih (hφ i hx)).append
    refine ⟨hφ i hx, fun _ => mem_image_of_mem _ hx, ?_⟩
    simp [directed, Walk, (hi i).leftInvOn_invFunOn hx, hx]

lemma walk_ratio (hφ : ∀ i, MapsTo (φ i) Ω Ω) (hi : ∀ i, InjOn (φ i) Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (he : word φ p y = word φ q x) :
    Walk Ω φ (expanded p q) x y := by
  have hh := walk_inverse hφ hi p hy
  rw [he] at hh
  exact (walk_positive hφ q hx).append hh

theorem pad_one (h : Letter Ω φ K ε A) (hk : K ⊆ Ω)
    (hφ : ∀ i, MapsTo (φ i) Ω Ω) (hi : ∀ i, InjOn (φ i) Ω) (i : ι) :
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
    h₁, h₂, fun z hz => walk_ratio hφ hi (hk hz) (hm hz) (h₁ z hz),
    fun z hz => walk_ratio hφ hi (hk hz) (hm' hz) (h₂ z hz)⟩

theorem pad_all (h : ∀ A ∈ s, Letter Ω φ K ε A) (hk : K ⊆ Ω)
    (hφ : ∀ i, MapsTo (φ i) Ω Ω) (hi : ∀ i, InjOn (φ i) Ω) (i : ι) :
    ∀ᶠ m : ℕ in atTop, ∀ A ∈ s, ∃ p q B, Padded Ω φ K ε m A p q B := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h₁ := pad_one (h a List.mem_cons_self) hk hφ hi i
    have h₂ := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    filter_upwards [h₁, h₂] with m hm hm' A hA
    rcases List.mem_cons.mp hA with rfl | hs
    · exact hm
    · exact hm' A hs

end HolomorphicOverlaps
