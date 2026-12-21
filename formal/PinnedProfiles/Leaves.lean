import PinnedProfiles.Compression

/-! From label counts to conditional probabilities, allowing arbitrary hidden data on the paths. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I X : Type*} [Fintype I]

theorem leaf_sum (v : I → ℝ) (h : ∀ i, 0 ≤ v i) (s : Finset I) {B : ℝ}
    (hv : ∀ i ∈ s, v i ≤ B) (A : I → Prop) (hs : ∀ i, A i → i ∈ s) :
    (∑ i, if A i then v i else 0) ≤ s.card * B := by
  calc
    _ = ∑ i ∈ univ.filter A, v i := (sum_filter A v).symm
    _ ≤ ∑ i ∈ s, v i := sum_le_sum_of_subset_of_nonneg
      (fun i hi => hs i (mem_filter.mp hi).2) (fun i _ _ => h i)
    _ ≤ ∑ _i ∈ s, B := sum_le_sum hv
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem occupied_mass [Fintype X] (μ : Law X) (f : X → I) (A : X → Prop)
    (s : Finset I) (hs : ∀ x, A x → f x ∈ s) {B : ℝ}
    (hb : ∀ a ∈ s, μ.mass (fun x => f x = a) ≤ B) :
    μ.mass A ≤ s.card * B := by
  refine (μ.mass_mono (B := fun x => f x ∈ s) hs).trans ?_
  rw [← Law.read_mass μ f (fun a => a ∈ s)]
  exact leaf_sum (μ.read f).w (μ.read f).nonneg s hb (fun a => a ∈ s) (fun _ h => h)

namespace Capacity

variable {f : ℕ → Ω → I} {A : Ω → Prop} {good : ℕ → Ω → Prop}
  {J : ℕ} {H : ℕ → ℝ} {D : ℝ} (C : Capacity f A good J H D)

include C

/-- Only the leaf observation of the sampled point has to be finite.
The witness path can live on an entirely different sample space. -/
theorem mass_via_lift [Fintype X] (μ : Law X) (leaf : X → I)
    (S : X → Prop) {B E : ℝ} (hB : 0 ≤ B)
    (hl : ∀ i ∈ reached (f J) (few A good J E), μ.mass (fun x => leaf x = i) ≤ B)
    (hw : ∀ x, S x → ∃ y, few A good J E y ∧ f J y = leaf x) :
    μ.mass S ≤ B * 2 ^ J * (∏ i ∈ range J, H i) * D ^ E := by
  have hs := occupied_mass μ leaf S (reached (f J) (few A good J E))
    (fun x hx => mem_reached.mpr (hw x hx)) hl
  refine hs.trans ((mul_le_mul_of_nonneg_right (C.compress E) hB).trans_eq ?_)
  ring

theorem mass [Fintype Ω] (μ : Law Ω) {B E : ℝ} (hB : 0 ≤ B)
    (hl : ∀ i ∈ reached (f J) (few A good J E), μ.mass (fun x => f J x = i) ≤ B) :
    μ.mass (few A good J E) ≤ B * 2 ^ J * (∏ i ∈ range J, H i) * D ^ E :=
  C.mass_via_lift μ (f J) (few A good J E) hB hl fun x hx => ⟨x,hx,rfl⟩

end Capacity

theorem uniform_mass [Fintype Ω] (μ : Law Ω) {f : ℕ → Ω → I}
    {A : Ω → Prop} {good : ℕ → Ω → Prop} {J : ℕ} {D H B E : ℝ} (hb : 0 ≤ B)
    (hc : Capacity f A good J (fun _ => H) D)
    (hl : ∀ i ∈ reached (f J) (few A good J E), μ.mass (fun x => f J x = i) ≤ B) :
    μ.mass (few A good J E) ≤ B * 2 ^ J * H ^ J * D ^ E := by
  simpa only [prod_const,card_range] using hc.mass μ hb hl

/-- A root label may include both the pin and the noisy target. -/
theorem root_average [Fintype X] [Fintype Ω] (μ : Law Ω) (root : Ω → X)
    (E : Ω → Prop) {B : ℝ}
    (h : ∀ a, 0 < μ.mass (fun x => root x = a) → (μ.fibre root a).mass E ≤ B) :
    μ.mass E ≤ B := by
  rw [← Law.ev_indicator, ← μ.ev_conditional root, ← μ.ev_const B]
  refine μ.ev_mono fun x hx => ?_
  rw [Law.conditional, Law.ev_indicator]
  exact h (root x) (μ.massAt_pos root hx)

theorem root_compression [Fintype X] [Fintype Ω] (μ : Law Ω) (root : Ω → X)
    (f : ℕ → Ω → I) (A : Ω → Prop) (good : ℕ → Ω → Prop)
    {J : ℕ} {H : X → ℕ → ℝ} {W D B E : ℝ} (hB : 0 ≤ B)
    (hc : ∀ a, 0 < μ.mass (fun x => root x = a) →
      Capacity f (fun x => root x = a ∧ A x) good J (H a) D)
    (hw : ∀ a, 0 < μ.mass (fun x => root x = a) → ∏ i ∈ range J, H a i ≤ W)
    (hl : ∀ a, 0 < μ.mass (fun x => root x = a) → ∀ i ∈
        reached (f J) (few (fun x => root x = a ∧ A x) good J E),
      (μ.fibre root a).mass (fun x => f J x = i) ≤ B) :
    μ.mass (few A good J E) ≤ B * 2 ^ J * W * D ^ E := by
  apply root_average μ root
  intro a ha
  have hh := (hc a ha).mass (μ.fibre root a) hB (hl a ha)
  have hd := (hc a ha).d_one
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw a ha)
    (show 0 ≤ B * 2^J by positivity)) (show 0 ≤ D ^ E by positivity))
  rw [← Law.ev_indicator] at hh ⊢
  apply le_trans _ hh
  apply Law.ev_mono
  intro x hx
  have he := (μ.posterior_support ha hx).1
  simp [few,he]

end PinnedProfiles
