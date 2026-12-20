import HolomorphicOverlaps.PlaneRounding

/-!
# Reading the accumulated pair of positive words

A letter list acts from its first letter inward in the evaluation order.
An inner block is therefore prepended to the lists of the previous cut.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Field Set

structure Clock (n : ℕ) (s d : ℕ → ℕ) : Prop where
  zero : s 0 = 0
  advance : ∀ j < n, s (j+1) = s j + d j

def Written {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (t : ℕ) (F Q : ℂ → ℂ) : Prop :=
  ∃ w v : List ι, w.length = t ∧ v.length = t ∧
    ∀ z ∈ closure Ω, F (word φ w z) = word φ v (Q z)

variable {ι I : Type*} {U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  {F P Q : ℂ → ℂ} {n t ℓ : ℕ} {s d : ℕ → ℕ}

lemma Written.add (h : Written Ω φ t F P) (g : Monitor Ω O K φ)
    (h' : Written Ω φ ℓ P Q) : Written Ω φ (t+ℓ) F Q := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨w,v,hw,hv,he'⟩ := h'
  refine ⟨w ++ a,v ++ b,?_,?_,?_⟩
  · simp [hw,ha,Nat.add_comm]
  · simp [hv,hb,Nat.add_comm]
  intro z hz
  have hg (i : ι) : MapsTo (φ i) (closure Ω) (closure Ω) :=
    fun _ hy => subset_closure (g.domain.inside i (g.domain.contains hy))
  have h' := he _ (word_maps hg w hz)
  rw [he' z hz] at h'
  simpa only [word_append, Function.comp_apply] using h'

variable [Fintype I] [DecidableEq I] [DecidableEq U]
  {w₀ : I → ℝ} {E : I → Prop} {p : ℕ → I → I} {R : ℕ → I → ℂ → ℂ}
  {m : ℕ} {J : Finset ℕ} {c : Coding ι U m} {δ α : ℝ} {μ : ℕ → ℝ}

lemma Trial.record (h : Trial Ω O φ c α δ μ w₀ E n J p R d)
    (g : Monitor Ω O K φ) (clock : Clock n s d)
    (i : I) (hi : E i) (start : ∀ z ∈ closure Ω, R 0 i z = F z) :
    ∀ j ≤ n, Written Ω φ (s j) F (R j i) := by
  intro j hj
  induction j with
  | zero =>
    rw [clock.zero]
    exact ⟨[], [], rfl, rfl, fun z hz => (start z hz).symm⟩
  | succ j ih =>
    rw [clock.advance j hj]
    apply (ih (Nat.le_of_succ_le hj)).add g
    cases h.step j hj with
    | other _ _ he =>
      obtain ⟨w,v,hw,hv,hx⟩ := he i hi i hi rfl
      exact ⟨w,v,hw,hv,fun z hz => (hx z hz).1⟩
    | marked u _ hl he _ =>
      have hd := (c.length (u.symbol i)).trans hl
      exact ⟨_,_,hd,hd,he i hi⟩

end HolomorphicOverlaps.History
