import HolomorphicOverlaps.PlaneMemory

/-!
# Labels generated simultaneously at all cuts of a trial
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι I : Type*} {U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {p : ℕ → I → I} {R : ℕ → I → ℂ → ℂ} {d k : ℕ → ℕ} {m n M : ℕ} {J : Finset ℕ}
  {c : Coding ι U m} {δ α : ℝ} {μ : ℕ → ℝ}

structure Trial (Ω O : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m) (α δ : ℝ)
    (μ : ℕ → ℝ) (w₀ : I → ℝ) (E : I → Prop) (n : ℕ) (J : Finset ℕ)
    (p : ℕ → I → I) (R : ℕ → I → ℂ → ℂ) (d : ℕ → ℕ) : Prop where
  start : ∃ x, ∀ i, p 0 i = x
  initial : ∃ F : ℂ → ℂ, ∀ i, E i → ∀ z ∈ closure Ω, R 0 i z = F z
  state : ∀ j ≤ n, ∀ i, E i → State O (R j i) δ
  marked : J ⊆ Finset.range n
  positive : ∀ j < n, 0 < d j
  step : ∀ j < n, Change (closure Ω) (closure Ω) φ c α (μ j) w₀ E
    (p j) (p (j+1)) (R j) (R (j+1)) (d j) (j ∈ J)

lemma Trial.known (h : Trial Ω O φ c α δ μ w₀ E n J p R d) (g : Monitor Ω O K φ)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) :
    ∀ j ≤ n, Knows E (p j) (R j) K := by
  intro j hj
  induction j with
  | zero =>
    intro i hi a ha _ z hz
    have hx := subset_closure (g.subset hz)
    obtain ⟨_,hf⟩ := h.initial
    exact (hf i hi z hx).trans (hf a ha z hx).symm
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    exact g.next (h.step j hj) (h.state j hj') (h.state _ hj) hd hs (ih hj')

theorem Trial.labels [Nonempty I] (h : Trial Ω O φ c α δ μ w₀ E n J p R d)
    (g : Monitor Ω O K φ) (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (k : ℕ → ℕ) (M : ℕ) :
    ∃ C : ℕ → Cut I, ∀ j ≤ n, Binning E (p j) (R j) K
      ((1/2 : ℝ)^(g.width M * k j)) (C j) := by
  have hx (j : ℕ) : ∃ C, j ≤ n → Binning E (p j) (R j) K
      ((1/2 : ℝ)^(g.width M * k j)) C := by
    by_cases hj : j ≤ n
    · obtain ⟨C,hC⟩ := (h.known g hd hs j hj).cut
        (show 0 ≤ (1/2 : ℝ)^(g.width M * k j) by positivity)
      exact ⟨C, fun _ => hC⟩
    exact ⟨⟨id,id⟩, fun hl => (hj hl).elim⟩
  choose C hC using hx
  exact ⟨C,hC⟩

end HolomorphicOverlaps.History
