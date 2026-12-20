import HolomorphicOverlaps.PlaneCharge

/-!
# The return bound with an absolute initial precision
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι : Type*} {I U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [Fintype ι] [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {p : ℕ → I → I} {R : ℕ → I → ℂ → ℂ} {d s : ℕ → ℕ} {m n M C : ℕ} {J : Finset ℕ}
  {c : Coding ι U m} {δ α σ cost B T : ℝ} {μ : ℕ → ℝ}

lemma Trial.capacity (h : Trial Ω O φ c α δ μ w₀ E n J p R d)
    (g : Monitor Ω O K φ) (clock : Clock n s d) (hs : δ ≤ g.slack) (j : ℕ) (hj : j ≤ n) :
    (views E (R j) K).card ≤ (Fintype.card ι ^ 2)^(s j) := by
  obtain ⟨F,hF⟩ := h.initial
  exact views_card g hs (h.state j hj) fun i hi =>
    h.record g clock i hi (F := F) (hF i hi) j hj

def threshold (η B T : ℝ) (s : ℕ → ℕ) (j : ℕ) : ℝ :=
  2^(-(η*(B^(s j)*T)))

theorem Trial.schedule [Nonempty I] (g : Monitor Ω O K φ)
    (law : ReturnLaw Ω K φ c α σ M cost) (hM : 0 < M)
    (h : Trial Ω O φ c α δ (threshold (1/(2*(g.width M : ℝ))) B T s) w₀ E n J p R d)
    (clock : Clock n s d) (hw : ∀ i, 0 ≤ w₀ i) (ht : (∑ i, w₀ i) = 1)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (hσ : δ ≤ σ)
    (hC : 0 < C) (ha : g.gain * ((Fintype.card ι ^ 2 : ℕ) : ℝ) ≤ 2^C)
    (hB : ((2*g.price : ℕ) : ℝ) ≤ B) (hT : (C:ℝ)*g.width M ≤ T)
    (hf : ∀ i, E i → ∀ x ∈ closure Ω, ‖R n i x - x‖ ≤ (2:ℝ)^(-(2*(B^(s n)*T)))) :
    probability w₀ E ≤ Real.exp (-(J.card * cost) / 2) := by
  have hB' : (2:ℝ) ≤ B := by
    have ht : 2 ≤ 2*g.price := by have := g.price_pos; omega
    exact (show (2:ℝ) ≤ ((2*g.price : ℕ):ℝ) by exact_mod_cast ht).trans hB
  have hB₀ : 0 ≤ B := by linarith
  have hT₀ : 0 ≤ T := (show 0 ≤ (C:ℝ)*g.width M by positivity).trans hT
  let k (j : ℕ) := bits (g.width M) (B^(s j)*T)
  have hcount (j : ℕ) : C * (s j+1) ≤ k j := letters_bits g.width_pos hB' hT
  have hk (j : ℕ) : 0 < k j := lt_of_lt_of_le (by positivity) (hcount j)
  have hu (j : ℕ) (hj : j ≤ n) (v : ℕ) (hv : v ≤ s j) :
      g.gain^v * (views E (R j) K).card ≤ (2:ℝ)^(k j) :=
    letters_budget g.unit ha (h.capacity g clock hs j hj) hv (hcount j)
  refine h.integer g law hw ht hd hs hσ hM (fun j _ => hk j) ?_ ?_ ?_
    (fun j _ => bits_read (hk j)) ?_
  · intro j hj
    simpa only [pow_zero,one_mul] using hu j hj.le 0 (Nat.zero_le _)
  · intro j hj
    apply hu (j+1) hj
    rw [clock.advance j hj]
    omega
  · intro j hj
    apply bits_advance g.width_pos (by positivity) hB
    rw [clock.advance j hj, pow_add]
    ring
  · intro i hi x hx
    exact (hf i hi x hx).trans (bits_terminal g.width_pos (by positivity))

end HolomorphicOverlaps.History
