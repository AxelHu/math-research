import ConditionalPowers.OriginalReturnClock

/-! A finite group label is required to respect composition only on actual
synchronized returns. It can therefore be the component of a return rotation,
even when a partial tuple has no component in the return group. -/

noncomputable section
namespace ConditionalPowers.OriginalReturnWords
open ResonantClocks.Resonance

variable {I : Type*} {A : I → Type*} {d : ∀ i, A i → ℝ}
    {Q : Type*} [Group Q]

structure Label (d : ∀ i, A i → ℝ) (Q : Type*) [Group Q] where
  read : Words A → Q
  prod : ∀ {w v : Words A} {s t : ℝ}, Same d w s → Same d v t →
    read (join w v) = read w * read v

def trivialLabel (d : ∀ i, A i → ℝ) (Q : Type*) [Group Q] : Label d Q :=
  ⟨fun _ => 1, fun _ _ => (one_mul 1).symm⟩

namespace Label
variable (χ : Label d Q)

theorem empty : χ.read (fun _ => []) = 1 := by
  have hs : Same d (fun _ => []) 0 := by
    intro i
    simp [elapsed,ClockReturnWords.wordDelay]
  have he := χ.prod hs hs
  change χ.read (fun _ => []) = χ.read (fun _ => []) * χ.read (fun _ => []) at he
  exact mul_left_cancel (((mul_one _).trans he).symm)

theorem read_power {w : Words A} {s : ℝ} (hw : Same d w s) (n : ℕ) :
    χ.read (power w n) = χ.read w ^ n := by
  induction n with
  | zero => rw [power,χ.empty,pow_zero]
  | succ n ih => rw [power,χ.prod hw (hw.powered n),ih,pow_succ']

theorem correct [Finite Q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Words A, ∀ t : ℝ, 0 ≤ t → Same d w t →
      ∃ v : Words A, ∃ s : ℝ, t ≤ s ∧ s ≤ t+C ∧
        Same d (join w v) s ∧ χ.read (join w v) = 1 := by
  classical
  let P := fun q : Q => fun u : ℝ =>
    0 ≤ u ∧ ∃ v : Words A, Same d v u ∧ q * χ.read v = 1
  obtain ⟨C,hC,h⟩ := bounded_choices P
  refine ⟨C,hC,?_⟩
  intro w t ht hw
  have e : ∃ s, P (χ.read w) s := by
    let n := Nat.card Q - 1
    refine ⟨n*t,by positivity,power w n,hw.powered n,?_⟩
    rw [χ.read_power hw,← pow_succ',show n+1 = Nat.card Q by
      have hp := Nat.card_pos (α := Q)
      unfold n
      omega]
    exact pow_card_eq_one'
  obtain ⟨u,hu,hu',v,hv,hr⟩ := h _ e
  exact ⟨v,t+u,le_add_of_nonneg_right hu',add_le_add le_rfl hu,hw.joined hv,
    (χ.prod hw hv).trans hr⟩

theorem connector [Finite Q] [Fintype I] [Nonempty I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hd : ∀ i a, 0 < d i a) (hc : ∀ i j, Comm d i j) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Words A, ∀ t : ℝ, 0 < t → Window d w t B →
      ∃ v : Words A, ∃ s : ℝ, t ≤ s ∧ s ≤ t+C ∧
        Same d (join w v) s ∧ χ.read (join w v) = 1 := by
  obtain ⟨C,hC,h⟩ := completion hd hc hB
  obtain ⟨D,hD,g⟩ := χ.correct
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro w t ht hw
  obtain ⟨u,s,hs,hs',hu⟩ := h w t ht hw
  obtain ⟨v,z,hz,hz',hv,he⟩ := g _ s (ht.le.trans hs) hu
  rw [join_assoc] at hv he
  exact ⟨join u v,z,hs.trans hz,by linarith,hv,he⟩

end Label
end ConditionalPowers.OriginalReturnWords
