import ConditionalPowers.OriginalReturnWords

/-! There are only finitely many residual vectors after first crossings.
For each attainable vector choose one completion. Subtracting the same
number of ticks on every arm does not change which suffixes synchronize.
This gives a uniform bound without constructing a graph of counters. -/

noncomputable section
namespace ConditionalPowers.OriginalReturnWords
open ResonantClocks.Resonance

variable {I : Type*} {A : I → Type*} {d : ∀ i, A i → ℝ} {B τ : ℝ}

theorem bounded_choices {α : Type*} [Finite α] (P : α → ℝ → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : α, (∃ t, P a t) → ∃ t ≤ C, P a t := by
  classical
  have h : ∀ a, ∃ t, (∃ s, P a s) → P a t := by
    intro a
    by_cases ha : ∃ t, P a t
    · exact ⟨_, fun _ => ha.choose_spec⟩
    · exact ⟨0, fun e => (ha e).elim⟩
  choose t ht using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range t
  exact ⟨max 0 C, le_max_left _ _, fun a ha =>
    ⟨t a, (hC (Set.mem_range_self a)).trans (le_max_right _ _), ht a ha⟩⟩

def Window (d : ∀ i, A i → ℝ) (w : Words A) (t B : ℝ) : Prop :=
  ∀ i, t ≤ elapsed d w i ∧ elapsed d w i ≤ t+B

theorem residual {w : Words A} {t : ℝ} (hτ : 0 < τ)
    (hc : ∀ i a, ∃ n : ℕ, d i a = n * τ) (ht : 0 < t) (hw : Window d w t B) :
    ∃ a : ℝ, a ≤ t ∧ ∃ r : I → Fin (⌈B/τ⌉₊+2), ∀ i,
      elapsed d w i = a + (r i).val * τ := by
  let n := ⌊t/τ⌋₊
  let m := ⌈B/τ⌉₊
  have hn : (n:ℝ)*τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity))
  have hn' : t < ((n:ℝ)+1)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have hm : B ≤ (m:ℝ)*τ := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  choose p hp using ticks hc w
  have lo (i) : n ≤ p i := by
    have le := hn.trans (hw i).1
    rw [hp] at le
    exact_mod_cast (le_of_mul_le_mul_right le hτ)
  have hi (i) : p i - n < m+2 := by
    have hh : (p i : ℝ)*τ < ((n:ℝ)+m+1)*τ := by linarith [(hw i).2,hp i]
    have e : p i < n+m+1 := by exact_mod_cast (lt_of_mul_lt_mul_right hh hτ.le)
    omega
  refine ⟨n*τ,hn,fun i => ⟨p i-n, hi i⟩,fun i => ?_⟩
  rw [hp, Nat.cast_sub (lo i)]
  ring

theorem lattice_completion [Fintype I] [Nonempty I] (hτ : 0 < τ)
    (hc : ∀ i a, ∃ n : ℕ, d i a = n * τ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Words A) (t : ℝ), 0 < t → Window d w t B →
      ∃ v : Words A, ∃ s : ℝ, t ≤ s ∧ s ≤ t+C ∧ Same d (join w v) s := by
  classical
  let P := fun (r : I → Fin (⌈B/τ⌉₊+2)) (s : ℝ) =>
    ∃ v : Words A, ∀ i, (r i).val * τ + elapsed d v i = s
  obtain ⟨C,hC,h⟩ := bounded_choices P
  refine ⟨C,hC,?_⟩
  intro w t ht hw
  obtain ⟨a,ha,r,hr⟩ := residual hτ hc ht hw
  obtain ⟨u,s,_,hs⟩ := complete hτ hc (fun i => ht.trans_le (hw i).1)
  have he : ∃ s, P r s := by
    refine ⟨s-a,u,fun i => ?_⟩
    have hi := hs i
    rw [elapsed_join, hr] at hi
    linarith
  obtain ⟨s',hs',v,hv⟩ := h r he
  have hs'' : Same d (join w v) (a+s') := by
    intro i
    rw [elapsed_join,hr,add_assoc,hv]
  refine ⟨v,a+s',?_,add_le_add ha hs',hs''⟩
  let i := Classical.choice (inferInstance : Nonempty I)
  obtain ⟨n,hn⟩ := ticks hc v i
  rw [← hs'' i,elapsed_join,hn]
  exact (hw i).1.trans (le_add_of_nonneg_right (by positivity))

theorem completion [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hd : ∀ i a, 0 < d i a) (hc : ∀ i j, Comm d i j) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Words A) (t : ℝ), 0 < t → Window d w t B →
      ∃ v : Words A, ∃ s : ℝ, t ≤ s ∧ s ≤ t+C ∧ Same d (join w v) s := by
  cases subsingleton_or_nontrivial I with
  | inr h =>
    obtain ⟨τ,hτ,he⟩ := common_clock hd hc
    exact lattice_completion hτ he B
  | inl h =>
    let i := Classical.choice (inferInstance : Nonempty I)
    refine ⟨B,hB,fun w t _ hw =>
      ⟨fun _ => [],elapsed d w i,(hw i).1,(hw i).2,fun j => ?_⟩⟩
    rw [Subsingleton.elim j i]
    simp [elapsed,join,ClockReturnWords.wordDelay]

end ConditionalPowers.OriginalReturnWords
