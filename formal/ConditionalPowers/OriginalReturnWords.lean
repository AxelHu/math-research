import ConditionalPowers.ClockReturnWords
import ResonantClocks.Resonance

/-! Exact returns in a commensurability class. The empty word is useful for
connectors. All words used as similarity letters will have positive duration. -/

noncomputable section
namespace ConditionalPowers.OriginalReturnWords
open ResonantClocks.Resonance ClockReturnWords

variable {I : Type*} {A : I → Type*}

abbrev Words (A : I → Type*) := ∀ i, List (A i)

def join (w v : Words A) : Words A := fun i => w i ++ v i
def elapsed (d : ∀ i, A i → ℝ) (w : Words A) (i : I) : ℝ := wordDelay d i (w i)
def Same (d : ∀ i, A i → ℝ) (w : Words A) (t : ℝ) : Prop := ∀ i, elapsed d w i = t

def power (w : Words A) : ℕ → Words A
  | 0 => fun _ => []
  | n+1 => join w (power w n)

theorem join_assoc (w u v : Words A) :
    join (join w u) v = join w (join u v) := by
  funext i
  simp [join]

theorem elapsed_join (d : ∀ i, A i → ℝ) (w v : Words A) (i : I) :
    elapsed d (join w v) i = elapsed d w i + elapsed d v i := by
  simp [elapsed, join, wordDelay]

theorem elapsed_power (d : ∀ i, A i → ℝ) (w : Words A) (i : I) (n : ℕ) :
    elapsed d (power w n) i = n * elapsed d w i := by
  induction n with
  | zero => simp [elapsed, power, wordDelay]
  | succ n ih => rw [power, elapsed_join, ih, Nat.cast_succ]; ring

variable {d : ∀ i, A i → ℝ} {w v : Words A} {s t : ℝ}

theorem Same.joined (hw : Same d w s) (hv : Same d v t) :
    Same d (join w v) (s+t) := by
  intro i
  rw [elapsed_join, hw, hv]

theorem Same.powered (hw : Same d w s) (n : ℕ) :
    Same d (power w n) (n*s) := by
  intro i
  rw [elapsed_power, hw]

/-- For a class with at least two arms, the clock is a consequence
of the original cross-ratio definition of the class. -/
theorem common_clock [Fintype I] [Nonempty I] [Nontrivial I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hd : ∀ i a, 0 < d i a) (hc : ∀ i j, Comm d i j) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i a, ∃ n : ℕ, d i a = n * τ := by
  classical
  let ℓ : (Σ i, A i) → ℝ := fun x => d x.1 x.2
  have pos : ∀ x, 0 < ℓ x := fun x => hd _ _
  have all : ∀ x y, Ratio (ℓ x) (ℓ y) := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i = j
    · subst j
      obtain ⟨l,hl⟩ := exists_ne i
      let c := Classical.choice (inferInstance : Nonempty (A l))
      have h := (hc i l).resolve_left (Ne.symm hl)
      exact (h a c).trans (h b c).symm
    · exact (hc i j).resolve_left e a b
  let i := Classical.choice (inferInstance : Nonempty I)
  letI : Nonempty (Σ i, A i) := ⟨⟨i,Classical.choice (inferInstance : Nonempty (A i))⟩⟩
  obtain ⟨τ,hτ,h,_⟩ := (cross_iff_clock ℓ ℓ pos pos).mp all
  refine ⟨τ,hτ,fun i a => ?_⟩
  obtain ⟨n,_,hn⟩ := h ⟨i,a⟩
  exact ⟨n,hn⟩

theorem ticks {τ : ℝ} (hc : ∀ i a, ∃ n : ℕ, d i a = n * τ)
    (w : Words A) (i : I) : ∃ n : ℕ, elapsed d w i = n * τ := by
  unfold elapsed wordDelay
  induction w i with
  | nil => exact ⟨0, by simp⟩
  | cons a v ih =>
    obtain ⟨m,hm⟩ := hc i a
    obtain ⟨n,hn⟩ := ih
    exact ⟨m+n, by simp only [List.map_cons, List.sum_cons, hm, hn, Nat.cast_add, add_mul]⟩

/-- Individual powers complete a given tuple to one exact common duration. -/
theorem complete [Fintype I] {τ : ℝ} (hτ : 0 < τ)
    (hc : ∀ i a, ∃ n : ℕ, d i a = n * τ) (hw : ∀ i, 0 < elapsed d w i) :
    ∃ v : Words A, ∃ s : ℝ, 0 < s ∧ Same d (join w v) s := by
  choose n hn using ticks hc w
  have hp : ∀ i, 0 < n i := by
    intro i
    by_contra! e
    have h := hw i
    rw [hn, Nat.eq_zero_of_le_zero e, Nat.cast_zero, zero_mul] at h
    exact lt_irrefl _ h
  obtain ⟨D,hD,k,hk,he⟩ := synchronized n hp
  refine ⟨fun i => power w (k i-1) i, D*τ, by positivity, fun i => ?_⟩
  rw [elapsed_join]
  change elapsed d w i + elapsed d (power w (k i-1)) i = _
  rw [elapsed_power, hn, ← he i, Nat.cast_mul, Nat.cast_sub (hk i), Nat.cast_one]
  ring

end ConditionalPowers.OriginalReturnWords
