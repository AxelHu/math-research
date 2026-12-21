import TrigonometricGaps.PairCriterion
import TrigonometricGaps.Progression

/-!
A prescribed minimum gap and an upper cutoff force an extremizer to
be the final arithmetic progression. The step threshold is sharp.
-/

noncomputable section

namespace TrigonometricGaps.Progression

variable {K : ℕ} {a h : ℝ}

def freq (K : ℕ) (a h : ℝ) (i : Fin (K+1)) : ℝ := a + i.val * h

theorem indices (i : Fin (K+1)) :
    (i.val : ℝ) + i.rev.val = K := by
  exact_mod_cast (show i.val + i.rev.val = K by rw [Fin.val_rev]; omega)

theorem freq_pair (a h : ℝ) (i : Fin (K+1)) :
    freq K a h i + freq K a h i.rev = 2 * a + K * h := by
  unfold freq
  rw [← indices i]
  ring

theorem increasing (K : ℕ) (a : ℝ) (hh : 0 < h) : StrictMono (freq K a h) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast (show i.val < j.val from hij) : (i.val : ℝ) < j.val) hh) _

/-- The short-step formula and precisely when it ceases to apply. -/
theorem value (K : ℕ) (ha : 0 < a) (hh : 0 < h) :
    ((K : ℝ)+1)/(2*a+K*h) ≤ Dual.M (freq K a h) ∧
    (Dual.M (freq K a h) = ((K : ℝ)+1)/(2*a+K*h) ↔ K = 0 ∨ h ≤ 2*a) := by
  have hp (i : Fin (K+1)) : 0 < freq K a h i := by unfold freq; positivity
  have hv := Pairs.estimate (increasing K a hh) hp (L := 2*a+K*h)
    (fun i => (freq_pair a h i).le)
  rw [Nat.cast_add,Nat.cast_one] at hv
  refine ⟨hv.1,?_,?_⟩
  · intro he
    by_cases hk : K = 0
    · exact Or.inl hk
    right
    have hu := (Dual.half_period_bounds hp 0).1
    rw [he, show freq K a h 0 = a by simp [freq], div_le_div_iff₀
      (by positivity) (by positivity)] at hu
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < K by positivity)
    linarith
  · rintro (rfl|hl)
    · have hz := (Dual.half_period_bounds hp 0).2
      apply le_antisymm _ hv.1
      simpa [freq] using hz
    · exact hv.2.mpr ⟨freq_pair a h,good ha hh hl⟩

theorem separated {f : Fin (K+1) → ℝ} {B : ℝ} (hp : ∀ i, 0 < f i)
    (hh : 0 < h) (hg : ∀ i : Fin K, f i.castSucc + h ≤ f i.succ)
    (hb : f (Fin.last K) ≤ B) :
    ((K : ℝ)+1)/(2*B-K*h) ≤ Dual.M f ∧
    (Dual.M f = ((K : ℝ)+1)/(2*B-K*h) ↔
      f = freq K (B-K*h) h ∧ (K = 0 ∨ h ≤ 2*(B-K*h))) := by
  have hm : Monotone (fun i => f i - (i.val : ℝ)*h) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith [hg i]
  have ht : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i => by linarith [hg i]
  have hu (i : Fin (K+1)) : f i ≤ freq K (B-K*h) h i := by
    have hi := hm (Fin.le_last i)
    simp only [Fin.val_last] at hi
    unfold freq
    linarith
  have hs (i : Fin (K+1)) :
      freq K (B-K*h) h i + freq K (B-K*h) h i.rev = 2*B-K*h := by
    rw [freq_pair]
    ring
  have he := Pairs.estimate ht hp (L := 2*B-K*h)
    (fun i => (add_le_add (hu i) (hu i.rev)).trans_eq (hs i))
  rw [Nat.cast_add,Nat.cast_one] at he
  have ha : 0 < B-K*h := by simpa [freq] using (hp 0).trans_le (hu 0)
  have hval := (value K ha hh).2
  rw [show 2*(B-K*h)+K*h = 2*B-K*h by ring] at hval
  refine ⟨he.1,?_,?_⟩
  · intro heq
    have hf : f = freq K (B-K*h) h := by
      funext i
      exact le_antisymm (hu i) (by linarith [(he.2.mp heq).1 i, hs i, hu i.rev])
    exact ⟨hf,hval.mp (hf ▸ heq)⟩
  · rintro ⟨hf,hl⟩
    rw [hf]
    exact hval.mpr hl

/-- A single cosine determines the critical length exactly when all
other frequencies lie in its odd residue class. -/
theorem single {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) (j : ι) :
    Dual.M f = 1 / (2 * f j) ↔ ∀ i, ∃ k : ℤ, f i = f j + k * (2 * f j) := by
  let u : Fin 1 → ℝ := fun _ => f j
  have hu : StrictMono u := by intro i j h; omega
  have hp : ∀ i, 0 < u i := fun _ => hf j
  have hs (i : Fin 1) : u i + u i.rev = 2 * f j := (two_mul _).symm
  have hsub : Set.range u ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    exact ⟨j,rfl⟩
  have he := (Pairs.selection hu hp (fun i => (hs i).le) hf hsub).2
  rw [Nat.cast_one] at he
  have hg : SymmetricGrid.Good (2 * f j) u := by
    have hval : Dual.M u = 1 / (2 * f j) := by
      obtain ⟨h₁,h₂⟩ := Dual.half_period_bounds hp 0
      exact le_antisymm (by simpa [u] using h₂) h₁
    have h := (Pairs.estimate hu hp (fun i => (hs i).le)).2
    rw [Nat.cast_one] at h
    exact (h.mp hval).2
  constructor
  · intro h i
    obtain ⟨_,k,hk⟩ := (he.mp h).2.2 i
    exact ⟨k,hk⟩
  · intro h
    exact he.mpr ⟨hs,hg,fun i => ⟨0,h i⟩⟩

/-- This includes the resonant large steps. -/
theorem half_period_iff (K : ℕ) (ha : 0 < a) (hh : 0 < h) :
    Dual.M (freq K a h) = 1 / (2 * a) ↔
      K = 0 ∨ ∃ n : ℤ, h = n * (2 * a) := by
  have hp (i : Fin (K+1)) : 0 < freq K a h i := by unfold freq; positivity
  have he := single hp 0
  rw [show freq K a h 0 = a by simp [freq]] at he
  rw [he]
  constructor
  · intro hu
    by_cases hz : K = 0
    · exact Or.inl hz
    obtain ⟨n,hn⟩ := hu ⟨1, by omega⟩
    exact Or.inr ⟨n, by simpa [freq] using hn⟩
  · rintro (rfl|⟨n,rfl⟩) i
    · exact ⟨0, by simp [freq]⟩
    · exact ⟨i.val * n, by unfold freq; push_cast; ring⟩

end TrigonometricGaps.Progression
