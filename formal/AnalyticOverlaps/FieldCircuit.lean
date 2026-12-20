import AnalyticOverlaps.FieldEncoding

/-!
# Repetition and the exact reverse list

Both lists traverse the original alphabet. The second starts at
the actual endpoint and uses the very same comparisons backwards.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω L D : Set ℂ} {ε : ℝ} {m N : ℕ}
variable {w : List (ℂ → ℂ)} {c : Encoding ι} {x : ℂ}

def copies {α : Type*} (s : List α) : ℕ → List α
  | 0 => []
  | n + 1 => copies s n ++ s

lemma copies_succ {α : Type*} (s : List α) (n : ℕ) :
    copies s (n + 1) = s ++ copies s n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, ih, List.append_assoc]
    exact congrArg (s ++ ·) ih

theorem Encoding.Valid.repeat_read (h : c.Valid Ω φ L ε m w) (hd : D ⊆ L)
    (hφ : ∀ i, Branch D (φ i)) (hi : ∀ i, InjOn (φ i) D)
    (hx : x ∈ D) (hguard : ∀ n : ℕ, n < N → ∀ u v, w = u ++ v →
      run u ((run w)^[n] x) ∈ D) :
    Walk D φ (copies (c.forward w) N) x ((run w)^[N] x) ∧
    Walk D φ (copies (c.backward w) N) ((run w)^[N] x) x ∧
      (run (w.reverse.map c.back))^[N] ((run w)^[N] x) = x := by
  induction N with
  | zero => exact ⟨⟨hx, rfl⟩, ⟨hx, rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨hf, hb, he⟩ := ih (fun k hk => hguard k (Nat.lt_succ_of_lt hk))
    obtain ⟨hf', hb', he'⟩ := h.read hd hφ hi (hguard n (Nat.lt_succ_self _))
    rw [Function.iterate_succ_apply' (run w)]
    refine ⟨hf.append hf', ?_, ?_⟩
    · rw [copies_succ]
      exact hb'.append hb
    · rw [Function.iterate_succ_apply, he']
      exact he

end AnalyticOverlaps.Field
