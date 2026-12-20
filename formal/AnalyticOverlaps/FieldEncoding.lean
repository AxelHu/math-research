import AnalyticOverlaps.FieldPad

/-!
# Reading a finite list in the original alphabet

The common guard L can surround the closure of a smaller invariant
domain D. Only the successive comparison endpoints are required to be
in D. All intermediate letters, including the padding, then stay in D.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

structure Encoding (ι : Type*) where
  den : (ℂ → ℂ) → List ι
  num : (ℂ → ℂ) → List ι
  back : (ℂ → ℂ) → (ℂ → ℂ)

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω L D : Set ℂ} {ε : ℝ} {m : ℕ}
variable {w : List (ℂ → ℂ)} {x : ℂ}

namespace Encoding

def Valid (c : Encoding ι) (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (L : Set ℂ) (ε : ℝ) (m : ℕ)
    (w : List (ℂ → ℂ)) : Prop :=
  ∀ a ∈ w, Padded Ω φ L ε m a (c.den a) (c.num a) (c.back a)

def forward (c : Encoding ι) (w : List (ℂ → ℂ)) : List (Bool × ι) :=
  w.flatMap fun a => expanded (c.den a) (c.num a)

def backward (c : Encoding ι) (w : List (ℂ → ℂ)) : List (Bool × ι) :=
  w.reverse.flatMap fun a => expanded (c.num a) (c.den a)

theorem choose_encoding (h : ∀ a ∈ w, ∃ p q B, Padded Ω φ L ε m a p q B) :
    ∃ c : Encoding ι, c.Valid Ω φ L ε m w := by
  have ht (a : ℂ → ℂ) : ∃ p q B, a ∈ w → Padded Ω φ L ε m a p q B := by
    by_cases ha : a ∈ w
    · obtain ⟨p, q, B, hp⟩ := h a ha
      exact ⟨p, q, B, fun _ => hp⟩
    · exact ⟨[], [], id, fun hx => (ha hx).elim⟩
  choose p q B hp using ht
  exact ⟨⟨p, q, B⟩, hp⟩

variable {c : Encoding ι}

theorem Valid.read (h : c.Valid Ω φ L ε m w) (hd : D ⊆ L)
    (hφ : ∀ i, Branch D (φ i)) (hi : ∀ i, InjOn (φ i) D)
    (hguard : ∀ u v, w = u ++ v → run u x ∈ D) :
    Walk D φ (c.forward w) x (run w x) ∧ Walk D φ (c.backward w) (run w x) x ∧
      run (w.reverse.map c.back) (run w x) = x := by
  induction w generalizing x with
  | nil =>
    have hx : x ∈ D := hguard [] [] rfl
    exact ⟨⟨hx, rfl⟩, ⟨hx, rfl⟩, rfl⟩
  | cons a w ih =>
    have hx : x ∈ D := hguard [] _ rfl
    have hy : a x ∈ D := hguard [a] w rfl
    have ha := h a List.mem_cons_self
    have heq := ha.identity x (hd hx)
    have hg (u v : List (ℂ → ℂ)) (he : w = u ++ v) : run u (a x) ∈ D :=
      hguard (a :: u) v (by rw [List.cons_append, ← he])
    obtain ⟨hf, hb, hr⟩ := ih (fun b hmem => h b (List.mem_cons_of_mem _ hmem)) hg
    refine ⟨(expanded_walk hφ hi hx hy heq).append hf, ?_, ?_⟩
    · rw [backward, List.reverse_cons, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hb.append (expanded_walk hφ hi hy hx heq.symm)
    · change run ((a :: w).reverse.map c.back) (run w (a x)) = x
      rw [List.reverse_cons, List.map_append, run, word_append, Function.comp_apply]
      change c.back a (run (w.reverse.map c.back) (run w (a x))) = x
      rw [hr, ha.left (hd hx)]

end Encoding
end AnalyticOverlaps.Field
