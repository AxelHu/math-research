import CutOverlaps.HistoryVarMessage
import CutOverlaps.PlaceSelectTypicalFinal

/-! Use the entire window law as the packet law. Replacing all
exceptional words by one fixed typical word loses at most the price of
a flag plus the exceptional mass times the raw spelling cost. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary
variable {p : Law A} {r : Schedule A} {x : Index} {k : ℕ} {ε t : ℝ}

structure TypicalSource (p : Law A) where
  r : Schedule A
  pos : ∀ i, 0 < r.n i
  live : ∀ i, (r.W i).Nonempty
  small : Tendsto (fun i => (p.window (r.n i)).real {w | List.ofFn w ∉ r.W i}) atTop (𝓝 0)

omit [Nonempty A] in
theorem from_ergodic (p : Law A) (erg : Ergodic (shift 1) p.μ) : Nonempty (TypicalSource p) := by
  obtain ⟨s,a,b,c⟩ := typical p erg
  exact ⟨s,a,b,c⟩

namespace TypicalSource

variable (s : TypicalSource p) (i : ℕ)
abbrev alpha := Word A (s.r.n i)
abbrev law := p.window (s.r.n i)
def bad : Set (s.alpha i) := {w | List.ofFn w ∉ s.r.W i}
def word (w : s.alpha i) := if w ∈ s.bad i then (s.live i).choose else List.ofFn w

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem admitted (w : s.alpha i) : s.word i w ∈ s.r.W i := by
  unfold word
  split
  · exact (s.live i).choose_spec
  · exact not_not.mp ‹w ∉ s.bad i›

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem live_wrap (x : Index) : ∀ i, wrapped s.r (fun _ => x) (s.word x.2) i ≠ [] := by
  intro w h
  simp only [wrapped,Schedule.wrap,List.append_eq_nil_iff] at h
  have e := s.r.len x.2 _ (s.admitted _ w)
  rw [h.1.2,List.length_nil] at e
  exact (s.pos x.2).ne e

abbrev packet (q : Frame A) (x : Index) := frame q _ (s.live_wrap x)

theorem exception (real : q.real) (V : Submodule ℝ ℂ) :
    p.cost (onQuotient q.factor q.b V) (s.r.n i) ≤
      Dictionary.price (s.law i) (view q V ∘ s.word i) + 1 +
        (s.law i).real (s.bad i) *
          (Real.log (Fintype.card A) / Real.log 2 * s.r.n i) := by
  let μ := s.law i
  let L := view q V ∘ s.word i
  let g := fun w : s.alpha i => multiply (onQuotient q.factor q.b V) (s.r.n i) (extend w)
  let flag := fun w => decide (w ∈ s.bad i)
  let P := (label L).pair (label flag)
  have many := encoded g (f := g) (fun w => ⟨w,rfl⟩)
  have list : Lists (label g) P (Fintype.card (s.alpha i)) :=
    many.weaken fun w => by rw [blank_at]; exact subset_univ _
  have ok : ∀ w ∉ s.bad i, P.atPoint w ⊆ (label g).atPoint w := by
    intro w hw u hu
    have hf : flag u = flag w := hu.2
    have no : u ∉ s.bad i := by simpa [flag,hw] using hf
    have eq : L u = L w := hu.1
    simp only [L,Function.comp_apply,word,if_neg no,if_neg hw] at eq
    apply view_equal real
    rwa [read_extend,read_extend]
  have bill := list.rare μ Fintype.card_pos ok
  have card : Fintype.card (s.alpha i) = (Fintype.card A)^(s.r.n i) := by
    simp [alpha,Word]
  rw [bits,card,Nat.cast_pow,one_div,Real.log_inv,neg_neg,Real.log_pow] at bill
  have one : H μ (label flag) ≤ 1 := by
    refine (Route.choices μ flag).trans_eq ?_
    have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp [two.ne']
  rw [Law.window_cost]
  have le : H μ P ≤ H μ (label L) + 1 :=
    (H_pair _ _).trans (add_le_add le_rfl one)
  refine (Tail.expense (μ := μ) (label g) P).trans
    (add_le_add le (bill.trans_eq ?_))
  dsimp only [μ,law]
  ring

end TypicalSource

end CutOverlaps.History.Sets.Variation
