import PlaneGap.Translate

/-! The disjoint-window variance estimate, with the origin averaged on a finite group. -/

noncomputable section

namespace PlaneGap.Shift

open Finset Real

variable {I A B G : Type*} [DecidableEq I] [Fintype I] [AddCommGroup G]
  (c : I → A → G) (V : View G B) (w : ℕ → ℝ)
  (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)

def schedule {R : Type*} [Fintype R] (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (P : Law R) (r : R → G) : Schedule (I → A) B R where
  law := P
  view a := view c V (r a)
  w _ j _ := w j
  predictable _ := ⟨fun _ _ _ _ => rfl, fun j _ => h0 j, fun j _ => h1 j⟩

variable [Fintype A] [DecidableEq A] [DecidableEq B]
  (d : I → Law A) (hp : ∀ i a, 0 < (d i).p a)

def term (P : Law (I → A)) (l t : ℕ) (x : I → A) (r : G) :=
  portion (P.info (view c V r)) (fun j _ => w j) l t x

theorem compare_term (i : I) (l t : ℕ) (x y : I → A) (r : G) :
    term c V w
      ((Law.joint d).given _ (Schedule.coordinate_positive d hp i (mix {i} x y i)))
      l t (mix {i} x y) (r + (c i (x i) - c i (y i))) =
    term c V w ((Law.joint d).given _ (Schedule.coordinate_positive d hp i (x i)))
      l t x r := by
  unfold term portion
  apply sum_congr rfl
  intro j _
  simp only [compare_info c V d hp i x y r]

include h0 h1 hp in
theorem finite_variance [Fintype G] [Fintype B] {m : ℕ} (D : Groups m) :
    ∑ j ∈ range m, (Law.joint d).variance (fun x => (Law.uniform G).avg
      (term c V w (Law.joint d) (D.left j) (D.right j) x)) ≤
    ∑ i, ∑ a, 160 * √((d i).p a) := by
  apply (schedule c V w h0 h1 (Law.uniform G) id).variance_sum d hp D
  intro i l t x y
  exact Law.uniform_translate _ _ _ (compare_term c V w d hp i l t x y)

end PlaneGap.Shift
