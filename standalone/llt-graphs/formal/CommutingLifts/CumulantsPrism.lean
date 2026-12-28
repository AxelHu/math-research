module
public import CommutingLifts.CumulantsSupport
public import Mathlib.Tactic.Abel

/-!
# Alternating faces and the relative prism homotopy
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Chains

variable {P M : Type*} [AddCommGroup M]

/-- Alternating omission of one entry. Index zero has positive sign. -/
def delta (f : List P → M) : List P → M
  | [] => 0
  | a :: l => f l - delta (fun t => f (a :: t)) l

/-- Prepend the image of the pivot, repeating the pivot in the original
and moved part. The recursion makes the signs alternate. -/
def prism (m : P → P) (f : List P → M) : List P → M
  | [] => 0
  | a :: l => f (m a :: a :: l) - prism m (fun t => f (m a :: t)) l

variable (m : P → P) (f g : List P → M) (l : List P)

theorem delta_sub :
    delta (fun t => f t - g t) l = delta f l - delta g l := by
  induction l generalizing f g with
  | nil => simp [delta]
  | cons a l ih =>
    simp only [delta]
    rw [ih (fun t => f (a :: t)) (fun t => g (a :: t))]
    abel

theorem prism_sub :
    prism m (fun t => f t - g t) l = prism m f l - prism m g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons a l ih =>
    simp only [prism]
    rw [ih (fun t => f (m a :: t)) (fun t => g (m a :: t))]
    abel

theorem delta_delta : delta (delta f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [delta]
    simp only [delta]
    rw [delta_sub f (delta fun t => f (a :: t)), ih]
    abel

/-- The prism identity holds on all finite lists, before imposing the
order, the endpoint and the coefficient restrictions. -/
theorem prism_identity :
    delta (prism m f) l + prism m (delta f) l = f l - f (l.map m) := by
  induction l generalizing f with
  | nil => simp [delta, prism]
  | cons a l ih =>
    simp only [delta, prism, List.map]
    rw [delta_sub (fun t => f (m a :: a :: t)) (prism m fun t => f (m a :: t)),
      prism_sub m f (delta fun t => f (m a :: t))]
    have h := ih (fun t => f (m a :: t))
    rw [sub_eq_iff_eq_add.mp h.symm]
    abel

theorem delta_zero : delta (fun _ : List P => (0 : M)) l = 0 := by
  induction l <;> simp_all [delta]

theorem prism_zero : prism m (fun _ : List P => (0 : M)) l = 0 := by
  induction l <;> simp_all [prism]


/-- A normalized cochain vanishes on adjacent repetitions. -/
def Normal (f : List P → M) : Prop :=
  ∀ (u : List P) (a : P) (v : List P), f (u ++ a :: a :: v) = 0

theorem Normal.head {f : List P → M} (h : Normal f) (b : P) :
    Normal (fun t => f (b :: t)) :=
  fun u a v => h (b :: u) a v

theorem Normal.delta {f : List P → M} (h : Normal f) : Normal (delta f) := by
  intro u a v
  induction u generalizing f with
  | nil =>
    have hz : (fun t => f (a :: a :: t)) = (fun _ => 0) :=
      funext (fun t => h [] a t)
    rw [List.nil_append, Chains.delta, Chains.delta, hz, delta_zero, sub_zero, sub_self]
  | cons b u ih =>
    rw [List.cons_append, Chains.delta, h u a v, ih (h.head b), sub_zero]

theorem Normal.prism {f : List P → M} (h : Normal f) : Normal (prism m f) := by
  intro u a v
  induction u generalizing f with
  | nil =>
    have hz : (fun t => f (m a :: m a :: t)) = (fun _ => 0) :=
      funext (fun t => h [] (m a) t)
    rw [List.nil_append, Chains.prism, Chains.prism, hz, prism_zero]
    have h₁ := h [m a] a v
    have h₂ := h [] (m a) (a :: v)
    simp only [List.cons_append, List.nil_append] at h₁ h₂
    rw [h₁, h₂, sub_zero, sub_zero]
  | cons b u ih =>
    rw [List.cons_append, Chains.prism, ih (h.head (m b)), sub_zero]
    exact h (m b :: b :: u) a v


end Chains

end Cumulants

end
end CommutingLifts
