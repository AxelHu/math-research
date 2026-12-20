import AnalyticOverlaps.FieldMain

/-!
# Expanding a comparison into original letters and local inverses

The Boolean tag is true for a positive letter. Every inverse step is
required to start in the actual image of the open domain. Thus an
arbitrary off-image value of invFunOn can never certify a path.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω : Set ℂ} {κ : ℝ}
variable {x y z : ℂ} {p q : List ι} {s t : List (Bool × ι)}

def directed (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (a : Bool × ι) : ℂ → ℂ :=
  if a.1 then φ a.2 else Function.invFunOn (φ a.2) Ω

def Walk (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : List (Bool × ι) → ℂ → ℂ → Prop
  | [], x, y => x ∈ Ω ∧ x = y
  | a :: s, x, y => x ∈ Ω ∧ (a.1 = false → x ∈ φ a.2 '' Ω) ∧
      Walk Ω φ s (directed Ω φ a x) y

namespace Walk

lemma start (h : Walk Ω φ s x y) : x ∈ Ω := by
  cases s <;> exact h.1

lemma append (h : Walk Ω φ s x y) (h' : Walk Ω φ t y z) : Walk Ω φ (s ++ t) x z := by
  induction s generalizing x with
  | nil =>
    rw [List.nil_append, show x = y from h.2]
    exact h'
  | cons a s ih =>
    exact ⟨h.1, h.2.1, ih h.2.2⟩

lemma endpoint (h : Walk Ω φ s x y) : word (directed Ω φ) s x = y ∧ y ∈ Ω := by
  induction s generalizing x with
  | nil => exact ⟨h.2, h.2 ▸ h.1⟩
  | cons _ _ ih => exact ih h.2.2

lemma prefix_mem (h : Walk Ω φ (s ++ t) x y) : word (directed Ω φ) s x ∈ Ω := by
  induction s generalizing x with
  | nil => exact h.start
  | cons _ _ ih => exact ih h.2.2

lemma inverse_at {i : ι} (h : Walk Ω φ (s ++ (false, i) :: t) x y) :
    word (directed Ω φ) s x ∈ φ i '' Ω := by
  induction s generalizing x with
  | nil => exact h.2.1 rfl
  | cons _ _ ih => exact ih h.2.2

end Walk

def forwardLetters (p : List ι) : List (Bool × ι) := p.map (fun i => (true, i))
def inverseLetters (p : List ι) : List (Bool × ι) := p.reverse.map (fun i => (false, i))
def expanded (p q : List ι) : List (Bool × ι) := forwardLetters q ++ inverseLetters p

lemma positive_walk (hφ : ∀ i, Branch Ω (φ i)) (p : List ι) (hx : x ∈ Ω) :
    Walk Ω φ (forwardLetters p) x (word φ p x) := by
  induction p generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i p ih =>
    exact ⟨hx, fun h => Bool.noConfusion h, ih ((hφ i).maps hx)⟩

lemma inverse_walk (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω)
    (p : List ι) (hx : x ∈ Ω) : Walk Ω φ (inverseLetters p) (word φ p x) x := by
  induction p generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i p ih =>
    rw [inverseLetters, List.reverse_cons, List.map_append, word, Function.comp_apply]
    apply (ih ((hφ i).maps hx)).append
    refine ⟨(hφ i).maps hx, fun _ => mem_image_of_mem _ hx, ?_⟩
    simp [directed, Walk, (hi i).leftInvOn_invFunOn hx, hx]

lemma expanded_walk (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (he : word φ p y = word φ q x) :
    Walk Ω φ (expanded p q) x y := by
  have hh := inverse_walk hφ hi p hy
  rw [he] at hh
  exact (positive_walk hφ q hx).append hh

end AnalyticOverlaps.Field
