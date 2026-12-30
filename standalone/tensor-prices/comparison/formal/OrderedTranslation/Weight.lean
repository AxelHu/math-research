module

public import OrderedTranslation.Filtration

@[expose] public section

/-!
# Filtered difference calculus with arbitrary steps

The inductive envelope below is a bookkeeping device for closing
under products and brackets. Each step raises the assigned degree,
so testing all differences recovers the original weight predicate.
-/

namespace OrderedPhases.Calculus

open scoped commutatorElement

variable {I α G : Type*} [Group G] (s : I → α → α)

def diff (j : I) (f : α → G) := (f ∘ s j) * f⁻¹

def walk : List I → (α → G) → (α → G)
  | [], f => f
  | j :: js, f => walk js (diff s j f)

def Weight (i : ℕ) (f : α → G) : Prop :=
  ∀ (js : List I) x, walk s js f x ∈ level G (i + js.length)

variable {s} {i k : ℕ} {f g : α → G}

theorem Weight.point (h : Weight s i f) (x : α) : f x ∈ level G i := h [] x

theorem Weight.step (h : Weight s i f) (j : I) : Weight s (i+1) (diff s j f) := by
  intro js x
  have hh := h (j::js) x
  rw [walk, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at hh
  exact hh

theorem Weight.weaken (h : Weight s i f) (le : k ≤ i) : Weight s k f :=
  fun js x => level_mono (Nat.add_le_add_right le _) (h js x)

theorem weight_iff : Weight s i f ↔
    (∀ x, f x ∈ level G i) ∧ ∀ j, Weight s (i+1) (diff s j f) := by
  refine ⟨fun h => ⟨h.point,h.step⟩,fun h js x => ?_⟩
  cases js with
  | nil => exact h.1 x
  | cons j js =>
    rw [walk, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact h.2 j js x

theorem weight_one (s : I → α → α) (i : ℕ) : Weight s i (1 : α → G) := by
  intro js x
  have h : walk s js (1 : α → G) = 1 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [walk, show diff s j (1 : α → G) = 1 by funext; simp [diff], ih]
  rw [h]
  exact Subgroup.one_mem _

theorem weight_const (s : I → α → α) {a : G} (ha : a ∈ level G i) :
    Weight s i (fun _ => a) := by
  refine weight_iff.mpr ⟨fun _ => ha, fun j => ?_⟩
  rw [show diff s j (fun _ => a) = 1 by funext; simp [diff]]
  exact weight_one _ _

private inductive Bag (s : I → α → α) : ℕ → (α → G) → Prop
  | base {i : ℕ} {f : α → G} : Weight s i f → Bag s i f
  | inv {i : ℕ} {f : α → G} : Bag s i f → Bag s i f⁻¹
  | mul {i : ℕ} {f g : α → G} : Bag s i f → Bag s i g → Bag s i (f*g)
  | weaken {i k : ℕ} {f : α → G} : Bag s i f → k ≤ i → Bag s k f
  | br {i k : ℕ} {f g : α → G} : Bag s i f → Bag s k g → Bag s (i+k) ⁅f,g⁆

private theorem Bag.value (h : Bag s i f) (x : α) : f x ∈ level G i := by
  induction h with
  | base hw => exact hw.point _
  | inv _ ih => exact Subgroup.inv_mem _ ih
  | mul _ _ ih ig => exact Subgroup.mul_mem _ ih ig
  | weaken _ le ih => exact level_mono le ih
  | br _ _ ih ig => exact at_level ih ig

private theorem Bag.conj (hf : Bag s i f) (hg : Bag s k g) : Bag s k (f*g*f⁻¹) := by
  rw [show f*g*f⁻¹ = ⁅f,g⁆ * g by rw [commutatorElement_def]; group]
  exact ((hf.br hg).weaken (Nat.le_add_left _ _)).mul hg

private theorem Bag.br_change {u v : α → G}
    (hf : Bag s i f) (hg : Bag s k g)
    (hu : Bag s (i+1) u) (hv : Bag s (k+1) v) :
    Bag s (i+k+1) (⁅u*f,v*g⁆ * ⁅f,g⁆⁻¹) := by
  let b := v*g
  have hb : Bag s k b := (hv.weaken (by omega)).mul hg
  have left : Bag s (i+k+1) (⁅u*f,b⁆ * ⁅f,b⁆⁻¹) := by
    rw [show ⁅u*f,b⁆ * ⁅f,b⁆⁻¹ = ⁅u,⁅f,b⁆⁆ * (⁅f,b⁆ * ⁅u,b⁆ * ⁅f,b⁆⁻¹) by
      simp only [commutatorElement_def]; group]
    exact ((hu.br (hf.br hb)).weaken (by omega)).mul
      ((hf.br hb).conj ((hu.br hb).weaken (by omega)))
  have right : Bag s (i+k+1) (⁅f,b⁆ * ⁅f,g⁆⁻¹) := by
    rw [show ⁅f,b⁆ * ⁅f,g⁆⁻¹ = ⁅f,v⁆ * ⁅v,⁅f,g⁆⁆ by
      simp only [b,commutatorElement_def]; group]
    exact ((hf.br hv).weaken (by omega)).mul ((hv.br (hf.br hg)).weaken (by omega))
  simpa only [mul_assoc,inv_mul_cancel_left] using left.mul right

private theorem Bag.step (h : Bag s i f) (j : I) : Bag s (i+1) (diff s j f) := by
  induction h with
  | base hw => exact .base (hw.step j)
  | @inv i f hf ih =>
    rw [show diff s j f⁻¹ = f⁻¹ * (diff s j f)⁻¹ * (f⁻¹)⁻¹ by
      funext x; simp [diff]]
    exact hf.inv.conj ih.inv
  | @mul i f g hf hg ih ig =>
    rw [show diff s j (f*g) = diff s j f * (f * diff s j g * f⁻¹) by
      funext x; simp [diff]; group]
    exact ih.mul (hf.conj ig)
  | weaken _ le ih => exact ih.weaken (by omega)
  | @br i k f g hf hg ih ig =>
    have eq : diff s j ⁅f,g⁆ = ⁅diff s j f*f,diff s j g*g⁆ * ⁅f,g⁆⁻¹ := by
      funext x
      simp [diff,commutatorElement_def]
    rw [eq]
    exact hf.br_change hg ih ig

private theorem Bag.weight (h : Bag s i f) : Weight s i f := by
  intro js x
  induction js generalizing i f with
  | nil => exact h.value x
  | cons j js ih =>
    rw [walk,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih (h.step j)

theorem Weight.mul (hf : Weight s i f) (hg : Weight s i g) : Weight s i (f*g) :=
  Bag.weight (.mul (.base hf) (.base hg))

theorem Weight.inv (hf : Weight s i f) : Weight s i f⁻¹ :=
  Bag.weight (.inv (.base hf))

theorem Weight.br (hf : Weight s i f) (hg : Weight s k g) : Weight s (i+k) ⁅f,g⁆ :=
  Bag.weight (.br (.base hf) (.base hg))

end OrderedPhases.Calculus
