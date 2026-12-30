module

public import OrderedTranslation.Weight

@[expose] public section

/-!
# Change of variables and translation steps

For a cyclic domain it suffices to control repeated differences in
one direction. A difference of any other step is a telescoping
product of translates, using closure at the next weight.
-/

namespace OrderedPhases.Calculus

variable {I J α β G H : Type*} [Group G] [Group H]
  {s : I → α → α} {t : J → β → β} {i : ℕ} {f : α → G}

theorem Weight.map (hf : Weight s i f) (φ : G →* H) : Weight s i (φ ∘ f) := by
  intro js x
  have he : walk s js (φ ∘ f) = φ ∘ walk s js f := by
    clear hf
    induction js generalizing f with
    | nil => rfl
    | cons j js ih =>
      rw [walk,walk,show diff s j (φ ∘ f) = φ ∘ diff s j f by funext; simp [diff],ih]
  rw [he]
  exact lowerCentralSeries.map φ _ ⟨_,hf js x,rfl⟩

theorem Weight.pull (hf : Weight s i f) (u : β → α) (a : J → I)
    (h : ∀ j x, u (t j x) = s (a j) (u x)) : Weight t i (f ∘ u) := by
  intro js x
  have he : walk t js (f ∘ u) = walk s (js.map a) f ∘ u := by
    clear hf
    induction js generalizing f with
    | nil => rfl
    | cons j js ih =>
      rw [walk,List.map_cons,walk,show diff t j (f ∘ u) = diff s (a j) f ∘ u by
        funext; simp [diff,h],ih]
  have hg := hf (js.map a) (u x)
  rw [List.length_map] at hg
  rw [he]
  exact hg

theorem walk_mul {g : α → G} (h : ∀ x y, Commute (f x) (g y)) (js : List I) :
    walk s js (f*g) = walk s js f * walk s js g := by
  induction js generalizing f g with
  | nil => rfl
  | cons j js ih =>
    have he : diff s j (f*g) = diff s j f * diff s j g := by
      funext x
      change (f (s j x) * g (s j x)) * (f x * g x)⁻¹ =
        f (s j x) * (f x)⁻¹ * (g (s j x) * (g x)⁻¹)
      rw [mul_inv_rev,mul_assoc,← mul_assoc (g _),
        ((h x (s j x)).inv_left.mul_right (h x x).inv_left.inv_right).symm.eq,← mul_assoc]
    rw [walk,walk,walk,he,ih]
    intro x y
    have hc (z : α) : Commute (f z) (diff s j g y) :=
      (h z (s j y)).mul_right (h z y).inv_right
    exact (hc (s j x)).mul_left (hc x).inv_left

def addStep (D : Type*) [Add D] (h x : D) := h+x

def oneStep (D : Type*) [Add D] [One D] (_ : Unit) (x : D) := x+1

variable {p : ℕ} [NeZero p] {u : ZMod p → G}

theorem Weight.cyclic_step (hu : Weight (oneStep _) i u) (y : ZMod p) :
    Weight (oneStep _) (i+1) (diff (addStep _) y u) := by
  suffices ∀ n : ℕ, Weight (oneStep _) (i+1) (diff (addStep _) (n : ZMod p) u) by
    simpa only [ZMod.natCast_zmod_val] using this y.val
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, show diff (addStep _) (0 : ZMod p) u = 1 by
      funext; simp [diff,addStep]]
    exact weight_one _ _
  | succ n ih =>
    let h := fun z : ZMod p => (n : ZMod p)+z
    have he : diff (addStep _) ((n+1 : ℕ) : ZMod p) u =
        (diff (oneStep _) () u ∘ h) * diff (addStep _) (n : ZMod p) u := by
      funext z
      simp [diff,oneStep,addStep,h,add_right_comm]
    rw [he]
    exact ((hu.step ()).pull h id (fun _ _ => (add_assoc _ _ _).symm)).mul ih

theorem Weight.cyclic (hu : Weight (oneStep _) i u) : Weight (addStep _) i u := by
  intro js x
  induction js generalizing i u with
  | nil => exact hu.point x
  | cons j js ih =>
    rw [walk,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih (hu.cyclic_step j)

end OrderedPhases.Calculus
