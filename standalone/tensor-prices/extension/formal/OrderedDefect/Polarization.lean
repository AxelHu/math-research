module

public import OrderedDefect.Path
public import OrderedDefect.Forms

@[expose] public section

/-!
# Extracting a walk from all affine projections

Store both running sums g and τ in the state. Each projected walk sees
their sum g+aτ. Summation over a leaves the walk that uses τ alone.
-/

namespace OrderedPhases.Defect

open Finset

variable {X D : Type*} {p : ℕ} [Fact p.Prime]

def slope (a : ZMod p) : ZMod p × ZMod p →+ ZMod p where
  toFun z := z.1 + a * z.2
  map_zero' := by simp
  map_add' := by
    rintro ⟨s,t⟩ ⟨u,v⟩
    simp only [Prod.fst_add, Prod.snd_add]
    ring

def second : ZMod p × ZMod p →+ ZMod p where
  toFun z := z.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pair the projected first coordinate with a local weight f. -/
def test (a : ZMod p) (f h : X → ZMod p) (w : Word X) : ZMod p :=
  walk h (fun x z => f x * kernel a (h x) z) w

lemma test_pull (a : ZMod p) (f g τ : X → ZMod p) (w : Word X) :
    test a f (fun x => g x + a*τ x) w =
      walk (fun x => (g x,τ x)) (fun x z =>
        f x * kernel a (g x + a*τ x) (z.1 + a*z.2)) w :=
  walk_pull (slope a) (fun x => (g x,τ x))
    (fun x z => f x * kernel a (g x + a*τ x) z) w

lemma sum_test (f g τ : X → ZMod p) (w : Word X) :
    (∑ a : ZMod p, test a f (fun x => g x + a*τ x) w) = -test 1 f τ w := by
  simp_rw [test_pull]
  rw [← walk_sum]
  simp only [← mul_sum, sum_kernel, mul_neg]
  rw [walk_neg]
  exact congrArg Neg.neg (walk_pull second (fun x => (g x,τ x))
    (fun x z => f x * kernel 1 (τ x) z) w).symm

lemma test_vanishes {J : Type*} {L : J → X → D} {w : Word X} (hc : Cancels L w)
    (f g τ : X → ZMod p) (j : ZMod p → J)
    (hf : ∀ a, ∃ u : D → ZMod p, ∀ x, u (L (j a) x) = f x)
    (hg : ∀ a, ∃ u : D → ZMod p, ∀ x, u (L (j a) x) = g x + a * τ x) :
    test 1 f τ w = 0 := by
  apply neg_eq_zero.mp
  rw [← sum_test f g]
  apply sum_eq_zero
  intro a _
  obtain ⟨u, hu⟩ := hf a
  obtain ⟨v, hv⟩ := hg a
  have h := walk_vanishes hc (j a) v (fun d z => u d * kernel a (v d) z)
  simpa only [hu, hv, test] using h

end OrderedPhases.Defect
