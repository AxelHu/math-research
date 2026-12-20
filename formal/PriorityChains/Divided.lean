import PriorityChains.Branch
import Mathlib.Tactic.Tauto

/-!
Divided differences with the sign convention in the recursion. The list
contains the successive nodes after the left endpoint. No distinctness
assumption is needed for the product decomposition below.
-/

noncomputable section
namespace PriorityChains

def chain (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [] => f
  | b::xs => step (chain f xs) b

def tails (F : List ℝ → ℝ) (G : List ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | b::xs => F [b]*G xs b + tails (fun ys => F (b::ys)) G xs

def middle (F : List ℝ → ℝ) (G : List ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | b::c::xs => F [b]*G (c::xs) b + middle (fun ys => F (b::ys)) G (c::xs)

theorem tails_last (F : List ℝ → ℝ) (G : List ℝ → ℝ → ℝ) (xs : List ℝ) (z : ℝ) :
    tails F G (xs++[z]) = middle F G (xs++[z]) + F (xs++[z])*G [] z := by
  induction xs generalizing F with
  | nil => simp [tails,middle]
  | cons x xs ih =>
    obtain ⟨y,ys,he⟩ : ∃ y ys, xs++[z] = y::ys := by
      cases xs with
      | nil => exact ⟨z,[],rfl⟩
      | cons y ys => exact ⟨y,ys++[z],rfl⟩
    rw [List.cons_append,tails,ih,he,middle]
    ring

theorem tails_sub (F K : List ℝ → ℝ) (G : List ℝ → ℝ → ℝ) (xs : List ℝ) (d : ℝ) :
    tails (fun ys => (F ys-K ys)/d) G xs = (tails F G xs-tails K G xs)/d := by
  induction xs generalizing F K with
  | nil => simp [tails]
  | cons x xs ih =>
    rw [tails,tails,tails,ih (fun ys => F (x::ys)) (fun ys => K (x::ys))]
    ring

theorem chain_product (f g : ℝ → ℝ) (xs : List ℝ) (a : ℝ) :
    chain (fun x => f x*g x) xs a =
      f a * chain g xs a + tails (fun ys => chain f ys a) (chain g) xs := by
  induction xs generalizing a with
  | nil => simp [chain,tails]
  | cons b xs ih =>
    rw [chain,step,ih,ih,chain,step,tails]
    change _ = _ + ((f a-f b)/(b-a)*chain g xs b +
      tails (fun ys => (chain f ys a-chain f ys b)/(b-a)) (chain g) xs)
    rw [tails_sub (fun ys => chain f ys a) (fun ys => chain f ys b)]
    ring

theorem chain_agree {f g : ℝ → ℝ} {xs : List ℝ} {a : ℝ}
    (h : ∀ z ∈ a::xs, f z = g z) :
    chain f xs a = chain g xs a := by
  induction xs generalizing a with
  | nil => exact h a (by simp)
  | cons b xs ih =>
    have ha := ih (a := a) (fun z hz => h z (by simp at hz ⊢; tauto))
    have hb := ih (a := b) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [chain,chain,step,step,ha,hb]

theorem middle_minus (F : List ℝ → ℝ) (G : List ℝ → ℝ → ℝ) (xs : List ℝ) :
    middle (fun ys => -F ys) (fun ys z => -G ys z) xs = middle F G xs ∧
    middle F (fun ys z => -G ys z) xs = -middle F G xs := by
  induction xs generalizing F with
  | nil => simp [middle]
  | cons x xs ih =>
    cases xs with
    | nil => simp [middle]
    | cons y ys =>
      have h := ih (fun zs => F (x::zs))
      simp only [middle,h.1,h.2,mul_neg,neg_mul,neg_neg,neg_add,true_and]

end PriorityChains
