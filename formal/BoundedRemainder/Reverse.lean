import BoundedRemainder.Digits

/-! Reverse chain rule and transport of conditional entropy loss. -/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {s : Finset Ω} {w : Ω → ℝ}

def cond (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) :=
  entropy s w (join g f) - entropy s w g

def loss (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (B : Ω → β) (Z : Ω → γ) :=
  cond s w f B - cond s w f (join B Z)

theorem loss_identity (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α)
    (B : Ω → β) (Z : Ω → γ) :
    loss s w f B Z = info s w (join B f) Z - info s w B Z := by
  have he : entropy s w (join (join B Z) f) = entropy s w (join (join B f) Z) := by
    apply entropy_congr
    intro x _ y _
    simp only [join, Prod.mk.injEq]
    tauto
  rw [loss, cond, cond, he, info, info]
  ring

theorem loss_cells (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α)
    (B : Ω → β) (Z : Ω → γ) :
    loss s w f B Z = ∑ i ∈ s.image B, info (cell s B i) w f Z := by
  have he : entropy s w (join (join B f) Z) = entropy s w (join B (join f Z)) := by
    apply entropy_congr
    intro x _ y _
    simp only [join, Prod.mk.injEq, and_assoc]
  rw [loss_identity, revealed s w f Z B _ (fun _ hx => mem_image_of_mem _ hx),
    info, info, he]
  ring

theorem loss_nonneg (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (B : Ω → β) (Z : Ω → γ) :
    0 ≤ loss s w f B Z := by
  rw [loss_cells]
  exact sum_nonneg fun _ _ => info_nonneg (fun x hx => hw x (cell_sub _ _ _ hx)) f Z

theorem loss_proj {κ : Type*} [DecidableEq κ]
    (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (B : Ω → β) (Z : Ω → γ) (π : α → κ) :
    loss s w (π ∘ f) B Z ≤ loss s w f B Z := by
  rw [loss_cells, loss_cells]
  exact sum_le_sum fun _ _ => info_projection
    (fun x hx => hw x (cell_sub _ _ _ hx)) f Z π

theorem info_congr {R : Ω → α} {S : Ω → β} (w : Ω → ℝ) (Z : Ω → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, R x = R y ↔ S x = S y) :
    info s w R Z = info s w S Z := by
  unfold info
  rw [entropy_congr w h]
  have he : entropy s w (join R Z) = entropy s w (join S Z) := by
    apply entropy_congr
    intro x hx y hy
    simp only [join, Prod.mk.injEq, h x hx y hy]
  rw [he]

theorem zero_tail (s : Finset Ω) (w : Ω → ℝ) (R : Ω → ℕ) (Z : Ω → γ) (p : ℕ) :
    info s w (tailWord p 0 ∘ R) Z = 0 := by
  have he : entropy s w (join (tailWord p 0 ∘ R) Z) = entropy s w Z := by
    apply entropy_congr
    intro x _ y _
    simp [join, tailWord, Nat.mod_one]
  have hz : entropy s w (tailWord p 0 ∘ R) = 0 := by
    apply sum_eq_zero
    intro x _
    have hh : cell s (tailWord p 0 ∘ R) ((tailWord p 0 ∘ R) x) = s := by
      simp [cell, tailWord, Nat.mod_one]
    rw [hh, sub_self, mul_zero]
  rw [info, he, hz, zero_add, sub_self]

theorem reverse_chain (w : Ω → ℝ) (R : Ω → ℕ) (Z : Ω → γ)
    (p m : ℕ) (hr : ∀ x ∈ s, R x < p^m) :
    (∑ n ∈ range m, loss s w (digit p n ∘ R) (tailWord p n ∘ R) Z) =
      info s w R Z := by
  let J (n : ℕ) := info s w (tailWord p n ∘ R) Z
  have hstep (n : ℕ) : loss s w (digit p n ∘ R) (tailWord p n ∘ R) Z =
      J (n+1) - J n := by
    rw [loss_identity]
    refine congrArg (fun t => t - J n) ?_
    exact info_congr w Z fun x _ y _ => by
      simp only [join, Function.comp_apply, Prod.mk.injEq, tail_pair]
  have htop : J m = info s w R Z :=
    info_congr w Z fun x hx y hy => by
      simp only [Function.comp_apply, tailWord, Nat.mod_eq_of_lt (hr x hx),
        Nat.mod_eq_of_lt (hr y hy)]
  simp_rw [hstep]
  rw [sum_range_sub, htop, show J 0 = 0 from zero_tail s w R Z p, sub_zero]

def SameLaw (s : Finset Ω) (w : Ω → ℝ) (R R' : Ω → ℕ) : Prop :=
  ∀ g : ℕ → ℝ, (∑ x ∈ s, w x * g (R x)) = ∑ x ∈ s, w x * g (R' x)

theorem SameLaw.ent {R R' : Ω → ℕ} (h : SameLaw s w R R') (f : ℕ → α) :
    entropy s w (f ∘ R) = entropy s w (f ∘ R') := by
  have hcell (a : α) : mass (cell s (f ∘ R) a) w = mass (cell s (f ∘ R') a) w := by
    have h₀ := h (fun r => if f r = a then 1 else 0)
    simpa only [cell, mass, sum_filter, Function.comp_apply, mul_ite, mul_one, mul_zero] using h₀
  unfold entropy
  simp_rw [hcell]
  exact h fun r => Real.log (mass s w) - Real.log (mass (cell s (f ∘ R') (f r)) w)

theorem SameLaw.conditioned {R R' : Ω → ℕ} (h : SameLaw s w R R') (f : ℕ → α)
    (g : ℕ → β) :
    cond s w (f ∘ R) (g ∘ R) = cond s w (f ∘ R') (g ∘ R') := by
  exact congrArg₂ (· - ·) (h.ent (join g f)) (h.ent g)

/-- New suffixes may be noninvertible. The refinement is the original
suffix plus the terminal label on both sides. -/
def newLoss (s : Finset Ω) (w : Ω → ℝ) (R R' Z : Ω → ℕ) (p p₀ n : ℕ) :=
  let D := fun x => digit p n (R' x) % p₀
  cond s w D (tailWord p n ∘ R') - cond s w D (join (tailWord p n ∘ R) Z)

theorem digit_transport (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') :
    (∀ n < m, 0 ≤ newLoss s w R R' Z p p₀ n) ∧
    (∑ n ∈ range m, newLoss s w R R' Z p p₀ n) ≤ info s w R Z := by
  let π (r : ℕ) := r % p₀
  have hid (n : ℕ) (hn : n < m) : newLoss s w R R' Z p p₀ n =
      loss s w (π ∘ (digit p n ∘ R)) (tailWord p n ∘ R) Z := by
    have hbefore := hstat.conditioned (π ∘ digit p n) (tailWord p n)
    have hafter := refined_entropy hp hn hd hc R R' Z h w
    have he : cond s w (π ∘ (digit p n ∘ R)) (join (tailWord p n ∘ R) Z) =
        cond s w (π ∘ (digit p n ∘ R')) (join (tailWord p n ∘ R) Z) :=
      congrArg (· - entropy s w (join (tailWord p n ∘ R) Z)) hafter
    exact congrArg₂ (· - ·) hbefore.symm he.symm
  constructor
  · intro n hn
    rw [hid n hn]
    exact loss_nonneg hw _ _ _
  · rw [← reverse_chain w R Z p m hr]
    refine sum_le_sum fun n hn => ?_
    rw [hid n (mem_range.mp hn)]
    exact loss_proj hw _ _ _ π

end BoundedRemainder
