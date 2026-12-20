import DependentOverlaps.Reveal.Entropy

/-!
Data processing for two finite cylinder partitions, with no assumption
that the comparison law assigns mass to every ambient cylinder.
-/

noncomputable section
namespace DependentOverlaps.Reveal.Comparison

open Finset

variable {ι α : Type*} (c : Comparison ι α)

theorem kl_antitone {u t : Finset ι} (hu : u ⊆ t) : c.kl t ≤ c.kl u := by
  let v (x : ι → α) :=
    mass c.p c.s u x / mass c.q c.e u x * (mass c.q c.e t x / mass c.p c.s t x)
  let w (y : ι → α) := c.p y / mass c.p c.s t y * mass c.q c.e t y
  have hv (x) (hx : x ∈ c.e) : 0 < v x :=
    mul_pos (div_pos (mass_pos c.hp u (c.sub hx)) (mass_pos c.hq u hx))
      (div_pos (mass_pos c.hq t hx) (mass_pos c.hp t (c.sub hx)))
  have hw (y) (hy : y ∈ c.s) : 0 ≤ w y :=
    mul_nonneg (div_pos (c.hp y hy) (mass_pos c.hp t hy)).le
      (mass_nonneg (fun x hx => (c.hq x hx).le) t y)
  have he (x : ι → α) : mass w c.s u x =
      mass c.p c.s u x * (mass c.q c.e t x / mass c.p c.s t x) := by
    change (∑ y ∈ fiber c.s u x, w y) =
      (∑ y ∈ fiber c.s u x, c.p y) * (mass c.q c.e t x / mass c.p c.s t x)
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have ha := (mem_fiber.mp hy).2.mono hu
    unfold w
    rw [mass_eq c.p c.s ha, mass_eq c.q c.e ha]
    ring
  have hs : (∑ x ∈ c.e, c.q x * v x) ≤ 1 := by
    calc
      _ = ∑ x ∈ c.e, (c.q x / mass c.q c.e u x) * mass w c.s u x := by
        refine sum_congr rfl fun x _ => ?_
        rw [he]
        unfold v
        ring
      _ ≤ ∑ y ∈ c.s, w y := mass_transfer_le c.hq hw u
      _ = 1 := (mass_transfer c.hp c.q c.sub t).trans c.hq1
  have hl := log_bound c.hq c.hq1 zero_lt_one v hv hs
  rw [Real.log_one] at hl
  apply sub_nonpos.mp
  refine le_trans (le_of_eq ?_) hl
  rw [kl, kl, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have p₁ := mass_pos c.hp u (c.sub hx)
  have p₂ := mass_pos c.hp t (c.sub hx)
  have q₁ := mass_pos c.hq u hx
  have q₂ := mass_pos c.hq t hx
  unfold v
  rw [Real.log_mul (div_pos p₁ q₁).ne' (div_pos q₂ p₂).ne',
    Real.log_div p₁.ne' q₁.ne', Real.log_div q₁.ne' p₁.ne']
  ring

end DependentOverlaps.Reveal.Comparison
