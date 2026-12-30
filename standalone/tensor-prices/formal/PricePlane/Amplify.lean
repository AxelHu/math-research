module

public import PricePlane.EfficientLedger

/-!
# Amplification removes the entire distance-dependent overhead

A single control on words has only one movement overhead. Applying the
bound separately on every letter would not justify the conclusion.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Real Filter Fintype

abbrev Alphabet (d n : ℕ) := Fin ((d^n)*(d^n))

def cost (d n : ℕ) (a b lam : ℝ) :=
  a * log (card (Finset (Alphabet d n))) + b * log (card (Finset (Alphabet d n))) -
    (a+b)*log (programSize (Alphabet d n)) +
    lam * (log √(2*(d : ℝ)^n) + log √((d : ℝ)^n))

theorem cost_eq {d : ℕ} (hd : 0 < d) (n : ℕ) (a b lam : ℝ) :
    cost d n a b lam =
      n * (lam * log d) + ((a+b)*log 2 + lam/2 * log 2) := by
  let _ : NeZero ((d^n)*(d^n)) := ⟨by positivity⟩
  exact (program_cost (Alphabet d n) hd n a b lam).trans (by ring)

theorem cost_tendsto {d : ℕ} (hd : 0 < d) (a b lam : ℝ) :
    Tendsto (fun n : ℕ => cost d n a b lam / n) atTop (nhds (lam*log d)) := by
  have h := (tendsto_const_nhds (x := lam*log d)).add
    ((tendsto_const_nhds (x := (a+b)*log 2 + lam/2 * log 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [cost_eq hd,add_div ((n : ℝ) * _),mul_div_cancel_left₀ _ (by positivity)]

theorem amplify {d : ℕ} (hd : 0 < d) {a b lam P Q : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n*Q ≤ n*P + cost d n a b lam) :
    Q ≤ P + lam*log d := by
  by_contra! h₁
  have ht := (tendsto_const_nhds (x := P)).add (cost_tendsto hd a b lam)
  obtain ⟨n,h₂,hn,h₃⟩ :=
    (h.and_eventually ((eventually_gt_atTop 0).and (ht.eventually_lt_const h₁))).exists
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he := mul_lt_mul_of_pos_left h₃ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at he
  exact h₂.not_gt he

end PhasePrices.Plane.Gate
