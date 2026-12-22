import EntropySubgroups.Profile.LowerDistance
import EntropySubgroups.Profile.LowerLabels
import EntropySubgroups.Rates

/-!
# Lower bound for the entropy of two independent laws

Only the distance from the proposed maximum to the logarithms of subgroup
orders is needed. Positive support restriction and the passage to the
packing theorem are both exact. There is no lower cutoff on the distance.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss
open EntropySubgroups.Section

namespace EntropySubgroups.Profile

private theorem outside_range {u v m : ℝ} (h : max u v + 1 ≤ m) :
    log (exp (2*u) + exp (2*v))/2 ≤ m := by
  have he : exp (2*u) + exp (2*v) ≤ exp (2*m) := by
    calc
      _ ≤ 2 * exp (2 * max u v) := by
        rw [two_mul (exp _)]
        exact add_le_add (exp_le_exp.mpr (by linarith only [le_max_left u v]))
          (exp_le_exp.mpr (by linarith only [le_max_right u v]))
      _ ≤ exp 2 * exp (2 * max u v) := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp 2]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [h])
  linarith only [log_le_iff_le_exp (by positivity : 0 < exp (2*u) + exp (2*v)) |>.mpr he]

private theorem log_cost {u v m e : ℝ}
    (h : exp (-(2*(m-u))) + exp (-(2*(m-v))) ≤ 1+e) :
    log (exp (2*u) + exp (2*v))/2 - m ≤ e/2 := by
  have hp : 0 < exp (2*u) + exp (2*v) := by positivity
  have ht := log_le_sub_one_of_pos (mul_pos hp (exp_pos (-(2*m))))
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp, add_mul, ← exp_add, ← exp_add,
    show 2*u + -(2*m) = -(2*(m-u)) by ring, show 2*v + -(2*m) = -(2*(m-v)) by ring] at ht
  linarith only [ht, h]

variable {G : Type*} [AddCommGroup G] [Fintype G] {X Y : G → ℝ}

theorem lower_half (hX : IsLaw X) (hY : IsLaw Y) {u v R : ℝ}
    (hu : u ≤ H X) (hv : v ≤ H Y)
    (hR : ∀ V : AddSubgroup G, R ≤ |max u v - log (Nat.card V)|) :
    log (exp (2*u) + exp (2*v))/2 - Hsum X Y ≤
      exp (3 - log (1 + max 0 ((R-1)/2)) / 3202) / 2 := by
  rcases le_total (max u v + 1) (Hsum X Y) with h | h
  · exact (sub_nonpos.mpr (outside_range h)).trans (by positivity)
  obtain ⟨Ω, inst, w, T, hw, hs, htotal, h₁, h₂⟩ := pair_labels hX hY
  let d := max 0 ((R-1)/2)
  have hl : max u v ≤ discreteEntropy (weight w) (Cover.Y T) := by
    have hx := Cover.D_nonneg hw hs T {true}
    have hy := Cover.D_nonneg hw hs T {false}
    rw [Cover.D, h₁] at hx
    rw [Cover.D, h₂] at hy
    exact max_le (hu.trans (sub_nonneg.mp hx)) (hv.trans (sub_nonneg.mp hy))
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have hsep : Separated (weight w) (Cover.Y T) d :=
    separated_of_order_gap _ _ hw' hs' hl (htotal.le.trans h) hR
  have hpack (i : Bool) : (∑ j : Bool, if i ∈ ({j} : Finset Bool) then (1:ℝ) else 0) ≤ 1 := by
    cases i <;> simp
  have hp := finite_packing hw hs T (fun j => {j}) (fun _ => 1)
    (fun _ => zero_le_one) hpack hsep
  simp only [Fintype.sum_bool, one_mul, Cover.D, htotal, h₁, h₂, add_sub_cancel_right,
    mul_one] at hp
  have hk : 0 ≤ doubling (weight w) (Cover.Y T) :=
    gain_nonneg _ _ _ _ hw' hs' hw' hs'
  apply log_cost
  have hleft : exp (-(2*(Hsum X Y-u))) ≤ exp (-(2*(Hsum X Y-H X))) :=
    exp_le_exp.mpr (by linarith only [hu])
  have hright : exp (-(2*(Hsum X Y-v))) ≤ exp (-(2*(Hsum X Y-H Y))) :=
    exp_le_exp.mpr (by linarith only [hv])
  exact (add_le_add hleft hright).trans
    (hp.trans (add_le_add le_rfl (loss_power_bound hk (le_max_left _ _))))

theorem lower (hX : IsLaw X) (hY : IsLaw Y) {u v R : ℝ}
    (hu : u ≤ H X) (hv : v ≤ H Y)
    (hR : ∀ V : AddSubgroup G, R ≤ |max u v - log (Nat.card V)|) :
    log (exp (2*u) + exp (2*v))/2 - Hsum X Y ≤
      exp (3 - log (1 + max 0 ((R-1)/2)) / 3202) :=
  (lower_half hX hY hu hv hR).trans (half_le_self (exp_pos _).le)

end EntropySubgroups.Profile
