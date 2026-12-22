import EntropySubgroups.Orders.Mean
import EntropySubgroups.Orders.Prime

/-!
# Entropy increments on discrete abelian groups

In prime order there are just two possible subgroup sizes, giving the two
ends of the entropy interval. In general a small increment locates the
current convolution power close to a finite subgroup in entropy distance.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss
namespace EntropySubgroups

variable {Ω G : Type*} [AddCommGroup G] (w : Ω → ℝ) (X : Ω → G)
    (hw : ∀ x, 0 < w x) (hs : HasSum w 1)
    (he : Summable (fun x => w x * (-log (w x))))
    {n : ℕ} (hn : 0 < n)

include hw hs he hn

/-- The separation is measured at order n. -/
theorem iid_increment {d : ℝ}
    (hd : Away (weight (fun _ : Fin n => w)) (Cover.Y (fun _ : Fin n => X)) d) :
    log (1+1/(n:ℝ))/2 * (1-incrementLoss d) ≤ iidEntropy w X (n+1) - iidEntropy w X n := by
  have hd' := Orders.away_iid_succ w X hw hs he n hd
  refine mean_deletion hn (fun _ => hw) (fun _ => hs) (fun _ => he)
    (fun _ => X) ?_ hd'
  simp only [Orders.iid_deficit_erase w X hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add_one]

/-- No restriction on the convolution order relative to the prime. -/
theorem prime_increment (hp : (Nat.card G).Prime) :
    let d := min (iidEntropy w X n) (log (Nat.card G) - iidEntropy w X n) / 2
    log (1+1/(n:ℝ))/2 * (1-incrementLoss d) ≤ iidEntropy w X (n+1) - iidEntropy w X n := by
  have ht := weight_hasSum (fun _ : Fin n => hw) (fun _ => hs)
  exact iid_increment w X hw hs he hn
    (Orders.away_prime _ (Cover.Y (fun _ : Fin n => X)) ht hp)

/-- Inverse statement for any fixed relative shortfall. -/
theorem subgroup_of_shortfall {ε : ℝ} (hε : 0 < ε)
    (hgap : iidEntropy w X (n+1) - iidEntropy w X n < log (1+1/(n:ℝ))/2 * (1-ε)) :
    ∃ V : AddSubgroup G, Finite V ∧
      countableGap (weight (fun _ : Fin n => w)) (Cover.Y (fun _ : Fin n => X)) V <
        4 * exp 12800 * (7 - log (ε/12)) := by
  by_contra! h
  have ha := iid_increment w X hw hs he hn
    (d := 4 * exp 12800 * (7 - log (ε/12))) h
  have hk : 7 - 4 * exp 12800 * (7 - log (ε/12)) / exp 12800 / 4 = log (ε/12) := by
    field_simp
    ring
  rw [incrementLoss, hk, exp_log (by positivity),
    show 12*(ε/12) = ε by ring] at ha
  exact hgap.not_ge ha

end EntropySubgroups
