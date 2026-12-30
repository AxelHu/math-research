module

public import PricePlane.Spectrum
public import PricePlane.Station

/-!
# A linear rather than quadratic bound for squared block norms

A power register need not come with a specified order on its indexing
set. Reindexing transfers the spectral estimate to arbitrary alphabets.
The cost identity charges the slightly larger bound 2d so that its
additive overhead is independent of dimension.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate
open Fintype Real

variable {B J A : Type*} [Fintype B] [LinearOrder B] [Fintype J] (e : J × J ≃ B)

theorem arbitrary (v : J → Space B) :
    ∑ i, ‖middle e v i‖^2 ≤ (2*(card J : ℝ)-1)*∑ i, ‖v i‖^2 := by
  let p := (equivFin J).symm
  let e' := (p.prodCongr p).trans e
  have hm (i : Fin (card J)) : middle e' (v ∘ p) i = middle e v (p i) :=
    p.sum_comp (fun j => act (create (e (p i,j))) (v j))
  rw [← p.sum_comp (fun i => ‖middle e v i‖^2),← p.sum_comp (fun j => ‖v j‖^2)]
  simp only [← hm]
  exact improved e' (v ∘ p)

theorem blocks [Fintype A] (x : A → J → Space B) :
    (∑ a, ∑ i, ‖middle e (x a) i‖^2) ≤
      (2*(card J : ℝ)-1) * ∑ a, ∑ i, ‖x a i‖^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => arbitrary e (x a)

theorem relaxed [Fintype A] (x : A → J → Space B) :
    (∑ a, ∑ i, ‖middle e (x a) i‖^2) ≤
      2*(card J : ℝ) * ∑ a, ∑ i, ‖x a i‖^2 :=
  (blocks e x).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem program_cost (I : Type*) [Fintype I] [Nonempty I] {d : ℕ} (hd : 0 < d)
    (n : ℕ) (a b lam : ℝ) :
    a * log (card (Finset I)) + b * log (card (Finset I)) -
      (a+b) * log (programSize I) +
      lam * (log √(2*(d : ℝ)^n) + log √((d : ℝ)^n)) =
      (a+b)*log 2 + lam*n*log d + lam/2*log 2 := by
  have hp : 0 < programSize I := pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [← program_twice,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (Nat.cast_ne_zero.mpr hp.ne'),log_sqrt (by positivity),log_sqrt (by positivity),
    log_mul (by norm_num) (by positivity),log_pow]
  ring

theorem station_cost (H J : Type*) [Fintype H] [Fintype J] [Nonempty J]
    (a b lam : ℝ) :
    a * log (card (Finset (Device H J))) + b * log (card (Finset (Device H J))) -
      (a+b)*log (programSize (Device H J)) +
      lam * (log √(2*(card J : ℝ)^card H) + log √((card J : ℝ)^card H)) =
      (a+b)*log 2 + lam*(card H)*log (card J) + lam/2*log 2 := by
  have hp : 0 < card J := card_pos
  let _ : NeZero ((card J ^ card H) * (card J ^ card H)) := ⟨by positivity⟩
  exact program_cost (Device H J) hp (card H) a b lam

end PhasePrices.Plane.Gate
