module

public import PricePlane.Measurement
public import PricePlane.Payload

/-!
# A concrete station with all control blocks

The controls have arbitrary multiplicities and arbitrary correlated
data. Encoding, the common middle operation and decoding are bounded
on the whole direct sum. The retained register can be half of a
normalized EPR, including when the inputs vary by control word.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Real

variable {B J A : Type*} [Fintype B] [LinearOrder B] [Fintype J] [Fintype A]

omit [LinearOrder B] in
theorem encode_blocks (enc : A → Register B →ₗᵢ[ℂ] Space B) (x : A → Register B) :
    ∑ a, ‖enc a (x a)‖^2 = ∑ a, ‖x a‖^2 :=
  Finset.sum_congr rfl fun a _ => by rw [(enc a).norm_map]

theorem common_blocks (e : J × J ≃ B) (x : A → J → Space B) :
    (∑ a, ∑ i, ‖middle e (x a) i‖^2) ≤ (card J : ℝ)^2 * ∑ a, ∑ i, ‖x a i‖^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => middle_bound e (x a)

omit [LinearOrder B] in
theorem decode_blocks (dec : A → Space B →ₗ[ℂ] Register B) {d : ℝ}
    (h : ∀ a y, ‖dec a y‖^2 ≤ d*‖y‖^2) (x : A → Space B) :
    ∑ a, ‖dec a (x a)‖^2 ≤ d * ∑ a, ‖x a‖^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => h a _

variable {I H : Type*} [Fintype H] [DecidableEq H] [DecidableEq I]
    [DecidableEq J] [Nonempty J]

abbrev Device (H J : Type*) [Fintype H] [Fintype J] :=
  Fin ((card J ^ card H) * (card J ^ card H))

def entries (H J : Type*) [Fintype H] [DecidableEq H] [Fintype J] :
    (H → J) × (H → J) ≃ Device H J :=
  Fintype.equivOfCardEq (by rw [card_prod,card_fun]; exact (card_fin _).symm)

theorem station [Fintype I] (v : H → I) :
    ∃ (enc : Words v → Register (Device H J) →ₗᵢ[ℂ] Space (Device H J))
      (dec : Words v → Space (Device H J) →ₗ[ℂ] Register (Device H J)),
      (∀ x : Words v → Space (Device H J), ∑ w, ‖dec w (x w)‖^2 ≤ (card J : ℝ)^card H * ∑ w, ‖x w‖^2) ∧
      (∀ (w : Words v) (u : (H → J) → ℂ) r b,
        dec w (middle (entries H J) (fun a => enc w (column r (u a))) b) =
          column r (u (pullback v w J b))) := by
  have hp : 0 < card J := card_pos
  let _ : NeZero ((card J ^ card H) * (card J ^ card H)) := ⟨by positivity⟩
  obtain ⟨enc,dec,hd,h⟩ := controlled_sort (entries H J) v
  exact ⟨enc,dec,decode_blocks dec hd,fun w u r b => h w (fun a => column r (u a)) b⟩

theorem station_charge (H J : Type*) [Fintype H] [Fintype J] [Nonempty J]
    (a b lam : ℝ) :
    a * log (card (Finset (Device H J))) + b * log (card (Finset (Device H J))) -
      (a+b)*log (programSize (Device H J)) +
      lam * (log ((card J : ℝ)^card H) + log √((card J : ℝ)^card H)) =
      (a+b)*log 2 + (3/2)*lam*(card H)*log (card J) := by
  have hp : 0 < card J := card_pos
  let _ : NeZero ((card J ^ card H) * (card J ^ card H)) := ⟨by positivity⟩
  exact program_charge (Device H J) hp (card H) a b lam

end PhasePrices.Plane
