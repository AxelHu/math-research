import CutOverlaps.HistoryScanRoot
import CutOverlaps.HistoryScanBill

/-! Aggregate the three prices. The initial square and
the first observed tier can use different precisions. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable [Fintype A] (p : Normal F K D I V i r)
    {J s : ℕ} {T : Set (Path q.R)}
    (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)

open Clock (Reserve entryFee unitFee)
variable {C E P U N : ℕ} {τ θ ρ : ℝ}

include cap
theorem Typical.discount
    (typ : Typical q φ I (k+t) v n θ) (positive : 0 < k+t)
    (balance : pointPrice q p (v+U) ≤ pointPrice q p v + pointPrice q p U + θ*(k+t:ℕ)*n)
    (size : ∀ a, n ≤ (q.word a).length) (loc : ∀ i, z i ∈ I)
    (acc : Accurate φ I z B (t*n) w) (focus : Focus q φ I z B e β m H)
    (pay : Reserve (reserveIndex P) C a b (2*d) m H t β θ τ
      (((k+t:ℕ):ℝ)*n) (Dictionary.price q.ν id))
    (small : θ ≤ 1) (base : (J:ℝ)+5 ≤ θ*n)
    (low : v ≤ P*(k+t)*n) (time : U ≤ P*(k+t)*n) (top : w ≤ P*(k+t)*n)
    (scale : v+v+H+E*(b+a) ≤ w) (enough : w+H ≤ v+U)
    (pb : 0 < B) (fine : B*period a ≤ e)
    (bound : E*(b+a) ≤ (C+2)*(k+t)*n)
    (end' : B*period (E*(b+a)) ≤ period L) :
    Efficient q p (k+t) L v (τ*(k+t:ℕ)*n) := by
  obtain ⟨init,info⟩ := typ.starting p cap balance m
  obtain ⟨s,T,loss,both,_,band,rare⟩ := typ
  let V₀ := v+s+H
  have endScale : V₀+E*(b+a) ≤ w := by unfold V₀; omega
  have vw : V₀ ≤ w := by omega
  have last : B*period (V₀+E*(b+a)) ≤ period L :=
    (mul_le_mul_of_nonneg_left (Jet.anti (Nat.le_add_left _ _)) pb.le).trans end'
  apply terminal (k := k) (j := v) p size acc endScale last
  refine (Clock.total_cost q.paths _ (tier q φ k t v z V₀) (start q φ k t v)).trans ?_
  have high := focus.climb p size acc band (show v+s+H ≤ V₀ from le_rfl)
    enough endScale fine pb pay.signal pay.unit rare v
  have root := band.root p cap (by omega) loc H
  have one : (1:ℝ) ≤ ((k+t:ℕ):ℝ) := by exact_mod_cast positive
  have raised : (J:ℝ)+5 ≤ θ*(((k+t:ℕ):ℝ)*n) := by
    rw [←mul_assoc]
    exact base.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right pay.positive.le one) (Nat.cast_nonneg _))
  have emb : ((v+s+H:ℕ):ℝ) ≤ (reserveIndex P:ℝ)*(((k+t:ℕ):ℝ)*n) := by
    rw [←mul_assoc]
    exact_mod_cast (vw.trans top).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show P ≤ reserveIndex P by
        unfold reserveIndex; omega)))
  have rootCost := front_cost (d := 2*d) pay.positive.le small pay.one raised
    emb (by rw [←mul_assoc]; exact loss) pay.extra rare
  have lim := Nat.cast_le (α := ℝ) |>.mpr bound
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] at lim
  rw [mul_assoc τ]
  refine pay.combine (E := fee J (k+t) v n θ) (E' := fee J (k+t) U n θ)
    (fee_cost pay.positive small base positive low) (fee_cost pay.positive small base positive time)
    init (root.trans rootCost) ?_ lim high
  rw [←mul_assoc θ]
  exact info

end CutOverlaps.History.Sets.Scan
