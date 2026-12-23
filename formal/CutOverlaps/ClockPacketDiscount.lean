import CutOverlaps.ClockPacketReserve

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {l L : ℕ} {e γ β : ℝ} {P Q : Piece G}

variable {k t v j n b a w : ℕ} {B : ℝ} {z : Fin d → ℝ} {u : ℝ}

variable {c N L₀ : ℕ} {T : Set (Path q.A)} {η : ℝ}

variable {F C A D U : ℕ} {τ θ : ℝ}

theorem Typical.discount
    (typ : Typical q (k+t) v n θ) (positive : 0 < k+t) (nn : 0 < n) (big : 8 ≤ v)
    (balance : pointPrice q (v+U) ≤ pointPrice q v + pointPrice q U + θ*(k+t:ℕ)*n)
    (size : ∀ i, n ≤ (r.piece i).length) (loc : ∀ i, z i ∈ Line.segment)
    (acc : Accurate G z B (t*n) w) (focus : Focus r z B u β m b F)
    (pay : Reserve A C a b d m F t β θ τ (((k+t:ℕ):ℝ)*n) (price q.ν id))
    (base : three+8 ≤ θ*n)
    (cap : v ≤ A*(k+t)*n) (time : U ≤ A*(k+t)*n) (top : w ≤ A*(k+t)*n)
    (scale : v+v+F+D*(b+a) ≤ w) (enough : w+F ≤ v+U)
    (fine : B*period (b+a) ≤ u/8)
    (bound : D*(b+a) ≤ (C+2)*(k+t)*n)
    (end' : B*period (D*(b+a)) ≤ period L) :
    Efficient q (k+t) L v (τ*(k+t:ℕ)*n) := by
  obtain ⟨j,cost,left,init,info⟩ := typ.starting big balance m
  obtain ⟨s,T,loss,both,_,band,rare⟩ := typ
  let V := v+s+F
  have endScale : V+D*(b+a) ≤ w := by unfold V; omega
  have vw : V ≤ w := by omega
  have jv : V ≥ j := by unfold V; omega
  have last : B*period (V+D*(b+a)) ≤ period L := by
    have high : period (V+D*(b+a)) ≤ period (D*(b+a)) :=
      tolerance_anti (by exact_mod_cast Nat.le_add_left (D*(b+a)) V)
    rcases le_total B 0 with neg|pos
    · exact (mul_nonpos_of_nonpos_of_nonneg neg (period_pos _).le).trans (period_pos _).le
    exact (mul_le_mul_of_nonneg_left high pos).trans end'
  apply terminal (k := k) (j := j) r size loc acc endScale last
  refine (total_cost q.paths _ (tier q k t j z V) (start q k t j)).trans ?_
  have high := focus.climb size loc acc band (show v+s+F ≤ V from le_rfl)
    enough endScale fine pay.signal pay.unit rare j
  have root := band.root_price loc jv
  have c := fee_upper pay.positive.le base positive nn cap
  have e := fee_upper pay.positive.le base positive nn time
  have emb := Nat.cast_le (α := ℝ) |>.mpr (vw.trans top)
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc] at emb
  have rootCost := entry_bound (d := d) (j := j) pay.positive.le pay.size pay.one
    emb (show V = v+s+F from rfl) (by rw [←mul_assoc]; exact loss)
    (by rw [←mul_assoc]; exact cost.trans (add_le_add le_rfl c)) pay.extra (by omega) rare
  rw [mul_assoc (q.paths.real Tᶜ)] at rootCost
  have lim := Nat.cast_le (α := ℝ) |>.mpr bound
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] at lim
  rw [mul_assoc τ]
  refine pay.combine (E := allowanceAt (k+t) v n θ) (E' := fee (k+t) U n θ) ?_ ?_ init
    (root.trans rootCost) ?_ lim high
  · rwa [← mul_assoc]
  · rw [←mul_assoc]
    unfold allowanceAt at e
    linarith only [e]
  rw [←mul_assoc]
  exact info

end DistinctPressure.PacketGain.Clock
