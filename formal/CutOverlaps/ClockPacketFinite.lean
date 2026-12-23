import CutOverlaps.ClockPacketLength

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

variable {F C A D U M P₀ : ℕ} {τ θ : ℝ}

variable {ρ : ℝ}

theorem finite (l : ℕ) (pl : 0 < l) (pn : 0 < n)
    (widths : Wide q A n ρ) (typ : Typical q l (l*width q) n θ)
    (balanced : Balanced q M (width q) l (θ*l*n))
    (size : ∀ i, n ≤ (r.piece i).length) (loc : ∀ i, z i ∈ Line.segment)
    (acc : Accurate G z B (t*n) (totalDepth A C*l*n))
    (focus : Focus r z B u β m b F)
    (pay : Reserve P₀ C a b d m F t β θ τ ((l:ℝ)*n) (price q.ν id))
    (base : three+8 ≤ θ*n)
    (ca : A ≤ P₀) (cm : M*A ≤ P₀) (ch : totalDepth A C ≤ P₀)
    (deep : ((totalDepth A C:ℝ)+1) ≤ M*ρ)
    (fine : B*period (b+a) ≤ u/8) (pb : 0 < B) (kn : b+a ≤ n)
    (big : 8 ≤ ρ*n) (small : B * period n ≤ 1)
    (wide : F ≤ l*n) (tl : t ≤ l) :
    Efficient q l (C*l*n) (l*width q) (τ*l*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' tl
  have cap : (k+t)*width q ≤ A*(k+t)*n := by
    rw [Nat.mul_comm A,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ widths.2
  have time : M*((k+t)*width q) ≤ P₀*(k+t)*n := by
    apply (Nat.mul_le_mul_left M cap).trans
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cm)
  have eight : 8 ≤ width q := by exact_mod_cast big.trans widths.1
  obtain ⟨D,de,ed⟩ := layer_pick C n (k+t) _ pl pay.width kn
  have h : (k+t)*width q + (k+t)*width q + F + D*(b+a) ≤ totalDepth A C*(k+t)*n := by
    have g := step_limit widths.2 (show k+t ≤ k+t by omega) ed
    omega
  have e := step_room deep widths.1 (show k+t ≤ k+t by omega)
  exact typ.discount pl pn (eight.trans (Nat.le_mul_of_pos_left _ pl)) balanced
    size loc acc focus pay base
    (cap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ca))) time
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ch)) h (by omega) fine ed
    (finishing pl de pb small)

end DistinctPressure.PacketGain.Clock
