import CutOverlaps.PlaneGainLattice

/-! A test detecting a long translation must see at least one short
edge. Negative coefficients cost the same number of steps. -/

noncomputable section
namespace CutOverlaps.Step.Plane

variable {G : ℂ → ℝ} {u v : ℂ} {r : ℝ}

theorem steps (unit : ∀ z, |G (z+u) - G z| ≤ r) (z : ℂ) (n : ℕ) :
    |G (z+(n:ℂ)*u) - G z| ≤ n*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul]
    exact (abs_sub_le _ (G (z+(n:ℂ)*u)) _).trans
      ((add_le_add (unit _) ih).trans_eq (add_comm _ _))

theorem integer_steps (unit : ∀ z, |G (z+u) - G z| ≤ r) (z : ℂ) (n : ℤ) :
    |G (z+(n:ℂ)*u) - G z| ≤ (↑|n|:ℝ)*r := by
  rcases le_total 0 n with pos|neg
  · rw [abs_of_nonneg pos,← Int.natCast_toNat_eq_self.mpr pos]
    push_cast
    exact steps unit z _
  let k := (-n).toNat
  have ek : (k:ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have en : (k:ℂ) = -(n:ℂ) := by exact_mod_cast ek
  have em : (k:ℝ) = ↑|n| := by rw [abs_of_nonpos neg]; exact_mod_cast ek
  have b := steps unit (z+(n:ℂ)*u) k
  rw [en,neg_mul,add_neg_cancel_right,em,abs_sub_comm] at b
  exact b

theorem two_steps (left : ∀ z, |G (z+u) - G z| ≤ r)
    (right : ∀ z, |G (z+v) - G z| ≤ r) (i j : ℤ) :
    |G ((i:ℂ)*u+(j:ℂ)*v) - G 0| ≤ ((↑|i|:ℝ)+(↑|j|:ℝ))*r := by
  have a := integer_steps left 0 i
  rw [zero_add] at a
  rw [add_mul,add_comm ((↑|i|:ℝ)*r)]
  exact (abs_sub_le _ (G ((i:ℂ)*u)) _).trans (add_le_add (integer_steps right _ j) a)

theorem edge {s a h b N η γ : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : 0 < s)
    (hb : 0 < b) (pg : 0 < γ) (pe : 0 < η)
    (area : a*s^2 ≤ |detPlane u v|) (hu : ‖u‖ ≤ h*s) (hv : ‖v‖ ≤ h*s)
    (price : 4*h*b/(a*s)+2 ≤ N) (cost : N*(2*γ) ≤ η/4)
    {z : ℂ} (hz : ‖z‖ ≤ b) (read : η ≤ G z - G 0)
    (close : ∀ w, ‖z-w‖ ≤ 2*h*s → |G z-G w| ≤ η/2) :
    (∃ t, 2*γ ≤ |G (t+u)-G t|) ∨ ∃ t, 2*γ ≤ |G (t+v)-G t| := by
  obtain ⟨i,j,near,norm⟩ := PlaneGain.lattice ha hh hs hb area hu hv hz
  by_contra! bad
  have steps' := (two_steps (fun z => (bad.1 z).le) (fun z => (bad.2 z).le) i j).trans
    ((mul_le_mul_of_nonneg_right (norm.trans price) (by positivity)).trans cost)
  linarith only [read,(abs_le.mp (close _ near)).2,(abs_le.mp steps').2,pe]

end CutOverlaps.Step.Plane
