import ReflectedPins.LiftEndpoint

/-! The enhanced slope is derived from the original sampled arrays before it is used in transport. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


open Shear

variable {p n h r : ℕ} {q s t C D ρ E : ℝ} {R : Rows n p q E}

theorem Shear.Plan.cover (A : Plan p h q ρ) (n : ℕ) (hE : 0 ≤ E) :
    E ≤ A.cost n E := by
  unfold Plan.cost
  linarith only [hE,mul_nonneg A.constant_pos.le hE,
    mul_nonneg A.linear_pos.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem Rows.enlarged_slope (hi : R.Integral) (A : Plan p h q ρ)
    (hρ : 0 ≤ ρ) (C : ℝ) :
    (R.enlarge (A.cover n R.pos.le)).Slope C (C-2*ρ) := by
  intro b v hb hv h
  have hh := R.improved A hi hρ (b:=b) hb hv h
  change R.z v+rate p q*((b:ℝ)-v)+(C-(C-2*ρ))*(R.M b-R.M v) ≤ R.z b+2*A.cost n E
  linarith only [hh,A.cover n R.pos.le,R.pos]

def Enhanced (p : ℕ) (q s t C D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E),
    E ≤ ε*n ∧ R.Integral ∧ R.Slope C D ∧ Nonempty (R.Joint s t)

theorem Ready.enhance (P : Ready p q s t) (hh : (h:ℝ)-1 < q)
    (hρ : 0 ≤ ρ) (hb : ρ ≤ h-q) (hu : ρ ≤ 1) (C : ℝ) :
    Enhanced p q s t C (C-2*ρ) := by
  intro ε he
  obtain ⟨A,hA⟩ := Plan.exists_plan hh hb hu (show 0 < ε/2 by positivity) p
  have hc : 0 < A.constant+3 := by linarith only [A.constant_pos]
  obtain ⟨n,E,R,hE,hi,⟨T⟩⟩ := P (ε/2/(A.constant+3)) (by positivity)
  have hm := A.cover n R.pos.le
  refine ⟨n,_,R.enlarge hm,?_,hi,Rows.enlarged_slope hi A hρ C,⟨T.enlarge hm⟩⟩
  rw [div_mul_eq_mul_div] at hE
  unfold Plan.cost
  linarith only [(le_div_iff₀ hc).mp hE,
    mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem Enhanced.bound (P : Enhanced p q s t C D)
    (ht : (p:ℝ)/2 ≤ t) (g : Gain p q D r) (hc : D ≤ C) (hr : C ≤ r) :
    critical (p+1) s t C ≤ 0 := by
  by_contra! hh
  let R₀ := Rows.reprice p q C D r
  let A := |testFactor p q C R₀|+1
  have hp : 0 < A := by unfold A;positivity
  let δ := min 1 (critical (p+1) s t C/(2*A))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hd : δ ≤ critical (p+1) s t C/(2*A) := min_le_right _ _
  obtain ⟨n,E,R,he,hi,hs,⟨T⟩⟩ := P _ (pow_pos hδ 2)
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right (R.pos.trans_le he) (sq_nonneg _)
  have he' := (T.strengthened ht g hc hs (hi.gap hr)).trans
    (R.threshold_decay (R.new_gain g hc) hδ (min_le_left _ _) he)
  have hx : critical (p+1) s t C ≤ testFactor p q C R₀*δ :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact he') hn
  have hl : testFactor p q C R₀ ≤ A :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [hx,hh,(le_div_iff₀ (by positivity : 0 < 2*A)).mp hd,
    mul_le_mul_of_nonneg_right hl hδ.le]

theorem Raw.weaken {q' s' t' : ℝ} (P : Raw p q s t)
    (h₀ : 0 ≤ q') (hq : q' ≤ q) (hs : s' ≤ s) (ht : t' ≤ t) :
    Raw p q' s' t' := by
  intro ε he
  obtain ⟨n,E,hE,⟨T⟩⟩ := P ε he
  exact ⟨n,E,hE,⟨T.weaken h₀ hq hs ht⟩⟩

end ReflectedPins
