module

public import PhaseRigidity.Rank
public import PhaseRigidity.Parity

@[expose] public section

/-!
# Matrix transport and quantitative obstruction

One two-step transition incurs two edge errors. Multiplication by the
transpose of the middle matrix preserves rank, so the proof never needs
to assign a common basis or a common exceptional subspace to the errors.
-/

namespace PhaseRigidity

open Matrix

variable {V F I : Type*} [Field F] [Fintype I] [DecidableEq I]

namespace Network

variable (G : Network V Fˣ) (U : V → Matrix I I F)

/-- Approximate transport in rank distance. -/
def Transport (d : ℕ) : Prop :=
  ∀ ⦃x y a⦄, G.edge x y a → Near (U y) ((a : F) • U x) d

variable {G U} {x y : V} {a : Fˣ} {d n : ℕ}

theorem Transport.walk (h : G.Transport U d) (w : G.Walk x y n a) :
    Near (U y) ((a : F) • U x) (n*d) := by
  induction w with
  | nil => rw [Units.val_one,one_smul]; exact Near.refl _ _
  | @snoc y z n a b _ e ih =>
    have hh := (h e).trans (ih.scale (b : F))
    rwa [smul_smul,← Units.val_mul,mul_comm b a,Nat.add_comm d,← Nat.succ_mul] at hh

theorem Transport.closed (h : G.Transport U d) (hu : IsUnit (U x)) (w : G.Walk x x n a)
    (hs : n*d < Fintype.card I) : a = 1 := by
  apply Units.ext
  rw [Units.val_one]
  exact Near.rigid hu (by rw [one_smul]; exact (h.walk w).symm) hs

theorem Transport.obstruction [Fintype V] (h : G.Transport U d) (hu : ∀ x, IsUnit (U x))
    (fail : ¬ G.Consistent) :
    ∃ x n a, n < 2 * Fintype.card V ∧ G.Walk x x n a ∧ a ≠ 1 ∧
      Fintype.card I ≤ n*d := by
  obtain ⟨x,n,a,hn,hw,ha⟩ := exists_obstruction fail
  exact ⟨x,n,a,hn,hw,ha,le_of_not_gt fun hs => ha (h.closed (hu x) hw hs)⟩

end Network

namespace Graph

variable (G : Graph V Fˣ) (U : V → Matrix I I F)

/-- Simultaneous invertible matrices with a rank tolerance on each edge. -/
structure Approx (d : ℕ) : Prop where
  unit : ∀ x, IsUnit (U x)
  edge : ∀ ⦃x y a⦄, G.edge x y a →
    Near ((U x).transpose * U y) ((a : F) • (1 : Matrix I I F)) d

structure Exact : Prop where
  unit : ∀ x, IsUnit (U x)
  edge : ∀ ⦃x y a⦄, G.edge x y a →
    (U x).transpose * U y = (a : F) • (1 : Matrix I I F)

/-- Feasibility on the given finite coordinate set. -/
def Solves (G : Graph V Fˣ) (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∃ U : V → Matrix I I F, G.Exact U

variable {G U} {d : ℕ}

theorem Exact.approx (h : G.Exact U) : G.Approx U 0 :=
  ⟨h.unit,fun _ _ _ he => near_zero.mpr (h.edge he)⟩

theorem Approx.transport (h : G.Approx U d) : G.pairs.Transport U (2*d) := by
  rintro x z _ ⟨y,a,b,ha,hb,rfl⟩
  have h₁ := (h.edge (G.symm ha)).scale ((b : F) / a)
  rw [← Matrix.mul_smul,smul_smul,div_mul_cancel₀ _ a.ne_zero] at h₁
  rw [Units.val_div_eq_div_val,two_mul]
  exact Near.cancel_left ((Matrix.isUnit_transpose _).mpr (h.unit y))
    ((h.edge hb).trans h₁.symm)

theorem Exact.transport (h : G.Exact U) {x y n a} (hw : G.pairs.Walk x y n a) :
    U y = (a : F) • U x := by
  apply near_zero.mp
  simpa only [mul_zero] using h.approx.transport.walk hw

theorem Exact.balanced [Nonempty I] (h : G.Exact U) : G.Balanced := by
  intro x n a hw
  exact h.approx.transport.closed (h.unit x) hw (by simp [Fintype.card_pos])

theorem Approx.obstruction [Fintype V] (h : G.Approx U d) (fail : ¬ G.Balanced) :
    ∃ x n a, n < 2 * Fintype.card V ∧ G.pairs.Walk x x n a ∧ a ≠ 1 ∧
      Fintype.card I ≤ 2*n*d := by
  obtain ⟨x,n,a,hn,hw,ha,hd⟩ := h.transport.obstruction h.unit fail
  exact ⟨x,n,a,hn,hw,ha,by rwa [mul_comm 2 n,mul_assoc]⟩

theorem Approx.balanced [Fintype V] (h : G.Approx U d)
    (hsmall : 2 * (2 * Fintype.card V - 1) * d < Fintype.card I) :
    G.Balanced := by
  by_contra hf
  obtain ⟨_,n,_,hn,_,_,hd⟩ := h.obstruction hf
  exact hsmall.not_ge (hd.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (by omega : n ≤ 2 * Fintype.card V - 1))))

end Graph

end PhaseRigidity
