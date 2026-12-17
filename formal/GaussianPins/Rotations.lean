import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Recurrent directions in the circle and a Gaussian rotation of infinite order
-/
noncomputable section
open Set Complex Metric
namespace GaussianPins

/-- A point of the circle with no nontrivial period generates a dense semigroup. -/
lemma dense_powers {u : Circle} (hu : ∀ k : ℕ, 0 < k → u ^ k ≠ 1) :
    DenseRange (fun k : ℕ => u ^ k) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨z,rfl⟩ := e.surjective u
  have hz : addOrderOf z = 0 := by
    by_contra hn
    apply hu _ (Nat.pos_of_ne_zero hn)
    rw [show e z = z.toCircle from AddCircle.homeomorphCircle_apply _ z,
      ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
  apply denseRange_zpow_iff_pow.mp
  have h := e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr hz) e.continuous
  simpa only [Function.comp_def, e, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zsmul] using h

/-- Directions exponentially shadowing the positive powers. -/
def hits (u : Circle) (N : ℝ) (l : ℕ) : Set Circle :=
  ⋃ k : ℕ, ⋃ (_ : l ≤ k), ball (u ^ k) ((N ^ k)⁻¹ ^ 2)
def recurrent (u : Circle) (N : ℝ) := ⋂ l : ℕ, hits u N l

lemma open_hits (u : Circle) (N : ℝ) (l : ℕ) : IsOpen (hits u N l) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem recurrent_Gdelta (u : Circle) (N : ℝ) : IsGδ (recurrent u N) :=
  IsGδ.iInter fun l => (open_hits u N l).isGδ

theorem recurrent_dense {u : Circle} {N : ℝ}
    (hu : DenseRange (fun k : ℕ => u ^ k)) (hN : 0 < N) :
    Dense (recurrent u N) := by
  apply dense_iInter_of_isOpen (open_hits u N)
  intro l
  have hd := (mul_left_surjective (u ^ l)).denseRange.comp hu (continuous_const.mul continuous_id)
  refine Dense.mono ?_ hd
  rintro _ ⟨j, rfl⟩
  apply mem_iUnion.mpr
  refine ⟨l+j, mem_iUnion.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
  rw [Function.comp_apply, ← pow_add]
  exact mem_ball_self (sq_pos_of_pos (inv_pos.mpr (pow_pos hN _)))

theorem hits_often {u v : Circle} {N : ℝ} (h : v ∈ recurrent u N) (l : ℕ) :
    ∃ k, l ≤ k ∧ ‖(v : ℂ) - (u : ℂ)^k‖ < (N^k)⁻¹ ^ 2 := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp h l)
  obtain ⟨e,hk⟩ := mem_iUnion.mp hk
  refine ⟨k,e,?_⟩
  rw [← Circle.coe_pow, ← Complex.dist_eq]
  exact mem_ball.mp hk

/-- The Gaussian integers represented as a predicate. -/
def lattice (z : ℂ) : Prop := ∃ r t : ℤ, z.re = r ∧ z.im = t

lemma lattice.add {z w : ℂ} (hz : lattice z) (hw : lattice w) : lattice (z+w) := by
  obtain ⟨a,b,h,k⟩ := hz
  obtain ⟨c,d,l,m⟩ := hw
  exact ⟨a+c,b+d,by simp [h,l],by simp [k,m]⟩

lemma lattice.mul {z w : ℂ} (hz : lattice z) (hw : lattice w) : lattice (z*w) := by
  obtain ⟨a,b,h,k⟩ := hz
  obtain ⟨c,d,l,m⟩ := hw
  exact ⟨a*c-b*d,a*d+b*c,by simp [h,k,l,m],by simp [h,k,l,m]⟩

lemma lattice.pow {z : ℂ} (hz : lattice z) (n : ℕ) : lattice (z^n) := by
  induction n with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hz

/-- The nonzero idempotent (3,4) in the mod-5 Gaussian ring. -/
def residue (z : ℂ) : Prop :=
  ∃ r t : ℤ, z.re = 3 + 5*r ∧ z.im = 4 + 5*t

lemma residue.mul {z w : ℂ} (hz : residue z) (hw : residue w) : residue (z*w) := by
  obtain ⟨a,b,h,k⟩ := hz
  obtain ⟨c,d,l,m⟩ := hw
  refine ⟨-2+3*(a+c)-4*(b+d)+5*(a*c-b*d),4+3*(b+d)+4*(a+c)+5*(a*d+b*c),?_,?_⟩
  · rw [mul_re,h,k,l,m]; push_cast; ring
  · rw [mul_im,h,k,l,m]; push_cast; ring

lemma residue.pow {z : ℂ} (hz : residue z) (n : ℕ) (hn : 0 < n) : residue (z^n) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    cases n with
    | zero => simpa using hz
    | succ n => rw [pow_succ]; exact (ih (Nat.succ_pos _)).mul hz

lemma residue.not_real {z : ℂ} (hz : residue z) : z.im ≠ 0 := by
  obtain ⟨_,t,_,h⟩ := hz
  intro h0
  have e : (4 : ℤ) + 5*t = 0 := by exact_mod_cast h.symm.trans h0
  omega

theorem recurrent_rotation {b : ℂ} {N : ℝ} {u : Circle}
    (hb : residue b) (hu : b = (N : ℂ) * (u : ℂ)) :
    DenseRange (fun k : ℕ => u ^ k) := by
  apply dense_powers
  intro k hk e
  apply (hb.pow k hk).not_real
  rw [hu, mul_pow, ← Circle.coe_pow, e, Circle.coe_one, mul_one, ← Complex.ofReal_pow]
  exact ofReal_im _

end GaussianPins
