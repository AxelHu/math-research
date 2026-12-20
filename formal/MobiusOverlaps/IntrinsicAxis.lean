import MobiusOverlaps.Attractor
import MobiusOverlaps.Counts

/-! The attractor is infinite and lies on the intrinsic axis. On this
actual set, not only on the entire axis, equality of maps of length
n is precisely equality of their digit words. -/

noncomputable section
open Set Function
open scoped Classical
namespace MobiusOverlaps.Example
open Normal

theorem body_normal (i : Bool) (x : Point) : (body i x).2 = factor i x • x.2 := by
  cases i
  · rfl
  · simp [body,special,num,axis,factor,smul_smul,mul_comm]

theorem step_normal (a : Letter) (x : Point) :
    (step a x).2 = factor a.1 x • turn a.2 x.2 := by
  rw [step,body_normal,factor_rotate]
  rfl

theorem norm2_nonneg (v : Vector) : 0 ≤ norm2 v := by
  unfold norm2
  positivity

theorem step_contracts_normal (a : Letter) {x : Point} (hx : x ∈ unit) :
    norm2 (step a x).2 ≤ (1/9 : ℝ)^2 * norm2 x.2 := by
  have smul (r : ℝ) (v : Vector) : norm2 (r • v) = r^2 * norm2 v := by
    simp [norm2]
    ring
  rw [step_normal,smul,turn_norm]
  have h := factor_bounds a.1 hx
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/25).trans h.1) h.2 2) (norm2_nonneg _)

theorem on_axis {x : Point} (hx : x ∈ attractor) : x = axis x.1 := by
  have cont : Continuous (fun v : Point => norm2 v.2) := by unfold norm2; fun_prop
  obtain ⟨z,hz,maximum⟩ := compact.exists_isMaxOn ⟨_,contains_zero⟩ cont.continuousOn
  obtain ⟨a,y,hy,e⟩ := backward hz
  have h := step_contracts_normal a (in_unit hy)
  rw [e] at h
  have zy : norm2 y.2 ≤ norm2 z.2 := maximum hy
  have xz : norm2 x.2 ≤ norm2 z.2 := maximum hx
  have zero : x.2 = 0 := by
    by_contra ne
    have pos := sq_positive (x := (0,x.2)) (fun h => by
      have e := congrArg Prod.snd h
      exact ne e)
    simp only [sq] at pos
    linarith
  exact Prod.ext rfl zero

theorem body_on_axis (i : Bool) {x : Point} (hx : x ∈ attractor) :
    body i x ∈ attractor := by
  have fix : rotate false x = x := by
    exact (congrArg (rotate false) (on_axis hx)).trans ((rotate_axis _ _).trans (on_axis hx).symm)
  have h := forward (i,false) hx
  change body i (rotate false x) ∈ attractor at h
  rwa [fix] at h

theorem eval_attractor (w : List Bool) {x : Point} (hx : x ∈ attractor) :
    eval w x ∈ attractor := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact body_on_axis i ih

theorem infinite : attractor.Infinite := by
  intro fin
  letI := fin.fintype
  let n := Fintype.card ↥attractor
  let points : Bits n → ↥attractor := fun w =>
    ⟨eval (List.ofFn w) 0,eval_attractor _ contains_zero⟩
  have inj : Injective points := by
    intro w z h
    apply List.ofFn_injective
    exact eval_level (in_unit contains_zero) (by simp) (congrArg Subtype.val h)
  have bound : Fintype.card (Bits n) ≤ n := Fintype.card_le_of_injective points inj
  rw [bits_card] at bound
  exact (Nat.lt_two_pow_self).not_ge bound

def onAttractor (n : ℕ) (w : Spelling n) : ↥attractor → Sphere :=
  fun x => full n w (some x.val)

theorem onAttractor_iff {n : ℕ} (w z : Spelling n) :
    onAttractor n w = onAttractor n z ↔ restricted n w = restricted n z := by
  constructor
  · intro eq
    have h := congrFun eq ⟨0,contains_zero⟩
    have at_zero (a : Spelling n) :
        onAttractor n a ⟨0,contains_zero⟩ = some (eval (List.ofFn a.1) 0) := by
      change restrictAxis (encode a) (some 0) = _
      rw [restrict_eq,digits_of]
      exact digits_eval _ (in_unit contains_zero)
    rw [at_zero,at_zero] at h
    exact (restricted_iff _ _).mpr (List.ofFn_injective
      (eval_level (in_unit contains_zero) (by simp) (Option.some.inj h)))
  · intro eq
    funext x
    change full n w (some x.val) = full n z (some x.val)
    rw [on_axis x.property]
    exact congrFun eq (some x.val.1)

end MobiusOverlaps.Example
