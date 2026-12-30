module

public import OrderedCriterion
public import OrderedDefect.CarryLocal
public import OrderedPhases.Perfect

/-!
# A prime-square phase which fails the one-shot factor test
-/

@[expose] public section

noncomputable section
namespace OrderedPhases.Defect

open Finset Power

variable {p : ℕ} [hp : Fact p.Prime] {X D I N : Type}

def root (p : ℕ) : Circle := Circle.exp (2 * Real.pi / (p:ℝ)^2)

theorem root_sq : root p ^ (p^2) = 1 := by
  have hn : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [root,← Circle.exp_nsmul,nsmul_eq_mul,Nat.cast_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ hn),Circle.exp_two_pi]

theorem root_ne : root p ^ p ≠ 1 := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : (p:ℝ) ≠ 0 := by linarith
  rw [root,← Circle.exp_nsmul,nsmul_eq_mul,ne_eq,Circle.exp_eq_one]
  rintro ⟨n,he⟩
  have hh : (1:ℝ) / p = n := by
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    rw [← he]
    field_simp
  have lo : 0 < (n:ℝ) := by rw [← hh]; positivity
  have hi : (n:ℝ) < 1 := by rw [← hh]; exact (div_lt_one (by positivity)).mpr h1
  have : 0 < n := by exact_mod_cast lo
  have : n < 1 := by exact_mod_cast hi
  omega

def meanSum (p : ℕ) [Fact p.Prime] := ∑ b : ZMod p, (root p : ℂ) ^ b.val

theorem mean_ne : meanSum p ≠ 0 := by
  have h : meanSum p = ∑ i ∈ range p, (root p : ℂ)^i := by
    apply sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr (ZMod.val_lt z))
      (fun _ _ _ _ e => ZMod.val_injective p e) _ (fun _ _ => rfl)
    exact fun i hi => ⟨(i : ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  intro hz
  have he := geom_sum_mul (root p : ℂ) p
  rw [← h,hz,zero_mul] at he
  apply root_ne (p := p)
  apply Circle.coe_eq_one.mp
  rw [Circle.coe_pow]
  exact sub_eq_zero.mp he.symm

def phase (τ : X → ZMod p) (x : X) : Circle := root p ^ (τ x).val

theorem no_factor [Fintype X] [Fintype D] [Fintype I] [DecidableEq D]
    (τ : X → ZMod p) (L : I → X → D)
    (z : X → ℤ) (hz : z ∈ relations L) (hm : ∑ x, z x * ((τ x).val : ℤ) = p) :
    ¬ Factors L (phase τ) := by
  intro h
  let a := angle (root p)
  have he : angle ∘ phase τ = fun x => (τ x).val • a := by
    funext x
    apply AddCircle.injective_toCircle one_ne_zero
    rw [Function.comp_apply,exp_angle,AddCircle.toCircle_nsmul,show a = angle (root p) from rfl,
      exp_angle]
    rfl
  have hf := (factors_iff L _).mp h
  rw [he] at hf
  have ha := (local_iff L _).mp hf hz
  rw [LinearMap.mem_ker,eval_apply] at ha
  have u (x : X) : z x • ((τ x).val • a) = (z x * ((τ x).val : ℤ)) • a := by
    rw [mul_smul,natCast_zsmul]
  simp only [u] at ha
  rw [← Finset.sum_smul,hm,natCast_zsmul] at ha
  apply root_ne (p := p)
  have hh := congrArg AddCircle.toCircle ha
  rw [AddCircle.toCircle_nsmul,AddCircle.toCircle_zero] at hh
  simpa only [a,exp_angle] using hh

end OrderedPhases.Defect
