module

public import OrderedTranslation.Steps
public import OrderedTranslation.PowerGain
public import OrderedPhases.Band

@[expose] public section

/-!
# Carry propagation for the binomial atoms

The cyclic difference of the i-th binomial is its predecessor minus
choose(p,i) times the top binomial. The second term moves the group
coefficient p-1 layers deeper. Induction on the length of the
difference string handles all carries without an integer ceiling.
-/

namespace OrderedPhases.Calculus

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

def atom (i : ℕ) (g : G) (s : ZMod p) := g ^ s.val.choose i

theorem carry {i : ℕ} (g : G) :
    diff (oneStep (ZMod p)) () (atom (i+1) g) =
      atom i g * atom (p-1) (g ^ p.choose (i+1))⁻¹ := by
  funext x
  change g ^ (x+1).val.choose (i+1) * (g ^ x.val.choose (i+1))⁻¹ =
    g ^ x.val.choose i * ((g ^ p.choose (i+1))⁻¹) ^ x.val.choose (p-1)
  have hp := (Fact.out : p.Prime).one_lt
  have hx := ZMod.val_lt x
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  by_cases h : x.val+1 < p
  · rw [Nat.mod_eq_of_lt h,Nat.choose_succ_succ,pow_add,mul_inv_cancel_right,
      Nat.choose_eq_zero_of_lt (by omega : x.val < p-1),pow_zero,mul_one]
  have he : x.val+1 = p := by omega
  rw [he,Nat.mod_self,Nat.choose_zero_succ,pow_zero,one_mul,
    show x.val.choose (p-1) = 1 by rw [show x.val=p-1 by omega,Nat.choose_self],
    pow_one, ← congrArg (fun k : ℕ => k.choose (i+1)) he, Nat.choose_succ_succ, pow_add,
    (Commute.refl g).pow_pow (x.val.choose i) (x.val.choose (i+1)) |>.eq, mul_inv_rev,
    mul_inv_cancel_left]

theorem atom_weight (gain : Gain G p (p-1)) {b i : ℕ} {g : G} (hi : i < p)
    (hg : g ∈ level G (b+i)) : Weight (addStep (ZMod p)) b (atom i g) := by
  apply Weight.cyclic
  intro js x
  induction js generalizing b i g with
  | nil => exact Subgroup.pow_mem _ (level_mono (by omega : b ≤ b+i) hg) _
  | cons j js ih =>
    cases i with
    | zero =>
      have h : Weight (oneStep (ZMod p)) b (atom 0 g) := by
        unfold atom
        simpa only [Nat.add_zero, Nat.choose_zero_right, pow_one] using
          weight_const (oneStep (ZMod p)) hg
      exact h _ _
    | succ i =>
      cases j
      rw [walk,carry,walk_mul,List.length_cons,← Nat.add_assoc,Nat.add_right_comm,Pi.mul_apply]
      · apply Subgroup.mul_mem
        · exact ih (b := b+1) (i := i) (by omega) (level_mono (by omega) hg)
        have h' : (g ^ p.choose (i+1))⁻¹ ∈ level G (b+1+(p-1)) := by
          apply Subgroup.inv_mem
          obtain ⟨t,ht⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) hi
          rw [ht,pow_mul]
          exact Subgroup.pow_mem _ (level_mono (by omega : b+1+(p-1) ≤ b+(i+1)+(p-1))
            (gain _ (by omega) g hg)) _
        exact ih (b := b+1) (i := p-1) (by omega) h'
      intro y z
      exact (((Commute.refl g).pow_right _).inv_right).pow_pow _ _

end OrderedPhases.Calculus
