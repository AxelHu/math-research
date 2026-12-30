module

public import OrderedPhases.Bridge

@[expose] public section

/-!
# The exponent of a lower central layer

If the abelianization has exponent dividing p then every lower
central layer has exponent dividing p. The two cyclic subgroups
in the concrete ambient group give the required initial statement.
-/

namespace OrderedPhases

open scoped commutatorElement

variable {G : Type*} [Group G]

def trunc (G : Type*) [Group G] (r : ℕ) := QuotientGroup.mk' (lowerCentralSeries G r)

theorem trunc_one (r : ℕ) (x : G) : trunc G r x = 1 ↔ x ∈ lowerCentralSeries G r :=
  QuotientGroup.eq_one_iff _

theorem trunc_commute (r : ℕ) {x : G} (hx : x ∈ lowerCentralSeries G r) (y : G) :
    Commute (trunc G (r+1) x) (trunc G (r+1) y) := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement,trunc_one,central_step,Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _)

theorem layer_pow (p : ℕ) (h : ∀ x : G, x^p ∈ lowerCentralSeries G 1) (r : ℕ) :
    ∀ x ∈ lowerCentralSeries G r, x^p ∈ lowerCentralSeries G (r+1) := by
  induction r with
  | zero => exact fun x _ => h x
  | succ r ih =>
    intro x hx
    let π := trunc G (r+2)
    rw [← trunc_one,map_pow]
    rw [central_step,Subgroup.commutator_def] at hx
    induction hx using Subgroup.closure_induction with
    | one => rw [map_one,one_pow]
    | inv x _ h => rw [map_inv,inv_pow,h,inv_one]
    | mul x y hx _ h₁ h₂ =>
      have hm : x ∈ lowerCentralSeries G (r+1) := by rw [central_step]; exact hx
      rw [map_mul,(trunc_commute _ hm y).mul_pow,h₁,h₂,mul_one]
    | mem x hx =>
      obtain ⟨g,_,y,hy,rfl⟩ := hx
      have hm : ⁅g,y⁆ ∈ lowerCentralSeries G (r+1) := by
        rw [central_step]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy
      have he (n : ℕ) : π ⁅g,y^n⁆ = (π ⁅g,y⁆)^n := by
        induction n with
        | zero => rw [pow_zero, pow_zero, commutatorElement_def, mul_one, mul_inv_cancel, inv_one, mul_one, map_one]
        | succ n hn =>
          have eqn : ⁅g,y^(n+1)⁆ = ⁅g,y^n⁆ * (y^n * ⁅g,y⁆ * (y^n)⁻¹) := by
            rw [pow_succ]
            simp only [commutatorElement_def]
            group
          rw [eqn,map_mul,map_mul,map_mul,map_inv,hn,
            (trunc_commute _ hm (y^n)).symm.eq,mul_inv_cancel_right,pow_succ]
      change (π ⁅g,y⁆)^p = 1
      rw [← he,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact (trunc_commute _ (ih y hy) g).symm.eq

namespace Translation

variable {p : ℕ}

def B (s : ZMod p) := u s * A s

theorem B_add (s t : ZMod p) : B (s+t) = B s * B t := by
  unfold B
  rw [A_add,show u (s+t) = u s * (A s * u t * (A s)⁻¹) by rw [conjugate,mul_inv_cancel_left]]
  group

theorem cyclic_powers {f : ZMod p → G} (h : ∀ s t, f (s+t) = f s * f t) (s : ZMod p) :
    f s ^ p = 1 := by
  have h₀ : f 0 = 1 := by
    simpa using (h 0 0).symm
  have he (n : ℕ) : f s ^ n = f (n*s) := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,h]
  rw [he,ZMod.natCast_self,zero_mul,h₀]

theorem ambient_power (p : ℕ) [NeZero p] (r : ℕ) (x : Ambient (ZMod p))
    (hx : x ∈ lowerCentralSeries _ r) : x^p ∈ lowerCentralSeries _ (r+1) := by
  apply layer_pow p _ r x hx
  let π := Group.Abelianization.of (G := Ambient (ZMod p))
  let f : Ambient (ZMod p) →* Group.Abelianization (Ambient (ZMod p)) :=
    { toFun := fun y => π y ^ p
      map_one' := by simp
      map_mul' := by intro x y; rw [map_mul,mul_pow] }
  have hu : N (ZMod p) ≤ f.ker := by
    apply kernel_le
    intro t
    change π (u t) ^ p = 1
    rw [show u t = B t * (A t)⁻¹ by simp [B],map_mul,map_inv,mul_pow,inv_pow,
      ← map_pow,← map_pow,cyclic_powers B_add,cyclic_powers A_add,map_one,inv_one,mul_one]
  intro g
  obtain ⟨n,y,hy,rfl⟩ := (cyclic p).decompose g
  rw [← A_nat,← show commutator (Ambient (ZMod p)) = lowerCentralSeries _ 1 by rfl,
    ← Group.Abelianization.ker_of,MonoidHom.mem_ker]
  change π _ = 1
  rw [map_pow,map_mul,mul_pow,show π y ^ p = 1 from hu hy,← map_pow,cyclic_powers A_add,
    map_one,one_mul]

end Translation
end OrderedPhases
