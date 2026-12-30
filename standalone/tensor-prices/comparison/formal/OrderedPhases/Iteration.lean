module

public import OrderedPhases.Average

@[expose] public section

/-!
# Shallow induction with an explicit layer input

The only layer hypothesis is an approximation statement on a specified
group of functions on the whole dual, independent of the selected
columns. It is stated separately and is not postulated as a theorem.
In the paper its proof uses filtered differences, the carry estimates,
homogeneous polynomial interpolation and the spanning brackets.
-/

noncomputable section

namespace OrderedPhases.Translation

variable {X J : Type*} [AddGroup X] {p : ℕ}

/-- The remaining homogeneous layer problem. The number r here labels
the paper's layer E_(r+1). Neither the readouts nor the incidence
lattice occur in this hypothesis. -/
def Approximation (X : Type*) [AddGroup X] (p r : ℕ) : Prop :=
  ∀ Z ∈ band X p, Derived Z → Deep r Z → Z 0 = 1 → Invariant r Z →
    ∃ C ∈ ⁅universal X p,universal X p⁆,
      ∀ ℓ, trunc _ (r+1) (Z ℓ) = trunc _ (r+1) (C ℓ)

def Through (X : Type*) [AddGroup X] (p n : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ n → Approximation X p r

theorem universal_zero {g : Functions X p} (hg : g ∈ universal X p) : g 0 = 1 := by
  obtain ⟨w,rfl⟩ := hg
  rw [read_apply]
  simp [code,inputs,readWord,u_zero]

theorem universal_derived {C : Functions X p}
    (hc : C ∈ ⁅universal X p,universal X p⁆) : Derived C :=
  fun ℓ => port_derived_le (fun g hg => at_kernel id g hg ℓ) ∅ ⟨C,hc,rfl,by simp⟩

variable (R : J → Dual X p)

/-- On the cone, the original word is changed by a universal derived
word. Away from it, the auxiliary function only needs to lie in the
band and the prescribed layer. -/
def State (g : Functions X p) (r : ℕ) : Prop :=
  ∃ F ∈ band X p, Derived F ∧ Deep r F ∧
    ∃ c ∈ ⁅universal X p,universal X p⁆, ∀ ℓ ∈ cone R, F ℓ = (g*c) ℓ

theorem start [NeZero p] [Fintype X] [DecidableEq X] {w : Word X}
    (hw : count w ∈ relations (inputs R)) :
    State R (readWord (code (inputs id) u) w) 2 := by
  let g : Functions X p := readWord (code (inputs id) u) w
  have hg : g ∈ universal X p := readWord_mem _ w
  have hn : Derived (g * (initialFix w)⁻¹) := initialFix_discrepancy w
  refine ⟨_,(band X p).mul_mem (universal_le hg) ((band X p).inv_mem (initialFix_mem w)),hn,
    fun ℓ => derived_third p (hn ℓ),1,Subgroup.one_mem _,fun ℓ hℓ => ?_⟩
  rw [mul_one,Pi.mul_apply,Pi.inv_apply,initialFix_cone R hw hℓ,inv_one,mul_one]

variable [Fact p.Prime] [Nonempty J]

theorem advance {g : Functions X p} (hg : g ∈ universal X p) {r : ℕ}
    (ha : Approximation X p r) (hs : State R g r) : State R g (r+1) := by
  obtain ⟨F,hF,hn,hd,c,hc,he⟩ := hs
  have hgc := (universal X p).mul_mem hg ((universal X p).commutator_le_self hc)
  have hcone := fun ℓ hℓ => average_cone R hgc he (ℓ := ℓ) hℓ
  have hz : average F 0 = 1 := by rw [hcone _ (cone_zero R),universal_zero hgc,one_pow]
  obtain ⟨C,hC,hmatch⟩ := ha (average F) (average_mem hF) (average_derived hn)
    (average_deep hd) hz (average_invariant hd)
  refine ⟨F^p * (average F)⁻¹ * C,?_,?_,?_,c*C,Subgroup.mul_mem _ hc hC,?_⟩
  · exact (band X p).mul_mem ((band X p).mul_mem ((band X p).pow_mem hF _)
      ((band X p).inv_mem (average_mem hF))) (universal_le ((universal X p).commutator_le_self hC))
  · intro ℓ
    simp only [Pi.mul_apply,Pi.inv_apply,Pi.pow_apply]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ (hn ℓ) _)
      (Subgroup.inv_mem _ (average_derived hn ℓ))) (universal_derived hC ℓ)
  · intro ℓ
    rw [mul_assoc,Pi.mul_apply,Pi.pow_apply,Pi.mul_apply,Pi.inv_apply]
    apply Subgroup.mul_mem _ (ambient_power p r _ (hd ℓ))
    rw [← trunc_one,map_mul,map_inv,hmatch,inv_mul_cancel]
  intro ℓ hℓ
  have hp : p = p-1+1 := (Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos).symm
  have heq (x : Ambient (ZMod p)) : x^p * (x^(p-1))⁻¹ = x := by
    have hx : x^p = x^(p-1+1) := congrArg (fun n : ℕ => x ^ n) hp
    rw [hx,pow_succ',mul_inv_cancel_right]
  rw [← mul_assoc g,Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,he ℓ hℓ,
    hcone ℓ hℓ,heq]
  rfl

theorem iterate [Fintype X] [DecidableEq X] {n : ℕ} (ha : Through X p n)
    {w : Word X} (hw : count w ∈ relations (inputs R)) :
    State R (readWord (code (inputs id) u) w) (n+1) := by
  suffices ∀ r, 2 ≤ r → r ≤ n+1 → State R (readWord (code (inputs id) u) w) r by
    by_cases hn : n = 0
    · subst n
      obtain ⟨F,hF,hd,hh,hc⟩ := start R hw
      exact ⟨F,hF,hd,fun ℓ => lowerCentralSeries_antitone (by decide : 1 ≤ 2) (hh ℓ),hc⟩
    exact this _ (by omega) le_rfl
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => exact fun _ => start R hw
  | succ r hr ih =>
    intro he
    exact advance R (readWord_mem _ _) (ha r hr (by omega)) (ih (by omega))

theorem shallow_of_layers [Fintype X] [DecidableEq X] {n : ℕ} (ha : Through X p n) :
    Shallow R n := by
  rintro _ ⟨w,rfl⟩ hn
  obtain ⟨F,_,_,hd,c,hc,he⟩ := iterate R ha ((kernel_iff _ w).mp hn)
  refine ⟨restrict R c,restrict_derived R hc,fun j => ?_⟩
  have h := hd (R j)
  rw [he _ (cone_mem R j),Pi.mul_apply] at h
  rw [← restrict_word R]
  exact h

theorem lifts_of_layers [Fintype X] [DecidableEq X] [Finite J] {n : ℕ}
    (hc : Cover (inputs R) 0 n) (ha : Through X p n) : Lifts (inputs R) :=
  (shallow_iff_lifts R hc).mp (shallow_of_layers R ha)

end OrderedPhases.Translation
