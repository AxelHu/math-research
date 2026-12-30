module

public import PhaseRigidity.Orders

@[expose] public section

/-!
# An explicit one-copy catalyst for two different codes

The auxiliary word carries one source-code label and one common flag
at each party. The target phase on the second flag is read after the
alignment. The same auxiliary array occurs on both sides and is nonzero.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor

section Arrays

variable {P D X Y : Type*} [Fintype P] [Fintype X] [Fintype Y] [Fintype D]

omit [Fintype D] in
theorem input_coefficient (R : P → X → D) (f : X → ℂ)
    (hr : Function.Injective (word R)) (x : X) : expand R f identity (word R x) = f x := by
  classical
  rw [expand,Finset.sum_eq_single x]
  · simp [identity,word]
  · intro y _ hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hr.ne (Ne.symm hy))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp only [identity,ite_eq_right (show word R x j ≠ R j y from hj)]),mul_zero]
  · simp

omit [Fintype D] [Fintype X] [Fintype P] in
theorem aux_injective [Nonempty P] (R : P → X → D)
    (hr : Function.Injective (word R)) : Function.Injective (word (auxRead R)) := by
  obtain ⟨j⟩ := ‹Nonempty P›
  intro x y he
  exact Prod.ext (hr (funext fun i => congrArg Prod.fst (congrFun he i)))
    (congrArg (fun u : D × Bool => u.2) (congrFun he j))

theorem Transfer.scale {R : P → X → D} {S : P → Y → D} {f : X → ℂ} {g : Y → ℂ}
    (h : Transfer R S f g 1) (c : ℂ) :
    Transfer R S (fun x => c * f x) (fun y => c * g y) 1 := by
  obtain ⟨U,hu,hh⟩ := h
  refine ⟨U,hu,fun b => ?_⟩
  simp only [expand,mul_assoc,← Finset.mul_sum,one_mul]
  exact congrArg (c * ·) (by simpa only [expand, one_mul] using hh b)

end Arrays



variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
variable (M : Sigma J → Y →ₗ[ZMod p] ZMod p)

variable (q : CirclePhase p (∀ v, X v)) (r : CirclePhase p Y)
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (J v)] [∀ v, Fintype (X v)] [Fintype Y]

/-- The explicit auxiliary input state, with an unnormalized common flag. -/
def flagWeight (a : Alignment L M) :=
  auxWeight (amplitude q) (amplitude (a.back r))

omit [Fintype V] [∀ v, Fintype (J v)] [∀ v, Fintype (X v)] [Fintype Y] [DecidableEq V] in
theorem flag_unit (a : Alignment L M) (x : (∀ v, X v) × Bool) :
    ‖flagWeight L M q r a x‖ = 1 := by
  obtain ⟨x,_|_⟩ := x <;> simp [flagWeight,auxWeight,amplitude,ray_norm]

variable [Nonempty V]

omit [Fintype Y] in
theorem flag_nonzero (hc : Configuration L) (a : Alignment L M) :
    expand (auxRead (parties L)) (flagWeight L M q r a) identity ≠ 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let : Nonempty (Sigma J) := ⟨⟨v,(hc.labels v).some⟩⟩
  have hs : Function.Injective (word (parties L)) :=
    fun _ _ he => hc.sep.read (funext fun j => congrFun he (j,true))
  let x : (∀ v, X v) × Bool := (0,false)
  intro hz
  have he := input_coefficient _ (flagWeight L M q r a) (aux_injective _ hs) x
  rw [hz,Pi.zero_apply] at he
  have h := flag_unit L M q r a x
  rw [← he,norm_zero] at h
  exact zero_ne_one h

/-- The factor `c` is common to the two product arrays and may include
the normalizations of both the original inputs and the flag. -/
def FlagConversion (a : Alignment L M) : Prop :=
  ∀ c : ℂ, Transfer
    (productRead (parties L) (auxRead (parties L)))
    (productRead (targetParties M) (auxRead (parties L)))
    (fun u => c * productWeight (amplitude q) (flagWeight L M q r a) u)
    (fun u => c * productWeight (targetAmplitude r) (flagWeight L M q r a) u) 1

omit [Nonempty V] in
theorem flag_of_certificate (a : Alignment L M) (m : Certificate L q (a.back r) (Fin 2)) :
    FlagConversion L M q r a := by
  let s := a.input.toEquiv.prodCongr (Equiv.refl ((∀ v, X v) × Bool))
  let b (j : Sigma J × Bool) := (Equiv.mulLeft₀ (a.scale j.1) (a.nonzero j.1)).prodCongr
    (Equiv.refl (ZMod p × Bool))
  have h (j : Sigma J × Bool) (x) :
      productRead (targetParties M) (auxRead (parties L)) j (s x) =
        b j (productRead (parties L) (auxRead (parties L)) j x) :=
    Prod.ext (a.read j.1 x.1) rfl
  let w := Bijection.extend (f := productWeight (amplitude q) (flagWeight L M q r a))
    (g := productWeight (targetAmplitude r) (flagWeight L M q r a)) s b h m.catalyst
  exact fun c => w.transfer.scale c

theorem projective_catalyst [Fintype I] [DecidableEq I] [Nonempty I]
    (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (h : Projective L M q r I) :
    ∃ a : Alignment L M, expand (auxRead (parties L)) (flagWeight L M q r a) identity ≠ 0 ∧
      FlagConversion L M q r a := by
  obtain ⟨a,hp,hb⟩ := (projective_two_iff L M q r hc hm).mp (projective_two L M q r hc hm h)
  obtain ⟨_,_,m,_⟩ := (graph_to_catalyst L q (a.back r) hc.sep hp hb).1
  exact ⟨a,flag_nonzero L M q r hc a,flag_of_certificate L M q r a m⟩

end PhaseRigidity
