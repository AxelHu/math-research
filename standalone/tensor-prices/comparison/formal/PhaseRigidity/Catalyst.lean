module

public import PhaseDetection.TensorMonomial
public import PhaseDetection.TensorGrouping

@[expose] public section

/-!
# A common-flag catalyst

A monomial conversion on two grouped copies gives a one-copy conversion
with the direct sum of source and target as catalyst. The auxiliary
alphabet at each party is exactly the original alphabet times one bit.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor

variable {P A X : Type*} [Fintype P]
variable {R : P → X → A} {f g : X → ℂ}

/-- A conversion certificate retaining its input and alphabet bijections. -/
structure Monomial (R : P → X → A) (f g : X → ℂ) where
  perm : X ≃ X
  localPerm : P → A ≃ A
  phase : P → A → ℂ
  norm : ∀ j a, ‖phase j a‖ = 1
  read : ∀ j x, R j (perm x) = localPerm j (R j x)
  weight : ∀ x, f x * ∏ j, phase j (R j x) = g (perm x)

theorem Monomial.converts [Fintype X] [Fintype A] (m : Monomial R f g) : Converts R f g :=
  converts_of_monomial R f g m.perm m.localPerm m.phase m.norm m.read m.weight

def Monomial.scale (m : Monomial R f g) (c : ℂ) :
    Monomial R (fun x => c * f x) (fun x => c * g x) where
  perm := m.perm
  localPerm := m.localPerm
  phase := m.phase
  norm := m.norm
  read := m.read
  weight x := by rw [mul_assoc,m.weight]

/-- One shared auxiliary flag, copied to all participants. -/
def auxRead (R : P → X → A) (j : P) (t : X × Bool) := (R j t.1,t.2)

def auxWeight (f g : X → ℂ) (t : X × Bool) := if t.2 then g t.1 else f t.1

def productRead {Y B : Type*} (R : P → X → A) (S : P → Y → B) (j : P) (u : X × Y) :=
  (R j u.1,S j u.2)

def productWeight {Y : Type*} (f : X → ℂ) (h : Y → ℂ) (u : X × Y) := f u.1 * h u.2

/-- With flag zero, apply the two-copy bijection. With flag one,
exchange the two inputs. In both cases exchange the flags. -/
def flagPerm (e : (Fin 2 → X) ≃ (Fin 2 → X)) : X × X × Bool ≃ X × X × Bool where
  toFun
    | (x,y,false) => (e ![x,y] 0,e ![x,y] 1,true)
    | (x,y,true) => (y,x,false)
  invFun
    | (x,y,false) => (y,x,true)
    | (x,y,true) => (e.symm ![x,y] 0,e.symm ![x,y] 1,false)
  left_inv := by
    rintro ⟨x,y,_|_⟩
    · have he (t : Fin 2 → X) : ![t 0,t 1] = t := (finTwoArrowEquiv X).symm_apply_apply t
      simp only [he,Equiv.symm_apply_apply]
      rfl
    rfl
  right_inv := by
    rintro ⟨x,y,_|_⟩
    · rfl
    have he (t : Fin 2 → X) : ![t 0,t 1] = t := (finTwoArrowEquiv X).symm_apply_apply t
    simp only [he,Equiv.apply_symm_apply]
    rfl

abbrev Two (R : P → X → A) (f g : X → ℂ) :=
  Monomial (groupedRead (Fin 2) R) (groupedWeight (Fin 2) f) (groupedWeight (Fin 2) g)

/-- The same auxiliary state occurs in both arguments. -/
def Monomial.catalyst (m : Two R f g) :
    Monomial (productRead R (auxRead R))
      (productWeight f (auxWeight f g)) (productWeight g (auxWeight f g)) where
  perm := flagPerm m.perm
  localPerm j := flagPerm (m.localPerm j)
  phase j u := if u.2.2 then 1 else m.phase j ![u.1,u.2.1]
  norm := by
    rintro j ⟨x,y,_|_⟩ <;> simp [m.norm]
  read := by
    rintro j ⟨x,y,_|_⟩
    · have hr := m.read j ![x,y]
      have he : groupedRead (Fin 2) R j ![x,y] = ![R j x,R j y] := by
        funext i
        fin_cases i <;> rfl
      rw [he] at hr
      exact Prod.ext (congrFun hr 0) (Prod.ext (congrFun hr 1) rfl)
    rfl
  weight := by
    rintro ⟨x,y,_|_⟩
    · have h := m.weight ![x,y]
      have he (j : P) : groupedRead (Fin 2) R j ![x,y] = ![R j x,R j y] := by
        funext i
        fin_cases i <;> rfl
      simp only [groupedWeight,Fin.prod_univ_two,he] at h
      exact h
    simp [flagPerm,productRead,productWeight,auxRead,auxWeight,mul_comm]

/-- The common normalization constant may include those of the original
states and the direct sum. -/
theorem catalytic_conversion [Fintype X] [Fintype A] (m : Two R f g) (c : ℂ) :
    Converts (productRead R (auxRead R))
      (fun u => c * productWeight f (auxWeight f g) u)
      (fun u => c * productWeight g (auxWeight f g) u) :=
  (m.catalyst.scale c).converts

end PhaseRigidity
