module
public import CommutingLifts.ModularDefectTransverse

/-!
# Weighted comparison graphs and polynomial spline images on actual words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [Field K]

abbrev Board (V : Type*) := V → V → ℕ

namespace Board

def addEdge (W : Board V) (a b : V) : Board V :=
  fun i j => if i = a ∧ j = b then 1 else W i j

def root (K : Type*) [Field K] (i j : V) : Pol V K := X j - X i

theorem root_ne {i j : V} (h : i < j) : root K i j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h.ne' (X_injective e))

omit [LinearOrder V] in
theorem root_degree (i j : V) : (root K i j).IsHomogeneous 1 :=
  (isHomogeneous_X K j).sub (isHomogeneous_X K i)

omit [LinearOrder V] in
theorem root_power (i j : V) (n : ℕ) : ((root K i j)^n).IsHomogeneous n := by
  simpa only [one_mul] using (root_degree (K := K) i j).pow n

variable (A : Stock V L) (W : Board V)
def pair (K : Type*) [Field K] (i j : V) (n : ℕ) : Space V K A.Word where
  carrier := {v | ∀ w, (root K i j)^n ∣ v w - v (A.act w (swap i j))}
  zero_mem' := by simp
  add_mem' := by
    intro v w h g u
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact dvd_add (h u) (g u)
  smul_mem' := by
    intro r v h w
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact dvd_mul_of_dvd_right (h w) r

def spl (K : Type*) [Field K] : Space V K A.Word :=
  ⨅ (i : V) (j : V) (_ : i < j), pair A K i j (W i j)

omit [LinearOrder L] in
theorem test {v : A.Word → Pol V K} :
    v ∈ W.spl A K ↔ ∀ i j, i < j → ∀ w, (root K i j)^(W i j) ∣ v w - v (A.act w (swap i j)) := by
  simp only [spl,Submodule.mem_iInf]
  rfl

omit [LinearOrder L] in
theorem extra {i j : V} (h : i < j) (hs : W i j = 0) :
    (W.addEdge i j).spl A K = W.spl A K ⊓ pair A K i j 1 := by
  ext v
  rw [Submodule.mem_inf,test,test]
  constructor
  · intro hv
    refine ⟨fun a b hab u => ?_,fun u => ?_⟩
    · by_cases q : a = i ∧ b = j
      · obtain ⟨rfl,rfl⟩ := q
        simp [hs]
      · simpa only [addEdge,ite_eq_right q] using hv a b hab u
    · simpa only [addEdge,ite_true,and_self] using hv i j h u
  · rintro ⟨hv,hp⟩ a b hab u
    rw [addEdge]
    split
    · obtain ⟨rfl,rfl⟩ := ‹a = i ∧ b = j›
      exact hp u
    · exact hv a b hab u

variable [Fintype V]

def inversions (v : V → L) :=
  ∑ e : V × V, if e.1 < e.2 ∧ v e.2 < v e.1 then W e.1 e.2 else 0

def deg (w : A.Word) := W.inversions (A.read w)

def lead (K : Type*) [Field K] (v : V → L) : Pol V K :=
  Stock.pivot (fun e => (root K e.1 e.2)^(W e.1 e.2)) (· < ·) v

theorem lead_ne (v : V → L) : W.lead K v ≠ 0 := by
  rw [lead,Stock.pivot]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  split
  · rename_i h
    exact pow_ne_zero _ (root_ne h.1)
  · exact one_ne_zero

theorem lead_degree (v : V → L) : (W.lead K v).IsHomogeneous (W.inversions v) := by
  rw [lead,Stock.pivot,inversions]
  apply IsHomogeneous.prod
  intro e _
  split_ifs <;> first
    | exact root_power e.1 e.2 (W e.1 e.2)
    | exact isHomogeneous_one V K
    | simp_all [Stock.active]

/-- Power substitution on an interval graph. On missing edges the exponent
is zero. Explicit inclusion of zero powers permits removing bridges. -/
structure Realization (K : Type*) [Field K] (W : Board V) where
  E : V → V → Prop
  good : Stock.Interval E
  value : V → Pol V K
  used : ∀ i j, E i j → value i - value j = (root K i j)^(W i j)
  zero : ∀ i j, i < j → ¬ E i j → W i j = 0

end Board

end ModularDefect

end
end CommutingLifts
