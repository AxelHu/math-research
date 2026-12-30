module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

/-!
# Four frames rule out extra first normal directions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-!
We use four ordinary cyclic frames over the line of quadratics spanned
by xy. Each frame allows *different* values of the two missing matrix
entries P and Q. The five adjacent support differences must be common
to the four frames.
-/

variable {R : Type*} [CommRing R]

def wedge (v w : R × R) : R := v.1 * w.2 - v.2 * w.1

/-- Necessary linearized commutators for the homogeneous frame
A=(1,u), D=(0,1), E=(1,0), B=(-u,m), H=0, F=(0,1),
G=(-1,0), C=(m,b). -/
def frameTest (a s d t e : R × R) (u m b : R) : Prop :=
  wedge a (1,u) = 0 ∧
  wedge d (-u,m) = 0 ∧
  wedge e (m,b) = 0 ∧
  ∃ p q : R × R,
    wedge p (1,u) + wedge (a+s) (0,1) = 0 ∧
    wedge (-u,m) p + wedge (s+d) (1,0) = 0 ∧
    wedge q (-u,m) + wedge (d+t) (0,1) = 0 ∧
    wedge (m,b) q + wedge (t+e) (-1,0) = 0 ∧
    wedge (0,1) p + wedge q (1,0) = 0

/-- The eliminant needs no division, even by the determinants
of the two adjacent pairs of frame vectors. -/
theorem frame_eliminant {s t : R × R} {u m b : R}
    (h : frameTest 0 s 0 t 0 u m b) :
    (m^2 + u*b) * (u*s.1 + s.2) + (m + u^2) * (b*t.1 + m*t.2) = 0 := by
  obtain ⟨_, _, _, p, q, h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [wedge, zero_add, add_zero] at h₁ h₂ h₃ h₄ h₅
  linear_combination (m^2 + u*b) * (u*h₁ - h₂) +
    (m + u^2) * (b*h₃ + m*h₄) + (m^2 + u*b) * (m + u^2) * h₅

/-- Rigidity of all five support differences. The coefficient ring may
have zero divisors as long as multiplication by two is injective. -/
theorem four_frames {a s d t e : R × R}
    (reg : ∀ x : R, 2 * x = 0 → x = 0)
    (h₁ : frameTest a s d t e 1 1 0)
    (h₂ : frameTest a s d t e 1 1 1)
    (h₃ : frameTest a s d t e 1 2 0)
    (h₄ : frameTest a s d t e 2 1 0) :
    a = 0 ∧ s = 0 ∧ d = 0 ∧ t = 0 ∧ e = 0 := by
  have ha : a = 0 := by
    have r := h₁.1
    have l := h₄.1
    unfold wedge at r l
    apply Prod.ext
    · change a.1 = 0
      linear_combination l - r
    · change a.2 = 0
      linear_combination l - 2*r
  have hd : d = 0 := by
    have r := h₁.2.1
    have l := h₃.2.1
    unfold wedge at r l
    apply Prod.ext
    · change d.1 = 0
      linear_combination l - r
    · change d.2 = 0
      linear_combination 2*r - l
  have he : e = 0 := by
    have r := h₁.2.2.1
    have l := h₂.2.2.1
    unfold wedge at r l
    apply Prod.ext
    · change e.1 = 0
      linear_combination l - r
    · change e.2 = 0
      linear_combination -r
  subst a d e
  have r₁ := frame_eliminant h₁
  have r₂ := frame_eliminant h₂
  have r₃ := frame_eliminant h₃
  have r₄ := frame_eliminant h₄
  have ty : t.2 = 0 := by
    apply reg
    linear_combination 4*r₁ - r₃
  have tx : t.1 = 0 := by
    apply reg
    linear_combination r₂ - 2*r₁ + 2*ty
  have sx : s.1 = 0 := by
    linear_combination r₄ - r₁ - 3*ty
  have sy : s.2 = 0 := by
    linear_combination r₁ - sx - 2*ty
  exact ⟨rfl, Prod.ext sx sy, rfl, Prod.ext tx ty, rfl⟩

/-- Each step applies one of the ten adjacent difference operators. -/
def killed {M : Type*} [Zero M] (X Y : Fin 5 → M → M) : ℕ → M → Prop
  | 0, v => v = 0
  | n+1, v => ∀ i, killed X Y n (X i v) ∧ killed X Y n (Y i v)

/-- The four geometric tests needed at one general quadratic. -/
def fourTests (z : Fin 5 → R × R) : Prop :=
  let check := frameTest (z 0) (z 1) (z 2) (z 3) (z 4)
  check 1 1 0 ∧ check 1 1 1 ∧ check 1 2 0 ∧ check 2 1 0

/-- If evaluations separate the socle and the first normal directions
pass the four tests at every evaluation, every torsion element is in
the socle. Only the order-two step needs the equations. -/
theorem torsion_is_socle {M ι : Type*} [Zero M] (X Y : Fin 5 → M → M)
    (reg : ∀ x : R, 2 * x = 0 → x = 0)
    (evaluate : ι → M → R)
    (separate : ∀ w, killed X Y 1 w → (∀ j, evaluate j w = 0) → w = 0)
    (tests : ∀ v, killed X Y 2 v → ∀ j,
      fourTests (fun i => (evaluate j (X i v), evaluate j (Y i v))))
    (torsion : ∀ v, ∃ n, killed X Y (n+1) v) (v : M) : killed X Y 1 v := by
  obtain ⟨n, hv⟩ := torsion v
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    have h₂ : killed X Y 2 v := fun i =>
      ⟨ih _ (hv i).1, ih _ (hv i).2⟩
    have vanish (j : ι) (i : Fin 5) :
        (evaluate j (X i v), evaluate j (Y i v)) = (0, 0) := by
      obtain ⟨h₁, h₂', h₃, h₄⟩ := tests v h₂ j
      obtain ⟨a, s, d, t, e⟩ := four_frames reg h₁ h₂' h₃ h₄
      fin_cases i
      · exact a
      · exact s
      · exact d
      · exact t
      · exact e
    intro i
    exact ⟨separate _ (h₂ i).1 (fun j => congrArg Prod.fst (vanish j i)),
      separate _ (h₂ i).2 (fun j => congrArg Prod.snd (vanish j i))⟩

end Flags

end
end CommutingLifts
