module
public import CommutingLifts.CumulantsPivot

/-!
# Two-stage projection, external shifts and the surviving horizontal factor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [IsDomain K]

/-- Cancel exactly the internal product. Only the divisible locus is used. -/
def quotient (r : MvPolynomial C K) : MvPolynomial C K :=
  if h : g.denominator K ∣ r then h.choose else 0

theorem cancel (r : MvPolynomial C K) :
    g.quotient (g.denominator K * r) = r := by
  have h := dvd_mul_right (g.denominator K) r
  rw [quotient,dite_eq_left h]
  exact mul_left_cancel₀ g.regular h.choose_spec.symm

theorem recover (r : MvPolynomial C K) (h : g.denominator K ∣ r) :
    r = g.denominator K * g.quotient r := by
  obtain ⟨a,rfl⟩ := h
  rw [g.cancel]

theorem zero : g.quotient (K := K) 0 = 0 := by
  simpa only [mul_zero] using g.cancel (0 : MvPolynomial C K)

def project (f : A.Word → MvPolynomial V K) (w : A.Word) :=
  g.diagram K (g.quotient (g.alt A f w))

theorem all_zero {f : A.Word → MvPolynomial V K} {w : A.Word}
    (h : g.alt A f w = 0) : g.project A f w = 0 := by
  rw [project,h,g.zero,map_zero]

variable [UniqueFactorizationMonoid K]

theorem internal_dvd {f : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph ⊥) f)
    (w : A.Word) : g.denominator K ∣ g.alt A f w :=
  g.divide A g.intact (fun _ _ h _ => h) hf w

theorem additive {f k : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph ⊥) f)
    (hk : A.Spl (g.graph ⊥) k) (w : A.Word) :
    g.project A (f+k) w = g.project A f w + g.project A k w := by
  unfold project
  rw [g.add, g.recover _ (g.internal_dvd A hf w), g.recover _ (g.internal_dvd A hk w),
    ← mul_add, g.cancel,g.cancel,g.cancel,map_add]

theorem semilinear {f : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph ⊥) f)
    (w : A.Word) (r : MvPolynomial V K) :
    g.project A (r • f) w = g.diagram K (g.column K r) * g.project A f w := by
  unfold project
  rw [g.scale, g.recover _ (g.internal_dvd A hf w), mul_left_comm,
    g.cancel,g.cancel,map_mul]

/-- A horizontal edge can be restored by multiplying its root. One
factor survives internal division and dies upon diagram substitution. -/
theorem killed {u v : V} (h : g.Horiz u v) {E : V → V → Prop}
    (he : ∀ a b, g.graph ⊥ a b → ¬(a = u ∧ b = v) → E a b)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl E f) (w : A.Word) :
    g.project A (g.root K (u,v) • f) w = 0 := by
  have hd := g.divide A (g.missing h) he hf w
  obtain ⟨z,hz⟩ := hd
  have heq : g.diag (g.col u) = g.diag (g.col v) := h.1
  rw [project,g.scale,hz,mul_left_comm,g.cancel,map_mul]
  unfold root
  split <;> simp [heq]

variable [Fintype T]

theorem shift_divides {B : Setoid T}
    {f : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph B) f)
    (w : A.Word) {b : Pairs T → ℕ} (hb : ∀ t, b t ≤ g.minimum t) :
    blocks K B b ∣ g.project A f w := by
  obtain ⟨r,hr⟩ := g.all_pairs A g.intact B (fun _ _ h _ => h) hf w
  rw [project, hr, mul_assoc, g.cancel, map_mul, g.regroup]
  apply dvd_mul_of_dvd_left
  apply Finset.prod_dvd_prod_of_dvd
  intro t _
  apply pow_dvd_pow
  by_cases h : B t.val.1 t.val.2
  · rw [ite_eq_left h, ite_eq_left h]
    exact hb t
  · rw [ite_eq_right h, ite_eq_right h]

end Grid

end Cumulants

end
end CommutingLifts
