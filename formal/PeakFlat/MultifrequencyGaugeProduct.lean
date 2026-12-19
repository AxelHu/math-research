import PeakFlat.ActualFourierTransferLimit
import PeakFlat.PaddedPhaseGauge

/-! The actual many-frequency unit gauge is the product of the
individual padded gauges, and is identically one on the late tail. -/
noncomputable section
namespace PeakFlat.MultifrequencyGaugeProduct
open Filter Topology Finset
open PeakFlat.ActualMultifrequencyRenewal PeakFlat.TransitMarkovKernel PeakFlat.GaugedFiniteTransfer
  PeakFlat.PaddedPhaseGauge
variable {K I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def single (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (j : ℤ) (t : ℕ) (s : State K d) : ℂ := timed d R (padGauge u) (j-(t:ℤ)) s

def many (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (J : Finset ℤ) (t : ℕ) (s : State K d) : ℂ := ∏ j∈J,single d R u j t s

theorem single_norm (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (hu : ∀ n k,‖u n k‖=1) (j : ℤ) (t : ℕ) (s : State K d) :
    ‖single d R u j t s‖=1 := by
  cases s with
  | inl k => exact pad_norm _ hu _ _
  | inr t => obtain ⟨i,k,r⟩ := t; exact pad_norm _ hu _ _

theorem many_norm (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (hu : ∀ n k,‖u n k‖=1) (J : Finset ℤ) (t : ℕ) (s : State K d) :
    ‖many d R u J t s‖=1 := by simp [many,norm_prod,single_norm _ _ _ hu]

theorem single_one_of_early (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (j : ℤ) (t : ℕ) (s : State K d) (ht : j≤(t:ℤ)) :
    single d R u j t s=1 := by
  have h₀ : ¬0<j-(t:ℤ) := by omega
  cases s with
  | inl k => simp only [single,timed,padGauge,if_neg h₀]
  | inr a =>
      obtain ⟨i,k,h⟩ := a
      have h₁ : ¬0<j-(t:ℤ)-(h.val+1:ℕ) := by omega
      simp only [single,timed,padGauge,if_neg h₁]

theorem many_eventually_one (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ) (J : Finset ℤ) :
    ∀ᶠ t in atTop,∀ s,many d R u J t s=1 := by
  filter_upwards [eventually_ge_atTop (J.sup Int.toNat)] with t ht
  intro s
  apply prod_eq_one
  intro j hj
  have H := le_sup (f:=Int.toNat) hj
  exact single_one_of_early d R u _ _ _ (by omega)

theorem label_many_eq (d : I→ℕ) (J : Finset ℤ) (ω : ℤ→K→V) (b : I→V)
    (t : ℕ) (s : State K d) (e : I⊕Unit) :
    label d J ω b t s e=∏ j∈J,label d {j} ω b t s e := by
  classical
  cases s <;> cases e <;> simp [label,phaseLabel]

theorem gauged_multipeak_eq (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ)
    (J : Finset ℤ) (ω : ℤ→K→V) (b : I→V) (t : ℕ) (s : State K d) (e : I⊕Unit) :
    gauge (next d R) (label d J ω b) (many d R u J) t s e =
      ∏ j∈J,gauge (next d R) (label d {j} ω b) (single d R u j) t s e := by
  simp only [PeakFlat.GaugedFiniteTransfer.gauge,label_many_eq d J,many,Finset.prod_div_distrib,Finset.prod_mul_distrib]

#print axioms many_eventually_one
#print axioms gauged_multipeak_eq
end PeakFlat.MultifrequencyGaugeProduct
