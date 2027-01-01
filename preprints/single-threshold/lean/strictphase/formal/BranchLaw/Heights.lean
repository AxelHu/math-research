import BranchLaw.Potential

/-! # Cofinal towers and transfer at infinite mass -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Tower

variable {S I X : Type*} [Fintype I] {P : Chain S I}
    {g : S → I → ℝ} {L U : ℝ} {s : S} {ρ : ℝ}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X}
    {d : Clock (P.lift g) Prod.snd} {B : ℕ → S × ℝ → Measure X}

def Tower (d : Clock (P.lift g) Prod.snd) (A : S → I → X → X)
    (K : Set X) (B : ℕ → S × ℝ → Measure X) :=
  ∀ n : ℕ, Family (P.lift g) Prod.snd d.M d.D (n:ℝ) (fun t ↦ A t.1) K (B n)

variable (T : Trap (fun t : S × ℝ ↦ A t.1) K ρ)
    (R : Tower d A K B)

include R

omit [MetricSpace X] [BorelSpace X] in
lemma move_up (c : ℝ) (n : ℕ) :
    Family (P.lift g) Prod.snd d.M d.D ((n:ℝ)+c)
      (fun t ↦ A t.1) K (fun t ↦ B n (offset c t)) := by
  refine ⟨fun _ ↦ (R n).finite _,fun t ↦ ((R n).mass _).trans (vertical d c n t),
    fun _ ↦ (R n).stays _,?_⟩
  intro t ht E he
  rw [(R n).push _ (by rw [origin]; exact ht) _ he]
  simp only [commutes]
  rfl

include T

theorem cofinal {n m : ℕ} {a b : ℝ} (h : (n:ℝ)+a ≤ (m:ℝ)+b) (s : S) :
    B n (s,a) ≤ B m (s,b) := by
  simpa only [offset,zero_add] using
    Heights.order T d.walk (move_up R a n) (move_up R b m) h (s,0)

def value (B : ℕ → S × ℝ → Measure X) (s : S) (E : Set X) :=
  ⨆ n, B n (s,0) E

lemma higher (s : S) (a b : ℝ) (E : Set X) :
    (⨆ n, B n (s,a) E) ≤ ⨆ n, B n (s,b) E := by
  refine iSup_le fun n ↦ ?_
  obtain ⟨m,hm⟩ := exists_nat_gt ((n:ℝ)+a-b)
  have h : (n:ℝ)+a ≤ (m:ℝ)+b := by linarith only [hm]
  exact (Measure.le_iff'.mp (cofinal T R h s) E).trans
    (le_iSup (fun k ↦ B k (s,b) E) m)

theorem converge (s : S) (a : ℝ) (E : Set X) :
    Tendsto (fun n ↦ B n (s,a) E) atTop (𝓝 (value B s E)) := by
  have hh : value B s E = ⨆ n, B n (s,a) E :=
    le_antisymm (higher T R s 0 a E) (higher T R s a 0 E)
  rw [hh]
  exact tendsto_atTop_iSup fun n m h ↦ Measure.le_iff'.mp
    (cofinal T R (add_le_add_left (Nat.cast_le.mpr h) a) s) _

end Tower

section Recursion

variable {S I X : Type*} [Fintype I] {P : Chain S I}
    {g : S → I → ℝ} {L U : ℝ} {s : S} {ρ : ℝ}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X}
    {d : Clock (P.lift g) Prod.snd} {B : ℕ → S × ℝ → Measure X}
variable (T : Trap (fun t : S × ℝ ↦ A t.1) K ρ)
    (R : Tower d A K B)

include R

omit [MetricSpace X] [BorelSpace X] in
lemma one_step (s : S) (E : Set X) (he : MeasurableSet E)
    {n : ℕ} (hn : 0 < n) :
    B n (s,0) E = ∑ i, ENNReal.ofReal (P.p s i) *
      B n (P.move s i,g s i) (A s i ⁻¹' E) := by
  haveI := (R n).finite
  have hh := (R n).push (s,0) (by simpa [Heights.lift]) E he
  change (B n (s,0)).real E = ∑ i, P.p s i *
    (B n (P.move s i,0+g s i)).real (A s i ⁻¹' E) at hh
  simp only [zero_add] at hh
  rw [← ofReal_measureReal (μ := B n (s,0)) (s := E),hh,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (P.nonneg s i) measureReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.ofReal_mul (P.nonneg _ _),ofReal_measureReal]

include T in
theorem invariance (s : S) (E : Set X) (he : MeasurableSet E) :
    value B s E = ∑ i, ENNReal.ofReal (P.p s i) *
      value B (P.move s i) (A s i ⁻¹' E) := by
  have ht := converge T R s 0 E
  have hw := tendsto_finset_sum Finset.univ (fun i _ ↦
    ENNReal.Tendsto.const_mul (converge T R (P.move s i) (g s i) (A s i ⁻¹' E))
      (Or.inr (ENNReal.ofReal_ne_top (r := P.p s i))))
  apply tendsto_nhds_unique ht
  apply hw.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (one_step R s E he hn).symm

end Recursion

end BranchLaw
end
