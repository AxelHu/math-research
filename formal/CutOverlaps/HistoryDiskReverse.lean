import CutOverlaps.HistoryDiskPosterior
import CutOverlaps.PacketGainSampleLengths

/-! Inner recovery with the literal rounded power, separate
bounds on the two sides and the exact information penalty. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks
open Dictionary Cells Phase Ground
variable {A : Type*} {φ : A → ℂ → ℂ} {I : Set ℂ} {m s b E H F N : ℕ}
    {B : Fin s → List A} {a : List A} {J X : Type} {Y Z : Type*}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

open RealMultipliers DistinctPressure.PacketGain.Stage
variable [Fintype A] {Ω K V : Set ℂ} {q : ℂ} {D θ : ℝ}
    {G : OpenFamily Ω φ} {i : A}

def anchor (i : A) (θ : ℝ) (m : ℕ) := List.replicate (portion θ m) i

theorem reverse (p : Sets.Normal G K D I V i q) (pos : 0 < θ) (hs : 0 < s) (b E : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∃ B : Fin s → List A, (∀ j, (B j).length = J) ∧
      Function.Injective B ∧ ∀ H : ℕ, ∃ T : ℕ, ∀ᶠ m : ℕ in atTop,
      let a := anchor i θ m
      ∀ N ≥ m, ∀ (X L : Type) (O Y : Type*) [Finite X] [Fintype O] [MeasurableSpace O]
        [MeasurableSingletonClass O] (μ : Measure O) [IsProbabilityMeasure μ]
        (j : O → Fin s) (x : O → X) (U S : O → List A)
        (W : X → List A) (R : X → L) (P : O → Y),
      Route.Uniform μ j (fun u => (S u,x u)) →
      (∀ z, (W z).length ≤ b*m) → Stable φ I a W R (E*m) →
      (∀ u, (U u).length ≤ H*N) → (∀ u, (S u).length ≤ H*N) →
      (∀ v u, P v = P u →
        Close φ I (encoded (U v) a (B (j v)) (W (x v)) (S v))
          (encoded (U u) a (B (j u)) (W (x u)) (S u)) (period (T*N))) →
      entropy μ univ (label (R ∘ x)) (label (fun u => (P u,S u,j u))) ≤
        Dictionary.price μ x / s + feeStamp m := by
  obtain ⟨C,hc⟩ := exists_nat_ge θ
  have short (m : ℕ) : (anchor i θ m).length ≤ C*m := by
    rw [anchor,List.length_replicate]
    exact Nat.ceil_le.mpr (by rw [Nat.cast_mul];gcongr)
  filter_upwards [markers p (portion_growth pos) s (b+C) E] with J good
  obtain ⟨B,len,inj,sel⟩ := good
  refine ⟨B,len,inj,?_⟩
  intro H
  obtain ⟨T,wins⟩ := sel (H+C+1+b+C+H)
  refine ⟨T,?_⟩
  filter_upwards [wins,eventually_ge_atTop J] with m win jm
  obtain ⟨o⟩ := win
  intro a N ge X L O Y _ _ _ _ μ _ j x U S W R P fair lw lab left right diam
  refine o.posterior μ j x U S W R P hs ge fair ?_ lab ?_ diam
  · intro z
    rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add (lw _) (short _)
  intro u
  have c := (short m).trans (Nat.mul_le_mul_left C ge)
  have w := (lw (x u)).trans (Nat.mul_le_mul_left b ge)
  have h := left u
  have h' := right u
  change (encoded (U u) (anchor i θ m) (B (j u)) (W (x u)) (S u)).length ≤ _
  simp only [encoded,List.length_append,len,Nat.add_mul,Nat.one_mul]
  omega

end CutOverlaps.History.Disks
