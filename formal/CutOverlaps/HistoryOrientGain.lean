import CutOverlaps.HistoryOrientReady

/-! Common gain for the short gate and the product of whole packets.
The pair, shift words, tolerance and group count are all chosen
before the shift range, precision, or packet laws. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} (P : X → List A) (R : Y → List A) (B : Z → List A)
    (L : Bool → List A) (T : ℕ → Bool → List A)

variable {L} (p : LogPair φ V L) {n : ℕ}
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

abbrev law (μ : Measure X) (ν : Measure Y) (τ : Measure Z) (J m : ℕ) :=
  draw ((Shift.env μ ν J).prod coin) τ m

def Profile (φ : A → ℂ → ℂ) (K : Set ℂ) (τ : Measure Z) [IsProbabilityMeasure τ] (B : Z → List A)
    (N J : ℕ) (δ ε : ℝ) :=
  ∀ z ∈ K, deficit (level τ (fun v => RealMultipliers.word φ (B v) z)) N J δ ≤ ε*N*J

def Gain (φ : A → ℂ → ℂ) (K I : Set ℂ) (D : ℝ)
    (L : Bool → List A) (T : ℕ → Bool → List A)
    (δ η ε : ℝ) (m J N : ℕ) : Prop :=
  ∀ {X Y Z : Type}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure Z) [IsProbabilityMeasure τ]
    (P : X → List A) (R : Y → List A) (B : Z → List A),
    Depth φ I N P → Depth φ I N R → Profile φ K τ B N J δ ε →
    (∀ u v : Record X Y Z J m, v.1 = u.1 → ∀ z ∈ I,
      dist (RealMultipliers.word φ (composite P R B L T m u) z)
        (RealMultipliers.word φ (composite P R B L T m v) z) ≤ period N) ∧
    (∀ z ∈ K, (D-η)*N ≤ entropy (law μ ν τ J m) univ
      (Lens.polar D N (fun u => deriv (RealMultipliers.word φ (composite P R B L T m u)) z))
      (Dictionary.label Prod.fst))

set_option maxHeartbeats 650000 in
include d in
theorem gains (pδ : 0 < δ) (pη : 0 < η) :
    ∃ L : Bool → List A, ∃ T : ℕ → Bool → List A, ∃ ε : ℝ, 0 < ε ∧
      ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, 0 < J → ∀ᶠ N in atTop, Gain φ K I D L T δ η ε m J N := by
  obtain ⟨L,⟨p⟩⟩ := readings d
  obtain ⟨T,a,h,geom⟩ := p.uniform (g := d)
  obtain ⟨f,hf⟩ := exists_nat_gt (5/(δ/4))
  have large := (div_lt_iff₀' (by positivity : 0 < δ/4)).mp hf
  have live : 0 < f := (Nat.cast_pos (α := ℝ)).mp (lt_trans (by positivity) hf)
  obtain ⟨ε,pe,m,pm,good⟩ := lower geom.pos geom.big pδ pη live large.le
  refine ⟨L,T,ε,pe,m,pm,fun J pj => ?_⟩
  letI : NeZero J := ⟨pj.ne'⟩
  filter_upwards [good J,readable d p pη m] with N window ok
  intro X Y Z _ _ _ _ _ _ _ _ _ μ _ ν _ τ _ P R B first last prof
  refine ⟨fun u v known z hz => ok.small d P R B T p pm first u v known hz,fun z hz => ?_⟩
  have input (y : Y) :
      deficit (level τ (sample φ R B y)) N J δ ≤ ε*N*J :=
    prof _ (maps d (R y) d.base.zero)
  have signal := window (Shift.env μ ν J) τ _ _ (frame d P R B T p geom)
    (mean μ ν τ (sample φ R B) input pδ live)
  exact ok.rich d P R B T p first last _ hz signal

end CutOverlaps.History.Oriented
