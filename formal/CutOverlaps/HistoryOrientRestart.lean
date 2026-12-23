import CutOverlaps.HistoryOrientWidth

/-! Only windows within J plus a fixed margin of the end can
contribute to the exceptional scale count. -/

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

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

variable (p : Split.Sep d a)

theorem edge (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℂ) (pos : 0 ≤ δ)
    (ok : ∀ v, v+l ≤ n → gap (level μ f) J δ (u+v) = 0) :
    band (level μ f) J δ u n ≤ l*(δ*J) := by
  have e : band (level μ f) J δ u (n-l) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hv
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ok v (by omega)
  refine (band_mono _ (show n ≤ n-l+l by omega)).trans ?_
  rw [band_add,e,zero_add]
  exact band_bound μ f pos J _ _

theorem Good.at_point (h : Good d J δ n c j μ U) (hz : z ∈ K) (enough : N ≤ n) :
    deficit (level μ (fun x => W (U x) z)) N J δ ≤ j*(δ*J) := by
  have a := h.bound μ (fun _ => z) (fun _ => hz) []
  have mp : MeasurePreserving (@Prod.fst X X) (μ.prod μ) μ :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have eq : level (μ.prod μ) (watch φ [] U (fun _ : X => z)) =
      level μ (fun x => W (U x) z) := level_map mp (fun x => W (U x) z)
  rw [Split.empty d,Nat.ceil_zero,eq] at a
  rw [←band_zero]
  exact (band_mono _ enough).trans a

def extra (p : Split.Sep d a) (k : ℕ) :=
  ⌈k*(p.extra+Split.tax d)+Split.tax d⌉₊

theorem restarted (r : Width p δ J) (n k : ℕ) :
    Good d J δ (k*n) (extra p k) (J+Split.reach d) (p.restart n k).ν (p.restart n k).word where
  low x := by rw [Nat.cast_mul];exact (p.restart_cost n k x).1
  high x := by
    rw [Nat.cast_mul]
    exact ((p.batch r.rate n k).high x).trans (add_le_add le_rfl (Nat.le_ceil _))
  bound := by
    intro Z _ _ _ τ _ z live P
    exact edge _ _ r.positive.le fun _ h => zero_gap p r τ z live P (by rwa [Nat.add_assoc])

theorem short_profile (r : Width p δ J) (nn : 0 ≤ ε)
    (hn : N+J+Split.reach d ≤ k*n) :
    Profile φ K (p.restart n k).ν (p.restart n k).word N J δ ε := by
  intro z hz
  let s := p.restart n k
  have mp : MeasurePreserving (@Prod.fst s.X s.X) (s.ν.prod s.ν) s.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have eq : level (s.ν.prod s.ν) (watch φ [] s.word (fun _ : s.X => z)) =
      level s.ν (fun x => W (s.word x) z) := level_map mp (fun x => W (s.word x) z)
  refine le_trans (le_of_eq (b := (0:ℝ)) ?_) (by positivity)
  refine Finset.sum_eq_zero fun v hv => ?_
  have lt := Finset.mem_range.mp hv
  have e := zero_gap p r s.ν (fun _ => z) (fun _ => hz) []
    (show v+J+Split.reach d ≤ k*n by omega)
  rw [eq,Split.empty d,Nat.ceil_zero,zero_add] at e
  exact e

end CutOverlaps.History.Oriented
