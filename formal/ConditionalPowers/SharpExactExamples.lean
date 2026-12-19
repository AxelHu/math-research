import ConditionalPowers.SharpExceptionEquality
import ConditionalPowers.SharpLocalClock

/-! Sharp projection examples with their complete exceptional sets. -/

noncomputable section
namespace ConditionalPowers.SharpExactExamples

open Set MeasureTheory
open scoped ENNReal
open OriginalSharpModel OriginalSharpProductSource OriginalSharpPlaneObstruction
  OriginalGlobalSchubert OriginalSharpGP SharpExceptionEquality SharpLocalClock FibreMeasure

/-- Loci are subsets of the actual Grassmannian in the operator metric. -/
def planes {m : ℕ} (k : ℕ) (T : Submodule ℝ (E m) → Prop) : Set (E m →L[ℝ] E m) :=
  {P | ∃ K : Submodule ℝ (E m), Module.finrank ℝ K = k ∧ P = K.starProjection ∧ T K}

/-- The product carrier, its exact-dimensional law and the simultaneous
equality of the three exceptional sets with the sharp Schubert variety. -/
def ExactSharp (m k : ℕ) (t : ℝ) : Prop :=
  ∃ (B : Set (E m)) (ρ : Measure (E m)) (V : Submodule ℝ (E m)),
    IsCompact B ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, x ∈ B) ∧
    exactLocal ρ t ∧ dimH B = ENNReal.ofReal t ∧ Module.finrank ℝ V = ⌈t⌉₊-1 ∧
    let D := variety k V (k-1)
    dimH D = ((k*(m-k)-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) ∧
    planes k (fun K => NullImage K B) = D ∧
    planes k (fun K => Singular K ρ) = D ∧
    planes k (fun K => Perpendicular K ρ) = D

theorem assemble (a c d : ℕ) (S : Set ℝ) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (car : ∀ᵐ y ∂σ, y ∈ S) (nul : volume S = 0) {t : ℝ}
    (ceil : ⌈t⌉₊ = a+c+1) (cp : IsCompact (carrier a c d S))
    (full : ∀ᵐ x ∂law a c d σ, x ∈ carrier a c d S) (ed : exactLocal (law a c d σ) t)
    (hd : dimH (carrier a c d S) = ENNReal.ofReal t) :
    ExactSharp (a+1+c+d) (a+1) t := by
  obtain ⟨size,hn,hs,hp⟩ := exact_locus a c d S σ car nul
  refine ⟨carrier a c d S,law a c d σ,cubeSpan a c d,cp,inferInstance,full,ed,hd,?_,?_,hn,hs,hp⟩
  · rw [ceil,Nat.add_sub_cancel]
    exact cube_rank a c d
  · rw [ceil]
    simpa only [Nat.add_sub_cancel,show a+1+c+d-(a+1)=c+d by omega,
      show a+c+1-(a+1)=c by omega] using size

/-- Every noninteger dimension in the stated range, unconditionally. -/
theorem noninteger {m k : ℕ} {t : ℝ} (hk : 0 < k) (kt : (k : ℝ) < t)
    (tm : t ≤ m) (ni : t < (⌈t⌉₊ : ℝ)) : ExactSharp m k t := by
  let q := ⌈t⌉₊
  let a := k-1
  let c := q-k
  let d := m-q
  let s := t-((a+c : ℕ) : ℝ)
  have tq : q ≤ m := Nat.ceil_le.mpr tm
  have kq : k < q := Nat.lt_ceil.mpr kt
  have ha : a+1 = k := by dsimp [a]; omega
  have hm : a+1+c+d = m := by dsimp [a,c,d]; omega
  have hq : a+c+1 = q := by dsimp [a,c]; omega
  have qr : ((a+c : ℕ) : ℝ)+1 = q := by exact_mod_cast hq
  have less : (q : ℝ) < t+1 := Nat.ceil_lt_add_one ((Nat.cast_nonneg k).trans kt.le)
  have hs : 0 < s := by dsimp [s]; linarith
  have hl : s < 1 := by change t < (q : ℝ) at ni; dsimp [s]; linarith
  have ht : ((a+c : ℕ) : ℝ)+s = t := by dsimp [s]; ring
  obtain ⟨r,hr,cut,_,cp,_,car,ed,dim,_⟩ :=
    OriginalSharpProductSource.noninteger a c d hs hl
  have r1 : r < 1 := by linarith
  letI := OriginalCantorSource.probability hr.le r1
  have cars := OriginalCantorSource.carried hr.le r1
  have nul := (OriginalCantorNull.attractor hr cut).2.2.2
  rw [ht] at ed dim
  have out := assemble a c d _ _ cars nul hq.symm cp car ed dim
  rwa [hm,ha] at out

/-- For an integer parameter only one fixed zero-length direction of
the GP source needs its lower local estimate. -/
theorem integer {m k n : ℕ} (hk : 0 < k) (kn : k < n) (nm : n ≤ m)
    (v : Circle) (one : OneDirection v) : ExactSharp m k (n : ℝ) := by
  let a := k-1
  let c := n-k
  let d := m-n
  have ha : a+1 = k := by dsimp [a]; omega
  have hc : a+c+1 = n := by dsimp [a,c]; omega
  have hm : a+1+c+d = m := by dsimp [a,c,d]; omega
  obtain ⟨cp,car⟩ := SharpLocalClock.carried v
  obtain ⟨hb,_,full,ed,dim,_⟩ :=
    OriginalSharpInteger.from_scalar a c d _ _ cp car one.1 (scalar v one)
  have ce : ⌈((a+c+1 : ℕ) : ℝ)⌉₊ = a+c+1 := Nat.ceil_natCast _
  have out := assemble a c d _ _ car one.1 ce hb full ed
    (by simpa only [ENNReal.ofReal_natCast] using dim)
  rwa [hm,ha,hc] at out

/-- The Section 2 data in the original paper imply the sharper
classification for every parameter in the original range. -/
theorem projection {ι : Type*} (clock : OriginalSharpPaper.ClockData ι)
    {m k : ℕ} {t : ℝ} (hk : 0 < k) (kt : (k : ℝ) < t) (tm : t ≤ m) :
    ExactSharp m k t := by
  by_cases e : t = (⌈t⌉₊ : ℝ)
  · obtain ⟨v,one⟩ := from_clock clock
    have out := integer hk (Nat.lt_ceil.mpr kt) (Nat.ceil_le.mpr tm) v one
    exact e.symm ▸ out
  exact noninteger hk kt tm (lt_of_le_of_ne (Nat.le_ceil t) e)

end ConditionalPowers.SharpExactExamples
