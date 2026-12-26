import CutOverlaps.JunctionTestBudget

/-! Combine any finite collection of observable events, retaining global cost control. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {O P : Cells Ω} {E : Set Ω} {a : ℝ} {Z : Ω → I}

def Reads (Z : Ω → I) (O : Cells Ω) :=
  ∀ x y, Z y = Z x → y ∈ O.atPoint x

def Allowed (Z : Ω → I) (E : Set Ω) :=
  MeasurableSet E ∧ ∀ x y, Z y = Z x → (y ∈ E ↔ x ∈ E)

theorem join {f : J → Set Ω} (ok : ∀ i, Allowed Z (f i)) (s : Finset J) :
    ∃ O : Cells Ω, Reads Z O ∧ ∀ i ∈ s, O.refines (flag (f i) (ok i).1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨blank Ω,fun _ _ _ => by simp [blank_at],by simp⟩
  | @insert i s _ ih =>
    obtain ⟨O,r,m⟩ := ih
    let D := flag (f i) (ok i).1
    have step : Reads Z D := by
      intro x y e
      have h := (ok i).2 x y e
      change y ∈ if x ∈ f i then f i else (f i)ᶜ
      split
      · exact h.mpr ‹_›
      exact mt h.mp ‹_›
    refine ⟨O.pair D,fun x y e => ⟨r x y e,step x y e⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|hs
    · subst j
      exact Cells.snd O D
    exact (Cells.fst O D).trans (m _ hs)

def profile (μ : Measure Ω) (P : Cells Ω) (a : ℝ) (E : Set Ω) :
    Set P.parts × Set P.parts :=
  ({U | 1/2 * μ.real U.val ≤ μ.real (U.val ∩ E)},
    {U | μ.real (U.val ∩ E) ≤ tolerance (a+a) * μ.real U.val})

end CutOverlaps.History.Junction.Panel
end

/-! Only the pass and fail profiles on the atoms matter. No bound on the root index is used. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {O P : Cells Ω} {E : Set Ω} {a : ℝ} {Z : Ω → I}
variable {κ N : ℝ}

def Admits (μ : Measure Ω) (P O : Cells Ω) (Z : Ω → I) (κ N : ℝ) :=
  ∀ L : ℕ, (L:ℝ) ≤ N → ∀ E, Allowed Z E →
    ∃ T : Set Ω, ∃ mT : MeasurableSet T, O.refines (flag T mT) ∧
      profile μ P (κ*L) E = profile μ P (κ*L) T

theorem finite (μ : Measure Ω) (P : Cells Ω) (Z : Ω → I) (κ N : ℝ) :
    ∃ O : Cells Ω, Reads Z O ∧ Admits μ P O Z κ N := by
  let K := Fin (⌈N⌉₊+1) × Set P.parts × Set P.parts
  let slot (r : K) (E : Set Ω) := profile μ P (κ*(r.1.val:ℝ)) E = r.2
  have pick (r : K) : ∃ T : Set Ω, Allowed Z T ∧
      ∀ E, Allowed Z E → slot r E → slot r T := by
    by_cases h : ∃ T, Allowed Z T ∧ slot r T
    · obtain ⟨T,a,t⟩ := h
      exact ⟨T,a,fun _ _ _ => t⟩
    exact ⟨∅,⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩,fun E a s => (h ⟨E,a,s⟩).elim⟩
  choose T ok realizes using pick
  obtain ⟨O,r,h⟩ := join ok Finset.univ
  refine ⟨O,r,fun L l E e => ?_⟩
  have eq : L ≤ ⌈N⌉₊ := by exact_mod_cast l.trans (Nat.le_ceil _)
  let i : K := (⟨L,Nat.lt_succ_of_le eq⟩,profile μ P (κ*L) E)
  exact ⟨T i,(ok i).1,h i (Finset.mem_univ _),(realizes i E e rfl).symm⟩

theorem high {T : Set Ω} (eq : profile μ P a E = profile μ P a T) (x : Ω)
    (h : 1/2 * μ.real (P.atPoint x) ≤ μ.real (P.atPoint x ∩ E)) :
    1/2 * μ.real (P.atPoint x) ≤ μ.real (P.atPoint x ∩ T) := by
  let i : P.parts := ⟨P.atPoint x,P.finite.mem_toFinset.mpr (mem_range_self x)⟩
  change i ∈ (profile μ P a T).1
  rw [←eq]
  exact h

theorem low {T : Set Ω} (eq : profile μ P a E = profile μ P a T) (x : Ω)
    (h : μ.real (P.atPoint x ∩ E) ≤ tolerance (a+a) * μ.real (P.atPoint x)) :
    μ.real (P.atPoint x ∩ T) ≤ tolerance (a+a) * μ.real (P.atPoint x) := by
  let i : P.parts := ⟨P.atPoint x,P.finite.mem_toFinset.mpr (mem_range_self x)⟩
  change i ∈ (profile μ P a T).2
  rw [←eq]
  exact h

end CutOverlaps.History.Junction.Panel
end

/-! Replacing measurable raw observations by a single finite partition. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {O P : Cells Ω} {E : Set Ω} {a : ℝ} {Z : Ω → I}

variable {κ N : ℝ} {L : ℕ} {D : Set Ω} {near far : Ω → Ω → Prop}

def Cases (μ : Measure Ω) (P : Cells Ω) (Z : Ω → I) (D : Set Ω) (a : ℝ)
    (near far : Ω → Ω → Prop) :=
  ∀ s : Finset Ω, (↑s : Set Ω) ⊆ D → (s.card:ℝ) * tolerance a ≤ 1 →
  ∀ x ∈ s, ∃ E : Set Ω, Allowed Z E ∧
    (∀ z ∈ D, near x z → 1/2 * μ.real (P.atPoint z) ≤ μ.real (P.atPoint z ∩ E)) ∧
    (∀ y ∈ s, Rare.apart near far x y → ∀ z ∈ D, near y z →
      μ.real (P.atPoint z ∩ E) ≤ tolerance (a+a) * μ.real (P.atPoint z))

theorem Admits.packets (h : Admits μ P O Z κ N) (bound : (L:ℝ) ≤ N)
    (c : Cases μ P Z D (κ*L) near far) :
    Rare.packets μ P O D (κ*L) near far := by
  intro s sub cap x hx
  obtain ⟨E,ok,a,b⟩ := c s sub cap x hx
  obtain ⟨T,m,r,e⟩ := h L bound E ok
  exact ⟨T,m,r,fun z hz nz => high e z (a z hz nz),
    fun y hy sep z hz nz => low e z (b y hy sep z hz nz)⟩

end CutOverlaps.History.Junction.Panel
end
