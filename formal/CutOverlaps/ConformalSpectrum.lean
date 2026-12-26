import CutOverlaps.ConformalGridUpper

/-! The shared measure statement, over the original and coded
alphabets. No freeness or prescribed coding is part of its input. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum Distinct Components TestGeometry
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type v} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

def StationaryFormula (Ω : Set E) (o : E) : Prop :=
  ∀ {I : Type v} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (F : I → Lift E) (_q : Core Ω F) (_ho : o ∈ Ω)
    (h : ∀ i, (F i).forward (range (Core.point F o))),
    (¬ ∃ x : Option E, ∀ i, (F i).act x = x) →
    ∀ p : Process I, p.Positive →
      Ball.Hausdorff (p.law.map (Core.point F o))
        (min (dimension (range (Core.point F o)) : ℝ)
          (rateOf (intrinsic F h) p / Core.exponent F o p))

omit [Nontrivial E] [BorelSpace E] in
theorem StationaryFormula.bernoulli (H : StationaryFormula Ω o) (I : Type v) :
    BernoulliFormula Ω o I := by
  intro _ _ _ _ F q ho h moves ν prob pos
  exact H F q ho h moves _ (Line.bernoulli_positive ν pos)

theorem Distinct.Source.all_dimensions (r : Source Ω f K) (H : StationaryFormula Ω r.o)
    {s : ℝ} (hs : 0 ≤ s) (hz : r.pressure s = 0) :
    Dimensions K (min (dimension K : ℝ) s) :=
  r.dimensions (fun _ _ => H.bernoulli _) hs hz

theorem Distinct.Source.all_grids [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : Source Ω f K) (H : StationaryFormula Ω r.o)
    (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
    {q : ℝ} (hq : 0 < q) (sq : q < 1) {d : ℕ} (e : Spectrum.Axes E d) :
    Tendsto (fun t : ℝ =>
      (1-q)⁻¹ * (Real.log (∑ z ∈ labels e r.compact t,
        (ρ.real {x | tag e t (r.output x) = z})^q) / Real.log 2) / t) atTop
      (𝓝 ((r.model (reference ρ h)).B (dimension K) (q/(1-q)))) :=
  r.grid_limit ρ h e (fun _ _ => H.bernoulli _) hq sq

end CutOverlaps.Lorentz
end

/-! Intrinsic and full-span stationary conclusions in terms of the
original maps. The alphabet action is independent of the process. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum Distinct Components TestGeometry
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
variable {A : Type v} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (H : StationaryFormula Ω o) (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

include H family ho moves

theorem OpenFamily.projection :
    let K := attractor g o
    ∃ h : A → Function.End (sphere (hull K)),
      (∀ i x, (h i x).val = g i x) ∧
      ∀ p : Process A,
        (0 < lyapunov g o p ∧
          Tendsto (fun n : ℕ => meanCost g o p n / n) atTop (𝓝 (lyapunov g o p))) ∧
        Tendsto (fun n : ℕ => entropyOf p (productLabel h n) / n)
          atTop (𝓝 (rateOf h p)) ∧
        (codimension K ≤ 2 → rateOf (action g) p = rateOf h p) ∧
        (p.Positive → Ball.Hausdorff (p.law.map (code g o))
          (min (dimension K : ℝ) (rateOf h p / lyapunov g o p))) := by
  obtain ⟨f,fg,⟨q⟩⟩ := family.realize
  have no : ¬ ∃ x : Option E, ∀ i, (f i).act x = x := by simpa only [fg] using moves
  have e : action g = ambient f := funext fun i => funext fun x => (congrFun (fg i) x).symm
  unfold attractor
  rw [code_eq fg]
  refine ⟨intrinsic f (q.range_forward ho),fun i x => congrFun (fg i) x,?_⟩
  intro p
  refine ⟨family.lyapunov_limit ho p,rate_limit _ _,?_,?_⟩
  · intro cod
    rw [e]
    exact rate_eq f (q.range_forward ho) (q.rich ho rfl no) cod p
  intro hp
  rw [q.lyapunov_eq fg ho p]
  exact H f q ho (q.range_forward ho) no p hp

theorem OpenFamily.full_projection (span : hull (attractor g o) = ⊤)
    (p : Process A) (hp : p.Positive) :
    0 < lyapunov g o p ∧
    Tendsto (fun n : ℕ => meanCost g o p n / n) atTop (𝓝 (lyapunov g o p)) ∧
    Tendsto (fun n : ℕ => entropyOf p (productLabel (action g) n) / n)
      atTop (𝓝 (rateOf (action g) p)) ∧
    Ball.Hausdorff (p.law.map (code g o))
      (min (finrank ℝ E : ℝ) (rateOf (action g) p / lyapunov g o p)) := by
  obtain ⟨h,_,a⟩ := family.projection H ho moves
  obtain ⟨⟨pos,lim⟩,_,rates,dim⟩ := a p
  refine ⟨pos,lim,rate_limit _ _,?_⟩
  have cod : codimension (attractor g o) ≤ 2 := by
    rw [codimension,full_dimension span,Nat.sub_self]
    norm_num
  rw [rates cod,←full_dimension span]
  exact dim hp

end CutOverlaps.Lorentz
end

/-! Theorem 1.4.3, with the real coordinatewise grid and every
low order. No family of coded measure theorems is needed separately. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum Distinct Components TestGeometry
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type v} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (H : StationaryFormula Ω o) (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

def LowOrderConclusion (Ω : Set E) (g : A → Ambient E) (o : E)
    (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ) (q : ℝ) : Prop :=
    let K := attractor g o
    let k : ℝ := dimension K
    let c := q/(1-q)
    ∃ (f : A → Lift E) (r : Source Ω f K),
      (∀ i, ⇑(f i).act = g i) ∧ r.o = o ∧
      let M := r.model (reference ρ h)
      (∀ ν : Stat A, 0 < M.chi ν ∧
        Tendsto (fun n => M.clock (Spectrum.window ν n)) atTop (𝓝 (M.chi ν)) ∧
        Tendsto (fun n => M.d.norm (Spectrum.window ν n)) atTop (𝓝 (M.R ν)) ∧
        Tendsto (fun n => M.divergence (Spectrum.window ν n)) atTop (𝓝 (M.J ν))) ∧
      (∀ u, 0 ≤ u →
        (∀ s : ℝ, Tendsto (fun n : ℕ => Real.log (∑ i : Maps f K n,
          (stdSimplex.map (token f K n) (prefixLaw ρ n) i)^(order u) *
          (sizeOn f K i)^((1-order u)*s)) / Real.log 2 / n)
          atTop (𝓝 (M.pressure u s))) ∧
        StrictAnti (M.pressure u) ∧ (∀ s, M.pressure u s = 0 ↔ s = M.S u) ∧
        IsGreatest (range (fun ν : Stat A => (M.R ν-u*M.J ν)/M.chi ν)) (M.S u)) ∧
      0 ≤ M.S 0 ∧ r.pressure (M.S 0) = 0 ∧
      (∀ᶠ n in atTop, IsGreatest (range (M.bn k c n)) (M.Bₙ k c n)) ∧
      Tendsto (M.Bₙ k c) atTop (𝓝 (M.B k c)) ∧
      IsGreatest (range (fun ν : Stat A =>
        min k (M.R ν / M.chi ν) - c * (M.J ν / M.chi ν))) (M.B k c) ∧
      IsLUB (M.ergodicValues k c) (M.B k c) ∧
      M.B k c = k - c * sSup ((fun u => (k-M.S u) / u) '' Ici c) ∧
      (codimension K ≤ 2 → (∀ ν : Stat A,
        Tendsto (fun n : ℕ => fullEntropy f n (Spectrum.window ν n) / n) atTop (𝓝 (M.R ν))) ∧
        ∀ u : ℝ, 0 ≤ u → ∀ s : ℝ, Tendsto (fun n : ℕ => Real.log
          (ambientSum f K (fullWeight f n (prefixLaw ρ n)) n (order u) ((1-order u)*s)) /
            Real.log 2 / n) atTop (𝓝 (M.pressure u s))) ∧
      Dimensions K (min k (M.S 0)) ∧
      ∀ {d : ℕ} (e : Spectrum.Axes E d), Tendsto (fun t : ℝ =>
          (1-q)⁻¹ * (Real.log (∑ z ∈ labels e r.compact t,
            (ρ.real {x | tag e t (oneCode g o x) = z})^q) / Real.log 2) / t)
          atTop (𝓝 (M.B k c))

include H family ho moves

theorem OpenFamily.spatial_spectrum (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ]
    (h : LS ρ) {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    LowOrderConclusion Ω g o ρ h q := by
  obtain ⟨f,r,fg,eq,limits,pressure,z,root,finite,conv,maximal,erg,dual,cod,space⟩ :=
    family.low_order ho moves ρ h hq sq
  exact ⟨f,r,fg,eq,limits,pressure,z,root,finite,conv,maximal,erg,dual,cod,
    space (fun _ _ => H.bernoulli _)⟩

theorem OpenFamily.independent_spectrum (p : Law A) (hp : ∀ i, 0 < p i)
    {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    LowOrderConclusion Ω g o (Spectrum.independent p) (independent_ls p hp) q :=
  family.spatial_spectrum H ho moves _ _ hq sq

end CutOverlaps.Lorentz
end

/-! The two set formulas in original coordinates. The use of a
representative in the restricted sum is immaterial by sizeOn_eq. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum Distinct Components TestGeometry
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type v} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

variable (H : StationaryFormula Ω o) (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

def sumOnSphere {n : ℕ} (K : Set E) (Y : Word A n → Ambient E) (s : ℝ) :=
  ∑ y : range (cut K ∘ Y), (size K (Y y.property.choose))^s

include H family ho moves

theorem OpenFamily.intrinsic_sets :
    let K := attractor g o
    ∃ (P : ℝ → ℝ) (s₀ : ℝ),
      (∀ s, 0 ≤ s → Tendsto (fun n : ℕ =>
        Real.log (sumOnSphere K (MobiusOverlaps.Small.word (n := n) g) s) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      (codimension K ≤ 2 → ∀ s, 0 ≤ s → Tendsto
        (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      StrictAntiOn P (Ici 0) ∧ 0 ≤ s₀ ∧ P s₀ = 0 ∧
      (∀ s, 0 ≤ s → P s = 0 → s = s₀) ∧
      Dimensions K (min (dimension K : ℝ) s₀) := by
  obtain ⟨f,P,s₀,fg,lim,cod,strict,nn,z,unique,_,sets⟩ := family.distinct_sets ho moves
  refine ⟨P,s₀,?_,cod,strict,nn,z,unique,sets (fun _ _ => H.bernoulli _)⟩
  intro s hs
  apply (lim s hs).congr
  intro n
  have e : full (n := n) f = MobiusOverlaps.Small.word g := funext (full_word g f fg)
  rw [←e]
  rfl

theorem OpenFamily.full_sets (span : hull (attractor g o) = ⊤) :
    let K := attractor g o
    ∃ (P : ℝ → ℝ) (s₀ : ℝ),
      (∀ s, 0 ≤ s → Tendsto (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      StrictAntiOn P (Ici 0) ∧ 0 ≤ s₀ ∧ P s₀ = 0 ∧
      (∀ s, 0 ≤ s → P s = 0 → s = s₀) ∧
      Dimensions K (min (finrank ℝ E : ℝ) s₀) := by
  have cod : codimension (attractor g o) ≤ 2 := by
    rw [codimension,full_dimension span,Nat.sub_self]
    norm_num
  obtain ⟨P,s,_,lim,strict,nn,z,unique,d⟩ := family.intrinsic_sets H ho moves
  rw [full_dimension span] at d
  exact ⟨P,s,lim cod,strict,nn,z,unique,d⟩

end CutOverlaps.Lorentz
end

/-! A single measure theorem discharges every occurrence of the
spatial input. In particular no coded-alphabet hypothesis occurs in
the resulting statements. The simultaneous free code is available
independently as OpenFamily.all_lengths. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum Distinct Components TestGeometry
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type v} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

variable [MeasurableSpace A] [MeasurableSingletonClass A]

structure IntrinsicConclusion (Ω : Set E) (g : A → Ambient E) (o : E) : Prop where
  measure :
    let K := attractor g o
    ∃ h : A → Function.End (sphere (hull K)),
      (∀ i x, (h i x).val = g i x) ∧
      ∀ p : Process A,
        (0 < lyapunov g o p ∧
          Tendsto (fun n : ℕ => meanCost g o p n / n) atTop (𝓝 (lyapunov g o p))) ∧
        Tendsto (fun n : ℕ => entropyOf p (productLabel h n) / n)
          atTop (𝓝 (rateOf h p)) ∧
        (codimension K ≤ 2 → rateOf (action g) p = rateOf h p) ∧
        (p.Positive → Ball.Hausdorff (p.law.map (code g o))
          (min (dimension K : ℝ) (rateOf h p / lyapunov g o p)))
  sets :
    let K := attractor g o
    ∃ (P : ℝ → ℝ) (s₀ : ℝ),
      (∀ s, 0 ≤ s → Tendsto (fun n : ℕ =>
        Real.log (sumOnSphere K (MobiusOverlaps.Small.word (n := n) g) s) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      (codimension K ≤ 2 → ∀ s, 0 ≤ s → Tendsto
        (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      StrictAntiOn P (Ici 0) ∧ 0 ≤ s₀ ∧ P s₀ = 0 ∧
      (∀ s, 0 ≤ s → P s = 0 → s = s₀) ∧
      Dimensions K (min (dimension K : ℝ) s₀)
  orders : ∀ (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ),
    ∀ {q : ℝ}, 0 < q → q < 1 → LowOrderConclusion Ω g o ρ h q

structure FullConclusion (g : A → Ambient E) (o : E) : Prop where
  measure :
    ∀ p : Process A, p.Positive →
      0 < lyapunov g o p ∧
      Tendsto (fun n : ℕ => meanCost g o p n / n) atTop (𝓝 (lyapunov g o p)) ∧
      Tendsto (fun n : ℕ => entropyOf p (productLabel (action g) n) / n)
        atTop (𝓝 (rateOf (action g) p)) ∧
      Ball.Hausdorff (p.law.map (code g o))
        (min (finrank ℝ E : ℝ) (rateOf (action g) p / lyapunov g o p))
  sets :
    let K := attractor g o
    ∃ (P : ℝ → ℝ) (s₀ : ℝ),
      (∀ s, 0 ≤ s → Tendsto (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      StrictAntiOn P (Ici 0) ∧ 0 ≤ s₀ ∧ P s₀ = 0 ∧
      (∀ s, 0 ≤ s → P s = 0 → s = s₀) ∧
      Dimensions K (min (finrank ℝ E : ℝ) s₀)

variable (H : StationaryFormula Ω o) (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

include H family ho moves

theorem OpenFamily.intrinsic_conclusion : IntrinsicConclusion Ω g o :=
  ⟨family.projection H ho moves,family.intrinsic_sets H ho moves,
    fun ρ _ h _ hq sq => family.spatial_spectrum H ho moves ρ h hq sq⟩

theorem OpenFamily.full_conclusion (span : hull (attractor g o) = ⊤) : FullConclusion g o :=
  ⟨family.full_projection H ho moves span,family.full_sets H ho moves span⟩

end CutOverlaps.Lorentz
end
