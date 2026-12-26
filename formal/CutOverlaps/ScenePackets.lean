import CutOverlaps.JunctionBackward
import CutOverlaps.JunctionOccupancy
import CutOverlaps.SceneSelection
import CutOverlaps.StepsBackward

/-! Packet tests for the very same observation at every scale. All centers and witnesses are arbitrary words. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)} [IsProbabilityMeasure ν]

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
variable [FiniteDimensional ℝ E] [BorelSpace E]
    {K : Type*} [Fintype K] {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {τ r c : ℝ} {h : ℕ}

open scoped Layer.Plant

omit [MeasurableSpace A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem event {U : Set (Signal.SeenPoint A E)} (m : Signal.readable U) : MeasurableSet U := by
  have eq : U = ⋃ l : List A, ({l} : Set (List A)) ×ˢ {z : E | (l,z) ∈ U} := by
    ext ⟨l,z⟩
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun l => (measurableSet_singleton l).prod (m l)

namespace Experiment

def Tests (x : Experiment p S b ν M C ζ ε G) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (c τ : ℝ) (h : ℕ) :=
  ∀ j ≥ off C (Collect.span b g), ∀ (s : Word A n) (T : Finset (Word A n)),
    T.card ≤ Real.exp (16*τ*((h+h:ℕ):ℝ)) →
    (∀ y ∈ T, close S p W o c j s y) →
    ∃ U : Set (Signal.SeenPoint A E), MeasurableSet U ∧
      (∀ v ∈ x.targets, close S p W o c (j+h) v s →
        1/2 ≤ x.given v (Collect.observed S W n (Collect.span b g) ⁻¹' U)) ∧
      ∀ y ∈ T, Apart S p W e o c τ j h s y →
        ∀ v ∈ x.targets, close S p W o c (j+h) v y →
          x.given v (Collect.observed S W n (Collect.span b g) ⁻¹' U) ≤
            Real.exp (-32*τ*((h+h:ℕ):ℝ))

theorem test (x : Experiment p S b ν M C ζ ε G)
    (pv : ∀ v ∈ G, 0 < Bridge.mass p v)
    (t : testRate M r ≤ 1/2) (good : Fees p S W e o (box M) ν c τ r n h) :
    x.Tests W e o c τ h := by
  intro j hj s T small near
  obtain ⟨U,m,hit,miss⟩ := good j s T small near
  refine ⟨U,event m,fun v hv c => x.hit hv (pv v (x.sub hv)) hj m t (hit v c),?_⟩
  intro y hy a v hv c
  exact x.miss hv (pv v (x.sub hv)) hj m t (miss y hy a v c)

end Experiment
end Mission
end CutOverlaps.History.Junction
end

/-! Fix the lengths, the finite list, the word laws and the exponential rate once and for all, before the testing horizon and the retained target set. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
variable [FiniteDimensional ℝ E] [BorelSpace E]
    {K : Type*} [Fintype K] {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {τ r c : ℝ} {h : ℕ}

variable [Nonempty A]
open Contact

def Valid (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (c ζ : ℝ) :=
  ∃ (b : ℕ) (M : Finset (List A)) (C β τ : ℝ) (h₀ : ℕ)
    (ν : ∀ g, Measure (Word A g)), 0 < C ∧ Series p (marker S e) β ν ∧ 0 < τ ∧
    ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ G : Set (Word A n),
      p.μ.real {y | block 0 n y ∉ G} ≤ ζ/2 → (∀ v ∈ G, 0 < Bridge.mass p v) →
        ∃ x : Experiment p S b (ν (size n)) M C ζ (ζ/8) G,
          ∀ h ≥ h₀, ((h+h:ℕ):ℝ) ≤ window B n → x.Tests W e o c τ h

theorem uniform (d : IntegrableWords p S) (po : o ∈ S.carrier p) (w : S.stable p W)
    (arc : Flight.ArcTest S p W) (e : E ≃ₗᵢ[ℝ] Space K) (pc : 1 ≤ c)
    (pz : 0 < ζ) (small : ζ ≤ 1/2) : Valid p S W e o c ζ := by
  obtain ⟨β,ν,law⟩ := series (marker S e) d.trivial d.positive
  have pe : 0 < ζ/64 := by positivity
  obtain ⟨b,C,M,gap,pos,high⟩ := Collect.prepare d pe
  obtain ⟨r,pr,budget⟩ := Panel.price M
  obtain ⟨τ,pt,u,tests⟩ := schedule d po w arc law (box M) pc pr
  refine ⟨b,M,C,β,τ,u,ν,pos,law,pt,fun B pb => ?_⟩
  filter_upwards [tests B pb,size_large.eventually (law.variation _ pe)] with n ok cl
  intro G cost allowed
  haveI := law.prob (size n)
  have bound := fit gap cl gate_m (high n (size n)) n
  rw [show 8*(ζ/64) = ζ/8 by ring] at bound
  have miss : (source p n).real Gᶜ + 4*(ζ/8) ≤ ζ := by
    rw [source,map_measureReal_apply (measurable_block _ _) (Layer.measurable Gᶜ)]
    change p.μ.real {y | block 0 n y ∉ G} + _ ≤ ζ
    linarith only [cost]
  obtain ⟨x⟩ := choose (pieces_m _ _ _) bound miss small
  exact ⟨x,fun h hu top => Experiment.test x allowed budget (ok h hu top)⟩
end Mission
end CutOverlaps.History.Junction
end

/-! Proposition 2.12.1 for the original process and arbitrary orthonormal coordinates on its full affine span. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
variable [FiniteDimensional ℝ E] [BorelSpace E]
    {K : Type*} [Fintype K] {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {τ r c : ℝ} {h : ℕ}

variable [Nonempty A]
open Contact

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem close_iff (ambient : S.carrier p = ⊤) (c : ℝ) (j : ℕ) (v w : Word A n) :
    close S p ⊥ 0 c j v w ↔
    Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn w) ∧
    (4:ℝ)^j * Exchange.gap S (List.ofFn v) (List.ofFn w) ≤ c := by
  simp [close,Signal.near,Flight.distance,action,ambient,place,Exchange.gap,Exchange.offset,
    proj,Submodule.starProjection_top]

theorem cost_length (C : ℝ) (pc : 0 < C) (b : ℕ) (pg : 1 ≤ g) :
    off C (Collect.span b g) ≤ off (C*(2+3*b)) g := by
  unfold Collect.off
  apply Nat.ceil_le_ceil
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<4)).le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pc.le
  have h : (1:ℝ) ≤ g := by exact_mod_cast pg
  simp only [Collect.span,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) b)]

theorem quotient (d : IntegrableWords p S) (po : o ∈ S.carrier p) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W) (e : E ≃ₗᵢ[ℝ] Space K)
    (pc : 1 ≤ c) (pz : 0 < ζ) (small : ζ ≤ 1/2) : Valid p S W e o c ζ :=
  uniform d po w (d.arcTest w lt strict) e pc pz small

/-- The packet test for every sufficiently large n, with the ceiling square-root
length, an arbitrary logarithmic window and all even test lengths in that window. -/
theorem packets [Nontrivial E] (d : IntegrableWords p S)
    (ambient : S.carrier p = ⊤)
    (strict : ∀ V : Submodule ℝ E, (∀ i, direction (S.f i) V = V) → V ≠ ⊥ →
      S.D p ⊥ < (Module.finrank ℝ V : ℝ) + S.D p V)
    (e : E ≃ₗᵢ[ℝ] Space K) (pz : 0 < ζ) (small : ζ < 1/2) :
    Valid p S ⊥ e 0 ((Fintype.card K + 1:ℝ)^2) ζ := by
  have w : S.stable p ⊥ := ⟨bot_le,fun a => by
    change (⊥ : Submodule ℝ E).map (S.f a).linear.toLinearMap = _
    rw [Submodule.map_bot]⟩
  have l : ⊥ < (S.carrier p).direction := by
    rw [ambient,AffineSubspace.direction_top]
    exact bot_lt_top
  have h : S.StrictAt p ⊥ := by
    intro V hv ne
    simpa only [dimension,finrank_bot,Nat.cast_zero,sub_zero] using strict V hv.2 ne.ne'
  have pc : 1 ≤ (Fintype.card K + 1:ℝ)^2 := by
    exact one_le_pow₀ (by simp)
  exact quotient d (by simp [ambient]) w l h e pc pz small.le
end Mission
end CutOverlaps.History.Junction
end

/-! Simultaneous witnesses for the backward coverings and all the packet tests. Restriction preserves the same covering prices. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
variable [FiniteDimensional ℝ E] [BorelSpace E]
    {K : Type*} [Fintype K] {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {τ r c : ℝ} {h : ℕ}

variable [Nonempty A]
open Contact

variable {N : ℕ} {u v : ℝ}

theorem together (d : IntegrableWords p S) (code : WordCode p S N)
    (po : o ∈ S.carrier p) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W)
    (e : E ≃ₗᵢ[ℝ] Space K) (pc : 1 ≤ c)
    (hu : 0 < u) (hv : 0 < v) (pz : 0 < ζ) (small : ζ ≤ 1/2) :
    ∃ (L : ℕ) (H : ℝ) (F : ∀ n, Set (Word A n)) (col : ∀ n, Word A n → Fin L)
      (b : ℕ) (M : Finset (List A)) (C β τ : ℝ) (h₀ : ℕ)
      (ν : ∀ g, Measure (Word A g)), 0 < H ∧ (∀ n, chosen code H (ζ/2) (F n)) ∧
      0 < C ∧ Series p (marker S e) β ν ∧ 0 < τ ∧
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∃ x : Experiment p S b (ν (size n)) M C ζ (ζ/8) (F n),
          (∀ h ≥ h₀, ((h+h:ℕ):ℝ) ≤ window B n → x.Tests W e o c τ h) ∧
          ∃ U : ℕ → Set (Word A n), covers S p W o u v x.targets (col n) U ∧
            ∀ s : Finset ℕ, ∑ j ∈ s, p.μ.real {y | block 0 n y ∈ U j} ≤ ε*n := by
  obtain ⟨L,H,F,col,pH,sel,cover⟩ := d.backward code w lt strict po hu hv (half_pos pz)
  obtain ⟨b,M,C,β,τ,h₀,ν,cp,law,pt,ok⟩ := quotient d po w lt strict e pc pz small
  refine ⟨L,H,F,col,b,M,C,β,τ,h₀,ν,pH,sel,cp,law,pt,fun B pb ε pe => ?_⟩
  filter_upwards [cover ε pe,ok B pb] with n rate test
  obtain ⟨x,a⟩ := test (F n) (sel n).2.1 (fun z hz =>
    (Real.exp_pos _).trans_le ((sel n).2.2 _ hz).2)
  obtain ⟨U,⟨_,all⟩,cost⟩ := rate
  refine ⟨x,a,fun j => U j ∩ x.targets,⟨fun _ => inter_subset_right,?_⟩,?_⟩
  · intro j z hz t ht c b
    exact (all j _ (x.sub hz) _ (x.sub ht) c b).imp (fun m => ⟨m,hz⟩) (fun m => ⟨m,ht⟩)
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (cost s)
  exact measureReal_mono fun _ h => h.1
end Mission
end CutOverlaps.History.Junction
end
