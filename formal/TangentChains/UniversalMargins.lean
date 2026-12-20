import TangentChains.MarginWitness

/-! Domination is equivalent to the model implication for margins.
It suffices to test injective laws on one countable order with a
common finite antichain supporting all optimal positive cores. -/

noncomputable section
namespace TangentChains

open ChainOptima ChainOptima.Positive ChainOptima.Obstruction
open SharpChain SharpChain.Sample MeasureTheory

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] {K : Set E}

def AntichainCores (C : Family E α) : Prop :=
  ∃ A : Finset α, (∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x → x = y) ∧
    ∀ p ∈ C.cone, ∀ T, BestChain (C.law p) T →
      positiveCore (atom (C.law p)) T ⊆ A

theorem AntichainCores.covered {C : Family E α} (h : AntichainCores C) :
    C.boundedCores C.cone := by
  obtain ⟨A,_,ha⟩ := h
  exact ⟨A,ha⟩

theorem AntichainCores.card_one {C : Family E α} (h : AntichainCores C)
    {p : E} (hp : p ∈ C.cone) {T : Finset α} (ht : BestChain (C.law p) T) :
    (positiveCore (atom (C.law p)) T).card ≤ 1 := by
  obtain ⟨_,ha,hb⟩ := h
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact ha _ (hb _ hp _ ht hx) _ (hb _ hp _ ht hy)
    (ht.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)

def AllMargins (K : Set E) (ι : Type*) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α), C.cone = K → ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → C.uniformMargin

def CoveredMargins (K : Set E) (ι : Type*) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α), C.cone = K → C.boundedCores C.cone →
      ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → C.uniformMargin

def ThinMargins (K : Set E) (ι : Type*) : Prop :=
  ∀ (C : Family E Node), C.cone = K → Function.Injective (fun p => fun x => C.mass {x} p) →
    AntichainCores C → ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → C.uniformMargin

variable [FiniteDimensional ℝ E] [Finite ι]
    (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)

include hc hk in
theorem domination_example (hd : ¬DominationFor K ι) :
    ∃ (C : Family E Node) (g : ι → E →ₗ[ℝ] ℝ), C.cone = K ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law K ∧
      C.formula g ∧ AntichainCores C ∧ ¬C.uniformMargin := by
  unfold DominationFor at hd
  push Not at hd
  obtain ⟨F,R,hm,hr,h,hf,hd⟩ := hd
  obtain ⟨b⟩ := comb_exists hc hr hf hm
  refine ⟨b.model hc hk,_,rfl,b.injective hc hk,b.injective_law hc hk,
    b.model_formula hc hk hm,⟨b.winners,fun _ hx _ hy => b.winners_anti hx hy,
      fun _ hp _ ht => b.winner_support hp ht⟩,?_⟩
  intro hu
  obtain ⟨c,hc',hb⟩ := b.margin_dominates hc hk hu
  obtain ⟨p,hp,hh⟩ := hd c hc'
  exact hh.not_ge (hb p hp)

include hk in
omit [Finite ι] in
theorem domination_all (hd : DominationFor K ι) : AllMargins K ι := by
  intro α _ _ _ C he g hg
  subst K
  exact domination_margin C hk hd hg

include hc hk in
theorem domination_iff_thin : DominationFor K ι ↔ ThinMargins K ι := by
  constructor
  · exact fun hd C he _ _ => domination_all hk hd Node C he
  intro h
  by_contra hd
  obtain ⟨C,g,he,hi,_,hg,ha,hn⟩ := domination_example hc hk hd
  exact hn (h C he hi ha g hg)

include hc hk in
theorem domination_iff_covered : DominationFor K ι ↔ CoveredMargins K ι := by
  refine ⟨fun hd α _ _ _ C he _ => domination_all hk hd α C he,?_⟩
  intro h
  exact (domination_iff_thin hc hk).mpr fun C he _ ha => h Node C he ha.covered

include hc hk in
theorem domination_iff_all : DominationFor K ι ↔ AllMargins K ι :=
  ⟨domination_all hk,fun h => (domination_iff_covered hc hk).mpr
    fun α _ _ _ C he _ => h α C he⟩

end TangentChains
