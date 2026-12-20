import SharpChain.LawProfile

/-! The finite-support formulation also captures arbitrary finite measures
when the width of the entire ambient lattice is bounded. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample SharpChain.Separation
open scoped Classical

variable {W : ℕ → ℕ} {d n N k q : ℕ} {D : ℝ} {B : ℕ → Prop}

def ambientTest (W : ℕ → ℕ) (N d : ℕ) (B : ℕ → Prop) : Test :=
  fun α _ _ _ r S w => AmbientWidth α N ∧ profileTest W d B α r S w

def widthTest (N : ℕ) (B : ℕ → Prop) : Test :=
  fun α _ _ _ _ S w => AmbientWidth α N ∧ B (internalSupport S w).card

theorem AmbientSharp.law (h : AmbientSharp W N d B D) :
    LawSharp (ambientTest W N d B) d D := by
  obtain ⟨hp,⟨he,_⟩,c,hc,U,hU,T,_,ht,hu⟩ := h
  refine LawSharp.of_upper hp ⟨_,_,U,U.probability hp ht hu,?_⟩ ?_
  · intro w hw
    exact ⟨hU.width,fun j hj hj' => (U.level_count w j hj hj').trans (min_le_left _ _),
      by rwa [U.positive_count hw]⟩
  intro α _ _ _ _ r μ _ S ho hr hd _ hs hC
  haveI := singletons ho
  obtain ⟨K,_,hK,hb⟩ := he α r S (atom μ) hr hd (atom_nonneg μ) hC.2.1 hC.1 hC.2.2
  exact hs.bound hK hb

theorem WidthSharp.law (h : WidthSharp N d B D) :
    LawSharp (widthTest N B) d D := by
  obtain ⟨hp,⟨he,_⟩,c,hc,U,hU,T,_,ht,hu⟩ := h
  refine LawSharp.of_upper hp ⟨_,_,U,U.probability hp ht hu,?_⟩ ?_
  · intro w hw
    exact ⟨hU.width,by rwa [U.positive_count hw]⟩
  intro α _ _ _ _ r μ _ S ho hr hd _ hs hC
  haveI := singletons ho
  obtain ⟨K,_,hK,hb⟩ := he α r S (atom μ) hr hd (atom_nonneg μ) hC.1 hC.2
  exact hs.bound hK hb

theorem law_ambient_joint (H : Settings k q) (hd : 2 ≤ d) (hN : k ≤ N)
    (hw : ∀ j, 1 ≤ j → j < d → k ≤ W j) (hn : baseCost q d ≤ n) :
    ∃ D, IsGreatest (feasible (capped W N) k d n) D ∧
      LawSharp (ambientTest W N d (fun m => m ≤ n)) d D := by
  obtain ⟨z,hz,hs⟩ := ambient_joint_exact H hd hN hw hn
  exact ⟨z,hz,hs.law⟩

theorem law_width_total (hd : 2 ≤ d) (hN : 9600 ≤ N) (hq : 19221 ≤ average d n) :
    LawSharp (widthTest N (fun m => m ≤ n)) d
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) :=
  (whole_width_total hd hN hq).law

theorem AmbientWidth.finite {α : Type} [PartialOrder α] [OrderTop α] {r : α → ℕ}
    (h : AmbientWidth α N) (hr : StrictMono r) : Finite α := by
  have hf (j : ℕ) : {x | r x = j}.Finite := by
    by_contra he
    obtain ⟨T,hT,hn⟩ := Set.Infinite.exists_subset_card_eq he (N+1)
    have ht : IsAntichain (· ≤ ·) (T : Set α) := by
      intro x hx y hy hne he'
      have hx' : r x = j := hT hx
      have hy' : r y = j := hT hy
      exact (hr (lt_of_le_of_ne he' hne)).ne (hx'.trans hy'.symm)
    have := h T ht
    omega
  apply Set.finite_univ_iff.mp
  have hh := (Finset.range (r ⊤ + 1)).finite_toSet.biUnion (fun j _ => hf j)
  refine hh.subset fun x _ => Set.mem_iUnion₂.mpr ⟨r x,?_,rfl⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr.monotone le_top))

theorem measure_width {α : Type} [MeasurableSpace α] [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} (μ : Measure α) [IsFiniteMeasure μ] (ho : MeasurableSet (orderedEvent α))
    (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥) (hW : AmbientWidth α N) (hN : 9600 ≤ N) :
    chainDistance μ ^ 2 ≤
      (Path.sharp (r ⊤ - r ⊥) - (singleCount (r ⊤ - r ⊥):ℝ)/N) *
        (μ.prod μ).real (crossings α) ∧
      ∃ T : Finset α, LinearSet T ∧ chainDistance μ = μ.real (T : Set α)ᶜ := by
  haveI := hW.finite hr
  letI := Fintype.ofFinite α
  haveI := singletons ho
  have hs : Carried μ Finset.univ := Filter.Eventually.of_forall Finset.mem_univ
  obtain ⟨T,_,ht,he⟩ := hs.closest
  have h := ((whole_width_exact hd hN).law.2.1 (fun _ => True) trivial).1
  exact ⟨h α r μ Finset.univ ho hr rfl trivial hs ⟨hW,trivial⟩,T,ht,he⟩

end SharpChain.Profile
