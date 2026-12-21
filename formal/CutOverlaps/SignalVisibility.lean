import CutOverlaps.SignalInverse

/-! A site may use a whole short word after the cut, an
arbitrarily fine finite reading of the output point, and
one additional bit depending on the entire path. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

def visible (n m : ℕ) (O : Cells (Path A)) : Prop :=
  ∃ (X : Cells I) (B : Set (Path A)) (mB : MeasurableSet B),
    (((Grid.moved (words A m) n).pair ((s.observed s.on_core).read X)).pair
      (flag B mB)).refines O

omit [Fintype K] in
theorem visible_longer {n m l : ℕ} {O : Cells (Path A)}
    (h : s.visible n m O) (le : m ≤ l) : s.visible n l O := by
  obtain ⟨X,B,mB,ref⟩ := h
  refine ⟨X,B,mB,?_⟩
  exact fun x y hy => ref x ⟨⟨shorter_prefix le hy.1.1,hy.1.2⟩,hy.2⟩

theorem fine_reading (b : ℝ) :
    ∃ X : Cells I, s.fineRead ((s.observed s.on_core).read X) b := by
  obtain ⟨L,small⟩ := (TestGeometry.mesh_eventually (a := 2) (tolerance_pos b)).exists
  obtain ⟨X,read⟩ := s.grid_reading s.on_core 0 L
  refine ⟨X,?_⟩
  rw [read]
  intro x y hy
  exact (s.lower _ _ _ (period_pos _).le (Coding.within_of_cell hy)).trans small

theorem enhance {n m : ℕ} {O : Cells (Path A)} (h : s.visible n m O) (b : ℝ)
    (L : ℕ) (R : Cells (Path A)) :
    ∃ X : Cells I, s.fineRead ((s.observed s.on_core).read X) b ∧
      ((s.observed s.on_core).read X).refines (s.coding.cell 0 L) ∧
      cmi p.law (words A n) O R ≤ cmi p.law (words A n)
        ((Grid.moved (words A m) n).pair ((s.observed s.on_core).read X)) R + 1 := by
  obtain ⟨Y,B,mB,seen⟩ := h
  obtain ⟨V,coarse⟩ := s.grid_reading s.on_core 0 L
  obtain ⟨U,good⟩ := s.fine_reading b
  let X := (Y.pair V).pair U
  let J := Grid.moved (words A m) n
  let Q := (s.observed s.on_core).read X
  refine ⟨X,fun x y hy => good x y hy.2,?_,?_⟩
  · rw [←coarse]
    exact fun _ _ hy => hy.1.2
  have ref : ((J.pair Q).pair (flag B mB)).refines O :=
    fun x _ hy => seen x ⟨⟨hy.1.1,hy.1.2.1.1⟩,hy.2⟩
  have price := cmi_le_entropy p.law (flag B mB) (words A n) (R.pair (J.pair Q))
  have bound := binary_bound p.law _ (R.pair (J.pair Q)) (flag_size mB)
  rw [probReal_univ] at bound
  rw [cmi_symm] at price
  refine (cmi_right p.law ((R.snd _).trans ref)).trans ?_
  rw [cmi_chain]
  exact add_le_add le_rfl (price.trans bound)

end CutOverlaps.Phase.Presentation
