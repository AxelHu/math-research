import MobiusOverlaps.Window

/-! Quantitative recurrence. For fixed positive probabilities a,b
there is a common positive lower bound on all sufficiently large
lag intersections. The starting lag can depend on the two events. -/

noncomputable section
open MeasureTheory Set Filter
open scoped symmDiff
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] (p : Process A)

theorem window_product {S T : Set (Path A)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {m n b k : ℤ} (s : Window m S) (t : Window n T) (left : m < b) (right : b+n ≤ k) :
    (joint p.law b).real (S ∩ shift k ⁻¹' T) = p.law.real S * p.law.real T := by
  have e : splice b ⁻¹' (S ∩ shift k ⁻¹' T) = S ×ˢ (shift k ⁻¹' T) := by
    ext ⟨x,y⟩
    have xs := s (splice b (x,y)) x fun j _ hj => by
      simp only [splice,if_pos (hj.trans_lt left)]
    have yt := t (shift k (splice b (x,y))) (shift k y) fun j hj _ => by
      simp only [shift,splice,if_neg (by omega : ¬ j+k < b)]
    exact and_congr xs yt
  rw [joint,measureReal_def,Measure.map_apply (measurable_splice _)
    (hs.inter (ht.preimage (measurable_shift k))),e]
  exact (measureReal_prod_prod _ _).trans (congrArg (p.law.real S * ·) (p.shift_measure ht k))

theorem lower_approximation (S U : Set (Path A)) {ε : ℝ} (h : p.law.real (U ∆ S) < ε)
    (e : ε ≤ p.law.real S/2) : p.law.real S/2 ≤ p.law.real U := by
  have sub : S ⊆ U ∪ (U ∆ S) := by
    intro x hx
    by_cases a : x ∈ U
    · exact Or.inl a
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx,a⟩))
  linarith only [(measureReal_mono (μ := p.law) sub).trans (measureReal_union_le _ _),h,e]

theorem lower_recurrence {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S T : Set (Path A)), MeasurableSet S → MeasurableSet T →
      a ≤ p.law.real S → b ≤ p.law.real T →
      ∀ᶠ k : ℤ in atTop, c ≤ p.law.real (S ∩ shift k ⁻¹' T) := by
  obtain ⟨δ,hd,small⟩ := (p.one_cut id).small (mul_pos (half_pos ha) (half_pos hb))
  let ε := min (min (a/2) (b/2)) (δ/4)
  have hp : 0 < ε := by unfold ε; positivity
  refine ⟨δ/2,by positivity,?_⟩
  intro S T hs ht sa tb
  obtain ⟨U,hu,⟨m,u⟩,eu⟩ := p.window_approximation hs hp
  obtain ⟨V,hv,⟨n,v⟩,ev⟩ := p.window_approximation ht hp
  have x : a/2 ≤ p.law.real U := (div_le_div_of_nonneg_right sa (by norm_num : (0:ℝ) ≤ 2)).trans
    (p.lower_approximation S U eu ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by linarith))))
  have y : b/2 ≤ p.law.real V := (div_le_div_of_nonneg_right tb (by norm_num : (0:ℝ) ≤ 2)).trans
    (p.lower_approximation T V ev ((min_le_left _ _).trans ((min_le_right _ _).trans
      (by linarith))))
  filter_upwards [eventually_ge_atTop (m+1+n)] with k hk
  have big : δ ≤ p.law.real (U ∩ shift k ⁻¹' V) := by
    by_contra! e
    have q := small (m+1) _ (hu.inter (hv.preimage (measurable_shift k))) e.le
    rw [id_eq,p.window_product hu hv u v (by omega) hk] at q
    exact q.not_ge (mul_le_mul x y (half_pos hb).le measureReal_nonneg)
  have sub : U ∩ shift k ⁻¹' V ⊆
      (S ∩ shift k ⁻¹' T) ∪ ((U ∆ S) ∪ shift k ⁻¹' (V ∆ T)) := by
    rintro z ⟨zu,zv⟩
    by_cases a : z ∈ S
    · by_cases b : shift k z ∈ T
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr (Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨zv,b⟩)))
    · exact Or.inr (Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨zu,a⟩)))
  have total := big.trans ((measureReal_mono sub).trans (measureReal_union_le _ _))
  have err := measureReal_union_le (μ := p.law) (U ∆ S) (shift k ⁻¹' (V ∆ T))
  rw [p.shift_measure (hv.symmDiff ht)] at err
  have e : ε ≤ δ/4 := min_le_right _ _
  linarith only [total,err,e,eu,ev]

end MobiusOverlaps.Cuts.Process
