import Centre

/-!
# Perturbing the denominator before taking the two infima

There can be infinitely many competing families. The estimates below
need neither a finite grid nor attainment after perturbation.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre
open Scheme Rows Census

section Infima
variable {X : Type*} {C : Set X} {f g : X → ℝ} {a e : ℝ}

private theorem sandwich {R : Set ℝ}
    (low : ∀ x ∈ R, a - e ≤ x) (hit : ∃ x ∈ R, x ≤ a + e) :
    |sInf R - a| ≤ e := by
  obtain ⟨x,hx,up⟩ := hit
  have bdd : BddBelow R := ⟨a-e,fun _ h => low _ h⟩
  have left := le_csInf (show R.Nonempty from ⟨x,hx⟩) low
  have right := (csInf_le bdd hx).trans up
  exact abs_le.mpr ⟨by linarith only [left],by linarith only [right]⟩

/-- Uniform perturbation controls the first infimum. -/
theorem first_error (best : IsLeast (f '' C) a) (close : ∀ x, |g x - f x| ≤ e) :
    |sInf (g '' C) - a| ≤ e := by
  apply sandwich
  · rintro _ ⟨x,hx,rfl⟩
    have small : a ≤ f x := best.2 ⟨x,hx,rfl⟩
    linarith only [small,(abs_le.mp (close x)).1]
  obtain ⟨x,hx,eq⟩ := best.1
  exact ⟨_,⟨x,hx,rfl⟩,by linarith only [eq,(abs_le.mp (close x)).2]⟩

/-- Comparing maxima keeps the same error constant even when two
different families attain the same minimum. -/
theorem second_error (best : IsLeast (twoCosts C f) a) (close : ∀ x, |g x - f x| ≤ e) :
    |sInf (twoCosts C g) - a| ≤ e := by
  apply sandwich
  · rintro _ ⟨x,hx,y,hy,ne,rfl⟩
    have small : a ≤ max (f x) (f y) := best.2 ⟨x,hx,y,hy,ne,rfl⟩
    apply sub_le_iff_le_add.mpr
    rw [← max_add_add_right]
    exact small.trans (max_le_max (by linarith only [(abs_le.mp (close x)).1])
      (by linarith only [(abs_le.mp (close y)).1]))
  obtain ⟨x,hx,y,hy,ne,eq⟩ := best.1
  refine ⟨_,⟨x,hx,y,hy,ne,rfl⟩,?_⟩
  rw [← eq,← max_add_add_right]
  exact max_le_max (by linarith only [(abs_le.mp (close x)).2])
    (by linarith only [(abs_le.mp (close y)).2])

end Infima

variable {I : Type*} {l : Filter I} {n L : I → ℕ}
variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T : Candidate p S} {D : ℝ}

/-- Only the entropy term is normalized by the replacement denominator. -/
def price (s t : ℕ) (T : Candidate p S) (n L : ℕ) (z : ℝ) (V : Candidate p S) :=
  (height s V : ℝ) - height s T +
  (∑ u ∈ pairs L, row (S.scheme V) s t (length n L u)) / z * factor p S

theorem price_error {n L : ℕ} (live : 0 < visits p s t n L) (z : ℝ)
    (T V : Candidate p S) :
    |price s t T n L z V - (offsets p s t n L).score s t T V| ≤
      symbol A * |letters p s t n L / z - 1| * factor p S := by
  rw [price,Sample.score,add_sub_add_left_eq_sub,← sub_mul,abs_mul,
    abs_of_pos (factor_pos p S)]
  exact mul_le_mul_of_nonneg_right (perturbation (S.scheme V) live z) (factor_pos p S).le

private theorem track {f g e : I → ℝ} {a : ℝ}
    (lim : Tendsto f l (𝓝 a)) (small : Tendsto e l (𝓝 0))
    (close : ∀ᶠ i in l, |g i - f i| ≤ e i) : Tendsto g l (𝓝 a) := by
  have low := lim.sub small
  have high := lim.add small
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [close] with i hi
    linarith only [(abs_le.mp hi).1]
  filter_upwards [close] with i hi
  linarith only [(abs_le.mp hi).2]

/-- Convergence of the two scores and persistence of a unique winner.
The clause about the second score requires two distinct competitors. -/
def Stable (s t : ℕ) (T : Candidate p S) (D : ℝ)
    (n L : I → ℕ) (z : I → ℝ) (l : Filter I) : Prop :=
  Tendsto (fun i => sInf (price s t T (n i) (L i) (z i) '' Ici T)) l (𝓝 D) ∧
  ((Ici T).Nontrivial → Tendsto (fun i =>
    sInf (twoCosts (Ici T) (price s t T (n i) (L i) (z i)))) l (𝓝 (barrier s T))) ∧
  ∀ V, T ≤ V → (∀ W, T ≤ W → value s T W = D → W = V) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ W, T ≤ W → W ≠ V →
      price s t T (n i) (L i) (z i) V + δ < price s t T (n i) (L i) (z i) W

theorem stability (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) {z : I → ℝ}
    (long : Long (fun i => offsets p s t (n i) (L i)) p s t l)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i))
    (lim : Tendsto (fun i => letters p s t (n i) (L i) / z i) l (𝓝 1)) :
    Stable s t T D n L z l := by
  let e := fun i => symbol A * |letters p s t (n i) (L i) / z i - 1| * factor p S
  have small : Tendsto e l (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,zero_mul] using
      (((lim.sub_const 1).abs.const_mul (symbol A)).mul_const (factor p S))
  refine ⟨?_,?_,?_⟩
  · apply track (long.minimum hs ht least) small
    filter_upwards [live] with i hit
    exact first_error ((offsets p s t (n i) (L i)).first_attained hs (offsets_valid hit) T)
      (price_error hit (z i) T)
  · intro two
    apply track (long.runner hs ht two) small
    filter_upwards [live] with i hit
    exact second_error ((offsets p s t (n i) (L i)).second_attained hs
      (offsets_valid hit) two).1 (price_error hit (z i) T)
  intro V tv unique
  obtain ⟨r,pos,event⟩ := long.identified hs ht least tv unique
  refine ⟨r/2,half_pos pos,?_⟩
  filter_upwards [event,live,small.eventually_lt_const
    (show 0 < r/4 by positivity)] with i choose hit tiny
  intro W tw ne
  have v := (abs_le.mp (price_error hit (z i) T V)).2
  have w := (abs_le.mp (price_error hit (z i) T W)).1
  dsimp only [e] at tiny
  have sep := choose.2 W tw ne
  linarith only [v,w,sep,tiny]

theorem nominal_stable (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D)
    (grow : Tendsto (fun i => n i + L i) l atTop)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Stable s t T D n L (fun i => visits p s t (n i) (L i) * (n i + (L i:ℝ))) l := by
  apply stability hs ht least (offsets_long hs ht grow live) live
  have h := mean_length hs ht grow live
  simp only [Sample.averageLength,div_div] at h
  exact h

theorem product_stable (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D)
    (n : I → ℕ) (wide : Tendsto L l atTop) :
    Stable s t T D n L (fun i => ((n i + (L i:ℝ)) * (L i:ℝ)^2) * share p s t) l := by
  apply stability hs ht least (wide_long hs ht n wide) (visits_pos hs ht n wide)
  have h := (wide_mass p s t n wide).2.div_const (share p s t)
  rw [div_self (share_pos hs ht).ne'] at h
  simp only [div_div] at h
  exact h

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre
end
