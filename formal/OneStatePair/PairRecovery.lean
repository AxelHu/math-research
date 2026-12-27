import OneStatePair.PairSearch

/-!
# Recovery from a triangular average and witnesses after deletions
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

/-- Long words with L tending to infinity and L / n tending to zero.
A single event in this filter already works for a fixed large enough L
and all longer central lengths n. -/
def growing : Filter (ℕ × ℕ) where
  sets := {B | ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
    ∀ L ≥ K, ∀ n : ℕ, (L:ℝ) ≤ δ*n → (n,L) ∈ B}
  univ_sets := ⟨1,1,one_pos,le_rfl,one_pos,fun _ _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro B C ⟨δ,K,d,e,k,h⟩ sub
    exact ⟨δ,K,d,e,k,fun L l n w => sub (h L l n w)⟩
  inter_sets := by
    rintro B C ⟨δ,K,d,e,k,h⟩ ⟨δ',K',d',_,_,h'⟩
    refine ⟨min δ δ',max K K',lt_min d d',(min_le_left _ _).trans e,
      k.trans_le (le_max_left _ _),?_⟩
    intro L l n w
    obtain ⟨l₁,l₂⟩ := max_le_iff.mp l
    exact ⟨h L l₁ n (w.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))),
      h' L l₂ n (w.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))⟩

theorem eventually_growing {P : ℕ × ℕ → Prop} :
    (∀ᶠ a in growing, P a) ↔
      ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
        ∀ L ≥ K, ∀ n : ℕ, (L:ℝ) ≤ δ*n → P (n,L) := Iff.rfl

instance : growing.NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have empty : ∀ᶠ _ in growing, False := by rw [h]; simp
  obtain ⟨δ,K,d,_,_,b⟩ := eventually_growing.mp empty
  obtain ⟨n,hn⟩ := exists_nat_gt ((K:ℝ)/δ)
  exact b K le_rfl n ((div_lt_iff₀' d).mp hn).le

theorem central_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) growing atTop := by
  apply tendsto_atTop.2
  intro N
  refine eventually_growing.mpr ⟨1,N+1,one_pos,le_rfl,Nat.succ_pos _,?_⟩
  intro L l n w
  rw [one_mul] at w
  have le : L ≤ n := by exact_mod_cast w
  exact (Nat.le_of_succ_le l).trans le

theorem along {ℓ : ℕ → ℕ} (large : Tendsto ℓ atTop atTop)
    (short : Tendsto (fun n : ℕ => (ℓ n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => (n,ℓ n)) atTop growing := by
  apply tendsto_def.mpr
  intro B h
  obtain ⟨δ,K,d,_,_,b⟩ := eventually_growing.mp (show ∀ᶠ a in growing, a ∈ B from h)
  filter_upwards [large.eventually (eventually_ge_atTop K),short.eventually (gt_mem_nhds d),
    eventually_gt_atTop (0:ℕ)] with n l hn pn
  exact b (ℓ n) l n ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le

theorem fixed_width {P : ℕ × ℕ → Prop} (h : ∀ᶠ a in growing, P a) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, P (n,L) := by
  obtain ⟨δ,K,d,_,_,b⟩ := eventually_growing.mp h
  filter_upwards [eventually_ge_atTop K] with L l
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)/δ)
  filter_upwards [eventually_ge_atTop N] with n le
  exact b L l n (((div_lt_iff₀' d).mp hN).le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le) d.le))

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

theorem uniform_score (hs : s ∈ p.active) (ht : t ∈ p.active) (T : Candidate p S)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a in growing, ∀ V, value s T V < score s t T V a.1 a.2 + ε ∧
      score s t T V a.1 a.2 <
        (height s V : ℝ) - height s T + (S.scheme V).free p.μ a.1 / a.1 * factor p S + ε := by
  have fp := factor_pos p S
  obtain ⟨δ,K,d,e,k,h⟩ := uniform_rates hs ht E (div_pos pos fp)
  refine eventually_growing.mpr ⟨δ,K,d,e,k,?_⟩
  intro L l n w V
  obtain ⟨x,y⟩ := h L l n w (S.scheme V)
  have lo := mul_lt_mul_of_pos_right x fp
  have hi := mul_lt_mul_of_pos_right y fp
  rw [add_mul,div_mul_cancel₀ _ fp.ne'] at lo hi
  rw [value_eq]
  unfold score
  dsimp only
  constructor <;> linarith only [lo,hi]

theorem window_limit (hs : s ∈ p.active) (ht : t ∈ p.active) (T V : Candidate p S) :
    Tendsto (fun a => score s t T V a.1 a.2) growing (𝓝 (value s T V)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [uniform_score hs ht T (sub_pos.mpr hr)] with a h
    linarith only [(h V).1]
  intro r hr
  have lim : Tendsto (fun n : ℕ => (S.scheme V).free p.μ n / n) atTop
      (𝓝 (S.scheme V).rate) := by
    simpa only [ProbabilityTheory.cond_univ] using (S.scheme V).free_rate
      (B := univ) MeasurableSet.univ (by simp)
  have e := (lim.mul_const (factor p S)).const_add ((height s V : ℝ) - height s T)
  rw [←value_eq] at e
  obtain ⟨q,lq,qr⟩ := exists_between hr
  filter_upwards [uniform_score hs ht T (sub_pos.mpr qr),
    central_top.eventually (e.eventually (gt_mem_nhds lq))] with a h hi
  change (height s V : ℝ) - height s T + (S.scheme V).free p.μ a.1 / a.1 * factor p S < q at hi
  linarith only [(h V).2,hi]

def triangle (p : Law A) (s t : ℕ) : Schedule (ℕ × ℕ) where
  centre := Prod.fst
  width := Prod.snd
  divisor a := share p s t * a.1
  nonneg _ := mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Nat.cast_nonneg _)

theorem triangular (hs : s ∈ p.active) (ht : t ∈ p.active) (T : Candidate p S) :
    (triangle p s t).Consistent s t T growing where
  lower := fun pos => (uniform_score hs ht T pos).mono fun _ h V => (h V).1
  point := window_limit hs ht T

omit [Nonempty A] in
theorem triangle_first (s t : ℕ) (T : Candidate p S) :
    (triangle p s t).first s t T = (fun a => firstScore s t T a.1 a.2) := by
  funext a
  rfl

omit [Nonempty A] in
theorem triangle_second (s t : ℕ) (T : Candidate p S) :
    (triangle p s t).second s t T = (fun a => secondScore s t T a.1 a.2) := by
  funext a
  rfl

theorem first_limit (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (fun a => firstScore s t T a.1 a.2) growing (𝓝 D) := by
  rw [←triangle_first]
  exact Schedule.first_limit (triangular hs ht T) hs least

/-- Width can be fixed for identification once it is large enough. -/
theorem fixed_identification (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) (attain : value s T V = D)
    (only : ∀ W, T ≤ W → value s T W = D → W = V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in atTop, ∀ᶠ n in atTop,
      V ∈ menu s t T n L ∧ ∀ W, T ≤ W → W ≠ V →
        score s t T V n L + δ < score s t T W n L := by
  have strict : ∀ W, T ≤ W → W ≠ V → value s T V < value s T W := by
    intro W w ne
    rw [attain]
    exact lt_of_le_of_ne (least.2 ⟨W,w,rfl⟩) (fun e => ne (only W w e.symm))
  obtain ⟨δ,pos,gap⟩ := Schedule.lock (triangular hs ht T) hs tv strict
  exact ⟨δ,pos,fixed_width gap⟩

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]

theorem relative (g : SimInput A E) (p : Law A) (T : Candidate p g.system)
    (hs : s ∈ p.active) (ht : t ∈ p.active) :
    let D := g.system.relative T
    Tendsto (fun a => firstScore s t T a.1 a.2) growing (𝓝 D) ∧
    ((Ici T).Nontrivial →
      Tendsto (fun a => secondScore s t T a.1 a.2) growing (𝓝 (Census.barrier s T)) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in growing,
        firstScore s t T a.1 a.2 + δ < secondScore s t T a.1 a.2) ↔
        ∃! V, T ≤ V ∧ value s T V = D)) ∧
    ∀ V, T ≤ V → value s T V = D → (∀ W, T ≤ W → value s T W = D → W = V) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in atTop, ∀ᶠ n in atTop, V ∈ menu s t T n L ∧
        ∀ W, T ≤ W → W ≠ V → score s t T V n L + δ < score s t T W n L := by
  obtain ⟨least,_,_⟩ := (g.compatible p).relative T s hs
  refine ⟨first_limit hs ht least,?_,fun _ tv eq only => fixed_identification hs ht least tv eq only⟩
  intro two
  have e := Schedule.runner_limit (triangular hs ht T) hs two
  have h := Schedule.gap_criterion (triangular hs ht T) hs least two
  rw [triangle_second] at e
  rw [triangle_first,triangle_second] at h
  exact ⟨e,h⟩

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

/-- The deletion can depend on the length and the whole two-sided path. -/
def survives (s t : ℕ) (V : Candidate p S) (n L : ℕ) (B : ℕ → Set (Path A)) :
    Set (MenuTest A) :=
  {i | i.1 ∈ (pairs L).image (length n L) ∧
    i.2 ∈ available V ((edge p s t i.1)ᶜ ∪ B i.1)}

def witnessed (s t : ℕ) (T V : Candidate p S) (n L : ℕ) (B : ℕ → Set (Path A)) :=
  ∃ F : Finset (MenuTest A), ↑F ⊆ survives s t V n L B ∧
    F.card + height s T ≤ height s V ∧ IsLeast (pool T menuHit F) V

def removed (p : Law A) (s t n L : ℕ) (B : ℕ → Set (Path A)) :=
  (∑ u ∈ pairs L, p.μ.real (edge p s t (length n L u) ∩ B (length n L u)) *
    (length n L u : ℝ)) / (L:ℝ)^2

theorem mean_loss {W : Candidate p S} {n L : ℕ} (hl : 0 < L) {B : ℕ → Set (Path A)}
    (b : ∀ m, MeasurableSet (B m)) (passes : ∀ i ∈ survives s t V n L B, menuHit W i) :
    mean (S.scheme W) s t n L ≤ mean (S.scheme V) s t n L +
      (1 + removed p s t n L B * symbol A) := by
  unfold mean removed
  have h := Finset.sum_le_sum (s := pairs L) (fun u hu =>
    row_loss s t (length n L u) V W (b _) (fun i hi =>
      passes ⟨_,i⟩ ⟨Finset.mem_image_of_mem _ hu,hi⟩))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    pairs,Finset.card_product,Finset.card_range,Nat.cast_mul,← mul_assoc,← Finset.sum_mul] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (L:ℝ))).trans_eq ?_
  simp only [pairs,add_div,← pow_two,div_self (by positivity : (L:ℝ)^2 ≠ 0),div_mul_eq_mul_div]
  rfl

/-- Finite test. The cost is in bits before normalization. -/
theorem force_finite (hs : s ∈ p.active) (ht : t ∈ p.active) (tv : T ≤ V)
    {n L : ℕ} (hl : 0 < L) {B : ℕ → Set (Path A)} (b : ∀ m, MeasurableSet (B m))
    (thin : score s t T V n L + (1 + removed p s t n L B * symbol A) /
      (share p s t * n) * factor p S < firstScore s t T n L + 1) :
    witnessed s t T V n L B := by
  obtain ⟨W, wv, passes, F, sub, card, least⟩ :=
    extract (height_strict hs) menu_intersection (survives s t V n L B) tv (fun _ h => h.2.2.2)
  rcases wv.eq_or_lt with eq|lt
  · subst W
    exact ⟨F,sub,card,least⟩
  have gap : (height s W : ℝ) + 1 ≤ height s V := by
    exact_mod_cast Nat.succ_le_of_lt (height_strict hs lt)
  have le := div_le_div_of_nonneg_right (mean_loss hl b passes)
    (mul_nonneg (share_pos hs ht).le (Nat.cast_nonneg n))
  rw [add_div] at le
  have price := mul_le_mul_of_nonneg_right le (factor_pos p S).le
  obtain ⟨X,_,eq,best⟩ := scan_window hs t T n L
  have low := eq.symm.trans_le (best W least.1.1)
  unfold score reading at thin low
  rw [add_mul] at price
  linarith only [thin,low,gap,price]

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
section Families
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

theorem width_top : Tendsto (Prod.snd : ℕ × ℕ → ℕ) growing atTop := by
  apply tendsto_atTop.2
  intro k
  exact eventually_growing.mpr ⟨1,max 1 k,one_pos,le_rfl,Nat.succ_le_iff.mp (le_max_left _ _),
    fun L l _ _ => le_trans (le_max_right _ _) l⟩

theorem robust_window (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) {δ : ℝ}
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1) :
    ∀ᶠ a in growing, ∀ B : ℕ → Set (Path A), (∀ m, MeasurableSet (B m)) →
      removed p s t a.1 a.2 B ≤ δ * (share p s t * a.1) →
      witnessed s t T V a.1 a.2 B := by
  have one : Tendsto (fun a : ℕ × ℕ => (1:ℝ) / (share p s t * a.1)) growing (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp central_top).const_mul_atTop (share_pos hs ht))
  have cost := (window_limit hs ht T V).add ((one.add_const (δ * symbol A)).mul_const (factor p S))
  have cheap : value s T V + (0 + δ * symbol A) * factor p S < D + 1 := by
    rw [zero_add,mul_assoc δ,symbol_factor,← mul_div_assoc]
    exact thin
  have ok := cost.eventually_lt ((first_limit hs ht least).add_const 1) cheap
  filter_upwards [ok,width_top.eventually (eventually_gt_atTop (0:ℕ)),
    central_top.eventually (eventually_gt_atTop (0:ℕ))] with a less l n
  intro B b mass
  apply force_finite hs ht tv l b
  refine lt_of_le_of_lt ?_ less
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (factor_pos p S).le)
  rw [add_div]
  refine add_le_add le_rfl ((div_le_iff₀ (mul_pos (share_pos hs ht) (Nat.cast_pos.mpr n))).mpr ?_)
  rw [mul_right_comm δ]
  exact mul_le_mul_of_nonneg_right mass (symbol_nn A)

end Families

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]

/-- No transition graph or state is an input.  The same arbitrary pair
recovers the dimension and supplies sparse witnesses for the open band. -/
theorem original (b : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0) :
    let S := (SimInput.mk b U r pos small).system
    let P := Law.mk μ erg ac
    let T := S.bottom P
    let D := S.relative T
    Ball.Hausdorff (S.measure P) D ∧ ∀ s ∈ P.active, ∀ t ∈ P.active,
      Tendsto (fun a => firstScore s t T a.1 a.2) growing (𝓝 D) ∧
      ∀ V : Candidate P S, ∀ δ : ℝ, value s T V + δ * Real.log (Fintype.card A) /
        Trip.chi P S.ρ < D + 1 →
        ∀ᶠ L in atTop, ∀ᶠ n in atTop, ∀ B : ℕ → Set (Path A), (∀ m, MeasurableSet (B m)) →
          removed P s t n L B ≤ δ * (share P s t * n) → witnessed s t T V n L B := by
  let g := SimInput.mk b U r pos small
  let P := Law.mk μ erg ac
  let T := g.system.bottom P
  refine ⟨(g.compatible P).exact,?_⟩
  intro j hj k hk
  obtain ⟨least,_,_⟩ := (g.compatible P).relative T j hj
  exact ⟨first_limit hj hk least,fun _ _ thin =>
    fixed_width (robust_window hj hk least (fun _ => bot_le) thin)⟩

end CutOverlaps.History.Junction.Witness.Windows
end
