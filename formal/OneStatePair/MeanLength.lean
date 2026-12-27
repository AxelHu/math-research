import OneStatePair.WeightedMenu
import OneStatePair.PairLine

/-!
# Recovering both scores under the mean-length condition
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V W : Candidate p S} {s t : ℕ}

variable {J I : Type*} {b : I → Sample J} {l : Filter I} {D : ℝ}

namespace Long

variable (h : Long b p s t l)
include h

theorem lower_score (hs : s ∈ p.active) (ht : t ∈ p.active)
    (T : Candidate p S) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in l, ∀ V, value s T V < (b i).score s t T V + ε := by
  have fp := factor_pos p S
  filter_upwards [h.lower hs ht E (div_pos pos fp)] with i step
  intro V
  have q := mul_lt_mul_of_pos_right (step (S.scheme V)) fp
  rw [add_mul,div_mul_cancel₀ _ fp.ne'] at q
  rw [value_eq,Sample.score,Sample.reading,add_assoc]
  exact add_lt_add_right q _

theorem score_limit (hs : s ∈ p.active) (ht : t ∈ p.active) (T V : Candidate p S) :
    Tendsto (fun i => (b i).score s t T V) l (𝓝 (value s T V)) := by
  rw [value_eq]
  exact ((h.point hs ht (S.scheme V)).mul_const (factor p S)).const_add
    ((height s V : ℝ) - height s T)

theorem minimum (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (fun i => (b i).first s t T) l (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [h.valid,h.lower_score hs ht T (sub_pos.mpr hr)] with i ok c
    obtain ⟨X,x,eq⟩ := ((b i).first_attained hs ok T).1
    have lb : D ≤ value s T X := least.2 ⟨X,x,rfl⟩
    rw [←eq]
    linarith only [c X,lb]
  intro r hr
  obtain ⟨X,x,eq⟩ := least.1
  change value s T X = D at eq
  filter_upwards [h.valid,(h.score_limit hs ht T X).eventually_lt_const (eq.trans_lt hr)]
    with i ok c
  exact (((b i).first_attained hs ok T).2 ⟨X,x,rfl⟩).trans_lt c

open Census

theorem runner (hs : s ∈ p.active) (ht : t ∈ p.active) (two : (Ici T).Nontrivial) :
    Tendsto (fun i => (b i).second s t T) l (𝓝 (barrier s T)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [h.valid,h.lower_score hs ht T (sub_pos.mpr hr)] with i ok c
    obtain ⟨X,x,Y,y,ne,eq⟩ := ((b i).second_attained hs ok two).1.1
    have lb := barrier_member (T := T) hs ⟨X,x,Y,y,ne,rfl⟩
    have bound := max_lt_max (c X) (c Y)
    rw [max_add_add_right,eq] at bound
    linarith only [lb,bound]
  intro r hr
  have live : (twoCosts (Ici T) (value s T)).Nonempty := by
    obtain ⟨X,x,Y,y,ne⟩ := two
    exact ⟨_,X,x,Y,y,ne,rfl⟩
  obtain ⟨_,⟨X,x,Y,y,ne,rfl⟩,lt⟩ := exists_lt_of_csInf_lt live hr
  have limits := (h.score_limit hs ht T X).max (h.score_limit hs ht T Y)
  filter_upwards [h.valid,limits.eventually_lt_const lt] with i ok small
  exact (((b i).second_attained hs ok two).1.2 ⟨X,x,Y,y,ne,rfl⟩).trans_lt small

theorem gap [l.NeBot] (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (two : (Ici T).Nontrivial) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, (b i).first s t T + δ < (b i).second s t T) ↔
      ∃! V, T ≤ V ∧ value s T V = D := by
  have lim := (h.runner hs ht two).sub (h.minimum hs ht least)
  rw [←Census.gap_iff hs two least,←sub_pos]
  constructor
  · rintro ⟨δ,pos,event⟩
    refine pos.trans_le (ge_of_tendsto lim ?_)
    filter_upwards [event] with i hi
    exact le_sub_iff_add_le'.mpr hi.le
  intro pos
  obtain ⟨δ,hδ,small⟩ := exists_between pos
  refine ⟨δ,hδ,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds small)] with i hi
  exact lt_sub_iff_add_lt'.mp hi

/-- Even without uniqueness, near minimizers eventually lie between the
extremal minimizing families. -/
theorem interval (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    ∃ X Y : Candidate p S, T ≤ X ∧ T ≤ Y ∧ value s T X = D ∧ value s T Y = D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ W, T ≤ W →
        (b i).score s t T W ≤ (b i).score s t T X + δ → X ≤ W ∧ W ≤ Y := by
  obtain ⟨X,Y,x,y,vx,vy,r,pr,force⟩ := ends_gap hs least
  have pos : 0 < r/4 := by positivity
  have e := h.score_limit hs ht T X
  rw [vx] at e
  refine ⟨X,Y,x,y,vx,vy,r/4,pos,?_⟩
  filter_upwards [h.lower_score hs ht T pos,e.eventually_lt_const (lt_add_of_pos_right D pos)]
    with i lo hi
  intro W w good
  apply force W w
  linarith only [lo W,good,hi,pr]

theorem identified (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V)
    (only : ∀ W, T ≤ W → value s T W = D → W = V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, V ∈ (b i).list s t T ∧
      ∀ W, T ≤ W → W ≠ V → (b i).score s t T V + δ < (b i).score s t T W := by
  obtain ⟨X,Y,x,y,vx,vy,δ,pos,trap⟩ := h.interval hs ht least
  have xv := only X x vx
  have yv := only Y y vy
  subst X
  subst Y
  refine ⟨δ,pos,?_⟩
  filter_upwards [trap] with i near
  have sep (W) (w : T ≤ W) (ne : W ≠ V) :
      (b i).score s t T V + δ < (b i).score s t T W := by
    by_contra! close
    exact ne (le_antisymm (near W w close).2 (near W w close).1)
  refine ⟨(b i).on_list hs tv ?_,sep⟩
  intro W w
  rcases eq_or_ne W V with rfl|ne
  · exact le_rfl
  exact ((lt_add_of_pos_right _ pos).trans (sep W w ne)).le

end Long

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# Deletions charged by letter mass

Even though deletions may be chosen independently at repeated lengths,
one long surviving row already supplies all the rank witnesses.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {J I : Type*} {b : I → Sample J} {l : Filter I}
variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

/-- The fraction of letter mass removed from the sample, when a fraction
`loss j` of the conditional words at occurrence `j` is removed. -/
def Sample.deleted (a : Sample J) (loss : J → ℝ) :=
  (∑ j ∈ a.indices, a.weight j * a.size j * loss j) / a.total

theorem Long.select_row (h : Long b p s t l) {δ r : ℝ} (nn : 0 ≤ δ) (small : δ < r)
    (N : ℕ) : ∀ᶠ i in l, ∀ loss : J → ℝ, (∀ j, 0 ≤ loss j) →
      (b i).deleted loss ≤ δ →
      ∃ j ∈ (b i).indices, 0 < (b i).weight j ∧ N ≤ (b i).size j ∧ loss j ≤ r := by
  have pr := nn.trans_lt small
  have tail := (h.sparse.mul_const (N*r)).eventually_lt_const
    (show 0 * ((N:ℝ)*r) < r-δ by simpa only [zero_mul] using sub_pos.mpr small)
  filter_upwards [h.valid,tail] with i ok low
  intro loss pos good
  by_contra! fail
  let a := b i
  have each (j : J) (hj : j ∈ a.indices) :
      a.weight j * a.size j * r ≤
        a.weight j * a.size j * loss j + a.weight j * (N*r) := by
    rcases (a.nonneg j hj).eq_or_lt with z|w
    · simp only [← z,zero_mul,add_zero,le_refl]
    have sc := mul_nonneg w.le (Nat.cast_nonneg (α := ℝ) (a.size j))
    rcases le_total N (a.size j) with le|le
    · refine (mul_le_mul_of_nonneg_left (fail j hj w le).le sc).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg w.le (mul_nonneg (Nat.cast_nonneg _) pr.le))
    rw [mul_assoc]
    refine le_add_of_nonneg_of_le (mul_nonneg sc (pos j)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pr.le) w.le
  have bound := div_le_div_of_nonneg_right (Finset.sum_le_sum each) ok.positive.le
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_div] at bound
  change a.total*r/a.total ≤ a.deleted loss + a.words*(N*r)/a.total at bound
  rw [mul_div_cancel_left₀ _ ok.positive.ne', ← div_mul_eq_mul_div] at bound
  change r ≤ (b i).deleted loss + (b i).density*(N*r) at bound
  linarith only [bound,low,good]

def fraction (p : Law A) (s t m : ℕ) (B : Set (Path A)) :=
  p.μ.real (edge p s t m ∩ B) / mass p s t m

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {D : ℝ}

theorem Long.robust (h : Long b p s t l) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) {δ : ℝ} (nn : 0 ≤ δ)
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1)
    (M : ℕ) :
    ∀ᶠ i in l, ∀ B : J → Set (Path A), (∀ j, MeasurableSet (B j)) →
      (b i).deleted (fun j => fraction p s t ((b i).size j) (B j)) ≤ δ →
      ∃ j ∈ (b i).indices, 0 < (b i).weight j ∧ M ≤ (b i).size j ∧
        forced s T V ((b i).size j) ((edge p s t ((b i).size j))ᶜ ∪ B j) := by
  let price (r : ℝ) := value s T V + r * Real.log (Fintype.card A) / Trip.chi p S.ρ
  have cont : Continuous price := by
    unfold price
    exact continuous_const.add ((continuous_id.mul continuous_const).div_const _)
  have lim : Tendsto price (𝓝[>] δ) (𝓝 (price δ)) := cont.continuousWithinAt
  obtain ⟨r,cheap,grow⟩ := ((lim.eventually_lt_const thin).and
    (show ∀ᶠ r : ℝ in 𝓝[>] δ, δ < r from self_mem_nhdsWithin)).exists
  have enough := Rows.robust hs ht least tv (δ := r) cheap
  obtain ⟨N,all⟩ := eventually_atTop.mp (eventually_inf_principal.mp enough)
  filter_upwards [h.valid,h.select_row nn grow (max N M)] with i ok sel
  intro B measurable budget
  obtain ⟨j,hj,pos,big,small⟩ := sel _ (fun j => div_nonneg measureReal_nonneg
    measureReal_nonneg) budget
  have live := (ok.live j hj pos).2
  obtain ⟨n,m⟩ := max_le_iff.mp big
  exact ⟨j,hj,pos,m,all _ n live (B j) (measurable j) ((div_le_iff₀ live).mp small)⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# Dimension and the first two scores for pooled rows

The words have known endpoint states, the geometry and mean contraction
exponent are given, and the weights do not vary with the competitor.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {I J : Type*} {l : Filter I} {b : I → Sample J}
variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}

/-- The minimum converges, and the runner-up counts ties. The last
conclusion asks for a single row in the retained sample, beyond any
prescribed cutoff. -/
def Result (b : I → Sample J) (l : Filter I) (s t : ℕ) (T : Candidate p S) (D : ℝ) :=
  IsLeast (S.scores T s) D ∧
  Tendsto (fun i => (b i).first s t T) l (𝓝 D) ∧
  ((Ici T).Nontrivial →
    Tendsto (fun i => (b i).second s t T) l (𝓝 (Census.barrier s T)) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, (b i).first s t T + δ < (b i).second s t T) ↔
      ∃! V, T ≤ V ∧ value s T V = D)) ∧
  (∀ V, T ≤ V → (∀ W, T ≤ W → value s T W = D → W = V) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, V ∈ (b i).list s t T ∧
      ∀ W, T ≤ W → W ≠ V → (b i).score s t T V + δ < (b i).score s t T W) ∧
  ∀ V, T ≤ V → ∀ δ : ℝ, 0 ≤ δ →
    value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1 →
    ∀ M : ℕ, ∀ᶠ i in l, ∀ B : J → Set (Path A), (∀ j, MeasurableSet (B j)) →
      (b i).deleted (fun j => fraction p s t ((b i).size j) (B j)) ≤ δ →
      ∃ j ∈ (b i).indices, 0 < (b i).weight j ∧ M ≤ (b i).size j ∧
        forced s T V ((b i).size j) ((edge p s t ((b i).size j))ᶜ ∪ B j)

theorem Long.relative [l.NeBot] (h : Long b p s t l)
    (g : SimInput A E) (T : Candidate p g.system)
    (hs : s ∈ p.active) (ht : t ∈ p.active) :
    let S := g.system
    let D := S.relative T
    Ball.Hausdorff (((p.atState s).map S.Y).map (Similarities.proj (T.val s))) D ∧
    Result b l s t T D := by
  obtain ⟨least,dim,_⟩ := (g.compatible p).relative T s hs
  exact ⟨dim,least,h.minimum hs ht least,fun two =>
    ⟨h.runner hs ht two,h.gap hs ht least two⟩,
    fun _ tv only => h.identified hs ht least tv only,
    fun _ tv _ nn thin => h.robust hs ht least tv nn thin⟩

theorem original [l.NeBot] (u : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0)
    (valid : ∀ᶠ i in l, (b i).Valid (Law.mk μ erg ac) s t)
    (grow : Tendsto (fun i => (b i).averageLength) l atTop)
    (hs : s ∈ (Law.mk μ erg ac).active) (ht : t ∈ (Law.mk μ erg ac).active) :
    let S := (SimInput.mk u U r pos small).system
    let P := Law.mk μ erg ac
    let T := S.bottom P
    let D := S.relative T
    Ball.Hausdorff (S.measure P) D ∧ Result b l s t T D := by
  let g := SimInput.mk u U r pos small
  let P := Law.mk μ erg ac
  have h := (long_iff valid).mpr grow
  exact ⟨(g.compatible P).exact,(h.relative g (g.system.bottom P) hs ht).2⟩

/-- A compact entry for the Hausdorff dimension and the observed minimum. -/
theorem dimension [l.NeBot] (g : SimInput A E)
    (hs : s ∈ p.active) (ht : t ∈ p.active)
    (valid : ∀ᶠ i in l, (b i).Valid p s t)
    (grow : Tendsto (fun i => (b i).averageLength) l atTop) :
    let S := g.system
    let T := S.bottom p
    Ball.Hausdorff (S.measure p) (S.relative T) ∧
    Tendsto (fun i => (b i).first s t T) l (𝓝 (S.relative T)) := by
  have h := (long_iff valid).mpr grow
  exact ⟨(g.compatible p).exact,(h.relative g (g.system.bottom p) hs ht).2.2.1⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-! ## Two scores with at most one dimension left -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ}
variable {J I : Type*} {l : Filter I}

omit [Nonempty A] in
theorem Sample.entire_score (a : Sample J) (s t : ℕ) (T : Candidate p S) :
    a.score s t T (entire p S) = (height s (entire p S) : ℝ) - height s T := by
  simp [Sample.score,Sample.reading,Sample.blend,Rows.read,row_entire]

theorem Sample.short (a : Sample J) (hs : s ∈ p.active) (ok : a.Valid p s t)
    (short : height s (entire p S) ≤ height s T + 1) :
    a.first s t T = min 1 (a.reading s t (S.scheme T) * factor p S) := by
  obtain ⟨⟨X,x,eq⟩,best⟩ := a.first_attained hs ok T
  have h := best ⟨entire p S,le_entire T,rfl⟩
  rw [Sample.entire_score] at h
  have br : (height s (entire p S) : ℝ) ≤ height s T + 1 := by exact_mod_cast short
  have top : a.first s t T ≤ 1 := by linarith only [h,br]
  have base := best ⟨T,le_refl T,rfl⟩
  rw [Sample.score,sub_self,zero_add] at base
  refine le_antisymm (le_min top base) ?_
  rw [←eq]
  rcases (show T ≤ X from x).eq_or_lt with e|lt
  · rw [←e,Sample.score,sub_self,zero_add]
    exact min_le_right _ _
  have lower : (height s T : ℝ) + 1 ≤ height s X := by exact_mod_cast height_strict hs lt
  have e := (alternatives hs short lt.le).resolve_left lt.ne'
  rw [e] at lower ⊢
  rw [Sample.entire_score]
  exact (min_le_left _ _).trans (by linarith only [lower])

theorem Sample.short_second (a : Sample J) (hs : s ∈ p.active) (ok : a.Valid p s t)
    (short : height s (entire p S) ≤ height s T + 1) (two : T ≠ entire p S) :
    a.second s t T = max 1 (a.score s t T T) := by
  have h₀ := height_strict hs (lt_of_le_of_ne (le_entire T) two)
  have h : height s (entire p S) = height s T + 1 := by omega
  have eq : a.score s t T (entire p S) = 1 := by
    rw [Sample.entire_score,h,Nat.cast_add,Nat.cast_one,add_comm,add_sub_cancel_right]
  have yes : (Ici T).Nontrivial := ⟨_,le_refl T,_,le_entire T,two⟩
  obtain ⟨V,v,W,w,ne,val⟩ := (a.second_attained hs ok yes).1.1
  rw [←val]
  rcases alternatives hs short v with u|u <;> rcases alternatives hs short w with z|z
  · exact (ne (u.trans z.symm)).elim
  · rw [u,z,eq,max_comm]
  · rw [u,z,eq]
  · exact (ne (u.trans z.symm)).elim
end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
