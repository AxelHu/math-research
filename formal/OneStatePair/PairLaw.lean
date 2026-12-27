import OneStatePair.PairPeriod
import OneStatePair.PairSearch

/-!
# Recovery and deletion certificates from one conditioned row
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

/-- All sufficiently large lengths of positive joint mass. -/
def reachable (p : Law A) (s t : ℕ) :=
  (atTop : Filter ℕ) ⊓ principal {m | 0 < mass p s t m}

theorem often (hs : s ∈ p.active) (ht : t ∈ p.active) : (reachable p s t).NeBot := by
  apply (frequently_iff_neBot (p := fun m => 0 < mass p s t m)).mp
  apply frequently_atTop.2
  intro N
  obtain ⟨m,hm,live⟩ := large_event hs ht N
  exact ⟨m,hm,(half_pos (share_pos hs ht)).trans live⟩

theorem large (p : Law A) (s t : ℕ) : Tendsto id (reachable p s t) atTop := inf_le_left

theorem live (p : Law A) (s t : ℕ) : ∀ᶠ m in reachable p s t, 0 < mass p s t m :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
open Scheme

/-- Per letter entropy of a single conditioned row, in bits. -/
def read (d : Scheme p E) (s t m : ℕ) := row d s t m / (mass p s t m * m)

omit [Nonempty A] in
theorem read_eq (d : Scheme p E) {m : ℕ} (pos : 0 < mass p s t m) :
    read d s t m = d.free (ProbabilityTheory.cond p.μ (edge p s t m)) m / m := by
  change mass p s t m * _ / (mass p s t m * _) = _
  rw [mul_div_mul_left _ _ pos.ne']
  rfl

omit [Nonempty A] in
theorem diag (d : Scheme p E) (s t n : ℕ) {L : ℕ} (hl : 0 < L) :
    sample d s t n L (fun i => (i.1,i.1)) = row d s t (n+L) := by
  have eq : (∑ i ∈ pairs L, row d s t (length n L (i.1,i.1))) =
      ∑ _i ∈ pairs L, row d s t (n+L) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp (Finset.mem_product.mp hi).1
    rw [show length n L (i.1,i.1) = n+L by unfold length; omega]
  have card : ((pairs L).card : ℝ) = (L:ℝ)^2 := by simp [pairs,pow_two]
  rw [sample,eq,Finset.sum_const,nsmul_eq_mul,card,mul_div_cancel_left₀ _ (by positivity)]

theorem single_bounds (d : Scheme p E) (s t n : ℕ) {L : ℕ} (hl : 0 < L)
    {δ : ℝ} (small : (∫ x, |count (fun u : ℕ × ℕ => window p s t n L (u.1,u.1)) L x -
      mass p s t (n+L)| ∂p.μ) ≤ δ) (cap : δ ≤ 1) :
    mass p s t (n+L) * (((n+L:ℕ) : ℝ) * d.rate) ≤ row d s t (n+L) + budget p n L δ ∧
    row d s t (n+L) ≤ mass p s t (n+L) * d.free p.μ n + budget p n L δ := by
  have h := sample_bounds d s t n hl (fun i => (i.1,i.1))
    (fun _ h => Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).1⟩)
    (show 0 ≤ mass p s t (n+L) from measureReal_nonneg) measureReal_le_one small cap
    (show n+L ≤ span n L by unfold span; omega)
  rw [diag d s t n hl] at h
  exact h

/-- An arbitrarily small loss works simultaneously for every scheme.
The discarded padding L in the upper bound is fixed before m varies. -/
theorem uniform (hs : s ∈ p.active) (ht : t ∈ p.active)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ε : ℝ} (pos : 0 < ε) :
    ∃ L : ℕ, ∀ᶠ m in reachable p s t, ∀ d : Scheme p E,
      d.rate < read d s t m + ε ∧ read d s t m < d.free p.μ (m-L) / (m-L : ℕ) + ε := by
  obtain ⟨δ,K,pd,cap,pk,event⟩ := cheap_window hs ht (show 0 < ε/2 by positivity)
  obtain ⟨L,hL,control⟩ := ((eventually_ge_atTop K).and (aligned p s t pd)).exists
  have pl := pk.trans_le hL
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ) / δ)
  refine ⟨L,eventually_inf_principal.mpr ?_⟩
  filter_upwards [eventually_gt_atTop (N+L),positive_rows hs ht] with m big full
  intro good d
  change 0 < mass p s t m at good
  let n := m-L
  have eq : n + L = m := Nat.sub_add_cancel (by omega)
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by unfold n; omega)
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have nm : (n:ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m L)
  have width : (L:ℝ) ≤ δ*n := ((div_lt_iff₀' pd).mp hN).le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold n; omega)) pd.le)
  have price := (event L hL n width).2
  have cheap : budget p n L δ < mass p s t m * m * ε := by
    have u := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (full good) pn.le).trans
        (mul_le_mul_of_nonneg_left nm good.le)) pos.le
    linarith only [price,u]
  have h := single_bounds d s t n pl (control n).le cap
  rw [eq] at h
  have liveCost := mul_pos good pm
  unfold read
  constructor
  · rw [← sub_lt_iff_lt_add,lt_div_iff₀ liveCost]
    linarith only [h.1,cheap]
  have nn : 0 ≤ d.free p.μ n := integral_nonneg fun _ => Report.bits_nn _ _ _
  apply lt_of_lt_of_le _ (add_le_add (div_le_div_of_nonneg_left nn pn nm) le_rfl)
  rw [div_lt_iff₀ liveCost,add_mul,←mul_assoc,mul_right_comm (_ / _),div_mul_cancel₀ _ pm.ne']
  linarith only [h.2,cheap]

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

/-- Width one at centre m−1 uses precisely the single length m for m>0. -/
def single (p : Law A) (s t : ℕ) : Schedule ℕ where
  centre m := m-1
  width _ := 1
  divisor m := mass p s t m * m
  nonneg _ := mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem one_mean (d : Scheme p E) (s t : ℕ) {m : ℕ} (hm : 0 < m) :
    mean d s t (m-1) 1 = row d s t m := by
  have e : 1 + (m-1) = m := by omega
  simp [mean,pairs,length,Finset.range_one,e]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem entropy (d : Scheme p E) (hs : s ∈ p.active) (ht : t ∈ p.active) :
    Tendsto (read d s t) (reachable p s t) (𝓝 d.rate) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨_,all⟩ := uniform hs ht E (sub_pos.mpr hr)
    filter_upwards [all] with m h
    linarith only [(h d).1]
  intro r hr
  have lim : Tendsto (fun n : ℕ => d.free p.μ n / n) atTop (𝓝 d.rate) := by
    simpa only [ProbabilityTheory.cond_univ] using d.free_rate
      (B := univ) MeasurableSet.univ (by simp)
  obtain ⟨q,lq,qr⟩ := exists_between hr
  obtain ⟨L,all⟩ := uniform hs ht E (sub_pos.mpr qr)
  have up : Tendsto (fun m => m - L) (reachable p s t) atTop :=
    (tendsto_sub_atTop_nat L).comp (large p s t)
  filter_upwards [all,up.eventually (lim.eventually (gt_mem_nhds lq))] with m h small
  linarith only [(h d).2,small]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem conditional_rate (d : Scheme p E) (hs : s ∈ p.active) (ht : t ∈ p.active) :
    Tendsto (fun m : ℕ => d.free (ProbabilityTheory.cond p.μ (edge p s t m)) m / m)
      (reachable p s t) (𝓝 d.rate) :=
  (entropy d hs ht).congr' ((live p s t).mono fun _ h => read_eq d h)

omit [Nonempty A] in
theorem one_price (s t : ℕ) (T V : Candidate p S) {m : ℕ} (pos : 0 < m) :
    (single p s t).price s t T V m =
      (height s V : ℝ) - height s T + read (S.scheme V) s t m * factor p S := by
  simp only [Schedule.price,single,priced,one_mean _ _ _ pos,read]

theorem consistent (hs : s ∈ p.active) (ht : t ∈ p.active) (T : Candidate p S) :
    (single p s t).Consistent s t T (reachable p s t) := by
  have steps : ∀ᶠ m in reachable p s t, 0 < m := (large p s t).eventually (eventually_gt_atTop (0:ℕ))
  constructor
  · intro ε pos
    have fp := factor_pos p S
    obtain ⟨L,all⟩ := uniform hs ht E (div_pos pos fp)
    filter_upwards [all,steps] with m h hm
    intro V
    have price := mul_lt_mul_of_pos_right (h (S.scheme V)).1 fp
    rw [add_mul,div_mul_cancel₀ _ fp.ne'] at price
    rw [one_price _ _ _ _ hm,value_eq]
    linarith only [price]
  intro V
  rw [value_eq]
  apply Tendsto.congr' _ (((entropy (S.scheme V) hs ht).mul_const (factor p S)).const_add
    ((height s V : ℝ) - height s T))
  exact steps.mono fun _ h => (one_price s t T V h).symm

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

/-- The one bit for the deletion flag is paid under the conditional
probability, even for a very rare pair of endpoints. -/
theorem loss (V W : Candidate p S) {m : ℕ} (hm : 0 < m) (pos : 0 < mass p s t m)
    {δ : ℝ} {B : Set (Path A)} (b : MeasurableSet B)
    (removed : p.μ.real (edge p s t m ∩ B) ≤ δ * mass p s t m)
    (passes : ∀ i ∈ available (n:=m) V ((edge p s t m)ᶜ ∪ B), hit W i) :
    read (S.scheme W) s t m ≤ read (S.scheme V) s t m + (1 / (m:ℝ) + δ * symbol A) := by
  have h := row_loss_exact s t m V W b passes
  have scale : 0 < (m:ℝ) := by positivity
  have w := mul_le_mul_of_nonneg_right removed (mul_nonneg scale.le (symbol_nn A))
  have e : mass p s t m + p.μ.real (edge p s t m ∩ B) * (m * symbol A) ≤
      (1 / (m:ℝ) + δ * symbol A) * (mass p s t m * m) := by
    rw [add_mul,mul_left_comm (1 / _),one_div,inv_mul_cancel₀ scale.ne']
    linarith only [w]
  have q := h.trans (add_le_add le_rfl e)
  unfold read
  rw [div_le_iff₀ (mul_pos pos scale),add_mul,div_mul_cancel₀ _ (mul_pos pos scale).ne']
  exact q

/-- A certificate from the finite scores at m alone. Both spellings
in every test have positive mass in the surviving part of this row. -/
theorem force_now (hs : s ∈ p.active) (tv : T ≤ V) {m : ℕ} (hm : 0 < m)
    (pos : 0 < mass p s t m) {δ : ℝ} {B : Set (Path A)} (b : MeasurableSet B)
    (removed : p.μ.real (edge p s t m ∩ B) ≤ δ * mass p s t m)
    (thin : (single p s t).price s t T V m + (1 / (m:ℝ) + δ * symbol A) * factor p S <
      (single p s t).first s t T m + 1) :
    forced s T V m ((edge p s t m)ᶜ ∪ B) := by
  obtain ⟨W,wv,passes,F,sub,card,least⟩ :=
    extract (height_strict hs) (intersection m) (available (n:=m) V ((edge p s t m)ᶜ ∪ B))
      tv (fun _ h => h.2.2)
  rcases wv.eq_or_lt with eq|lt
  · subst W
    exact ⟨F,sub,card,least⟩
  have gap : (height s W : ℝ) + 1 ≤ height s V := by
    exact_mod_cast Nat.succ_le_of_lt (height_strict hs lt)
  have le := mul_le_mul_of_nonneg_right (loss V W hm pos b removed passes) (factor_pos p S).le
  obtain ⟨X,_,eq,best⟩ := (single p s t).scan hs t T m
  have low := eq.symm.trans_le (best W least.1.1)
  rw [one_price _ _ _ _ hm] at low thin
  rw [add_mul] at le
  linarith only [low,thin,gap,le]

/-- All sufficiently long reachable lengths work. The set removed from
the chosen row can be selected after the length has been fixed. -/
theorem robust (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) {δ : ℝ}
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1) :
    ∀ᶠ m in reachable p s t, ∀ B : Set (Path A), MeasurableSet B →
      p.μ.real (edge p s t m ∩ B) ≤ δ * mass p s t m →
      forced s T V m ((edge p s t m)ᶜ ∪ B) := by
  have h := consistent hs ht T
  have one : Tendsto (fun m : ℕ => (1:ℝ) / m) (reachable p s t) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large p s t))
  have cost := (h.point V).add ((one.add_const (δ * symbol A)).mul_const (factor p S))
  have cheap : value s T V + (0 + δ * symbol A) * factor p S < D + 1 := by
    rw [zero_add,mul_assoc δ,symbol_factor,← mul_div_assoc]
    exact thin
  have ok := cost.eventually_lt ((Schedule.first_limit h hs least).add_const 1) cheap
  have steps : ∀ᶠ m in reachable p s t, 0 < m :=
    (large p s t).eventually (eventually_gt_atTop (0:ℕ))
  filter_upwards [ok,steps,live p s t] with m less l pos
  exact fun _ b removed => force_now hs tv l pos b removed less

theorem identified (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) (tv : T ≤ V) (attain : value s T V = D)
    (only : ∀ W, T ≤ W → value s T W = D → W = V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in reachable p s t, V ∈ menu s t T (m-1) 1 ∧
      ∀ W, T ≤ W → W ≠ V → (single p s t).price s t T V m + δ <
        (single p s t).price s t T W m := by
  apply Schedule.lock (consistent hs ht T) hs tv
  intro W w ne
  rw [attain]
  exact lt_of_le_of_ne (least.2 ⟨W,w,rfl⟩) (fun e => ne (only W w e.symm))

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

theorem along_class {d a : ℕ} (hd : 0 < d) (law : ResidueLaw p s t d a) :
    Tendsto (fun k : ℕ => k*d+a) atTop (reachable p s t) := by
  have up : Tendsto (fun k : ℕ => k*d+a) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hd).trans
      (Nat.le_add_right _ _)) tendsto_id
  refine tendsto_inf.mpr ⟨up,tendsto_principal.mpr ?_⟩
  filter_upwards [up.eventually law.2.2.1] with k e
  exact e.mpr (by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt law.1])

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]

/-- All three observations use only one state pair and one word length:
the minimum, its competitor and the sparse tests after deletions. -/
def Recovery (s t : ℕ) {S : Similarities A E} (T : Candidate p S) (D : ℝ) :=
  let q := single p s t
  let l := reachable p s t
  IsLeast (S.scores T s) D ∧
  Tendsto (q.first s t T) l (𝓝 D) ∧
  ((Ici T).Nontrivial →
    Tendsto (q.second s t T) l (𝓝 (Census.barrier s T)) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in l, q.first s t T m + δ < q.second s t T m) ↔
      ∃! V, T ≤ V ∧ value s T V = D)) ∧
  (∀ V, T ≤ V → value s T V = D → (∀ W, T ≤ W → value s T W = D → W = V) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in l, V ∈ menu s t T (m-1) 1 ∧
      ∀ W, T ≤ W → W ≠ V → q.price s t T V m + δ < q.price s t T W m) ∧
  ∀ V, T ≤ V → ∀ δ : ℝ,
    value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1 →
    ∀ᶠ m in l, ∀ B : Set (Path A), MeasurableSet B →
      p.μ.real (edge p s t m ∩ B) ≤ δ * mass p s t m →
      forced s T V m ((edge p s t m)ᶜ ∪ B)

theorem relative (g : SimInput A E) (p : Law A) (T : Candidate p g.system)
    (hs : s ∈ p.active) (ht : t ∈ p.active) :
    let S := g.system
    let D := S.relative T
    Ball.Hausdorff (((p.atState s).map S.Y).map (Similarities.proj (T.val s))) D ∧
    Recovery s t T D := by
  obtain ⟨least,dim,_⟩ := (g.compatible p).relative T s hs
  have h := consistent hs ht T
  haveI := often hs ht
  exact ⟨dim,least,Schedule.first_limit h hs least,fun two =>
    ⟨Schedule.runner_limit h hs two,Schedule.gap_criterion h hs least two⟩,
    fun _ tv eq only => identified hs ht least tv eq only,
    fun _ tv _ thin => robust hs ht least tv thin⟩

/-- Start with translations, orthogonal maps, ratios and the source law.
The same period works for all pairs. -/
theorem original (b : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0) :
    let S := (SimInput.mk b U r pos small).system
    let P := Law.mk μ erg ac
    let T := S.bottom P
    let D := S.relative T
    Ball.Hausdorff (S.measure P) D ∧
      ∃ d : ℕ, 0 < d ∧ ∀ s ∈ P.active, ∀ t ∈ P.active, ∃ a, ResidueLaw P s t d a ∧
        Recovery s t T D ∧
        Tendsto (fun k : ℕ => (single P s t).first s t T (k*d+a)) atTop (𝓝 D) := by
  let g := SimInput.mk b U r pos small
  let P := Law.mk μ erg ac
  let T := g.system.bottom P
  obtain ⟨d,hd,h⟩ := cyclic P
  refine ⟨(g.compatible P).exact,d,hd,?_⟩
  intro i hi j hj
  obtain ⟨a,law⟩ := h i hi j hj
  have recov := (relative g P T hi hj).2
  exact ⟨a,law,recov,recov.2.1.comp (along_class hd law)⟩

end CutOverlaps.History.Junction.Witness.Windows.Rows
end
