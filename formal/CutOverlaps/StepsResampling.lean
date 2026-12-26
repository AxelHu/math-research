import CutOverlaps.Drift
import CutOverlaps.RawFilling
import MobiusOverlaps.TotalErgodicity

/-! At a fixed stride the history charge and the number of exceptional contexts are eventually within their budgets, almost surely. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω : Type*} {T : Ω → Ω} {f : Ω → ℝ}

open Finset in
lemma many_sites {B : Set Ω} {x : Ω} {n : ℕ}
    (a : Drift.total T (bit B) n x ≤ n * (1/4)) :
    ∃ good : Finset (Fin n), 3*n ≤ 4*good.card ∧ ∀ i ∈ good, T^[i.val] x ∉ B := by
  classical
  let P : Fin n → Prop := fun i => T^[i.val] x ∈ B
  let bad := univ.filter P
  have eq : (∑ i ∈ range n, bit B (T^[i] x)) = (bad.card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => bit B (T^[i] x)) n]
    refine Eq.trans ?_ (sum_boole (R := ℝ) P univ)
    refine sum_congr rfl ?_
    intro i _
    by_cases b : T^[i.val] x ∈ B <;> simp [P,bit,b]
  have few : 4*bad.card ≤ n := by
    have le := a
    unfold Drift.total at le
    rw [eq] at le
    have aux : 4*(bad.card:ℝ) ≤ n := by linarith
    exact_mod_cast aux
  have tot := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,Fintype.card_fin] at tot
  refine ⟨univ.filter fun i => ¬ P i,?_,fun _ hi => (mem_filter.mp hi).2⟩
  unfold bad at few
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem eventually_funded (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) {a : ℝ} (above : (∫ x, f x ∂μ) < a) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, Drift.total T f n x ≤ n*a := by
  obtain ⟨b,hb,ba⟩ := exists_between above
  have null : ∀ᵐ x ∂μ, x ∉ ⋂ k, Drift.excess T f b k := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using Drift.null h mf it nn hb
  filter_upwards [null] with x hx
  rw [mem_iInter] at hx
  obtain ⟨k,nk⟩ := not_forall.mp hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((k:ℝ)/(a-b)))] with n hn
  have high := (div_le_iff₀ (sub_pos.mpr ba)).mp hn
  have low : Drift.total T f n x ≤ k+n*b :=
    le_of_not_gt (fun e => nk ⟨n,e⟩)
  linarith only [high,low]

def limitAt (T : Ω → Ω) (f : Ω → ℝ) (a : ℝ) (n : ℕ) :=
  {x | Drift.total T f n x ≤ n*a}

lemma limitAt_measurable (mT : Measurable T) (mf : Measurable f) (a : ℝ) (n : ℕ) :
    MeasurableSet (limitAt T f a n) :=
  measurableSet_le ((Finset.range n).measurable_fun_sum
    fun i _ => mf.comp (mT.iterate i)) measurable_const

end CutOverlaps.Slots.Typical
end

/-! A word qualifies when its own fibre is at least half good. The two inequalities are used respectively for all tests and for the first failure. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  [MeasurableSingletonClass β] [Fintype β] {μ : Measure Ω} [IsFiniteMeasure μ]
  {b : Ω → β} {G U : Set Ω}

def eligible (μ : Measure Ω) (b : Ω → β) (G : Set Ω) : Set β :=
  {w | μ.real {x | b x = w} ≤ 2*μ.real ({x | b x = w} ∩ G)}

theorem union_cells (μ : Measure Ω) [IsFiniteMeasure μ] (mb : Measurable b)
    (mg : MeasurableSet G) (T : Set β) :
    μ.real (b ⁻¹' T ∩ G) = ∑ w : ↥T, μ.real ({x | b x = w.val} ∩ G) := by
  let F : ↥T → Set Ω := fun w => {x | b x = w.val} ∩ G
  have eq : b ⁻¹' T ∩ G = ⋃ w, F w := by
    ext x
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨b x,h.1⟩,rfl,h.2⟩
    intro h
    obtain ⟨w,hw,g⟩ := mem_iUnion.mp h
    exact ⟨show b x ∈ T from (show b x = w.val from hw).symm ▸ w.property,g⟩
  have disj : Pairwise (Function.onFun Disjoint F) := by
    intro w v ne
    exact disjoint_left.mpr fun _ hw hv => ne (Subtype.ext (hw.1.symm.trans hv.1))
  rw [eq]
  exact measureReal_iUnion_fintype disj fun w => (mb (measurableSet_singleton w.val)).inter mg

theorem on_classes (mb : Measurable b) (mg : MeasurableSet G) {T : Set β}
    (good : T ⊆ eligible μ b G) :
    μ.real (b ⁻¹' T) ≤ 2*μ.real (b ⁻¹' T ∩ G) := by
  have eq := union_cells μ mb MeasurableSet.univ T
  simp only [inter_univ] at eq
  rw [eq,union_cells μ mb mg T,Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => good w.property

theorem on_failure (mb : Measurable b) (mg : MeasurableSet G)
    (const : ∀ x ∈ U, ∀ y, b y = b x → y ∈ U)
    (reject : ∀ x ∈ U, b x ∉ eligible μ b G) :
    μ.real U ≤ 2*μ.real (U ∩ Gᶜ) := by
  have pre : b ⁻¹' (b '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image b U)
    rintro y ⟨x,h,e⟩
    exact const x h y e.symm
  rw [← pre]
  apply on_classes mb mg.compl
  rintro _ ⟨x,hx,rfl⟩
  let V := {y | b y = b x}
  have less : 2 * μ.real (V ∩ G) < μ.real V := lt_of_not_ge (reject x hx)
  have mv : MeasurableSet V := mb (measurableSet_singleton _)
  have eq : V ∩ Gᶜ = V \ (V ∩ G) := by ext; simp
  change μ.real V ≤ 2 * μ.real (V ∩ Gᶜ)
  rw [eq,measureReal_diff inter_subset_left (mv.inter mg)]
  linarith only [less]

end CutOverlaps.Slots.Typical
end

/-! One set per horizon pays all tests at once. Ergodicity lets us keep the stride unchanged as the allowed tail error decreases. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω α β : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : Ω → α} {V : Ω → β} {f : Ω → ℝ} {T : Ω → Ω}
    [Fintype α] [DecidableEq α] [Fintype β]

def Tests (μ : Measure Ω) (T : Ω → Ω) (X : Ω → α) (V : Ω → β)
    (G : ℕ → Set Ω) (q : α → ℝ) (r c : ℝ) : Prop :=
  ∀ (n : ℕ) (E : (Fin n → β) → Finset (Fin n → α))
    (marked : (Fin n → β) → Finset (Fin n)),
    (∀ v, Tested (E v) (marked v) q r) →
    (∀ v, 3*n ≤ 4*(marked v).card) →
    μ.real ({x | window T X n x ∈ E (window T V n x)} ∩ G n) ≤ Real.exp (-(n*c))

theorem single (hT : Ergodic T μ)
    (h : Record m (fun i => X ∘ T^[i]) (fun i => f ∘ T^[i]) m₀)
    (hv : ∀ (i : ℕ) v, MeasurableSet[m 0] {x | V (T^[i] x) = v})
    (hi : Integrable f μ)
    {p : β → α → ℝ} (hn : ∀ v a, 0 ≤ p v a) (hs : ∀ v, ∑ a, p v a = 1)
    (hp : ∀ i a, ∀ᵐ x ∂μ,
      μ[({z | X (T^[i] z) = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (f (T^[i] x)) * p (V (T^[i] x)) a)
    {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    {c r δ : ℝ} (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (mb : MeasurableSet B) (floor : ∀ x ∉ B, ∀ a, δ*q a ≤ p (V x) a)
    (price : (∫ x, f x ∂μ) / c + 4*μ.real B < 1) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet (G n)) ∧
      (∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) ∧ Tests μ T X V G q r c := by
  have mf : Measurable f := (h.seen 0).mono (h.full 0) le_rfl
  have nf : ∀ x, 0 ≤ f x := h.nn 0
  have cost : (∫ x, f x ∂μ) < c :=
    (div_lt_one hc).mp (by linarith only [price, measureReal_nonneg (μ := μ) (s := B)])
  have rare : (∫ x, bit B x ∂μ) < 1/4 := by
    rw [bit_mean μ mb]
    linarith only [price, div_nonneg (integral_nonneg (μ := μ) nf) hc.le]
  refine ⟨fun n => limitAt T f c n ∩ limitAt T (bit B) (1/4) n,
    fun n => (limitAt_measurable hT.measurable mf c n).inter
      (limitAt_measurable hT.measurable (bit_measurable mb) (1/4) n),?_,?_⟩
  · filter_upwards [eventually_funded hT mf hi nf cost,
      eventually_funded hT (bit_measurable mb) (bit_integrable μ mb) (bit_nonneg B) rare]
      with x hx hy
    exact hx.and hy
  intro n E marked test many
  let P (v : Fin n → β) (i : ℕ) := if hi' : i < n then p (v ⟨i,hi'⟩) else q
  have mv (v : Fin n → β) : MeasurableSet[m 0] {x | window T V n x = v} := by
    simp only [funext_iff,Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => hv i.val (v i))
  have np (v : Fin n → β) (i : ℕ) (a : α) : 0 ≤ P v i a := by
    unfold P
    split
    · exact hn _ _
    · exact hq _
  refine h.visible mv np ?_ ?_ hq h1 hc.le hd ht hu test many ?_ (fun x gx => gx.1)
  · intro v i
    simp [P,i.isLt,hs]
  · intro i il a
    simpa only [P,dif_pos il,Function.comp_apply,window] using hp i a
  · intro x gx
    obtain ⟨s,k,good⟩ := many_sites gx.2
    refine ⟨s,k,?_⟩
    intro i ii a
    simp only [P,dif_pos i.isLt]
    exact floor _ (good i ii) a

end CutOverlaps.Slots.Typical
end

/-! The first rejected prefix is decided by that prefix. Summing only the disjoint first failures controls an entire tail, without assuming a rate in the ergodic theorem. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] [∀ n, MeasurableSingletonClass (β n)]
    [∀ n, Fintype (β n)] {b : ∀ n, Ω → β n} {G : ℕ → Set Ω}

def goodTail (G : ℕ → Set Ω) (m : ℕ) := {x | ∀ n ≥ m, x ∈ G n}

def acceptable (μ : Measure Ω) (b : ∀ n, Ω → β n) (G : ℕ → Set Ω) (n : ℕ) :=
  b n ⁻¹' eligible μ (b n) (G n)

theorem rejection (mb : ∀ n, Measurable (b n))
    (nested : ∀ n i, i < n → ∀ x y, b n y = b n x → b i y = b i x)
    (mg : ∀ n, MeasurableSet (G n)) (m : ℕ) :
    μ (goodTail (acceptable μ b G) m)ᶜ ≤ 2 * μ (goodTail G m)ᶜ := by
  let R (n : ℕ) := {x | m ≤ n ∧ x ∉ acceptable μ b G n}
  have mr (n : ℕ) : MeasurableSet (R n) := by
    have ma : MeasurableSet (acceptable μ b G n) :=
      mb n (Set.toFinite _).measurableSet
    exact (MeasurableSet.const _).inter ma.compl
  have union : (goodTail (acceptable μ b G) m)ᶜ = ⋃ n, R n := by
    ext x
    simp only [goodTail,mem_compl_iff,mem_setOf_eq,mem_iUnion,R]
    push Not
    rfl
  let H := disjointed R
  have mh : ∀ n, MeasurableSet (H n) := MeasurableSet.disjointed mr
  have cost (n : ℕ) : μ (H n) ≤ 2 * μ (H n ∩ (G n)ᶜ) := by
    have const : ∀ x ∈ H n, ∀ y, b n y = b n x → y ∈ H n := by
      intro x hx y eq
      unfold H at hx ⊢
      rw [disjointed_eq_inter_compl] at hx ⊢
      refine ⟨⟨hx.1.1,?_⟩,mem_iInter.mpr fun i => mem_iInter.mpr fun il => ?_⟩
      · intro hy
        exact hx.1.2 (show b n x ∈ eligible μ (b n) (G n) from eq ▸ hy)
      rintro ⟨le,hy⟩
      refine mem_iInter.mp (mem_iInter.mp hx.2 i) il ⟨le,?_⟩
      intro ok
      apply hy
      change b i y ∈ eligible μ (b i) (G i)
      rwa [nested n i il x y eq]
    have small := on_failure (μ := μ) (mb n) (mg n) const
      (fun x hx => (disjointed_subset R n hx).2)
    have eq := ENNReal.ofReal_le_ofReal small
    simpa only [measureReal_def,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal (measure_ne_top μ _)] using eq
  have disj : Pairwise (Function.onFun Disjoint H) := disjoint_disjointed R
  have rest : Pairwise (Function.onFun Disjoint (fun n => H n ∩ (G n)ᶜ)) :=
    fun _ _ ne => (disj ne).mono inter_subset_left inter_subset_left
  rw [union, ← iUnion_disjointed,measure_iUnion disj mh]
  refine le_trans (ENNReal.tsum_le_tsum cost) ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion rest (fun n => (mh n).inter (mg n).compl)]
  apply mul_le_mul_right
  apply measure_mono
  rintro x hx
  obtain ⟨n,hn,no⟩ := mem_iUnion.mp hx
  exact fun yes => no (yes n (disjointed_subset R n hn).1)

end CutOverlaps.Slots.Typical
end

/-! Expected charge below the available budget, using the smoothed finite-context predictor. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

open Finset

variable {Ω α β : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β} {T : Ω → Ω}

variable [Fintype α] [DecidableEq α] [Fintype β]

lemma local_tests (h : View m e m₀ T X V) (erg : Ergodic T μ)
    {L : β → α → ℝ} (ln : ∀ v a, 0 ≤ L v a) (ls : ∀ v, ∑ a, L v a = 1)
    {q : α → ℝ} (qn : ∀ a, 0 ≤ q a) (qs : ∑ a, q a = 1)
    {l K c r δ : ℝ} (hl : 0 < l) (sl : l ≤ 1) (hk : 0 ≤ K)
    (large : ∀ a, 1+l ≤ K*(l*q a)) (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (mb : MeasurableSet B) (floor : ∀ x ∉ B, ∀ a, 2*δ*q a ≤ L (V x) a)
    (cheap : (l+K*totalError μ e X (fun a x => L (V x) a))/c + 4*μ.real B < 1) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet (G n)) ∧
      (∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) ∧ Tests μ T X V G q r c := by
  have hT := erg.toMeasurePreserving
  let u := fun a x => L (V x) a
  let p := fun v a => blend l (q a) (L v a)
  let f := chargeRow μ m X u l K
  have mu (a : α) : Measurable[m] (u a) := h.local_row fun v => L v a
  have iu (a : α) : Integrable (u a) μ := by
    refine Integrable.of_bound ((mu a).mono (h.part.trans h.full) le_rfl).aestronglyMeasurable
      1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (ln _ _),← ls (V x)]
    exact single_le_sum (fun b _ => ln (V x) b) (mem_univ a)
  obtain ⟨mf,fi,fn,ea⟩ := charge_properties (X := X) h.part h.full mu iu hl hk
  have bound (a : α) : ∀ᵐ x ∂μ, μ[letter X a | m] x ≤
        Real.exp (f x) * p (V x) a := by
    filter_upwards with x
    exact blend_estimate hl (qn a) (ln _ _) hk (large a)
      (single_le_sum (f := fun b => |μ[letter X b | m] x - u b x|)
        (fun _ _ => abs_nonneg _) (mem_univ a))
  have vis : ∀ i v, MeasurableSet[observed m T 0] {x | V (T^[i] x) = v} := by
    rw [show observed m T 0 = m from MeasurableSpace.comap_id]
    exact h.visible
  refine single erg
    (shifted_record hT.measurable (h.part.trans h.full) h.inc h.reveal mf fn)
    vis fi (p := p) (fun v a => blend_nn hl (qn a) (ln v a)) (fun v => blend_sum qs (ls v) hl)
    (shifted_comparison (p := fun x => p (V x)) hT (h.part.trans h.full)
      (h.symbol hT.measurable) bound)
    qn qs hc hd ht hu mb (fun x hx a => blend_floor hl sl (qn a) hd (floor x hx a)) ?_
  exact lt_of_le_of_lt (add_le_add
    (div_le_div_of_nonneg_right ea hc.le) le_rfl) cheap

end CutOverlaps.Slots.Typical
end

/-! Convergence of the probability of simultaneous success at every horizon above a given threshold. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] [∀ n, MeasurableSingletonClass (β n)]
    [∀ n, Fintype (β n)] {b : ∀ n, Ω → β n} {G : ℕ → Set Ω}

theorem goodTail_meas (mg : ∀ n, MeasurableSet (G n)) (m : ℕ) :
    MeasurableSet (goodTail G m) := by
  simp only [goodTail,setOf_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => mg n

theorem failures_vanish (mg : ∀ n, MeasurableSet (G n))
    (hit : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) :
    Tendsto (fun m => μ.real (goodTail G m)ᶜ) atTop (𝓝 0) := by
  have anti : Antitone (fun m => (goodTail G m)ᶜ) :=
    fun _ _ le => compl_subset_compl.mpr fun _ h n hn => h n (le.trans hn)
  have null : μ (⋂ m, (goodTail G m)ᶜ) = 0 := by
    rw [ae_iff] at hit
    apply measure_mono_null _ hit
    intro x hx yes
    obtain ⟨m,hm⟩ := eventually_atTop.1 yes
    exact mem_iInter.mp hx m hm
  have t := tendsto_measure_iInter_atTop (μ := μ) (s := fun m => (goodTail G m)ᶜ)
    (fun m => (goodTail_meas mg m).compl.nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [null] at t
  exact (ENNReal.tendsto_toReal (a := 0) (by simp)).comp t

theorem tail_success (mb : ∀ n, Measurable (b n))
    (nested : ∀ n i, i < n → ∀ x y, b n y = b n x → b i y = b i x)
    (mg : ∀ n, MeasurableSet (G n)) (hit : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) :
    Tendsto (fun m => μ.real (goodTail (acceptable μ b G) m)) atTop (𝓝 1) := by
  have cost (m : ℕ) : μ.real (goodTail (acceptable μ b G) m)ᶜ ≤
      2 * μ.real (goodTail G m)ᶜ := by
    have z := ENNReal.toReal_mono (by finiteness) (rejection (μ := μ) mb nested mg m)
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using z
  have t : Tendsto (fun m => μ.real (goodTail (acceptable μ b G) m)ᶜ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) cost
      (by simpa only [mul_zero] using (failures_vanish mg hit).const_mul 2)
  have ma (n : ℕ) : MeasurableSet (acceptable μ b G n) := mb n (Set.toFinite _).measurableSet
  have t' := tendsto_const_nhds (x := (1:ℝ)) |>.sub t
  simpa only [measureReal_compl (goodTail_meas ma _),probReal_univ,
    sub_sub_cancel,sub_zero] using t'

end CutOverlaps.Slots.Typical
end

/-! An eventually affordable sequence of horizons at one fixed choice of context length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω α : Type*} {e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α}

theorem energetic [Fintype α] [DecidableEq α]
    {β : ℕ → Type*} [∀ n, Fintype (β n)] {V : ∀ n, Ω → β n}
    {T : ℕ → Ω → Ω} {m : ℕ → MeasurableSpace Ω}
    (erg : ∀ n, Ergodic (T n) μ)
    (view : ∀ n, View (m n) e m₀ (T n) X (V n))
    (mono : Monotone (fun n => cells (V n))) (ex : (⨆ n, cells (V n)) = e)
    (positive : ∀ᵐ x ∂μ, ∀ a, 0 < μ[letter X a | e] x)
    {q : α → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)

    {r : ℝ} (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : ℕ → Set Ω, (∀ a, MeasurableSet (G a)) ∧
        (∀ᵐ x ∂μ, ∀ᶠ a in atTop, x ∈ G a) ∧ Tests μ (T n) X (V n) G q r c := by
  have hx := (view 0).symbol (erg 0).measurable
  have hq : IsRow q := ⟨fun a => (pos a).le,qs⟩
  have sub (n : ℕ) : cells (V n) ≤ m₀ :=
    (cells_le ((view n).visible 0)).trans ((view n).part.trans (view n).full)
  obtain ⟨L,valid,tend,cost⟩ := local_rows (μ := μ) hx hq sub mono ex
  have local_m (n : ℕ) (a : α) : Measurable (fun x => L n (V n x) a) :=
    ((view n).local_row (fun v => L n v a)).mono
      ((view n).part.trans (view n).full) le_rfl
  obtain ⟨d,hd,sd,B,mb,bad,late⟩ :=
    uniform_floor local_m tend positive (show 0 < (1:ℝ)/8 by positivity)
  obtain ⟨c,l,K,hc,hl,sl,hk,big,ht,hu,small⟩ := price pos (show (0:ℝ) < 1 by norm_num) hd sd nr sr
  refine ⟨c,hc,?_⟩
  filter_upwards [late,late_cost (K := K) cost small bad] with n floor error
  have bound (x : Ω) (hx : x ∉ B) (a : α) : 2*(d/2)*q a ≤ L n (V n x) a := by
    rw [show 2*(d/2)=d by ring]
    exact (mul_le_of_le_one_right hd.le (hq.le a)).trans (floor x hx a)
  exact local_tests (view n) (erg n) (fun v => (valid n v).1)
    (fun v => (valid n v).2) hq.1 hq.2 hl sl hk big hc
    (by positivity : 0 ≤ d/2) ht hu mb bound error

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [DecidableEq A]

theorem letter_tests (p : Process A) (hp : p.Positive)
    {q : A → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {r : ℝ} (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : ℕ → Set (Path A), (∀ a, MeasurableSet (G a)) ∧
        (∀ᵐ x ∂p.law, ∀ᶠ a in atTop, x ∈ G a) ∧
        Tests p.law (shift (stride n)) (fun z => z 0) (neighbors n) G q r c := by
  refine energetic (T := fun n => shift (stride n))
    (V := fun n => neighbors n) (m := history A)
    (fun n => p.ergodic (by unfold stride; omega)) progression increasing exhausted ?_
      pos qs nr sr
  filter_upwards [p.finite_energy hp] with x h
  intro a
  have eq : occurrence 0 (fun _ : Fin 1 => a) = {z : Path A | z 0 = a} := by
    ext y
    simp [occurrence]
  have positive := h 0 1 (fun _ => a)
  rw [Process.posterior,eq] at positive
  exact positive

end CutOverlaps.Slots.Typical
end

/-! Passing from the path test in natural units to an exact bound in bits. Empty initial word events absorb the fixed factor two. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  {p : Process A} {G : ℕ → Set (Path A)} {h : ℕ} {c γ : ℝ}

def readAt (h n : ℕ) (x : Path A) := block 0 (n*h) x

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
lemma nested (h n i : ℕ) (il : i < n) (x y : Path A) (e : readAt h n y = readAt h n x) :
    readAt h i y = readAt h i x := by
  funext j
  exact congrFun e ⟨j.val, lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right h il.le)⟩

lemma discount (pc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ a : ℕ in atTop,
      2*Real.exp (-(a*c)) ≤ (2:ℝ)^(-γ*a) := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ := (c/2) / Real.log 2
  refine ⟨γ,by unfold γ; positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*Real.log 2/c))] with a ha
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have half : Real.log 2 * (-γ*a) = -(a*c)/2 := by
    unfold γ
    field_simp
  rw [half,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [(div_le_iff₀ pc).mp ha]

def chosenWords (p : Process A) (G : ℕ → Set (Path A)) (h k a : ℕ) :
    Set (Word A (a*h)) :=
  if k ≤ a then eligible p.law (readAt h a) (G a) else ∅

theorem words_success (mg : ∀ a, MeasurableSet (G a))
    (hit : ∀ᵐ x ∂p.law, ∀ᶠ a in atTop, x ∈ G a) (h k : ℕ) :
    Tendsto (fun m => p.law.real {x | ∀ a ≥ m, block 0 (a*h) x ∈ chosenWords p G h k a})
      atTop (𝓝 1) := by
  have ok (n : ℕ) : Measurable (readAt (A := A) h n) := measurable_block _ _
  apply (tail_success ok (nested h) mg hit).congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  apply congrArg p.law.real
  ext x
  constructor
  · intro hx a ha
    rw [chosenWords,if_pos (hm.trans ha)]
    exact hx a ha
  intro hx a ha
  have good := hx a ha
  rw [chosenWords,if_pos (hm.trans ha)] at good
  exact good

end CutOverlaps.Slots.Typical
end

/-! Raw paths and the count of uniform independent replacements in a prescribed set of centre slots. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {Ω Ω' α β : Type*} {f : Ω → Ω'} {T : Ω → Ω} {S : Ω' → Ω'}

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure ν] {X : Ω' → α} {V : Ω' → β}
    {G : ℕ → Set Ω'} {q : α → ℝ} {r c : ℝ}

theorem pullback (h : Tests ν S X V G q r c) (hf : MeasurePreserving f μ ν)
    (hs : Function.Semiconj f T S) :
    Tests μ T (X ∘ f) (V ∘ f) (fun n => f ⁻¹' G n) q r c := by
  intro n E marked test many
  apply le_trans _ (h n E marked test many)
  let D := {x | window S X n x ∈ E (window S V n x)} ∩ G n
  have eq : {x | window T (X ∘ f) n x ∈ E (window T (V ∘ f) n x)} ∩ f ⁻¹' G n =
      f ⁻¹' D := by
    ext x
    simp only [D,mem_inter_iff,mem_setOf_eq,mem_preimage,window_pull hs]
  rw [eq]
  have a := Measure.le_map_apply (μ := μ) hf.measurable.aemeasurable D
  rw [hf.map_eq] at a
  exact ENNReal.toReal_mono (measure_ne_top _ _) a

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {ℓ n a : ℕ} {c₀ : ℝ}

set_option maxHeartbeats 500000 in
theorem raw (p : Process A) (hp : p.Positive) (ℓ : ℕ) (pc : 0 < c₀) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧
      ∃ G : ℕ → Set (Path A), (∀ a, MeasurableSet (G a)) ∧
        (∀ᵐ x ∂p.law, ∀ᶠ a in atTop, x ∈ G a) ∧
        Tests p.law (shift (rawLength ℓ n)) (chosen ℓ n) (surroundings ℓ n)
          G (fair A ℓ) (attenuation c₀) c := by
  have below : attenuation c₀ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos pc (Real.log_pos (by norm_num))))
  obtain ⟨c,hc,late⟩ := letter_tests (p.blocked ℓ) (p.positive_blocks hp ℓ)
    fair_pos (fair_sum ℓ) (Real.exp_pos _).le below
  obtain ⟨n,hn,G,mg,hit,tests⟩ := ((eventually_gt_atTop (0:ℕ)).and late).exists
  have hf := center_preserving p ℓ n
  refine ⟨n,hn,c,hc,fun a => centerMap ℓ n ⁻¹' G a,fun a => hf.measurable (mg a),?_,?_⟩
  · have pulled := hf.quasiMeasurePreserving.ae hit
    exact pulled
  have result := pullback tests hf (semiconj ℓ n)
  simpa only [surroundings, show chosen (A := A) ℓ n =
    (fun z : Path (Word A ℓ) => z 0) ∘ centerMap ℓ n from rfl] using result

def Constrained (ℓ n : ℕ) (E : Set (Path A))
    (M : Finset (Fin a)) (c₀ : ℝ) : Prop :=
  ∀ J ⊆ M, ∀ anchor,
    ((fillings ℓ n J anchor E).card:ℝ) / ((Fintype.card A:ℝ)^ℓ)^J.card ≤
      (2:ℝ)^(-c₀ * J.card)

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem charge {p : Process A} {G : ℕ → Set (Path A)} {E : Set (Path A)}
    {M : Finset (Fin a)} (tests : Tests p.law (shift (rawLength ℓ n)) (chosen ℓ n)
      (surroundings ℓ n) G (fair A ℓ) (attenuation c₀) c)
    (large : 3*a ≤ 4*M.card) (bound : Constrained ℓ n E M c₀) :
    p.law.real (E ∩ G a) ≤ Real.exp (-(a*c)) := by
  refine le_trans (measureReal_mono ?_)
    (tests a (attainable ℓ n a E) (fun _ => M) (from_fillings bound) (fun _ => large))
  exact fun x hx => ⟨attained.mpr ⟨x,hx.1,rfl,rfl⟩,hx.2⟩

end CutOverlaps.Slots.Typical
end

/-! Uniform resampling directly on words of length a(2n+1)ℓ. A single assignment on J is counted once, irrespective of any path extending the resulting word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {A : Type*} {ℓ n a : ℕ} {c₀ : ℝ}

def tile (ℓ n : ℕ) (w : Word A (a * rawLength ℓ n)) (j : Fin a)
    (u : ℕ) (hu : u < 2*n+1) : Word A ℓ :=
  fun i => w ⟨j.val * rawLength ℓ n + u*ℓ + i.val, by
    have first := Nat.mul_le_mul_right ℓ (show u+1 ≤ 2*n+1 from hu)
    have next := Nat.mul_le_mul_right (rawLength ℓ n) (show j.val+1 ≤ a from j.isLt)
    rw [Nat.succ_mul] at first next
    unfold rawLength at *
    omega⟩

lemma tile_block (x : Path A) (j : Fin a) (u : ℕ) (hu : u < 2*n+1) :
    tile ℓ n (block 0 (a * rawLength ℓ n) x) j u hu = physical ℓ n x j u := by
  funext i
  simp only [tile,physical,block,Nat.cast_zero,zero_add,Nat.cast_add]

variable [Fintype A]

def possible (ℓ n : ℕ) (J : Finset (Fin a)) (w : Word A (a * rawLength ℓ n))
    (E : Set (Word A (a * rawLength ℓ n))) :=
  Finset.univ.filter fun y : ↥J → Word A ℓ =>
    ∃ z ∈ E, (∀ (i : Fin a) (u : ℕ) (hu : u < 2*n+1), (i ∉ J ∨ u ≠ n) →
      tile ℓ n z i u hu = tile ℓ n w i u hu) ∧
      ∀ i : ↥J, tile ℓ n z i.val n (by omega) = y i

def sections (ℓ n : ℕ) (E : Set (Word A (a * rawLength ℓ n)))
    (M : Finset (Fin a)) (c₀ : ℝ) : Prop :=
  ∀ J ⊆ M, ∀ w,
    ((possible ℓ n J w E).card:ℝ) / ((Fintype.card A:ℝ)^ℓ)^J.card ≤
      (2:ℝ)^(-c₀ * J.card)

lemma constrained {M : Finset (Fin a)} {E : Set (Word A (a * rawLength ℓ n))}
    (small : sections ℓ n E M c₀) :
    Constrained ℓ n (block 0 (a * rawLength ℓ n) ⁻¹' E) M c₀ := by
  intro J sub x
  refine le_trans ?_ (small J sub (block 0 (a * rawLength ℓ n) x))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  obtain ⟨z,hit,eq,f⟩ := (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hit,?_,?_⟩
  · intro i u hu alt
    rw [tile_block,tile_block]
    exact eq i u hu alt
  intro i
  rw [tile_block]
  exact f i

end CutOverlaps.Slots.Typical
end

/-! One fixed spacing, one strictly positive exponent, and a sequence of events on finite words. Its tail intersection has probability tending to one. Slot positions are independent of the tested event. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Slots.Typical

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] {ℓ : ℕ} {c₀ : ℝ}

/-- The centre of each block starts at offset nℓ, strictly inside the
block. The section probabilities use the actual finite alphabet. -/
theorem resample (p : Process A) (hp : p.Positive) (hl : 0 < ℓ) (pc : 0 < c₀) :
    ∃ n : ℕ, 0 < n ∧ ℓ ∣ rawLength ℓ n ∧ ℓ < rawLength ℓ n ∧
      0 < n*ℓ ∧ n*ℓ + ℓ < rawLength ℓ n ∧
      ∃ γ : ℝ, 0 < γ ∧ ∃ W : ∀ a, Set (Word A (a * rawLength ℓ n)),
        Tendsto (fun m => p.law.real
          {x | ∀ a ≥ m, block 0 (a * rawLength ℓ n) x ∈ W a}) atTop (𝓝 1) ∧
        ∀ a (M : Finset (Fin a)) (E : Set (Word A (a * rawLength ℓ n))),
          3*a ≤ 4*M.card → sections ℓ n E M c₀ →
          p.law.real {x | block 0 (a * rawLength ℓ n) x ∈ E ∩ W a} ≤ (2:ℝ)^(-γ*a) := by
  obtain ⟨n,hn,c,hc,G,mg,hit,tests⟩ := raw p hp ℓ pc
  obtain ⟨γ,hγ,late⟩ := discount hc
  obtain ⟨k,hk⟩ := eventually_atTop.1 late
  have start := Nat.mul_pos hn hl
  have room : n*ℓ + ℓ < rawLength ℓ n := by
    rw [rawLength,Nat.succ_mul, Nat.mul_assoc]
    omega
  refine ⟨n,hn,dvd_mul_left _ _,by omega,start,room,γ,hγ,
    chosenWords p G (rawLength ℓ n) k,words_success mg hit _ k,?_⟩
  intro a M E marked bound
  by_cases large : k ≤ a
  · rw [chosenWords,if_pos large]
    have rd : Measurable (readAt (A := A) (rawLength ℓ n) a) := measurable_block _ _
    have first := on_classes (μ := p.law) rd (mg a)
      (T := E ∩ eligible p.law (readAt (rawLength ℓ n) a) (G a)) inter_subset_right
    have last := charge (p := p) tests marked (constrained bound)
    refine le_trans first (le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) (hk a large))
    refine le_trans (measureReal_mono ?_) last
    exact fun _ h => ⟨h.1.1,h.2⟩
  rw [chosenWords,if_neg large,inter_empty]
  simp only [mem_empty_iff_false,setOf_false,measureReal_empty]
  positivity

end CutOverlaps.Slots.Typical
end
