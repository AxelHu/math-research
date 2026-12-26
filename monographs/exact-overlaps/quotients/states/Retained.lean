import CutOverlaps.JunctionRescaling
import CutOverlaps.JunctionDeletion
import CutOverlaps.JunctionCompatibility
import Quotients

/-!
# Sparse tests and finite observations for countably many common states

Theorem 1.3.2 of *Exact overlaps and dimension* supplies the original
dimension and the variational principle. Here `original` and `real_family`
apply sparse recovery to that principle. For finite observations, see
`scan`, `locked`, `avoid` and `certificate`. Entropies in the code are measured in bits.
The function `factor` converts a bit rate to a dimension contribution.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness

section DiscardSection

/-! A flag and a word on the discarded event. -/

section Mask

variable {Ω I : Type*} [MeasurableSpace Ω] {B : Set Ω}

def erase (X : Report Ω I) (m : MeasurableSet B) : Report Ω (Option I) where
  read x := if x ∈ B then some (X x) else none
  row i := by
    cases i with
    | none =>
      convert m.compl using 1
      ext x
      by_cases h : x ∈ B <;> simp [h]
    | some i =>
      convert m.inter (X.row i) using 1
      ext x
      by_cases h : x ∈ B <;> simp [h]

theorem erase_cost [Fintype I] [Nonempty I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Report Ω I) (m : MeasurableSet B) :
    Report.FiniteCost μ (erase X m) ∧
      Report.H μ (erase X m) ≤ 1 + μ.real B * (Real.log (Fintype.card I) / Real.log 2) := by
  let b := (Fintype.card I : ℝ)
  have bp : 0 < b := by unfold b; positivity
  let q : Option I → ℝ := fun i => i.elim (1/2) fun _ => 1/2*b⁻¹
  have h : ∀ i, 0 < q i := by
    intro i
    cases i <;> simp only [q, Option.elim] <;> positivity
  have total : HasSum q 1 := by
    convert hasSum_fintype q using 1
    rw [Fintype.sum_option]
    change (1:ℝ) = 1/2 + ∑ _i : I, (1/2*b⁻¹)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (1:ℝ) = 1/2 + b * (1/2*b⁻¹)
    field_simp
    ring
  let c := Real.log b / Real.log 2
  have it := (integrable_const (μ := μ) (1:ℝ)).add ((integrable_const c).indicator m)
  have cost : ∀ᵐ x ∂μ, 0 < q (erase X m x) ∧
      bits (q (erase X m x)) = 1 + B.indicator (fun _ => c) x := by
    apply Eventually.of_forall
    intro x
    refine ⟨h _,?_⟩
    have half : bits (1/2) = 1 := by simp [bits,log_two_pos.ne']
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      change bits (q (if x ∈ B then some (X x) else none)) = _
      rw [if_pos hx]
      change bits (1/2*b⁻¹) = 1 + c
      rw [Report.bits_mul (by norm_num) (inv_pos.mpr bp),half]
      simp [bits,c]
    rw [indicator_of_notMem hx,add_zero]
    change bits (q (if x ∈ B then some (X x) else none)) = _
    rw [if_neg hx]
    exact half
  have ans := Report.predict (X:=erase X m) (fun i => (h i).le) total it cost
  rw [integral_add' (integrable_const _) ((integrable_const c).indicator m),
    integral_indicator m,setIntegral_const,smul_eq_mul] at ans
  simpa [c,b] using ans

end Mask

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

open Scheme

/-- On the retained part the first report determines the second, given both endpoints.
Any dependence of the discarded event on the full path is allowed. -/
def Matches (d e : Scheme p E) (n : ℕ) (B : Set (Path A)) : Prop :=
  ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.μ, y ∉ B → x ∉ B → ends p n y = ends p n x →
    d.representative n y = d.representative n x → e.representative n y = e.representative n x

theorem transfer (d e : Scheme p E) (n : ℕ) {B : Set (Path A)}
    (m : MeasurableSet B) (same : Matches d e n B) :
    e.charge p.μ n ≤ d.free p.μ n + (1 + p.μ.real B * (n * symbol A)) := by
  obtain ⟨i,price⟩ := erase_cost p.μ (e.representative n) m
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc] at price
  obtain ⟨joint,sub⟩ := Report.combined (Report.uniform p.μ (d.representative n)).1 i
  refine (Report.conditional_finer joint (Report.uniform p.μ (e.representative n)).1 ?_).trans
    (sub.trans (add_le_add le_rfl price))
  filter_upwards [same] with x hx
  filter_upwards [hx] with y hy
  intro ends_eq data
  have mask := congrArg Prod.snd data
  change (if y ∈ B then some (e.representative n y) else none) =
    (if x ∈ B then some (e.representative n x) else none) at mask
  by_cases a : y ∈ B <;> by_cases b : x ∈ B
  · simpa [a,b] using mask
  · simp [a,b] at mask
  · simp [a,b] at mask
  exact hy a b ends_eq (congrArg Prod.fst data)

/-- The endpoint overhead can be chosen uniformly in the quotient.
The auxiliary cutoff k is independent of the discarded event. -/
theorem price (d e : Scheme p E) {n : ℕ} (hn : 0 < n) {B : Set (Path A)}
    (m : MeasurableSet B) (same : Matches d e n B) (k : ℕ) :
    e.rate ≤ d.free p.μ n / n + p.μ.real B * symbol A +
      2*p.μ.real (tail p k)*symbol A + (1 + ((box k).card + 1 : ℝ)/Real.log 2)/n := by
  have h := Report.endpoint_price p.μ (e.representative n) (ends p n) (box k)
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,mul_div_assoc] at h
  have b : e.free p.μ n ≤ e.charge p.μ n + ((box k).card + 1 : ℝ)/Real.log 2 +
      2*p.μ.real (tail p k)*(n*symbol A) :=
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (exposure p k n)
      (mul_nonneg (Nat.cast_nonneg _) (symbol_nn A))))
  refine (e.at_most hn).trans ?_
  have nn : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ nn, add_mul,add_mul,add_mul,div_mul_cancel₀ _ nn.ne',
    div_mul_cancel₀ _ nn.ne']
  linarith only [b,transfer d e n m same]

/-- One fixed source report, all target quotients, all deletions of mass at most δ. -/
theorem uniform (d : Scheme p E) (δ ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (e : Scheme p E) (B : Set (Path A)), MeasurableSet B →
      p.μ.real B ≤ δ → Matches d e n B → e.rate < d.rate + δ * symbol A + ε := by
  have l := ((vanishing p).const_mul 2).mul_const (symbol A)
  rw [mul_zero,zero_mul] at l
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds pos)).exists
  let b := 1 + ((box k).card + 1 : ℝ)/Real.log 2
  have limit : Tendsto (fun n : ℕ => d.free p.μ n / n) atTop (𝓝 d.rate) := by
    simpa only [ProbabilityTheory.cond_univ] using d.free_rate
      (B := univ) MeasurableSet.univ (by simp)
  have lim := limit.add ((tendsto_const_nhds (x:=b)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [add_zero] at lim
  have target : d.rate < d.rate + ε - 2*p.μ.real (tail p k)*symbol A := by
    change 2*p.μ.real (tail p k)*symbol A < ε at hk
    linarith only [hk]
  filter_upwards [lim.eventually (gt_mem_nhds target),eventually_gt_atTop (0:ℕ)] with n h hn
  intro e B m small same
  refine lt_of_le_of_lt (price d e hn m same k) ?_
  change d.free p.μ n / n + b / n < _ at h
  unfold b at h
  linarith only [h,mul_le_mul_of_nonneg_right small (symbol_nn A)]

end DiscardSection

section CompressionSection

/-! Extracting sparse tests does not require the full lattice of
compatible families to be enumerated. -/

section Greedy

variable {X I : Type*} [PartialOrder X] {r : X → ℕ} {satisfies : X → I → Prop}

def pool (T : X) (hit : X → I → Prop) (F : Finset I) :=
  {W | T ≤ W ∧ ∀ i ∈ F, hit W i}

def CommonLower (hit : X → I → Prop) :=
  ∀ U V, ∃ W, W ≤ U ∧ W ≤ V ∧ (∀ T, T ≤ U → T ≤ V → T ≤ W) ∧
    (∀ i, hit U i → hit V i → hit W i)

theorem minimum (strict : StrictMono r) (meet : CommonLower satisfies)
    {T V : X} {F : Finset I} (ok : V ∈ pool T satisfies F) :
    ∃ W, IsLeast (pool T satisfies F) W := by
  have exists_rank : ∃ k, ∃ W ∈ pool T satisfies F, r W = k := ⟨_,V,ok,rfl⟩
  obtain ⟨W,w,rw⟩ := Nat.find_spec exists_rank
  refine ⟨W,w,?_⟩
  intro U u
  obtain ⟨M,mw,mu,lb,keep⟩ := meet W U
  have m : M ∈ pool T satisfies F :=
    ⟨lb _ w.1 u.1,fun i hi => keep i (w.2 i hi) (u.2 i hi)⟩
  have le := Nat.find_min' exists_rank (show ∃ x ∈ pool T satisfies F, r x = r M from ⟨M,m,rfl⟩)
  have eq : M = W := mw.eq_or_lt.resolve_right fun h =>
    (strict h).not_ge (rw.trans_le le)
  exact eq ▸ mu

theorem extract (strict : StrictMono r) (meet : CommonLower satisfies)
    (P : Set I) {T V : X} (tv : T ≤ V) (passes : ∀ i ∈ P, satisfies V i) :
    ∃ W, W ≤ V ∧ (∀ i ∈ P, satisfies W i) ∧
    ∃ F : Finset I, ↑F ⊆ P ∧ F.card + r T ≤ r W ∧ IsLeast (pool T satisfies F) W := by
  suffices loop : ∀ (fuel : ℕ) (F : Finset I) (W : X),
      ↑F ⊆ P → F.card + r T ≤ r W → IsLeast (pool T satisfies F) W →
      r V ≤ r W + fuel →
      ∃ U, U ≤ V ∧ (∀ i ∈ P, satisfies U i) ∧
      ∃ G : Finset I, ↑G ⊆ P ∧ G.card + r T ≤ r U ∧ IsLeast (pool T satisfies G) U by
    exact loop (r V) ∅ T (by simp) (by simp)
      ⟨⟨le_rfl,by simp⟩,fun _ h => h.1⟩ (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro F W sub card low bound
    have wv := low.2 (show V ∈ pool T satisfies F from ⟨tv,fun i hi => passes i (sub hi)⟩)
    have e := wv.eq_or_lt.resolve_right fun h => (strict h).not_ge (by omega)
    exact ⟨W,wv,e.symm ▸ passes,F,sub,card,low⟩
  | succ fuel ih =>
    intro F W sub card low bound
    by_cases h : ∀ i ∈ P, satisfies W i
    · exact ⟨W,low.2 ⟨tv,fun i hi => passes i (sub hi)⟩,h,F,sub,card,low⟩
    push Not at h
    obtain ⟨i,member,fail⟩ := h
    have fresh : i ∉ F := fun hi => fail (low.1.2 i hi)
    have extend : ↑(insert i F : Finset I) ⊆ P := by
      rw [Finset.coe_insert]
      exact insert_subset member sub
    obtain ⟨U,best⟩ := minimum strict meet
      (show V ∈ pool T satisfies (insert i F) from
        ⟨tv,fun j hj => passes j (extend hj)⟩)
    have wu : W ≤ U := low.2
      ⟨best.1.1,fun j hj => best.1.2 j (Finset.mem_insert_of_mem hj)⟩
    have more : r W < r U := strict (wu.lt_of_ne fun eq =>
      fail (eq.symm ▸ best.1.2 i (Finset.mem_insert_self i F)))
    exact ih _ U extend (by rw [Finset.card_insert_of_notMem fresh];omega) best (by omega)

end Greedy

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}

abbrev Candidate (p : Law A) (S : Similarities A E) := Family p S.Y S.f

abbrev Test (A : Type*) (n : ℕ) := (ℕ × ℕ) × Word A n × Word A n

def hit {n : ℕ} (V : Candidate p S) (i : Test A n) :=
  (S.scheme V).Same i.1.1 i.1.2 (List.ofFn i.2.1) (List.ofFn i.2.2)

def height (s : ℕ) (V : Candidate p S) := finrank ℝ (V.val s)

omit [Nonempty A] [MeasurableSingletonClass A] [BorelSpace E] in
theorem height_strict {s : ℕ} (hs : s ∈ p.active) :
    StrictMono (height (S:=S) (p:=p) s) := by
  intro U V h
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge ((U.property.compare V.property hs).mpr h.le)
    fun le => h.not_ge ((V.property.compare U.property hs).mp le)

/-- Compatibility is preserved by taking the lattice operations at every state. -/
def meet (V W : Candidate p S) : Candidate p S :=
  ⟨fun i => V.val i ⊓ W.val i, by
    refine ⟨fun i hi => inf_le_left.trans (V.property.inside i hi),?_,?_⟩
    · intro i a j hij
      dsimp only
      rw [← V.property.along _ _ _ hij,← W.property.along _ _ _ hij]
      exact (Submodule.orderIsoMapComap (S.f a).linear).map_inf _ _
    intro t ht
    simp [V.property.outside t ht]⟩

omit [Nonempty A] in
theorem intersection (n : ℕ) :
    CommonLower (hit (S:=S) (p:=p) (n:=n)) := by
  intro U V
  refine ⟨meet U V,fun _ => inf_le_left,fun _ => inf_le_right,
    fun T tu tv i => le_inf (tu i) (tv i),?_⟩
  intro j u v
  exact (S.scheme (meet U V)).same_iff.mpr fun z hz =>
    ⟨(S.scheme U).same_iff.mp u z hz,(S.scheme V).same_iff.mp v z hz⟩

open Scheme

abbrev Datum (A : Type*) (n : ℕ) := (ℕ × ℕ) × Word A n

def observation (p : Law A) (n : ℕ) : Report (Path A) (Datum A n) :=
  (ends p n).pair (raw A n)

/-- Both the endpoints and the literal word have positive joint mass
on the retained event. This excludes witnesses on forbidden words. -/
def occurs {n : ℕ} (p : Law A) (B : Set (Path A)) (a : Datum A n) :=
  0 < p.μ.real {x | x ∉ B ∧ observation p n x = a}

def available {n : ℕ} (V : Candidate p S) (B : Set (Path A)) : Set (Test A n) :=
  {i | occurs p B (i.1,i.2.1) ∧ occurs p B (i.1,i.2.2) ∧ hit V i}

omit [Nonempty A] in
theorem occurs_ae (p : Law A) (n : ℕ) {B : Set (Path A)} (m : MeasurableSet B) :
    ∀ᵐ x ∂p.μ, x ∉ B → occurs p B (observation p n x) := by
  let X := observation p n
  filter_upwards [Report.live p.μ (erase X m.compl)] with x hx
  intro outside
  have val : erase X m.compl x = some (X x) := if_pos outside
  rw [val] at hx
  have eq : {y | erase X m.compl y = some (X x)} = {y | y ∉ B ∧ X y = X x} := by
    ext y
    by_cases h : y ∈ B <;> simp [erase,h]
  change 0 < p.μ.real {y | erase X m.compl y = some (X x)} at hx
  rwa [eq] at hx

omit [Nonempty A] in
theorem matching (V W : Candidate p S) (n : ℕ) {B : Set (Path A)} (m : MeasurableSet B)
    (all : ∀ i ∈ available (n:=n) V B, hit W i) :
    Matches (S.scheme V) (S.scheme W) n B := by
  filter_upwards [occurs_ae p n m] with x hx
  filter_upwards [occurs_ae p n m] with y hy
  intro ygood xgood e h
  have both : occurs p B (ends p n y,block 0 n x) := by
    rw [e]
    exact hx xgood
  let i : Test A n := (ends p n y,block 0 n y,block 0 n x)
  have test (U : Candidate p S) : hit U i ↔
      (S.scheme U).representative n y = (S.scheme U).representative n x := by
    rw [(S.scheme U).representative_eq n e]
    simp only [hit,i,ends_val,letters]
  exact (test W).mp (all i ⟨hy ygood,both,(test V).mpr h⟩)

end CompressionSection

section BandSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

def factor (p : Law A) (S : Similarities A E) := Real.log 2 / Trip.chi p S.ρ

def value (s : ℕ) (T V : Candidate p S) :=
  Similarities.dimension (V.val s) - Similarities.dimension (T.val s) +
    S.rate V / Trip.chi p S.ρ

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem factor_pos (p : Law A) (S : Similarities A E) : 0 < factor p S :=
  div_pos log_two_pos (Trip.chi_pos p S.pos S.small)

omit [Nonempty A] in
theorem value_eq (s : ℕ) (T V : Candidate p S) :
    value s T V = (height s V : ℝ) - height s T + (S.scheme V).rate * factor p S := by
  unfold value Similarities.dimension Similarities.rate factor height
  rw [mul_div_assoc]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] [MeasurableSingletonClass A] in
theorem symbol_factor (p : Law A) (S : Similarities A E) :
    symbol A * factor p S = Real.log (Fintype.card A) / Trip.chi p S.ρ := by
  unfold symbol factor
  rw [← mul_div_assoc,div_mul_cancel₀ _ log_two_pos.ne']

/-- After arbitrary erasures, a small list of surviving, positive-mass
coincidences forces a subfamily W of V. Each lost dimension costs one
full unit against the entropy of the erased words. -/
theorem sparse_lower (hs : s ∈ p.active) (tv : T ≤ V) (δ b : ℝ)
    (above : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < b) :
    ∀ᶠ n in atTop, ∀ B : Set (Path A), MeasurableSet B → p.μ.real B ≤ δ →
      ∃ (W : Candidate p S) (F : Finset (Test A n)),
        W ≤ V ∧ (↑F ⊆ available (n:=n) V B) ∧ F.card + height s T ≤ height s W ∧
        IsLeast (pool T hit F) W ∧
        value s T W + ((height s V : ℝ) - height s W) < b := by
  have limit : value s T V + δ * symbol A * factor p S < b := by
    rw [mul_assoc δ,symbol_factor,← mul_div_assoc]
    exact above
  have diff := sub_pos.mpr limit
  obtain ⟨ε,pos,small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * factor p S <
      b - (value s T V + δ * symbol A * factor p S) := by
    have h := factor_pos p S
    refine ⟨_ / factor p S,div_pos (half_pos diff) h,?_⟩
    rw [div_mul_cancel₀ _ h.ne']
    exact half_lt_self diff
  filter_upwards [uniform (S.scheme V) δ ε pos] with n control
  intro B m mass
  obtain ⟨W,wv,passes,F,sub,card,least⟩ :=
    extract (height_strict hs) (intersection n) (available (n:=n) V B) tv (fun _ h => h.2.2)
  refine ⟨W,F,wv,sub,card,least,?_⟩
  have bound := control (S.scheme W) B m mass (matching V W n m passes)
  have scaled := mul_lt_mul_of_pos_right bound (factor_pos p S)
  rw [value_eq] at small ⊢
  linarith only [scaled,small]

def forced (s : ℕ) (T V : Candidate p S) (n : ℕ) (B : Set (Path A)) :=
  ∃ F : Finset (Test A n), ↑F ⊆ available (n:=n) V B ∧
    F.card + height s T ≤ height s V ∧ IsLeast (pool T hit F) V

/-- All sufficiently long lengths work, not just one length or a subsequence.
The erasures may be adaptive and need not be endpoint events. -/
theorem robust (hs : s ∈ p.active) (tv : T ≤ V) {D δ : ℝ}
    (lower : ∀ W, T ≤ W → D ≤ value s T W)
    (thin : value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1) :
    ∀ᶠ n in atTop, ∀ B : Set (Path A), MeasurableSet B → p.μ.real B ≤ δ →
      forced s T V n B := by
  filter_upwards [sparse_lower hs tv δ (D+1) thin] with n bound
  intro B m mass
  obtain ⟨W,F,wv,sub,card,low,close⟩ := bound B m mass
  rcases wv.eq_or_lt with eq|lt
  · subst W
    exact ⟨F,sub,card,low⟩
  have gap : (height s W : ℝ) + 1 ≤ height s V := by
    exact_mod_cast Nat.succ_le_of_lt (height_strict hs lt)
  linarith only [lower W low.1.1,close,gap]

/-- The entire open unit band above the dimension consists of a countable
set of compatible families, even with countably many active states. -/
theorem countable (hs : s ∈ p.active) {D : ℝ}
    (lower : ∀ W, T ≤ W → D ≤ value s T W) :
    {V | T ≤ V ∧ value s T V < D+1}.Countable := by
  let low (n : ℕ) (F : Finset (Test A n)) := {W | IsLeast (pool T hit F) W}
  have small (n : ℕ) (F : Finset (Test A n)) : (low n F).Countable := by
    apply Set.Subsingleton.countable
    intro V v W w
    exact IsLeast.unique v w
  refine (Set.countable_iUnion fun n => Set.countable_iUnion (small n)).mono ?_
  rintro V ⟨tv,thin⟩
  obtain ⟨n,recov⟩ := (robust hs tv (δ:=0) lower (by simpa using thin)).exists
  obtain ⟨F,_,_,least⟩ := recov ∅ MeasurableSet.empty (by simp)
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨F,least⟩⟩

end BandSection

section FiniteReadSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

open Scheme
abbrev Label (k : ℕ) := Option (↥(box k))

def tag (p : Law A) (n k : ℕ) : Report (Path A) (Label k) :=
  (ends p n).post fun z => if h : z ∈ box k then some ⟨z,h⟩ else none

def bad (p : Law A) (n k : ℕ) := (ends p n).outside (box k)

def attach {I : Type*} {k : ℕ} (z : Label k × I) := z.1.map fun a => (a,z.2)

def table (d : Scheme p E) (n k : ℕ) :=
  ((tag p n k).pair (d.representative n)).post attach

def cost (d : Scheme p E) (n k : ℕ) :=
  Report.H p.μ (table d n k) - Report.H p.μ (tag p n k)

def tagPrice (k : ℕ) := Real.log (Fintype.card (Label k)) / Real.log 2

variable {n k : ℕ} {x y : Path A}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem tag_bad (h : x ∈ bad p n k) : tag p n k x = none :=
  dif_neg h

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem tag_good (h : x ∉ bad p n k) :
    tag p n k x = some ⟨ends p n x,not_not.mp h⟩ :=
  dif_pos (not_not.mp h)

omit [Nonempty A] in
theorem missing (d : Scheme p E) (h : x ∈ bad p n k) :
    table d n k x = none := by
  change (tag p n k x).map (fun a => (a,d.representative n x)) = _
  rw [tag_bad h]
  rfl

omit [Nonempty A] in
theorem read_good (d : Scheme p E) (h : x ∉ bad p n k) :
    table d n k x = some (⟨ends p n x,not_not.mp h⟩,d.representative n x) := by
  change (tag p n k x).map (fun a => (a,d.representative n x)) = _
  rw [tag_good h]
  rfl

omit [Nonempty A] in
theorem table_eq (d : Scheme p E) (hy : y ∉ bad p n k) (hx : x ∉ bad p n k) :
    table d n k y = table d n k x ↔
      ends p n y = ends p n x ∧ d.representative n y = d.representative n x := by
  rw [read_good d hy,read_good d hx]
  simp only [Option.some.injEq,Prod.mk.injEq,Subtype.mk.injEq]

theorem cost_upper (d : Scheme p E) (n k : ℕ) : cost d n k ≤ d.free p.μ n := by
  obtain ⟨i,h⟩ := Report.combined (Report.uniform p.μ (tag p n k)).1
    (Report.uniform p.μ (d.representative n)).1
  unfold cost
  rw [sub_le_iff_le_add']
  refine (Report.finer i ?_).2.trans h
  exact ae_of_all _ fun _ => ae_of_all _ fun _ eq => congrArg attach eq

end FiniteReadSection

section FutureSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

open Scheme

/-- A spelling need not be canonical on the whole block. The two endpoints
and any valid spelling determine its row of the truncated table. -/
theorem by_spelling (d : Scheme p E) {n : ℕ} {r : ℝ}
    (h : d.priced p.μ 0 n r) (j : ℕ) : cost d n j ≤ r := by
  obtain ⟨X,hX,b⟩ := h
  rw [Report.h_pull (p.moves 0)] at b
  obtain ⟨i,sub⟩ := Report.combined (Report.uniform p.μ (tag p n j)).1
    (Report.uniform p.μ X).1
  unfold cost
  rw [sub_le_iff_le_add']
  refine (Report.finer i ?_).2.trans (sub.trans (add_le_add le_rfl b))
  filter_upwards [hX] with x hx
  filter_upwards [hX] with y hy
  intro z
  have a : tag p n j y = tag p n j x := congrArg Prod.fst z
  have eq : X y = X x := congrArg Prod.snd z
  by_cases c : y ∈ bad p n j <;> by_cases e : x ∈ bad p n j
  · rw [missing _ c,missing _ e]
  · rw [tag_bad c,tag_good e] at a
    contradiction
  · rw [tag_good c,tag_bad e] at a
    contradiction
  rw [tag_good c,tag_good e,Option.some.injEq,Subtype.mk.injEq] at a
  refine (table_eq _ c e).mpr ⟨a,(d.representative_eq n a).mpr ?_⟩
  rw [ends_val,ends_val,Prod.mk.injEq] at a
  rw [←a.1,←a.2] at hx
  rw [eq] at hy
  exact d.same_trans hy (d.same_symm hx)

/-- Concatenate optimal length-n spellings with a literal tail. -/
theorem block_cost (d : Scheme p E) (m j n : ℕ) :
    cost d m j ≤ (m / n : ℕ) * d.free p.μ n + (m % n : ℕ) * symbol A := by
  have hit (l : ℕ) : d.priced p.μ l n (d.free p.μ n) :=
    ⟨d.representative n,d.canonical n,(Report.h_pull (p.moves l) _).le⟩
  have packets := d.many (g:=fun _ => d.free p.μ n) hit (m/n) 0
  have hist := d.concatenate packets (d.raw_price p.μ _ (m%n))
  rw [Nat.div_add_mod' m n,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hist
  exact by_spelling d hist j

theorem blocks (d : Scheme p E) (m j : ℕ) {n : ℕ} (hn : 0 < n) :
    cost d m j / m ≤ d.free p.μ n / n + (m % n : ℕ) * symbol A / m := by
  have free_nn : 0 ≤ d.free p.μ n := integral_nonneg (fun _ => Report.bits_nn _ _ _)
  have small : (m/n : ℕ) * d.free p.μ n ≤ (m:ℝ) * (d.free p.μ n / n) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self m n) free_nn
  apply (div_le_div_of_nonneg_right ((block_cost d m j n).trans
    (add_le_add small le_rfl)) (Nat.cast_nonneg _)).trans
  rw [add_div]
  apply add_le_add_left
  by_cases hm : m = 0
  · simp [hm,div_nonneg free_nn (Nat.cast_nonneg n)]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0)]

theorem free_bound (d : Scheme p E) (n k : ℕ) :
    d.free p.μ n ≤ cost d n k + tagPrice k + (1 + 2*p.μ.real (tail p k)*(n*symbol A)) := by
  have m : MeasurableSet (bad p n k) := (ends p n).outside_m (box k)
  obtain ⟨i,price⟩ := erase_cost p.μ (d.representative n) m
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc] at price
  have label : Report.H p.μ (table d n k) ≤ cost d n k + tagPrice k := by
    unfold cost
    have q : Report.H p.μ (tag p n k) ≤ tagPrice k := (Report.uniform p.μ (tag p n k)).2
    linarith only [q]
  have charge : Report.H p.μ (erase (d.representative n) m) ≤
      1 + 2*p.μ.real (tail p k)*(n*symbol A) :=
    price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (exposure p k n)
      (mul_nonneg (Nat.cast_nonneg _) (symbol_nn A))))
  obtain ⟨ic,b⟩ := Report.combined (Report.uniform p.μ (table d n k)).1 i
  refine (Report.finer ic ?_).2.trans
    (b.trans (add_le_add label charge))
  refine ae_of_all _ fun x => ae_of_all _ fun y data => ?_
  have mask := congrArg Prod.snd data
  change (if y ∈ bad p n k then some (d.representative n y) else none) =
    (if x ∈ bad p n k then some (d.representative n x) else none) at mask
  by_cases a : y ∈ bad p n k <;> by_cases b : x ∈ bad p n k
  · simpa [a,b] using mask
  · simp [a,b] at mask
  · simp [a,b] at mask
  exact ((table_eq d a b).mp (congrArg Prod.fst data)).2

/-- Cost of the two endpoint labels, one flag, and the words outside the box. -/
def overhead (p : Law A) (n k : ℕ) :=
  (tagPrice k + 1)/n + 2*p.μ.real (tail p k)*symbol A

theorem upper_free (d : Scheme p E) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    d.free p.μ n / n ≤ cost d n k / n + overhead p n k := by
  have np : 0 < (n:ℝ) := by positivity
  unfold overhead
  rw [div_le_iff₀ np,add_mul,add_mul,div_mul_cancel₀ _ np.ne',div_mul_cancel₀ _ np.ne']
  linarith only [free_bound d n k]

end FutureSection

section LimitsSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

open Scheme

/-- A bound on the tag cost for k ≤ n. -/
def labelBound (n : ℕ) := (Real.log 2 + 2*Real.log n)/Real.log 2

theorem bound_tag (n k : ℕ) (hn : 0 < n) (le : k ≤ n) : tagPrice k ≤ labelBound n := by
  have eq : Fintype.card (Label k) = k*k+1 := by
    have e := Fintype.card_option (α:=↥(box k))
    have f : Fintype.card (↥(box k)) = k*k := by
      rw [Fintype.card_coe]
      exact (Finset.card_product (Finset.range k) (Finset.range k)).trans (by simp)
    rw [f] at e
    exact e
  unfold tagPrice labelBound
  rw [eq,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have pos : 0 < (n:ℝ) := by positivity
  have size : (k:ℝ)*k+1 ≤ 2*(n*n:ℝ) := by
    have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have b : (k:ℝ) ≤ n := by exact_mod_cast le
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have h := Real.log_le_log (by positivity) size
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul pos.ne' pos.ne'] at h
  exact div_le_div_of_nonneg_right (by linarith only [h]) log_two_pos.le

theorem small_labels :
    Tendsto (fun n : ℕ => labelBound n / n) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have one := (tendsto_const_nhds (x:=Real.log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := (one.add (small.const_mul 2)).div_const (Real.log 2)
  rw [mul_zero,add_zero,zero_div] at t
  apply t.congr
  intro n
  dsimp only [labelBound]
  rw [div_right_comm _ (Real.log 2) (n:ℝ),add_div _ _ (n:ℝ),mul_div_assoc 2 _ (n:ℝ)]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem tail_loss (p : Law A) :
    Tendsto (fun k => 2*p.μ.real (tail p k)*symbol A) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using ((vanishing p).const_mul 2).mul_const (symbol A)

theorem uniform_lower (p : Law A) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ), k ≤ n → ∀ d : Scheme p E,
      d.rate < cost d n k / n + 2*p.μ.real (tail p k)*symbol A + ε := by
  have t := small_labels.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [add_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds pos),eventually_gt_atTop (0:ℕ)] with n sum hn
  intro k le d
  have lower := (d.at_most hn).trans (upper_free d hn k)
  unfold overhead at lower
  rw [add_div (tagPrice k)] at lower
  have labels := div_le_div_of_nonneg_right (bound_tag n k hn le) (Nat.cast_nonneg n)
  linarith only [lower,labels,sum]

theorem diagonal (d : Scheme p E) :
    Tendsto (fun n : ℕ => cost d n n / n) atTop (𝓝 d.rate) := by
  have lim : Tendsto (fun n : ℕ => d.free p.μ n / n) atTop (𝓝 d.rate) := by
    simpa only [ProbabilityTheory.cond_univ] using d.free_rate
      (B := univ) MeasurableSet.univ (by simp)
  apply tendsto_order.2
  constructor
  · intro a ha
    have pos := half_pos (sub_pos.mpr ha)
    filter_upwards [uniform_lower p E pos,(tail_loss p).eventually (gt_mem_nhds pos)]
      with n low loss
    change 2*p.μ.real (tail p n)*symbol A < _ at loss
    linarith only [low n le_rfl d,loss]
  intro b hb
  filter_upwards [lim.eventually (gt_mem_nhds hb)] with n h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (cost_upper d n n) (Nat.cast_nonneg _)) h

end LimitsSection

section OrderCostSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

def join (V W : Candidate p S) : Candidate p S :=
  ⟨fun i => V.val i ⊔ W.val i, by
    refine ⟨fun i hi => sup_le (V.property.inside i hi) (W.property.inside i hi),?_,?_⟩
    · intro i a j hij
      dsimp only
      rw [← V.property.along _ _ _ hij,← W.property.along _ _ _ hij]
      exact (Submodule.orderIsoMapComap (S.f a).linear).map_sup _ _
    intro t ht
    simp [V.property.outside t ht,W.property.outside t ht]⟩

abbrev compatibleLattice (p : Law A) (S : Similarities A E) : Lattice (Candidate p S) where
  inf := meet
  sup := join
  le_sup_left := fun _ _ _ => le_sup_left
  le_sup_right := fun _ _ _ => le_sup_right
  sup_le := fun _ _ _ x y i => sup_le (x i) (y i)
  inf_le_left := fun _ _ _ => inf_le_left
  inf_le_right := fun _ _ _ => inf_le_right
  le_inf := fun _ _ _ x y i => le_inf (x i) (y i)

omit [Nonempty A] in
theorem compare_table {n k : ℕ} {W : Candidate p S}
    (h : Matches (S.scheme V) (S.scheme W) n (bad p n k)) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.μ, table (S.scheme V) n k y = table (S.scheme V) n k x →
      table (S.scheme W) n k y = table (S.scheme W) n k x := by
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  intro same
  by_cases a : y ∈ bad p n k <;> by_cases b : x ∈ bad p n k
  · rw [missing _ a,missing _ b]
  · rw [missing _ a,read_good _ b] at same
    contradiction
  · rw [missing _ b,read_good _ a] at same
    contradiction
  obtain ⟨ends,eq⟩ := (table_eq _ a b).mp same
  exact (table_eq _ a b).mpr ⟨ends,hy a b ends eq⟩

omit [Nonempty A] in
theorem coarser {V W : Candidate p S} (le : V ≤ W) (n k : ℕ) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.μ, table (S.scheme V) n k y = table (S.scheme V) n k x →
      table (S.scheme W) n k y = table (S.scheme W) n k x := by
  apply compare_table
  refine ae_of_all _ fun x => ae_of_all _ fun y _ _ e h => ?_
  rw [(S.scheme W).representative_eq n e,(S.scheme W).same_iff]
  rw [(S.scheme V).representative_eq n e,(S.scheme V).same_iff] at h
  exact fun z hz => le _ (h z hz)

omit [Nonempty A] in
theorem knows {V W : Candidate p S} (le : V ≤ W) (n k : ℕ) :
    Report.H p.μ ((table (S.scheme V) n k).pair (table (S.scheme W) n k)) ≤
      Report.H p.μ (table (S.scheme V) n k) := by
  refine (Report.finer (Report.uniform _ _).1 ?_).2
  filter_upwards [coarser le n k] with x hx
  filter_upwards [hx] with y hy
  exact fun eq => Prod.ext eq (hy eq)

theorem submod_cost (V W : Candidate p S) (n k : ℕ) :
    cost (S.scheme (meet V W)) n k + cost (S.scheme (join V W)) n k ≤
      cost (S.scheme V) n k + cost (S.scheme W) n k := by
  letI := upgradeStandardBorel A
  let M := table (S.scheme (meet V W)) n k
  let X := table (S.scheme V) n k
  let Y := table (S.scheme W) n k
  let Z := table (S.scheme (join V W)) n k
  have h := Report.submodular (Report.uniform p.μ X).1 (Report.uniform p.μ Y).1
    (Report.uniform p.μ Z).1
  have a : Report.H p.μ M ≤ Report.H p.μ (X.pair Y) := by
    refine (Report.finer (Report.uniform _ _).1 ?_).2
    refine ae_of_all _ fun x => ae_of_all _ fun y eq => ?_
    have u : X y = X x := congrArg Prod.fst eq
    have v : Y y = Y x := congrArg Prod.snd eq
    dsimp only [X] at u
    dsimp only [Y] at v
    dsimp only [M]
    by_cases c : y ∈ bad p n k <;> by_cases d : x ∈ bad p n k
    · rw [missing _ c,missing _ d]
    · rw [missing _ c,read_good _ d] at u
      contradiction
    · rw [missing _ d,read_good _ c] at u
      contradiction
    obtain ⟨e,uv⟩ := (table_eq _ c d).mp u
    have vw := ((table_eq _ c d).mp v).2
    apply (table_eq _ c d).mpr
    refine ⟨e,?_⟩
    rw [(S.scheme (meet V W)).representative_eq n e,(S.scheme (meet V W)).same_iff]
    rw [(S.scheme V).representative_eq n e,(S.scheme V).same_iff] at uv
    rw [(S.scheme W).representative_eq n e,(S.scheme W).same_iff] at vw
    exact fun z hz => ⟨uv z hz,vw z hz⟩
  have b := (add_le_add a le_rfl).trans (h.trans
    (add_le_add (knows (V:=V) (W:=join V W) (fun _ => le_sup_left) n k)
      (knows (V:=W) (W:=join V W) (fun _ => le_sup_right) n k)))
  unfold cost
  dsimp only [M,X,Y,Z] at b
  linarith only [b]

end OrderCostSection

section LockingSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

def finiteValue (s : ℕ) (T V : Candidate p S) (n k : ℕ) :=
  (height s V : ℝ) - height s T + cost (S.scheme V) n k / n * factor p S

theorem tends (s : ℕ) (T V : Candidate p S) :
    Tendsto (fun n => finiteValue s T V n n) atTop (𝓝 (value s T V)) := by
  rw [value_eq]
  exact tendsto_const_nhds.add ((diagonal _).mul_const _)

theorem submod_value (s : ℕ) (T U V : Candidate p S) :
    value s T (meet U V) + value s T (join U V) ≤ value s T U + value s T V := by
  have rank : (height s (join U V) : ℝ) + height s (meet U V) =
      (height s U : ℝ) + height s V := by
    unfold height join meet
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (U.val s) (V.val s)
  refine le_of_tendsto_of_tendsto ((tends s T (meet U V)).add (tends s T (join U V)))
    ((tends s T U).add (tends s T V)) (Eventually.of_forall fun n => ?_)
  have b := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (submod_cost U V n n) (Nat.cast_nonneg n)) (factor_pos p S).le
  rw [add_div,add_div,add_mul,add_mul] at b
  dsimp only [finiteValue]
  linarith only [b,rank]

theorem ends_gap {D : ℝ} (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D) :
    ∃ L U : Candidate p S, T ≤ L ∧ T ≤ U ∧ value s T L = D ∧ value s T U = D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ W, T ≤ W → value s T W < D + δ → L ≤ W ∧ W ≤ U := by
  letI := compatibleLattice p S
  have range : value s T '' Ici T = S.scores T s := by
    ext y
    constructor
    · rintro ⟨V,v,rfl⟩
      exact ⟨V,v,rfl⟩
    rintro ⟨V,v,rfl⟩
    exact ⟨V,v,rfl⟩
  rw [←range] at least
  obtain ⟨L,l,U,u,a,b,rest⟩ := Dictionary.MetricCode.Orient.gap
    (D:=Ici T) (f:=value s T) (height s) (height_strict hs)
    (finrank ℝ E) (fun W => (W.val s).finrank_le)
    (fun U i V j => (show T ≤ U ⊓ V from le_inf (show T ≤ U from i) (show T ≤ V from j))) (fun U i V _ => (show T ≤ U from i).trans (show U ≤ U ⊔ V from le_sup_left))
    (fun U _ V _ => submod_value s T U V) least
  exact ⟨L,U,l,u,a,b,rest⟩

theorem uniform_value (s : ℕ) (T : Candidate p S) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, k ≤ n → ∀ V, value s T V <
      finiteValue s T V n k + 2*p.μ.real (tail p k) * symbol A * factor p S + ε := by
  have fp := factor_pos p S
  filter_upwards [uniform_lower p E (div_pos pos fp)] with n h
  intro k le V
  have b := mul_lt_mul_of_pos_right (h k le (S.scheme V)) fp
  rw [add_mul,add_mul,div_mul_cancel₀ _ fp.ne'] at b
  rw [value_eq]
  unfold finiteValue
  linarith only [b]

/-- All large n and every sufficiently large fixed endpoint box work at once. -/
theorem trapping (hs : s ∈ p.active) {D : ℝ} (least : IsLeast (S.scores T s) D) :
    ∃ L U : Candidate p S, T ≤ L ∧ T ≤ U ∧ value s T L = D ∧ value s T U = D ∧
      ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ᶠ n in atTop,
        ∀ k, K ≤ k → k ≤ n → ∀ W, T ≤ W →
          finiteValue s T W n k ≤ finiteValue s T L n k + δ → L ≤ W ∧ W ≤ U := by
  obtain ⟨L,U,l,u,vl,vu,r,pr,force⟩ := ends_gap hs least
  have small := (tail_loss p).mul_const (factor p S)
  rw [zero_mul] at small
  have pos : 0 < r/4 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds pos))
  refine ⟨L,U,l,u,vl,vu,r/4,K,pos,?_⟩
  have lim : Tendsto (fun n : ℕ => (S.scheme L).free p.μ n / n) atTop (𝓝 (S.scheme L).rate) := by
    simpa only [ProbabilityTheory.cond_univ] using (S.scheme L).free_rate
      (B := univ) MeasurableSet.univ (by simp)
  have e := (lim.mul_const (factor p S)).const_add
    ((height s L : ℝ) - height s T)
  rw [←value_eq,vl] at e
  filter_upwards [uniform_value s T pos,e.eventually (gt_mem_nhds (lt_add_of_pos_right D pos))]
    with n close upper
  intro k hk le W w good
  have lb := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (cost_upper (S.scheme L) n k) (Nat.cast_nonneg n)) (factor_pos p S).le
  have hi : finiteValue s T L n k < D + r/4 :=
    lt_of_le_of_lt (add_le_add le_rfl lb) upper
  apply force W w
  have t : 2*p.μ.real (tail p k)*symbol A*factor p S < r/4 := hK k hk
  linarith only [hi,good,close k le W,t]

end LockingSection

section MenuSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

def tests (A : Type*) [Fintype A] (n k : ℕ) : Finset (Test A n) :=
  (box k).product Finset.univ

/-- List only least families generated by same-length coincidences.
Families with a smaller rank difference get the smaller witness budget. -/
def choices (s : ℕ) (T : Candidate p S) (n k : ℕ) :=
  {V | forced s T V n (bad p n k)}

omit [Nonempty A] in
theorem inside {V : Candidate p S} {n k : ℕ} :
    available (n:=n) V (bad p n k) ⊆ ↑(tests A n k) := by
  intro i h
  by_contra miss
  have wrong : i.1 ∉ box k := by
    intro ok
    exact miss (Finset.mem_product.mpr ⟨ok,Finset.mem_univ _⟩)
  have same : {x | x ∉ bad p n k ∧ observation p n x = (i.1,i.2.1)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have eq : ends p n x = i.1 := congrArg Prod.fst hx.2
    exact hx.1 (show ends p n x ∉ box k from eq ▸ wrong)
  have obs := h.1
  unfold occurs at obs
  rw [same,measureReal_empty] at obs
  exact lt_irrefl _ obs

omit [Nonempty A] in
theorem finite (s : ℕ) (T : Candidate p S) (n k : ℕ) : (choices s T n k).Finite := by
  let all := (tests A n k).powerset
  have h : (⋃ F ∈ (all : Set (Finset (Test A n))), {V | IsLeast (pool T hit F) V}).Finite := by
    apply all.finite_toSet.biUnion
    intro F _
    apply Set.Subsingleton.finite
    intro U u V v
    exact IsLeast.unique u v
  apply h.subset
  rintro W ⟨F,sub,_,best⟩
  exact mem_iUnion₂.mpr ⟨F,Finset.mem_powerset.mpr (fun i hi => inside (sub hi)),best⟩

omit [Nonempty A] in
theorem selected {V : Candidate p S} {n k : ℕ} (v : V ∈ choices s T n k) : T ≤ V := by
  obtain ⟨_,_,_,least⟩ := v
  exact least.1.1

omit [Nonempty A] in
theorem compress (hs : s ∈ p.active) (tv : T ≤ V) (n k : ℕ) :
    ∃ W ∈ choices s T n k, W ≤ V ∧ cost (S.scheme W) n k = cost (S.scheme V) n k := by
  obtain ⟨W,wv,passes,F,sub,card,best⟩ :=
    extract (height_strict hs) (intersection n) (available (n:=n) V (bad p n k))
      tv (fun _ h => h.2.2)
  have sub' : ↑F ⊆ available (n:=n) W (bad p n k) := by
    intro i hi
    exact ⟨(sub hi).1,(sub hi).2.1,passes i (sub hi)⟩
  refine ⟨W,⟨F,sub',card,best⟩,wv,?_⟩
  have h : MeasurableSet (bad p n k) := (ends p n).outside_m (box k)
  have a := compare_table (matching V W n h passes)
  have b := coarser wv n k
  exact congrArg (fun x : ℝ => x - Report.H p.μ (tag p n k))
    (le_antisymm (Report.finer (Report.uniform _ _).1 a).2
      (Report.finer (Report.uniform _ _).1 b).2)

omit [Nonempty A] in
theorem scan (hs : s ∈ p.active) (T : Candidate p S) (n k : ℕ) :
    ∃ W ∈ choices s T n k, ∀ V, T ≤ V → finiteValue s T W n k ≤ finiteValue s T V n k := by
  obtain ⟨X,x,_⟩ := compress hs (le_refl T) n k
  obtain ⟨W,w,best⟩ := Set.exists_min_image _
    (fun U => finiteValue s T U n k) (finite s T n k) ⟨X,x⟩
  refine ⟨W,w,?_⟩
  intro V tv
  obtain ⟨U,u,uv,same⟩ := compress hs tv n k
  refine (best U u).trans ?_
  unfold finiteValue
  rw [same]
  have le := (height_strict hs).monotone uv
  have h : (height s U : ℝ) ≤ height s V := by exact_mod_cast le
  exact add_le_add (sub_le_sub h le_rfl) le_rfl

theorem locked (hs : s ∈ p.active) (tv : T ≤ V)
    (strict : ∀ W, T ≤ W → W ≠ V → value s T V < value s T W) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ᶠ n in atTop, ∀ k, K ≤ k → k ≤ n →
      V ∈ choices s T n k ∧ ∀ W, T ≤ W → W ≠ V →
        finiteValue s T V n k + δ < finiteValue s T W n k := by
  have least : IsLeast (S.scores T s) (value s T V) := by
    refine ⟨⟨V,tv,rfl⟩,?_⟩
    rintro r ⟨W,w,rfl⟩
    rcases eq_or_ne W V with rfl|ne
    · exact le_rfl
    exact (strict W w ne).le
  obtain ⟨L,U,l,u,a,b,δ,K,pos,h⟩ := trapping hs least
  have lV : L = V := Classical.byContradiction fun ne => (strict L l ne).ne a.symm
  have uV : U = V := Classical.byContradiction fun ne => (strict U u ne).ne b.symm
  subst L U
  refine ⟨δ,K,pos,?_⟩
  filter_upwards [h] with n force
  intro k hk le
  constructor
  · obtain ⟨W,w,best⟩ := scan hs T n k
    obtain ⟨lo,hi⟩ := force k hk le W (selected w)
      ((best V tv).trans (le_add_of_nonneg_right pos.le))
    rwa [le_antisymm lo hi]
  intro W w ne
  apply lt_of_not_ge
  intro good
  have pair := force k hk le W w good
  exact ne (le_antisymm pair.2 pair.1)

section Second

omit [Nonempty A]

omit [Fintype A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem next_exists (s : ℕ) (W : Candidate p S) :
    ∃ U, W ≤ U ∧ ∀ V, W < V → W < U ∧ height s U ≤ height s V := by
  by_cases done : ∃ V, W < V
  · obtain ⟨V,wv⟩ := done
    have possible : ∃ k, ∃ V, W < V ∧ height s V = k := ⟨_,V,wv,rfl⟩
    obtain ⟨U,wu,eq⟩ := Nat.find_spec possible
    exact ⟨U,wu.le,fun V wv => ⟨wu,eq.trans_le (Nat.find_min' possible
      (show ∃ U, W < U ∧ height s U = height s V from ⟨V,wv,rfl⟩))⟩⟩
  exact ⟨W,le_rfl,fun V wv => (done ⟨V,wv⟩).elim⟩

def extra (s : ℕ) (W : Candidate p S) := (next_exists s W).choose

def doubleList (s : ℕ) (T : Candidate p S) (n k : ℕ) :=
  choices s T n k ∪ extra s '' choices s T n k

theorem double_finite (s : ℕ) (T : Candidate p S) (n k : ℕ) :
    (doubleList s T n k).Finite :=
  (finite s T n k).union ((finite s T n k).image _)

theorem double_bound (s : ℕ) (T : Candidate p S) (n k : ℕ) :
    (doubleList s T n k).ncard ≤ 2*(choices s T n k).ncard := by
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_image_le (s:=choices s T n k) (f:=extra s)
      (finite s T n k)) _)

/-- Excluding one specified family is enough to compute the second value,
including a possible tie. -/
theorem avoid (hs : s ∈ p.active) (T X : Candidate p S) (n k : ℕ)
    (tv : T ≤ V) (ne : V ≠ X) :
    ∃ W ∈ doubleList s T n k, T ≤ W ∧ W ≠ X ∧ finiteValue s T W n k ≤ finiteValue s T V n k := by
  obtain ⟨Y,y,yv,same⟩ := compress hs tv n k
  have ty := selected y
  by_cases eq : Y = X
  · subst Y
    have less := yv.lt_of_ne ne.symm
    obtain ⟨z,r⟩ := (next_exists s X).choose_spec.2 V less
    change X < extra s X at z
    change height s (extra s X) ≤ height s V at r
    have smaller : cost (S.scheme (extra s X)) n k ≤ cost (S.scheme X) n k :=
      sub_le_sub ((Report.finer (Report.uniform _ _).1 (coarser z.le n k)).2) le_rfl
    refine ⟨extra s X, Or.inr ⟨X,y,rfl⟩,ty.trans z.le,z.ne',?_⟩
    unfold finiteValue
    refine add_le_add (sub_le_sub (by exact_mod_cast r) le_rfl) ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (smaller.trans_eq same) (Nat.cast_nonneg _)) (factor_pos p S).le
  refine ⟨Y,Or.inl y,ty,eq,?_⟩
  unfold finiteValue
  rw [same]
  have b := (height_strict hs).monotone yv
  exact add_le_add (sub_le_sub (by exact_mod_cast b) le_rfl) le_rfl

end Second

end MenuSection

section CertificateSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

def error (p : Law A) (S : Similarities A E) (n k : ℕ) :=
  overhead p n k * factor p S

def remainder (p : Law A) (S : Similarities A E) (n m : ℕ) :=
  ((m % n : ℕ) * symbol A / m) * factor p S

theorem upper (s : ℕ) (T V : Candidate p S) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    value s T V ≤ finiteValue s T V n k + error p S n k := by
  have le := mul_le_mul_of_nonneg_right
    (((S.scheme V).at_most hn).trans (upper_free (S.scheme V) hn k)) (factor_pos p S).le
  rw [value_eq]
  unfold finiteValue error
  linarith only [le]

/-- A single layer controls every later score, including the stages
which have not yet converged. The tail is zero at multiples of n. -/
theorem later (s : ℕ) (T V : Candidate p S) {n : ℕ} (hn : 0 < n) (k m j : ℕ) :
    finiteValue s T V m j ≤ finiteValue s T V n k + error p S n k + remainder p S n m := by
  have le := mul_le_mul_of_nonneg_right
    ((blocks (S.scheme V) m j hn).trans (add_le_add (upper_free (S.scheme V) hn k) le_rfl))
    (factor_pos p S).le
  unfold finiteValue error remainder
  linarith only [le]

def SecondLower (s : ℕ) (T : Candidate p S) (b : ℝ) :=
  ∀ X Y : Candidate p S, T ≤ X → T ≤ Y → X ≠ Y → b ≤ max (value s T X) (value s T Y)

omit [Nonempty A] in
theorem second_one (hs : s ∈ p.active) (T : Candidate p S) : SecondLower s T 1 := by
  have rank (W : Candidate p S) (h : T < W) : 1 ≤ value s T W := by
    have r : (height s T : ℝ) + 1 ≤ height s W := by
      exact_mod_cast Nat.succ_le_of_lt (height_strict hs h)
    have hit : (S.scheme W).prices.Nonempty := ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩
    have nn : 0 ≤ (S.scheme W).rate := by
      apply le_csInf hit
      rintro _ ⟨n,rfl⟩
      exact div_nonneg (integral_nonneg fun _ => Report.bits_nn _ _ _) (Nat.cast_nonneg _)
    rw [value_eq]
    exact le_add_of_le_of_nonneg (by linarith only [r]) (mul_nonneg nn (factor_pos p S).le)
  intro X Y x y ne
  rcases x.eq_or_lt with eq|lt
  · exact le_max_of_le_right (rank Y (y.lt_of_ne (eq.trans_ne ne)))
  exact le_max_of_le_left (rank X lt)

/-- The strict test certifies the limiting family now. It also excludes
every competitor at every layer satisfying the indicated error test. -/
theorem certificate {b : ℝ} (bound : SecondLower s T b) (tv : T ≤ V)
    {n k : ℕ} (hn : 0 < n) (h : finiteValue s T V n k + error p S n k < b) :
    value s T V < b ∧ ∀ W, T ≤ W → W ≠ V → b ≤ value s T W ∧
      ∀ m j, 0 < m →
        finiteValue s T V n k + error p S n k + remainder p S n m + error p S m j < b →
        finiteValue s T V m j < finiteValue s T W m j := by
  have low := (upper s T V hn k).trans_lt h
  refine ⟨low,?_⟩
  intro W tw ne
  have high := (le_max_iff.mp (bound V W tv tw ne.symm)).resolve_left low.not_ge
  refine ⟨high,?_⟩
  intro m j hm small
  linarith only [later s T V hn k m j,small,high,upper s T W hm j]

end CertificateSection

section ApplicationSection

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

variable [FiniteDimensional ℝ E] [BorelSpace E] {s : ℕ}

/-- The open unit band is countable over the original, possibly infinite
state process. The bound is relative to the Hausdorff dimension from
Theorem 1.3.2. No finiteness of state entropy is assumed. -/
theorem real_family (g : SimInput A E) (p : Law A) (T : Candidate p g.system)
    (hs : s ∈ p.active) :
    let S := g.system
    let D := S.relative T
    Ball.Hausdorff (((p.atState s).map S.Y).map (Similarities.proj (T.val s))) D ∧
    IsLeast (S.scores T s) D ∧
    {V | T ≤ V ∧ value s T V < D+1}.Countable ∧
    ∀ V, T ≤ V → ∀ δ : ℝ,
      value s T V + δ * Real.log (Fintype.card A) / Trip.chi p S.ρ < D+1 →
      ∀ᶠ n in atTop, ∀ B : Set (Path A), MeasurableSet B → p.μ.real B ≤ δ →
        forced s T V n B := by
  obtain ⟨minim,dim,_⟩ := (g.compatible p).relative T s hs
  have low : ∀ W, T ≤ W → g.system.relative T ≤ value s T W :=
    fun W tw => minim.2 ⟨W,tw,rfl⟩
  exact ⟨dim,minim,countable hs low,fun _ tv _ thin => robust hs tv low thin⟩

/-- The geometry and cut law, before any state or quotient is chosen. -/
theorem original (b : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0) :
    let S := (SimInput.mk b U r pos small).system
    let P := Law.mk μ erg ac
    let T := S.bottom P
    let D := S.relative T
    Ball.Hausdorff (S.measure P) D ∧ ∀ s ∈ P.active,
      {V | T ≤ V ∧ value s T V < D+1}.Countable ∧
      ∀ V, value s T V = D → ∀ δ : ℝ,
        δ * Real.log (Fintype.card A) < Trip.chi P S.ρ →
        ∀ᶠ n in atTop, ∀ B : Set (Path A), MeasurableSet B → μ.real B ≤ δ →
          forced s T V n B := by
  let g := SimInput.mk b U r pos small
  let P := Law.mk μ erg ac
  let T := g.system.bottom P
  refine ⟨(g.compatible P).exact,?_⟩
  intro j hj
  have h := real_family g P T hj
  refine ⟨h.2.2.1,fun V same δ bound => h.2.2.2 V (fun _ => bot_le) δ ?_⟩
  rw [same,add_lt_add_iff_left,div_lt_iff₀ (Trip.chi_pos P g.system.pos g.system.small),
    one_mul]
  exact bound

end ApplicationSection

end CutOverlaps.History.Junction.Witness
end
