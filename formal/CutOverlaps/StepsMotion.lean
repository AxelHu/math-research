import CutOverlaps.StepsGrids

/-! A positive proportion in the perpendicular observation already rules out near invariance under translation. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {G U : Set (Path A)} {z : E} {c η : ℝ}
    {ν : Measure (Path A)} [IsProbabilityMeasure ν] {K : Set (Submodule ℝ E)}
    {T : Trial A}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem many (h : Travels S ν W z t δ) (pd : 0 < δ)
    (l : M*δ ≤ η) (cap : η ≤ 1) (g : 1-η ≤ ν.real G) :
    (M:ℝ)*(1-2*η) ≤ ∑ i ∈ Finset.range M, ν.real (trail S W G z t 1 i) := by
  have a (i) (hi : i ∈ Finset.range M) : 1-2*η ≤ ν.real (trail S W G z t 1 i) := by
    have e := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) pd.le
    have sub : trail S W G z t ((i+1:ℕ)*δ) i ⊆ trail S W G z t 1 i := by
      rintro x ⟨y,hy,z⟩
      exact ⟨y,hy,z.trans_le (mul_le_mul_of_nonneg_right
        (e.trans (l.trans cap)) (Real.exp_pos _).le)⟩
    have q := (h.repeat pd G i).trans (add_le_add (measureReal_mono sub) le_rfl)
    rw [Nat.cast_succ] at e
    linarith only [q,l,e,g,pd]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum a

theorem trial_total (mix : T.rows p ∘ₘ ν = ν)
    (mU : MeasurableSet U) (cost : ν.real U ≤ η)
    (good : ∀ᵐ x ∂ν, x ∉ U → ReadyRow p S K W u b κ ε R T x)
    (pe : 0 < ε) (s : Slide J c C (u+b) M z) (l : W ≤ J) (j : J ∈ K)
    (hb : 0 ≤ b) (m : (M:ℝ) ≤ Real.exp b)
    (nesting : nest (watch S W 0 (u+b)) (watch S W 0 u)) (θ : ℝ) :
    (∑ i ∈ Finset.range M, ν.real (trail S W (likely p S W u b θ) z (u+b) 1 i)) ≤
      M * (ε+η) + countFactor E c C R * Real.exp ((θ-κ)*b) := by
  have h := good.mono fun _ hx nx =>
    trial_visit p s l j hb m nesting (hx nx).2 (hx nx).1 θ
  have q : 0 ≤ countFactor E c C R := by
    unfold countFactor
    have pc := s.pos
    have pw := width_pos E
    positivity
  have v := count_mean mix (Finset.range M)
    (fun i => trail_m S W _ z (u+b) 1 i) mU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) pe.le) (mul_nonneg q (Real.exp_pos _).le)) h
  rw [Finset.card_range] at v
  linarith only [v,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) M)]

theorem stop_motion (pc : 0 < c) (pC : 0 ≤ C)
    (pd : 0 < δ) (pm : 0 < M) (scale : Real.exp b = M) (small : M*δ ≤ η)
    (ph : 0 < η) (cap : η < 1/6)
    (_pe : 0 < ε) (mU : MeasurableSet U) (cost : p.μ.real U ≤ (η)*(ε/2))
    (good : ∀ᵐ x ∂p.μ, x ∉ U → ReadyRow p S (S.Lines p W) W u b κ (1-5*η) R T x)
    (most : p.μ.real (likely p S W u b θ)ᶜ ≤ (η)*(ε/2))
    (tight : countFactor E c C R * Real.exp ((θ-κ)*b) < (M:ℝ)*η) :
    p.pasts.real {y | ¬Rigid p S W (u+b) c C δ y} ≤ ε := by
  let G := likely p S W u b θ
  have mG : MeasurableSet G := heavy_m _ _ _ _
  let F := {y | η < (p.fresh y).real U}
  let H := {y | η < (p.fresh y).real Gᶜ}
  have f : p.pasts.real F ≤ ε/2 := cheap_mass p.regroup mU ph cost
  have g : p.pasts.real H ≤ ε/2 := cheap_mass p.regroup mG.compl ph most
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add f g).trans_eq (add_halves _)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Clock.regular p,Slice.conditional_ae past_m good] with y h q bad
  by_contra u₀
  apply bad
  intro J j z hz ez moves
  have ss : Slide J c C (u+b) M z := ⟨pc,pC,hz,Or.inr ez.1,ez.2⟩
  have s : Scale b := ⟨_,pm,scale⟩
  have a := trial_total (T.conditional h) mU (not_lt.mp (not_or.mp u₀).1)
    q (by linarith only [cap]) ss j.1 j s.nonneg scale.ge (s.nested W S u) θ
  have k : 1-η ≤ (p.fresh y).real G := by
    have e : (p.fresh y).real Gᶜ ≤ η := not_lt.mp (not_or.mp u₀).2
    rw [measureReal_compl mG,probReal_univ] at e
    linarith
  have o := (many moves pd small (by linarith only [cap]) k).trans a
  linarith only [tight,o,mul_pos (show (0:ℝ) < M by exact_mod_cast pm) ph]
end Exchange
end CutOverlaps.History.Junction
end

/-! The information left in a crossing with a fixed delay has uniformly sublinear growth. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

theorem fine (d : Data p S) (w : S.stable p W) (T : Trial A)
    (u b B : ℝ) (v : E) :
    ∀ᵐ x ∂p.μ, front S (T.N x) x ∈ Icc u (u+B) →
      Views.rate (S.pointLaw p (T.last x)) W b - Mesh.adjust E B ≤
        Forecast.price (T.rows p x) (watch S W v (u+b)) := by
  filter_upwards [trial_codes p T S] with x hx l
  let n := T.N x
  let q := chunk n x
  let m := (S.project_m W).add_const v
  let y := trial_swap T p x
  have i := conditional_grid d W (T.last x) b
  let A₀ : Set (Path A) := {s | S.Y (shift (-(n:ℤ)) s) = points S.f q (S.Y s)}
  have h := Mesh.change_grid (A := A₀) (S.project_m W) (m.comp y.measurable) b (u+b) i.1 hx
    (Trip.factor_pos S.pos q) (fun s hs t ht => by
      change S.Y (shift (-(n:ℤ)) s) = points S.f q (S.Y s) at hs
      change S.Y (shift (-(n:ℤ)) t) = points S.f q (S.Y t) at ht
      change dist (proj W (S.Y (shift (-(n:ℤ)) s)) + v)
        (proj W (S.Y (shift (-(n:ℤ)) t)) + v) = _
      rw [dist_add_right,hs,ht]
      exact step_word w.2 q _ _)
  have r : |u+b-b+Real.log (Trip.factor S.ρ q)| ≤ B := by
    change u ≤ -Real.log (Trip.factor S.ρ q) ∧ -Real.log (Trip.factor S.ρ q) ≤ u+B at l
    rw [abs_le]
    constructor <;> linarith only [l.1,l.2]
  have a := (abs_le.mp h.2).1
  have z : Report.H (p.fresh (T.last x)) (Mesh.read (m.comp y.measurable) (u+b)) =
      Report.H (T.rows p x) (watch S W v (u+b)) := h_pull y (watch S W v (u+b))
  rw [z] at a
  rw [←i.2]
  unfold Forecast.price
  have e := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  unfold Mesh.adjust at a ⊢
  linarith only [a,e]

theorem floor_trial (d : Data p S) (w : S.stable p W) (T : Trial A)
    (base : ∀ x, u ≤ front S (T.N x) x) (v : E)
    (late : p.μ.real {x | u+B < front S (T.N x) x} ≤ ε)
    (low : p.μ.real {x | Views.rate (S.pointLaw p (T.last x)) W b < D*b} ≤ ε)
    (allow : κ*b ≤ D*b - Mesh.adjust E B) (pos : 0 ≤ κ*b) :
    (1-2*ε) * (κ*b) ≤ ∫ x, Forecast.price (T.rows p x) (watch S W v (u+b)) ∂p.μ := by
  let U := {x | u+B < front S (T.N x) x}
  let V := {x | Views.rate (S.pointLaw p (T.last x)) W b < D*b}
  let F := (U ∪ V)ᶜ
  have m : MeasurableSet (U ∪ V) :=
    (measurableSet_lt measurable_const (select_m (f := front S) T.meas (front_m S))).union
      (measurableSet_lt ((actual_m d W b).comp T.last_m) measurable_const)
  have l : 1-2*ε ≤ p.μ.real F := by
    rw [measureReal_compl m,probReal_univ,two_mul]
    exact sub_le_sub le_rfl ((measureReal_union_le _ _).trans (add_le_add late low))
  refine (mul_le_mul_of_nonneg_right l pos).trans ?_
  have it := price_int (T.total p) (translates d W v (u+b)).1
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator m.compl]
  apply integral_mono_ae ((integrable_const _).indicator m.compl) it
  filter_upwards [fine d w T u b B v] with x hx
  by_cases e : x ∈ F
  · rw [Set.indicator_of_mem e]
    obtain ⟨a,g⟩ := not_or.mp (show x ∉ U ∪ V from e)
    exact allow.trans ((sub_le_sub (not_lt.mp g) le_rfl).trans (hx ⟨base _,not_lt.mp a⟩))
  rw [Set.indicator_of_notMem e]
  exact price_nn _ _

theorem mean (d : Data p S) (w : Profile p S W D) (r : Outbound p S a)
    (j : ℕ) (l : κ < D) :
    ∀ᶠ b in atTop, ∀ u : ℝ, 0 ≤ u → ∀ v : E,
      κ*b ≤ ∫ x, Forecast.price ((pass r.here u j).rows p x) (watch S W v (u+b)) ∂p.μ := by
  by_cases k : 0 < κ
  · obtain ⟨θ,kt,t⟩ := exists_between l
    obtain ⟨ξ,tx,q⟩ := exists_between t
    let ε := (θ-κ)/(2*θ)
    have pt := k.trans kt
    have pe : 0 < ε := div_pos (sub_pos.mpr kt) (by positivity)
    obtain ⟨B,hb⟩ := (pass_tight r j pe).exists
    obtain ⟨δ,pd,good⟩ := pass_past r pe
    have st := (rate_good d w q).eventually_lt_const pd
    filter_upwards [st,eventually_ge_atTop (Mesh.adjust E B / (ξ-θ)),
      eventually_ge_atTop (0:ℝ)] with b hu high pb u pu v
    have small := good _ (measurableSet_lt (actual_m d W b) (measurable_const (a := ξ*b)))
      hu.le u pu j
    have allow : θ*b ≤ ξ*b - Mesh.adjust E B := by
      linarith only [(div_le_iff₀ (sub_pos.mpr tx)).mp high]
    have e : κ*b = (1-2*ε)*(θ*b) := by
      unfold ε
      field_simp
      ring
    rw [e]
    exact floor_trial d w.stable (pass r.here u j) (pass_lower _ _ _) v (hb _ pu)
      small allow (mul_nonneg pt.le pb)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b pb u _ v
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt k) pb).trans
    (integral_nonneg fun _ => price_nn _ _)

theorem translated_window (d : Data p S) (w : Profile p S W D) (pe : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → ∀ v : E,
      Forecast.price p.μ (watch S W v (u+b)) - Forecast.price p.μ (watch S W v u) ≤
        (D + ε)*b := by
  have he := half_pos pe
  filter_upwards [w.window _ he,eventually_ge_atTop (2*Mesh.adjust E 0 / (ε/2))]
    with b ub big u pu v
  have f := (abs_le.mp (translates d W v (u+b)).2).2
  have c := (abs_le.mp (translates d W v u).2).1
  linarith only [ub u pu,f,c,(div_le_iff₀ he).mp big]

theorem budget (d : Data p S) (w : Profile p S W D) (r : Outbound p S a)
    (j : ℕ) (pe : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∀ v : E,
      let τ := (pass r.here u j).rows p
      remaining p.μ p.μ τ (watch S W v (u+b)) -
        remaining p.μ p.μ τ (watch S W v u) ≤ ε*b := by
  obtain ⟨R,pR,pr⟩ := d.bounded
  have h : 0 < ε/3 := by positivity
  filter_upwards [translated_window d w h,mean d w r j
    (sub_lt_self (D) h),eventually_ge_atTop (overhead E R / (ε/3))]
    with b up low big u pu v
  let T := pass r.here u j
  have c := integral_mono_ae (price_int (T.total p) (translates d W v u).1)
    (integrable_const _) (coarse T p pr pR.le W v (pass_lower r.here u j))
  rw [integral_const,probReal_univ,one_smul] at c
  unfold remaining
  linarith only [up u pu v,low u pu v,c,(div_le_iff₀ h).mp big]
end Exchange
end CutOverlaps.History.Junction
end

/-! The spelling length, loss and word surprise have a joint linear budget. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

def totalLoad (S : Similarities A E) (code : Spelling p N) (n : ℕ) (x : Path A) :=
  (code.size n x:ℝ) + front S n x + info p.μ (reading A n) x * Real.log 2

def tariff (S : Similarities A E) (code : Spelling p N) :=
  code.mean + Trip.chi p S.ρ + Report.H p.μ (letter A) * Real.log 2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem tariff_pos (d : Data p S) (code : Spelling p N) :
    0 < tariff S code := by
  have h : 0 ≤ Report.H p.μ (letter A) := integral_nonneg (fun _ => bits_nn _ _ _)
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos code.mean_nn d.positive_chi)
    (mul_nonneg h log_two_pos.le)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem front_expect (d : Data p S) (n : ℕ) :
    Integrable (front S n) p.μ ∧ (∫ x, front S n x ∂p.μ) = n * Trip.chi p S.ρ := by
  have eq : front S n = Drift.total (shift 1) S.loss n := by
    funext x
    simpa only [depth,radius,one_mul,Real.log_one,sub_zero] using
      S.log_depth zero_lt_one n x
  rw [eq]
  refine ⟨Drift.total_integrable p.erg.toMeasurePreserving d.clock n,?_⟩
  by_cases h : n = 0
  · simp [h,Drift.total]
  have e := Average.average_integral p.erg.toMeasurePreserving S.loss_m d.clock
    n (Nat.pos_of_ne_zero h)
  unfold Average.avg at e
  rw [integral_div,div_eq_iff (Nat.cast_ne_zero.mpr h),mul_comm] at e
  exact e

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem load_price (d : Data p S) (code : Spelling p N) (n : ℕ) :
    Integrable (totalLoad S code n) p.μ ∧ (∫ x, totalLoad S code n x ∂p.μ) ≤ n * tariff S code := by
  obtain ⟨a,b⟩ := front_expect d n
  obtain ⟨h,l⟩ := WordInfo.length_cost (fun _ => Report.H p.μ (letter A))
    (fun i => cost_pull (p.moves i) code.paid)
    (fun i => (h_pull (p.moves i) (letter A)).le) n
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at l
  have c := code.length_integrable n
  have q := (show Integrable _ _ from h).mul_const (Real.log 2)
  refine ⟨(c.add a).add q,?_⟩
  unfold totalLoad
  have ca : Integrable (fun x => (code.size n x:ℝ) + front S n x) p.μ := c.add a
  rw [integral_add ca q,integral_add c a,code.length_mean,b,integral_mul_const,
    tariff,mul_add,mul_add,←mul_assoc (n:ℝ) (Report.H _ _)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right l log_two_pos.le) _

def admissible (S : Similarities A E) (code : Spelling p N) (Q : ℝ) (v : Word A n) : Prop :=
  ((code.serial (List.ofFn v)).length : ℝ) + spanCost S (List.ofFn v) ≤ Q*n ∧
    Real.exp (-(Q*n)) ≤ Bridge.mass p v

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem raw_nn (d : Data p S) (code : Spelling p N) (n : ℕ) (x : Path A) :
    0 ≤ (code.size n x:ℝ) + front S n x := by
  obtain ⟨a,f,_⟩ := crossings d
  exact add_nonneg (Nat.cast_nonneg _) ((mul_nonneg (Nat.cast_nonneg _) f.here.pos.le).trans
    (f.here.lower n x))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem supplies (d : Data p S) (code : Spelling p N) (n : ℕ) (Q : ℝ) :
    ∀ᵐ x ∂p.μ, totalLoad S code n x ≤ Q*n → admissible S code Q (block 0 n x) := by
  filter_upwards [live p.μ (reading A n)] with x hx e
  unfold totalLoad at e
  refine ⟨?_,?_⟩
  · rw [Scheme.letters]
    exact (le_add_of_nonneg_right (mul_nonneg (bits_nn _ _ _) log_two_pos.le)).trans e
  have u := (le_add_of_nonneg_left (raw_nn d code n x)).trans e
  rw [info,bits,div_mul_cancel₀ _ log_two_pos.ne'] at u
  rw [←letter_mass,←Real.exp_log hx]
  exact Real.exp_le_exp.mpr (neg_le.mp u)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem load_nn (d : Data p S) (code : Spelling p N) (n : ℕ) (x : Path A) :
    0 ≤ totalLoad S code n x :=
  add_nonneg (raw_nn d code n x) (mul_nonneg (bits_nn _ _ _) log_two_pos.le)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem discard (d : Data p S) (code : Spelling p N)
    (pz : 0 < ζ) (n : ℕ) :
    p.μ.real {x | ¬ admissible S code (tariff S code / ζ) (block 0 n x)} ≤ ζ := by
  let Q := tariff S code / ζ
  have pq : 0 < Q := div_pos (tariff_pos d code) pz
  by_cases l : n = 0
  · subst n
    have m : ∀ᵐ x ∂p.μ, admissible S code Q (block 0 0 x) := by
      filter_upwards [supplies d code 0 Q] with x h
      apply h
      rw [totalLoad,WordInfo.empty_info]
      simp [Spelling.size,Report.post,reading,Spelling.serial,front,spanCost,chunk,Trip.factor]
    rw [measureReal_def,ae_iff.mp m,ENNReal.toReal_zero]
    exact pz.le
  have k : 0 < Q*n := mul_pos pq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero l))
  have s := load_price d code n
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (load_nn d code n)) s.1 (Q*n)
  refine le_trans (b := p.μ.real {x | Q*n ≤ totalLoad S code n x}) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [supplies d code n Q] with x hx e
    exact le_of_not_ge (fun a => e (hx a))
  apply (mul_le_mul_iff_right₀ k).mp
  refine (h.trans s.2).trans_eq ?_
  rw [mul_right_comm Q,show Q * ζ = tariff S code from div_mul_cancel₀ _ pz.ne',mul_comm]
end Exchange
end CutOverlaps.History.Junction
end

/-! Pass from posterior grid information to a restriction of the actual conditional path measure. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {z : Stream A}

def row (p : Law A) (S : Similarities A E) (J : Submodule ℝ E) (z : Stream A) :=
  (S.pointLaw p z).map (proj J)

instance row_prob (p : Law A) (S : Similarities A E) (J : Submodule ℝ E) (z : Stream A) :
    IsProbabilityMeasure (row p S J z) :=
  Measure.isProbabilityMeasure_map (proj J).continuous.measurable.aemeasurable

theorem row_mp (p : Law A) (S : Similarities A E) (J : Submodule ℝ E) (z : Stream A) :
    MeasurePreserving (S.project J) (p.fresh z) (row p S J z) :=
  ⟨S.project_m _,(Measure.map_map (proj J).continuous.measurable S.measurable).symm⟩

theorem bounded_row (h : ∀ x, ‖S.Y x‖ ≤ R) (r : 0 ≤ R) (p : Law A) (J : Submodule ℝ E)
    (z : Stream A) : Mesh.Bounded (row p S J z) R :=
  Views.bounded_map ⟨r,(ae_map_iff S.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)⟩ J

theorem restrict_row (pc : 0 ≤ C) (high : overhead E C ≤ (θ-κ)*b)
    (part : (row p S J z).real (lightCells (row p S J z) θ b)ᶜ ≤ ε) :
    ∃ U : Set (Path A), MeasurableSet U ∧ (p.fresh z).real Uᶜ ≤ ε ∧
    ∀ y, (p.fresh z).real (U ∩ {x | dist (S.project J x) y ≤ C * Real.exp (-b)}) ≤
      Real.exp (-(κ*b)) := by
  have e := row_mp p S J z
  have m := light_m (row p S J z) θ b
  refine ⟨S.project J ⁻¹' _,e.measurable m,?_,fun y => ?_⟩
  · exact (e.measureReal_preimage m.compl.nullMeasurableSet).trans_le part
  exact (e.measureReal_preimage (m.inter (measurableSet_le
    (measurable_id.dist measurable_const) measurable_const)).nullMeasurableSet).trans_le
      (local_mass pc high y)

theorem dark_m (p : Law A) (S : Similarities A E) (J : Submodule ℝ E) (θ b : ℝ) :
    Measurable (fun z => (row p S J z).real (lightCells (row p S J z) θ b)ᶜ) := by
  let g := fun u : Stream A × Path A =>
    Mesh.cost (row p S J u.1) b (S.project J u.2)
  have mg : Measurable g := by
    let X := cell E b
    let Z := X.pull ((S.project_m J).comp (measurable_snd (α:=Stream A)))
    let f := fun i (u : Stream A × Path A) =>
      -Real.log ((row p S J u.1).real (X.fibre i))
    have mf : ∀ i, Measurable (f i) := by
      intro i
      have k : Measurable (fun z => (row p S J z).real (X.fibre i)) := by
        simp_rw [←fun z => (row_mp p S J z).measureReal_preimage (X.fibre_m i).nullMeasurableSet]
        exact (p.fresh.measurable_coe ((S.project_m J) (X.fibre_m i))).ennreal_toReal
      exact (k.comp measurable_fst).log.neg
    have e : g = fun u => f (Z u) u := by
      funext u
      exact div_mul_cancel₀ _ log_two_pos.ne'
    rw [e]
    exact Conditional.select_m Z mf
  have e : (fun z => (row p S J z).real (lightCells (row p S J z) θ b)ᶜ) =
      fun z => (p.fresh z).real (S.project J ⁻¹' (lightCells (row p S J z) θ b)ᶜ) := by
    funext z
    exact ((row_mp p S J z).measureReal_preimage (light_m _ θ b).compl.nullMeasurableSet).symm
  rw [e]
  exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ:=p.fresh)
    (measurableSet_le (measurable_const (a:=θ*b)) mg).compl).ennreal_toReal
end Exchange
end CutOverlaps.History.Junction
end

/-! One depth for the finite family of translated grids and continuity on past collars. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {σ : ℝ}

theorem telescope (d : Data p S) (h : Real.exp l = M)
    (pd : 0 < δ) (W : Submodule ℝ E) (T : Trial A) (v : E) (u : ℝ) (n : ℕ) :
    δ^2 * (∑ i ∈ Finset.range n, p.μ.real (misses p S W v u l δ T i)) ≤
      remaining p.μ p.μ (T.rows p) (watch S W v (u + n*l)) -
        remaining p.μ p.μ (T.rows p) (watch S W v u) := by
  have pm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from (Real.exp_pos _).trans_eq h)
  let X := observeAt S W v u l
  let f := fun i => remaining p.μ p.μ (T.rows p) (X i)
  have a (i) : nest (X (i+1)) (X i) := by
    simp only [X,observeAt,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact nest_watch pm h
  have c (i) : FiniteCost p.μ (X i) := (translates d W v _).1
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.range n) (g := fun i => f (i+1) - f i)
    (fun i _ => penalty (T.total p) (a i) (c _) (c _) pd)).trans ?_
  rw [Finset.sum_range_sub]
  simp only [f,X,observeAt,Nat.cast_zero,zero_mul,add_zero,le_refl]

theorem miss_cost (d : Data p S) (w : Profile p S W D) (r : Outbound p S a)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (j : ℕ) (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ u → ∀ v : E,
      (∑ i ∈ Finset.range n, p.μ.real (misses p S W v u l δ (pass r.here u j) i)) ≤ ε*n := by
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pl
  have ev := lim.eventually (budget d w r j (show 0 < δ^2 * ε / l by positivity))
  filter_upwards [ev] with n hn u pu v
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos pd)).mp
  refine (telescope d h pd W (pass r.here u j) v u n).trans ((hn u pu v).trans_eq ?_)
  field_simp

theorem rare_failure (d : Data p S) (w : Profile p S W D) (r : Outbound p S a)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (pB : 0 ≤ B) (v : ℝ → E) :
    Thin p (fun u i => failure p S W (v u) u B l δ i) := by
  let F := fun j u i => misses p S W (v u) u l δ (pass r.here u j) i
  have z : ∀ j, Thin p (F j) := by
    intro j ε pe
    filter_upwards [miss_cost d w r pl h pd j pe] with n hn u pu
    exact hn _ pu _
  let s := Finset.range (⌈B/a⌉₊ + 1)
  have pa := r.here.pos
  apply Thin.le (Thin.finite (s := s) (fun i _ => z i)) (show 0 < 1 + B/a by positivity)
  intro u _ i
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (suffix_price r.here pB (u := u) p)
  rintro x ⟨n,lx,q⟩
  refine ⟨n,lx,?_⟩
  let y := shift (-(n:ℤ)) x
  obtain ⟨le,up⟩ := r.here.delay (x := y) lx
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
  have eq : (pass r.here u j).N y = n := e.symm
  have f : (pass r.here u j).rows p y = reverseRow p n x := by
    rw [Trial.row,Trial.last,atCut,eq]
    simp only [y,ahead,reverseRow]
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
  change ¬ Safe p.μ ((pass r.here u j).rows p y) _ _ _
  rwa [f]

theorem universal (d : Data p S) (w : Profile p S W D)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (pB : 0 ≤ B)
    {I : Type*} [Fintype I] (v : I → ℝ → E) (pe : 0 < ε) :
    ∃ n : ℕ, ∀ u, 0 ≤ u → ∃ i < n, ∃ G : Set (Path A), MeasurableSet G ∧
      p.μ.real G ≤ ε ∧ ∀ x ∉ G, Applies p S W (range (fun j => v j u)) u B l δ i x := by
  obtain ⟨a,r,_⟩ := crossings d
  let f := fun j u i => failure p S W (v j u) u B l δ i
  have z : ∀ j, Thin p (f j) := fun j => rare_failure d w r pl h pd pB _
  obtain ⟨n,q⟩ := (Thin.finite (s := Finset.univ) (fun i _ => z i)).exists_small pe
  refine ⟨n,fun u pu => ?_⟩
  obtain ⟨i,l,g,mg,b,c⟩ := q u pu
  refine ⟨i,l,g,mg,b,?_⟩
  rintro x hx n hn _ ⟨j,rfl⟩
  by_contra bad
  exact hx (c (mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,n,hn,bad⟩))

theorem close_rows (d : Data p S) (ps : 0 < σ) (pd : 0 < δ) (pe : 0 < ε) :
    ∃ L : ℕ, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
      ∀ x ∉ G, ∀ y ∉ G, Bridge.collar L x = Bridge.collar L y →
        CloseRows S (p.fresh (past x)) (p.fresh (past y)) σ δ := by
  have a := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    (2*Mesh.width E)
  rw [mul_zero] at a
  obtain ⟨t,small,_⟩ := ((a.eventually_lt_const ps).and (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨R,_,bd⟩ := d.bounded
  let X := Mesh.read S.measurable t
  let s := Mesh.box (key t (0:E)) (side E R t)
  have full (x) : X x ∈ s := by
    apply reaches
    rw [dist_zero_right,mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact bd x
  let f := fun i x => Report.mass (p.fresh (past x)) X i
  have m (i) : Measurable (f i) :=
    ((p.fresh.measurable_coe (X.fibre_m i)).comp past_m).ennreal_toReal
  have b (i x) : f i x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  let η := δ/(s.card+1)
  have ph : 0 < η := by unfold η; positivity
  obtain ⟨L,G,mg,c,h⟩ := local_list p s f m b pe ph
  refine ⟨L,G,mg,c,fun x hx y hy e f g mf mg bf bg near => ?_⟩
  refine (Forecast.agree X s full ph.le (h x hx y hy e) mf mg bf bg ?_).trans ?_
  · intro z v zv
    apply near
    have u := Mesh.close t (S.Y z)
    rw [show key t (S.Y z) = key t (S.Y v) from zv] at u
    refine ((dist_triangle_right _ _ _).trans (add_le_add u (Mesh.close _ _))).trans ?_
    rw [←add_mul,←two_mul]
    exact le_of_lt small
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ph.le).trans_eq
      (mul_div_cancel₀ _ (show (s.card:ℝ)+1 ≠ 0 by positivity)))
end Exchange
end CutOverlaps.History.Junction
end

/-! All lengths use the same palette. Atypical words and the domains of the exterior tests are removed together. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

def chosen (S : Similarities A E) (c : Spelling p N) (C ζ : ℝ) (G : Set (Word A n)) : Prop :=
  G.Finite ∧ p.μ.real {x | block 0 n x ∉ G} ≤ ζ ∧
  ∀ v ∈ G, ((c.serial (List.ofFn v)).length:ℝ) + spanCost S (List.ofFn v) ≤ C*n ∧
    Real.exp (-(C*n)) ≤ Bridge.mass p v

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem base_lists (d : Data p S) (code : Spelling p N)
    (pz : 0 < ζ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ n, ∃ F : Set (Word A n), chosen S code Q (ζ/2) F := by
  have e : 0 < ζ/4 := by positivity
  let Q := tariff S code / (ζ/4)
  refine ⟨Q,div_pos (tariff_pos d _) e,fun n => ?_⟩
  obtain ⟨s,h⟩ := Bridge.finite_values (μ := p.μ) (measurable_block 0 n) e
  let F := {v : Word A n | v ∈ s ∧ admissible S code Q v}
  refine ⟨F,s.finite_toSet.subset (fun _ x => x.1),?_,fun _ hv => hv.2⟩
  have u : {x | block 0 n x ∉ F} ⊆ {x | block 0 n x ∉ s} ∪
      {x | ¬ admissible S code Q (block 0 n x)} :=
    fun _ a => not_and_or.mp a
  exact (measureReal_mono u).trans ((measureReal_union_le _ _).trans
    ((add_le_add h (discard d code e n)).trans_eq (by ring)))

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem trim_list (code : Spelling p N)
    {U V : Set (Word A n)} (h : chosen S code Q (ζ/2) F)
    (a : p.μ.real {x | block 0 n x ∉ U} ≤ ζ/4)
    (b : p.μ.real {x | block 0 n x ∉ V} ≤ ζ/4) :
    chosen S code Q ζ (F ∩ (U ∩ V)) := by
  refine ⟨h.1.subset inter_subset_left,?_,fun _ e => h.2.2 _ e.1⟩
  have l : {x | block 0 n x ∉ F ∩ (U ∩ V)} ⊆ {x | block 0 n x ∉ F} ∪
      ({x | block 0 n x ∉ U} ∪ {x | block 0 n x ∉ V}) := by
    intro x hx
    exact (not_and_or.mp hx).imp id not_and_or.mp
  exact (measureReal_mono l).trans ((measureReal_union_le _ _).trans
    ((add_le_add h.2.1 ((measureReal_union_le _ _).trans (add_le_add a b))).trans_eq (by ring)))

theorem painted_lists (d : Data p S) (code : Spelling p N)
    (po : o ∈ S.carrier p) (pz : 0 < ζ) :
    ∃ (L : ℕ) (Q c C τ : ℝ) (F : ∀ n, Set (Word A n)) (col : ∀ n, Word A n → Fin L),
      0 < Q ∧ 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧
      (∀ n, chosen S code Q ζ (F n)) ∧ ∀ᶠ n in atTop, Painted p S o (F n) (col n) c C τ := by
  obtain ⟨Q,pQ,base⟩ := base_lists d code pz
  have e : 0 < ζ/4 := by positivity
  obtain ⟨c,a,pc,pa,geo⟩ := d.probes po e
  let τ := a/12
  have pt : 0 < τ := by unfold τ; positivity
  obtain ⟨L,C,pC,paint⟩ := Bridge.coloring p e pt
  obtain ⟨r,hr⟩ := eventually_atTop.mp paint
  obtain ⟨_,tmp,_⟩ := hr r le_rfl
  have z (n) : ∃ (F : Set (Word A n)) (col : Word A n → Fin L),
      chosen S code Q ζ F ∧ (r ≤ n → Painted p S o F col c C τ) := by
    obtain ⟨G,hG⟩ := base n
    by_cases hn : r ≤ n
    · obtain ⟨U,u,probes⟩ := geo n
      obtain ⟨V,col,v,ok⟩ := hr n hn
      refine ⟨G ∩ (U ∩ V),col,trim_list code hG u v,fun _ w hw => ⟨?_,?_⟩⟩
      · rw [show 12*τ = a by unfold τ; ring]
        exact probes w hw.2.1
      intro H m
      obtain ⟨fit,near⟩ := ok w hw.2.2 H m
      exact ⟨fit,fun w' hw' => near w' hw'.2.2⟩
    exact ⟨G,fun _ => tmp (fun _ => Classical.arbitrary A),
      ⟨hG.1,hG.2.1.trans (half_le_self pz.le),hG.2.2⟩,fun h => (hn h).elim⟩
  choose F col h using z
  exact ⟨L,Q,c,C,τ,F,col,pQ,pc,pC,pt,fun n => (h n).1,
    (eventually_ge_atTop r).mono fun n hn => (h n).2 hn⟩
end Exchange
end CutOverlaps.History.Junction
end

/-! The lower bound for projected entropies supplies one positive fraction for every line. No union over lines is required. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

def Floor (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (κ : ℝ) :=
  ∀ θ < κ, ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℝ in atTop,
    ∃ F : Set (Stream A), MeasurableSet F ∧ p.pasts.real F ≤ ε ∧
      ∀ᵐ z ∂p.pasts, z ∉ F → ∀ J ∈ S.Lines p W,
        θ*b ≤ Views.rate (S.pointLaw p z) J b

theorem axes (d : Data p S) (w : S.stable p W) (h : Floor p S W κ) (lt : θ < κ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/6 ∧ Spreads p S (S.Lines p W) θ (1-5*η) := by
  have a : ∀ J ∈ S.Lines p W, S.Allows (S.Lines p W) J 0 :=
    fun _ j => line_allows d.stable w le_rfl j
  rcases lt_or_ge θ 0 with neg|nn
  · refine ⟨1/8,by norm_num,by norm_num,a,fun C _ δ pd => ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b pb
    refine ⟨∅,MeasurableSet.empty,by simp [pd.le],ae_of_all _ fun z _ J _ =>
      ⟨univ,MeasurableSet.univ,by norm_num,fun _ => ?_⟩⟩
    exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg neg.le pb)))
  obtain ⟨ξ,k,f⟩ := exists_between lt
  obtain ⟨u,g,v⟩ := exists_between k
  obtain ⟨R,r,bd⟩ := d.bounded
  obtain ⟨η,⟨ph,cap⟩,good⟩ := share (E:=E) R (nn.trans g.le) v
  refine ⟨η/6,by positivity,by linarith only [cap],a,fun C pc δ pd => ?_⟩
  filter_upwards [good,h ξ f δ pd,eventually_ge_atTop (overhead E C / (u-θ))]
    with b hb k cost
  obtain ⟨F,mF,cF,gF⟩ := k
  refine ⟨F,mF,cF,?_⟩
  filter_upwards [gF] with z hz nz J j
  have e := hb _ inferInstance (bounded_row bd r.le p J z) (hz nz _ j)
  exact restrict_row pc (((div_le_iff₀ (sub_pos.mpr g)).mp cost).trans_eq (mul_comm _ _))
    (e.trans (by linarith only [ph]))
end Exchange
end CutOverlaps.History.Junction
end
