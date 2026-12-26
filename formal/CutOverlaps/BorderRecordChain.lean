import CutOverlaps.BorderRecordScale

/-! Independent prefixes amplify any fixed one-step chance of coalescence. We use this estimate once for the iid state and once for its recovery from the observed digits. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

theorem coupling (ν : Measure X) [IsProbabilityMeasure ν] (E : ℕ → Set (Stream X))
    (hE : ∀ n, MeasurableSet (E n)) {r : ℝ≥0∞} (hr : r < 1)
    (joint : ∀ n, ∀ᵐ y ∂Tape.law ν,
      ν {a | Tape.prepend (a,y) ∈ E (n+1)} ≤ (E n).indicator (fun _ => r) y) :
    ∀ᵐ x ∂Tape.law ν, ∀ᶠ n in atTop, x ∉ E n := by
  have geom (n : ℕ) : Tape.law ν (E n) ≤ r^n := by
    induction n with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ n ih =>
      conv_lhs => rw [←Tape.build ν,Measure.map_apply Tape.prepend_m (hE _),
        Measure.prod_apply_symm (Tape.prepend_m (hE _))]
      refine (lintegral_mono_ae (joint n)).trans ?_
      rw [lintegral_indicator (hE n),setLIntegral_const,pow_succ']
      exact mul_le_mul_right ih _
  apply ae_eventually_notMem
  refine ((ENNReal.tsum_le_tsum geom).trans_lt ?_).ne
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)

theorem merge (ν : Measure X) [IsProbabilityMeasure ν] (f g : ℕ → Stream X → S)
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (mf : ∀ n, Measurable (f n)) (mg : ∀ n, Measurable (g n))
    {r : ℝ≥0∞} (hr : r < 1)
    (joint : ∀ n, ∀ᵐ y ∂Tape.law ν,
      (f n y = g n y → ∀ a, f (n+1) (Tape.prepend (a,y)) = g (n+1) (Tape.prepend (a,y))) ∧
      ν {a | f (n+1) (Tape.prepend (a,y)) ≠ g (n+1) (Tape.prepend (a,y))} ≤ r) :
    ∀ᵐ x ∂Tape.law ν, ∀ᶠ n in atTop, f n x = g n x := by
  suffices h : ∀ᵐ x ∂Tape.law ν, ∀ᶠ n in atTop, x ∉ {x | f n x ≠ g n x} by
    simpa only [mem_setOf_eq,not_not] using h
  apply coupling ν (fun n => {x | f n x ≠ g n x})
    (fun n => (measurableSet_eq_fun (mf n) (mg n)).compl) hr
  intro n
  filter_upwards [joint n] with y hy
  by_cases e : f n y = g n y
  · have empty : {a | f (n+1) (Tape.prepend (a,y)) ≠ g (n+1) (Tape.prepend (a,y))} = ∅ :=
      eq_empty_of_forall_notMem (fun a h => h (hy.1 e a))
    simp only [empty,measure_empty,zero_le]
  rw [Set.indicator_of_mem (show y ∈ {x | f n x ≠ g n x} from e)]
  exact hy.2

end Record

end CutOverlaps.History.Tail
end

/-! Each state receives two uniform classes of digits. All safe digits have a common positive lower bound. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

def danger (s : Node N quiet) : Finset (Raw N) := (safe s)ᶜ

theorem danger_card (s : Node N quiet) : (danger s).card = N + 3 - (safe s).card := by
  rw [danger,Finset.card_compl,raw_card]

theorem danger_pos (s : Node N quiet) : 0 < ((danger s).card : ℝ) := by
  exact_mod_cast show 0 < (danger s).card by
    rw [danger_card]
    have := safe_hi s
    omega

include p in
theorem safe_pos (s : Node N quiet) : 0 < ((safe s).card : ℝ) := by
  exact_mod_cast show 0 < (safe s).card by
    have := p.large
    have := safe_lo s
    omega

variable [Fintype R]

def draw (s : Node N quiet) (a : Raw N) :=
  if a ∈ safe s then (1-p.risk s) / (safe s).card else p.risk s / (danger s).card

theorem draw_pos (s : Node N quiet) (a : Raw N) : 0 < p.draw s a := by
  unfold draw
  split
  · exact div_pos (p.risk_small _) (p.safe_pos _)
  exact div_pos (p.risk_pos _) (danger_pos _)

theorem draw_reset (s : Node N quiet) : ∑ a ∈ safe s, p.draw s a = 1-p.risk s := by
  rw [Finset.sum_congr (f := p.draw s) (rfl : safe s = safe s) (g := fun _ => (1-p.risk s) / (safe s).card)
    (fun a ha => if_pos ha),Finset.sum_const,nsmul_eq_mul,
    mul_div_cancel₀ _ (p.safe_pos _).ne']

theorem draw_rare (s : Node N quiet) : ∑ a ∈ danger s, p.draw s a = p.risk s := by
  rw [Finset.sum_congr (f := p.draw s) (rfl : danger s = danger s) (g := fun _ => p.risk s / (danger s).card)
    (fun a ha => if_neg (Finset.mem_compl.mp ha)),Finset.sum_const,nsmul_eq_mul,
    mul_div_cancel₀ _ (danger_pos _).ne']

theorem draw_sum (s : Node N quiet) : ∑ a, p.draw s a = 1 := by
  rw [←Finset.sum_add_sum_compl (safe s),p.draw_reset,←danger,p.draw_rare,sub_add_cancel]

theorem write_ctrl (i : ℕ) (a : Fin 3) : p.draw (.write i : Node N quiet) (.inl a) =
    p.risk (.write i : Node N quiet) / 3 := by
  simp [draw,danger_card,safe_home,special,normal_card]

theorem home_normal {a} (h : a ∈ normal N) :
    p.draw (home : Node N quiet) a = (1-p.η) / N := by
  have e : safe (home : Node N quiet) = normal N := safe_home 0
  rw [draw,e,if_pos h,normal_card,p.risk_home]

theorem lower {s : Node N quiet} {a} (h : a ∈ safe s) : (1-p.η)/N ≤ p.draw s a := by
  rw [draw,if_pos h]
  exact div_le_div₀ (p.risk_small s).le (by linarith [p.risk_le s])
    (p.safe_pos s) (by exact_mod_cast safe_hi s)

theorem upper {s : Node N quiet} {a} (h : a ∈ safe s) :
    p.draw s a ≤ 1 / ((N:ℝ)-1) := by
  rw [draw,if_pos h]
  have e : (5:ℝ) ≤ N := by exact_mod_cast p.large
  refine div_le_div₀ zero_le_one (by linarith [p.risk_pos s]) (by linarith) ?_
  have h' : N ≤ (safe s).card + 1 := by have := safe_lo s; omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast h')

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The iid input is an independent array of digits indexed by starting state. Only the entry for the state supplied by the future is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

theorem atoms_fin {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (E : Finset I) :
    atoms f E = ENNReal.ofReal (∑ i ∈ E, f i) := by
  rw [←sum_measure_singleton,ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
  exact Finset.sum_congr rfl (fun i _ => atoms_one f i)

abbrev Fly (N : ℕ) [NeZero N] (quiet : R) := Node N quiet → Raw N

variable [Fintype R]

abbrev roll (s : Node N quiet) := atoms (p.draw s)

instance roll_prob (s : Node N quiet) : IsProbabilityMeasure (p.roll s) :=
  blend_prob (fun i => (p.draw_pos s i).le) ((p.draw_sum s) ▸ hasSum_fintype (p.draw s))

def table (quiet : R) := Measure.infinitePi (p.roll (quiet := quiet))

instance table_prob : IsProbabilityMeasure (p.table quiet) := by
  unfold table
  infer_instance

theorem table_at (s : Node N quiet) :
    (p.table quiet).map (fun v => v s) = p.roll s :=
  Measure.infinitePi_map_eval p.roll s

theorem table_one (s : Node N quiet) (a : Raw N) :
    p.table quiet {v | v s = a} = ENNReal.ofReal (p.draw s a) := by
  rw [←atoms_one (p.draw s) a]
  change p.table quiet ((fun v => v s) ⁻¹' {a}) = _
  rw [←Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton _),p.table_at]

theorem table_unsafe (s : Node N quiet) :
    p.table quiet {v | v s ∉ safe s} = ENNReal.ofReal (p.risk s) := by
  have e : {v : Fly N quiet | v s ∉ safe s} =
      (fun v => v s) ⁻¹' (danger s : Set (Raw N)) := by
    ext v; exact Finset.mem_compl.symm
  rw [e,←Measure.map_apply (measurable_pi_apply s) (Finset.measurableSet _),
    p.table_at,roll,atoms_fin (fun a => (p.draw_pos _ a).le),p.draw_rare]

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Both updates couple. The first uses two entries of the same iid table and the second replays only the true observed digit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

def go (s : Node N quiet) (v : Fly N quiet) := step s (v s)

theorem go_m {s : X → Node N quiet} {v : X → Fly N quiet}
    (hs : Measurable s) (hv : Measurable v) :
    Measurable (fun x => go (s x) (v x)) := by
  have pick : Measurable (fun u : Fly N quiet × Node N quiet => u.1 u.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  exact (measurable_of_countable (fun z : Node N quiet × Raw N => step z.1 z.2)).comp
    (hs.prodMk (pick.comp (hv.prodMk hs)))

theorem couple (s t : Node N quiet) : p.table quiet {v | go s v ≠ go t v} ≤
    ENNReal.ofReal (p.η+p.η) := by
  have sub : {v : Fly N quiet | go s v ≠ go t v} ⊆
      {v | v s ∉ safe s} ∪ {v | v t ∉ safe t} := by
    intro v h
    by_cases hs : v s ∈ safe s
    · exact .inr (fun ht => h ((reset hs).2.trans (reset ht).2.symm))
    exact .inl hs
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [p.table_unsafe,p.table_unsafe,←ENNReal.ofReal_add (p.risk_pos _).le (p.risk_pos _).le]
  exact ENNReal.ofReal_le_ofReal (add_le_add (p.risk_le _) (p.risk_le _))

theorem imitate (s t : Node N quiet) : p.table quiet {v | go s v ≠ step t (v s)} ≤
    1 - ENNReal.ofReal ((1-p.η)/N) := by
  obtain ⟨a,ha,hb⟩ := double_safe s t (by have := p.large; omega)
  have sub : {v : Fly N quiet | go s v ≠ step t (v s)} ⊆ {v | v s = a}ᶜ := by
    intro v h e
    change v s = a at e
    change step s (v s) ≠ step t (v s) at h
    rw [e] at h
    exact h ((reset ha).2.trans (reset hb).2.symm)
  refine (measure_mono sub).trans ?_
  rw [measure_compl (show MeasurableSet {v : Fly N quiet | v s = a} from
    measurableSet_eq_fun (measurable_pi_apply s) measurable_const)
    (measure_ne_top _ _),measure_univ,p.table_one]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (p.lower ha)) _

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The reverse recursion is a measurable factor of the one-sided iid tables. The same future works for every possible prepended table. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

abbrev input (quiet : R) := Tape.law (p.table quiet)

def play : ℕ → Stream (Fly N quiet) → Node N quiet
  | 0, _ => home
  | i+1, x => go (play i (Tape.drop x)) (x 0)

def state (x : Stream (Fly N quiet)) := settle home (fun i => play i x)

theorem play_m (n : ℕ) : Measurable (play (N := N) (quiet := quiet) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact go_m (ih.comp Tape.drop_m) (measurable_pi_apply 0)

theorem state_m : Measurable (state (N := N) (quiet := quiet)) := settle_m home play_m

theorem stop (quiet : R) : ∀ᵐ x ∂p.input quiet, ∀ᶠ n in atTop, play n x = state x := by
  have h : ENNReal.ofReal (p.η+p.η) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith [p.slim])
  have e := merge (p.table quiet) play (fun n => play (n+1)) play_m
    (fun n => play_m (n+1)) h (by
      intro n
      exact ae_of_all _ (fun y => ⟨fun e v => congrArg (fun s => go s v) e,
        p.couple (play n y) (play (n+1) y)⟩))
  filter_upwards [e] with x hx
  exact stabilize hx home

theorem evolve (quiet : R) : ∀ᵐ x ∂p.input quiet, ∀ v,
    state (Tape.prepend (v,x)) = go (state x) v := by
  filter_upwards [p.stop quiet] with x hx v
  apply settle_eq
  obtain ⟨i,hi⟩ := eventually_atTop.mp hx
  apply eventually_atTop.mpr
  refine ⟨i+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k => exact congrArg (fun s => go s v) (hi k (by omega))

theorem forget (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving Tape.drop (Tape.law ν) (Tape.law ν) := by
  refine ⟨Tape.drop_m,?_⟩
  conv_lhs => rw [←Tape.build ν,Measure.map_map Tape.drop_m Tape.prepend_m]
  change (ν.prod (Tape.law ν)).map Prod.snd = _
  exact Measure.snd_prod

theorem recurse (quiet : R) : ∀ᵐ x ∂p.input quiet,
    state x = go (state (Tape.drop x)) (x 0) := by
  filter_upwards [(forget (p.table quiet)).quasiMeasurePreserving.ae (p.evolve quiet)] with x hx
  have a := hx (x 0)
  have e : Tape.prepend (x 0,Tape.drop x) = x := by funext n; cases n <;> rfl
  rw [e] at a
  exact a

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! An observer initialized in the empty writing state replays the true digits. Mismatch probabilities decrease geometrically, even though there need not be a single digit resetting every state. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

def expose (x : Stream (Fly N quiet)) : Stream (Raw N) :=
  fun n => x n (state (fun i => x (i + (n+1))))

theorem expose_m : Measurable (expose (N := N) (quiet := quiet)) := by
  have pick : Measurable (fun u : Fly N quiet × Node N quiet => u.1 u.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  apply measurable_pi_lambda
  intro n
  have suffix : Measurable (fun x : Stream (Fly N quiet) => fun i => x (i+(n+1))) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  exact pick.comp ((measurable_pi_apply n).prodMk (state_m.comp suffix))

def predict : ℕ → Stream (Raw N) → Node N quiet
  | 0, _ => home
  | n+1, y => step (predict n (Tape.drop y)) (y 0)

theorem predict_m (n : ℕ) : Measurable (predict (N := N) (quiet := quiet) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun z : Node N quiet × Raw N => step z.1 z.2)).comp
      ((ih.comp Tape.drop_m).prodMk (measurable_pi_apply 0))

def estimate (y : Stream (Raw N)) : Node N quiet := settle home (fun n => predict n y)

theorem estimate_m : Measurable (estimate (N := N) (quiet := quiet)) :=
  settle_m home predict_m

theorem observe (quiet : R) : ∀ᵐ x ∂p.input quiet, estimate (expose x) = state x := by
  have h : 1 - ENNReal.ofReal ((1-p.η)/N) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (div_pos p.margin (Nat.cast_pos.mpr (NeZero.pos N)))).ne'
  have e := merge (p.table quiet) (fun _ => state) (fun n => predict n ∘ expose)
    (fun _ => state_m) (fun n => (predict_m n).comp expose_m) h (by
      intro n
      filter_upwards [p.evolve quiet] with x hx
      constructor
      · intro eq v
        change state (Tape.prepend (v,x)) = step (predict n (expose x)) (v (state x))
        rw [hx]
        exact congrArg (fun s => step s (v (state x))) eq
      · change p.table quiet {v | state (Tape.prepend (v,x)) ≠
          step (predict n (expose x)) (v (state x))} ≤ _
        simp only [hx]
        exact p.imitate (state x) (predict n (expose x)))
  filter_upwards [e] with x hx
  exact settle_eq _ (hx.mono (fun _ h' => h'.symm))

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The law at the cut is stationary under a fresh draw and the deterministic update. The coefficients are actual singleton probabilities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

def steady (quiet : R) := (p.input quiet).map state
instance steady_prob : IsProbabilityMeasure (p.steady quiet) :=
  Measure.isProbabilityMeasure_map state_m.aemeasurable

def mark (s : Node N quiet) := (p.steady quiet).real {s}

theorem mark_nn (s : Node N quiet) : 0 ≤ p.mark s := measureReal_nonneg

theorem mass (s : Node N quiet) : ENNReal.ofReal (p.mark s) = p.steady quiet {s} :=
  ofReal_measureReal

theorem expand (quiet : R) : p.steady quiet = atoms p.mark :=
  Measure.ext_of_singleton (fun i => (p.mass i).symm.trans (atoms_one _ _).symm)

theorem total (quiet : R) : HasSum (p.mark (quiet := quiet)) 1 := by
  have h : ∑' s : Node N quiet, ENNReal.ofReal (p.mark s) = 1 := by
    have eq := congrArg (fun M : Measure (Node N quiet) => M univ) (p.expand quiet)
    simpa only [atoms,blend_apply _ _ MeasurableSet.univ,measure_univ,mul_one] using eq.symm
  have small : Summable (p.mark (quiet := quiet)) := by
    have q := ENNReal.summable_toReal (h ▸ ENNReal.one_ne_top :
      (∑' s : Node N quiet, ENNReal.ofReal (p.mark s)) ≠ ∞)
    simpa only [ENNReal.toReal_ofReal (p.mark_nn _)] using q
  rw [←ENNReal.ofReal_tsum_of_nonneg p.mark_nn small,ENNReal.ofReal_eq_one] at h
  exact h ▸ small.hasSum

def transition (s : Node N quiet) := (p.roll s).map (step s)

instance transition_prob (s : Node N quiet) : IsProbabilityMeasure (p.transition s) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem steady_step (quiet : R) : p.steady quiet =
    ((p.steady quiet).prod (p.table quiet)).map (fun z => go z.1 z.2) := by
  have m : Measurable (fun z : Node N quiet × Fly N quiet => go z.1 z.2) :=
    go_m measurable_fst measurable_snd
  have e : (p.table quiet).prod (p.steady quiet) =
      ((p.table quiet).prod (p.input quiet)).map (Prod.map id state) := by
    rw [←Measure.map_prod_map _ _ measurable_id state_m,Measure.map_id]; rfl
  rw [←Measure.prod_swap (μ := p.table quiet),e,
    Measure.map_map measurable_swap (measurable_id.prodMap state_m),
    Measure.map_map m (measurable_swap.comp (measurable_id.prodMap state_m))]
  unfold steady
  conv_lhs => rw [input,←Tape.build,Measure.map_map state_m Tape.prepend_m]
  apply Measure.map_congr
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := p.table quiet)).ae (p.evolve quiet)] with z hz
  exact hz z.1

theorem steady_blend (quiet : R) : p.steady quiet = blend p.mark p.transition := by
  have m : Measurable (fun z : Node N quiet × Fly N quiet => go z.1 z.2) :=
    go_m measurable_fst measurable_snd
  rw [p.steady_step quiet]
  conv_lhs => rw [p.expand,atoms,blend_prod,blend_map _ _ m]
  congr 1
  funext s
  rw [Measure.dirac_prod,Measure.map_map m measurable_prodMk_left,transition,←p.table_at,
    Measure.map_map (measurable_of_countable (step s))
      (show Measurable (fun v : Fly N quiet => v s) from measurable_pi_apply _)]
  rfl

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The stationary law dominates the reserves. In particular every prescribed list can be loaded with positive mass. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

theorem average (quiet : R) (c : ℝ≥0∞) :
    ∑' s : Node N quiet, ENNReal.ofReal (p.mark s) * c = c := by
  rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg p.mark_nn
    (p.total _).summable,(p.total _).tsum_eq,ENNReal.ofReal_one,one_mul]

theorem home_step (s : Node N quiet) :
    ENNReal.ofReal (1-p.η) ≤ p.transition s {home} := by
  rw [transition,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have e : (safe s : Set (Raw N)) ⊆ step s ⁻¹' {home} := fun _ ha => (reset ha).2
  apply le_trans _ (measure_mono e)
  rw [roll,atoms_fin (fun a => (p.draw_pos _ a).le),p.draw_reset]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (p.risk_le s) _)

theorem home_lower : 1-p.η ≤ p.mark (home : Node N quiet) := by
  apply (ENNReal.ofReal_le_ofReal_iff (p.mark_nn _)).mp
  rw [p.mass,p.steady_blend,blend_apply _ _ (measurableSet_singleton _)]
  conv_lhs => rw [←p.average quiet (ENNReal.ofReal (1-p.η))]
  exact ENNReal.tsum_le_tsum (fun s => mul_le_mul_right (p.home_step s) _)

theorem step_lower (s : Node N quiet) (a : Raw N) :
    p.mark s * p.draw s a ≤ p.mark (step s a) := by
  apply (ENNReal.ofReal_le_ofReal_iff (p.mark_nn _)).mp
  rw [ENNReal.ofReal_mul (p.mark_nn _),p.mass (step s a),p.steady_blend,
    blend_apply _ _ (measurableSet_singleton _)]
  refine le_trans ?_ (ENNReal.le_tsum s)
  apply mul_le_mul_right
  rw [transition,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ←atoms_one (p.draw s) a]
  exact measure_mono (singleton_subset_iff.mpr rfl)

theorem reached (i : ℕ) : p.reserve i ≤ p.mark (.write i : Node N quiet) := by
  induction i with
  | zero => exact p.home_lower
  | succ i ih =>
    refine le_trans ?_ (p.step_lower (.write i : Node N quiet) (.inl 0))
    rw [p.advance (quiet := quiet),p.write_ctrl,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ih (div_nonneg (p.risk_pos _).le (by norm_num))

theorem funded (s : Node N quiet) : p.bound s ≤ p.mark s := by
  cases s with
  | write i => exact p.reached i
  | read w =>
    have h := p.step_lower (.write (number w) : Node N quiet) (.inl 1)
    rw [switch,load_list,p.write_ctrl] at h
    refine le_trans ?_ h
    rw [bound,p.advance (quiet := quiet),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (p.reached _) (div_nonneg (p.risk_pos _).le (by norm_num))

theorem mark_pos (s : Node N quiet) : 0 < p.mark s :=
  (p.bound_pos s).trans_le (p.funded s)

theorem mark_small (s : Node N quiet) : p.mark s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Independent bit extension. The invariant state and all raw decisions are insensitive to the bit distribution. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

structure Coin where
  weight : Bit → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

def Coin.law (b : Coin) := atoms b.weight

instance (b : Coin) : IsProbabilityMeasure b.law :=
  blend_prob (fun i => (b.positive i).le) (b.total ▸ hasSum_fintype b.weight)

namespace Plan
variable [NeZero N] {quiet : R} [Fintype R] (p : Plan N) (b : Coin)

abbrev Token (N : ℕ) [NeZero N] (quiet : R) := Fly N quiet × Bit

def offer (s : Node N quiet) (v : Token N quiet) : Offer N := (v.1 s,v.2)

omit [Fintype R] in
theorem offer_m (s : Node N quiet) : Measurable (offer s) :=
  ((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd

def seed (quiet : R) := (p.table quiet).prod b.law

instance seed_prob : IsProbabilityMeasure (p.seed b quiet) := by unfold seed; infer_instance

abbrev noise (quiet : R) := Tape.law (p.seed b quiet)

def tables (x : Stream (Token N quiet)) : Stream (Fly N quiet) := fun i => (x i).1

omit [Fintype R] in
theorem tables_m : Measurable (tables (N := N) (quiet := quiet)) :=
  measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i))

theorem tables_law (quiet : R) : MeasurePreserving tables (p.noise b quiet) (p.input quiet) := by
  refine ⟨tables_m,?_⟩
  have eq := Measure.infinitePi_map_pi (fun _ : ℕ => p.seed b quiet)
    (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  simpa only [seed,Measure.map_fst_prod,measure_univ,one_smul] using eq

def price (s : Node N quiet) (z : Offer N) := p.draw s z.1 * b.weight z.2

theorem price_pos (s : Node N quiet) (z : Offer N) : 0 < p.price b s z :=
  mul_pos (p.draw_pos _ _) (b.positive _)

theorem price_sum (s : Node N quiet) : ∑ z, p.price b s z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [price,←Finset.mul_sum,b.total,mul_one,p.draw_sum]

abbrev bid (s : Node N quiet) := atoms (p.price b s)

instance bid_prob (s : Node N quiet) : IsProbabilityMeasure (p.bid b s) :=
  blend_prob (fun i => (p.price_pos _ _ i).le) (p.price_sum b s ▸ hasSum_fintype (p.price b s))

theorem bid_eq (s : Node N quiet) : p.bid b s = (p.roll s).prod b.law := by
  refine Measure.ext_of_singleton (fun z => ?_)
  rw [bid,atoms_one,price,ENNReal.ofReal_mul (p.draw_pos _ _).le]
  have e : ({z} : Set (Offer N)) = {z.1} ×ˢ {z.2} := by ext w; simp [Prod.ext_iff]
  rw [e,Measure.prod_prod,roll,Coin.law,atoms_one,atoms_one]

theorem offer_law (s : Node N quiet) : (p.seed b quiet).map (offer s) = p.bid b s := by
  simpa only [seed,Prod.map_def,Measure.map_id,p.table_at,p.bid_eq] using
    (Measure.map_prod_map (p.table quiet) b.law (measurable_pi_apply s) measurable_id).symm

end Plan

end Record

end CutOverlaps.History.Tail
end
