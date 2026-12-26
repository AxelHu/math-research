import CutOverlaps.JunctionClipping
import CutOverlaps.JunctionSelection

/-! A single edge configuration both has enough flexible slots
and gives little probability to the forbidden event. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

def Redrawn (h : r ≤ n) (k : ℕ) (ε : ℝ) :=
  ∀ G : (Fin k → Word A n) → ℝ, UnitTest G →
    |(∫ x, G (blocks k n x) ∂p.μ) -
      (∫ x, redraw (source p n) (edge h) G (blocks k n x) ∂p.μ)| ≤ ε

theorem source_mean (F : Word A n → ℝ) :
    (∫ w, F w ∂source p n) = ∫ x, F (block 0 n x) ∂p.μ :=
  integral_map (measurable_block _ _).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable

theorem cheap {h : r ≤ n} (close : Redrawn p h k (1/16))
    {T : Set (Word A (k*n))} (small : (source p (k*n)).real T ≤ 1/8)
    {U : Set (Word A n)} (often : p.μ.real (failure U m k) ≤ 1/16) :
    ∃ w : Fin k → Word A n, m ≤ (slots U w).card ∧
      redraw (source p n) (edge h) (test (join ⁻¹' T)) w ≤ 1/4 := by
  let G := test (join ⁻¹' T)
  let H := redraw (source p n) (edge h) G
  let F := H ∘ blocks k n
  let J := test (failure U m k)
  have g : UnitTest G := unit_test _
  have eq : (∫ x, G (blocks k n x) ∂p.μ) = (source p (k*n)).real T := by
    rw [←test_mean,source_mean]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [G,test,indicator,blocks_join]
  have hf : UnitTest F := fun _ => redraw_unit _ _ g _
  have fi : Integrable F p.μ := Bridge.unit_int
    ((measurable_of_countable H).comp (blocks_m _ _))
    (fun x => (abs_of_nonneg (hf x).1).le.trans (hf x).2)
  have ji : Integrable J p.μ := (integrable_const (1:ℝ)).indicator (failure_m _ _ _)
  have je : (∫ x, J x ∂p.μ) = p.μ.real (failure U m k) :=
    integral_indicator_one (failure_m _ _ _)
  have e := (abs_le.mp (close G g)).1
  rw [eq] at e
  change -(1/16) ≤ (source p (k*n)).real T - (∫ x, F x ∂p.μ) at e
  obtain ⟨x,hx⟩ := exists_le_integral (fi.add ji)
  simp only [Pi.add_apply] at hx
  rw [integral_add fi ji,je] at hx
  have u : F x + J x ≤ 1/4 := by linarith only [small,e,often,hx]
  refine ⟨blocks k n x,?_,(le_add_of_nonneg_right ((unit_test (failure U m k)) x).1).trans u⟩
  by_contra! bad
  have v : x ∈ failure U m k := bad
  have j : J x = 1 := by simp [J,test,v]
  linarith only [u,j,(hf x).1]

end CutOverlaps.History.Junction.Layer
end

/-! View the first word from the end of that word. This puts the
first junction at time zero for both the original and the spliced
law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open Bridge
variable {f : Word A r → Word A r → ℝ}

def across (k n : ℕ) (x : Path A) : Fin (k+1) → Word A n :=
  Fin.cons (collar n x).1 (blocks k n x)

theorem across_m (k n : ℕ) : Measurable (across (A := A) k n) :=
  (measurable_of_countable (fun z : Word A n × (Fin k → Word A n) => (Fin.cons z.1 z.2 : Fin (k+1) → Word A n))).comp
    ((collar_m n).fst.prodMk (blocks_m _ _))

theorem previous_mean (F : Word A n → ℝ) :
    (∫ x, F (collar n x).1 ∂p.μ) = ∫ a, F a ∂source p n := by
  rw [source_mean]
  have h := integral_map (μ := p.μ) (p.moves_back n).measurable.aemeasurable
    (((measurable_of_countable F).comp (measurable_block 0 n)).aestronglyMeasurable)
  rw [(p.moves_back n).map_eq] at h
  exact h.symm

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem across_shift (k n : ℕ) (x : Path A) :
    across k n (shift n x) = blocks (k+1) n x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    funext j
    simp [across,collar,blocks,block,shift]
  | succ i =>
    funext j
    simp only [across,Fin.cons_succ,blocks,block,shift,Fin.val_succ]
    congr 1
    push_cast
    ring

theorem across_mean (G : (Fin (k+1) → Word A n) → ℝ) :
    (∫ x, G (across k n x) ∂p.μ) = ∫ x, G (blocks (k+1) n x) ∂p.μ := by
  have h := integral_map (μ := p.μ) (p.moves n).measurable.aemeasurable
    (((measurable_of_countable G).comp (across_m k n)).aestronglyMeasurable)
  rw [(p.moves n).map_eq] at h
  simpa only [Function.comp_apply,across_shift] using h

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A]

theorem across_splice (k n : ℕ) (x y : Path A) :
    across k n (splice 0 (x,y)) = Fin.cons (collar n x).1 (blocks k n y) := by
  unfold across
  rw [collar_splice]
  have h : blocks k n (splice 0 (x,y)) = blocks k n y := by
    funext i j
    simp only [blocks,block,splice,if_neg (show ¬ (↑(i.val*n:ℕ):ℤ)+j.val < 0 by omega)]
  rw [h]

theorem edge_previous (h : r ≤ n) (x : Path A) :
    (edge h (collar n x).1).2 = (collar r x).1 := by
  funext i
  simp only [edge,collar,block,shift]
  congr 1
  omega

theorem edge_following (h : r ≤ n) (k : ℕ) (x : Path A) :
    (edge h (blocks (k+1) n x 0)).1 = (collar r x).2 := by
  funext i
  simp [edge,blocks,collar,block]

end CutOverlaps.History.Junction.Layer
end

/-! A single stationary block already has the required law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

omit [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem blocks_one (n : ℕ) (x : Path A) :
    blocks 1 n x = fun _ => block 0 n x := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [blocks]

theorem one (h : r ≤ n) : Redrawn p h 1 0 := by
  intro G g
  let μ := source p n
  let B := edge (A := A) h
  let F : Word A n → ℝ := fun a => G (fun _ => a)
  let H a := ∫ b, F b ∂draw μ B a
  have f : UnitTest F := fun _ => g _
  have av : UnitTest H := fun _ => f.mean _
  have eq (a) : redraw μ B G (fun _ => a) = H a := by
    unfold redraw lottery
    rw [pi_head _ g]
    have z (b : Word A n) (y : Fin 0 → Word A n) : G (Fin.cons b y) = F b := by
      unfold F
      congr 1
      funext i
      rw [show i = 0 from Fin.ext (by simp),Fin.cons_zero]
    simp only [z,integral_const,probReal_univ,one_smul]
    rfl
  simp only [blocks_one]
  change |(∫ x, F (block 0 n x) ∂p.μ) -
    (∫ x, redraw μ B G (fun _ => block 0 n x) ∂p.μ)| ≤ 0
  simp only [eq]
  rw [←source_mean,←source_mean]
  have e : (∫ a, H a ∂μ) = ∫ a, F a ∂μ :=
    tower μ B F (f.integrable μ) (av.integrable μ)
  rw [show (∫ a, H a ∂source p n) = ∫ a, F a ∂source p n from e,sub_self,abs_zero]

end CutOverlaps.History.Junction.Layer
end

/-! Propagate an avoidance statement. Redrawing is charged only
against the original source, then independently selected trials
are conditioned on avoiding the forbidden event. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open CutOverlaps.Dictionary.MetricCode

theorem propagate (pn : 0 < n) (pk : 0 < k) {h : r ≤ n}
    (close : Redrawn p h k (1/16)) (pt : 0 < t) (st : t/2 ≤ 1)
    (budget : ∀ b ≥ m, (2:ℝ)^l * Offer.decay (t/2) ^ b ≤ 1/4)
    (enough : Plenty p (t/2) m k n) (yes : Rich p r n t P)
    (next : Advances P Q l) : Rich p r (k*n) (1/8) Q := by
  intro T small
  let U := eligible p h (t/2) P
  have ok := enough U (available p h pt yes).le
  obtain ⟨w,many,low⟩ := cheap p close small ok
  let q := fun i => draw (source p n) (edge h) (w i)
  let R := request r P n
  have flexible : ∀ i ∈ slots U w, Flexible (q i) (t/2) R := by
    intro i hi
    exact ready_draw (source p n) (edge h) (half_pos pt).le (Finset.mem_filter.mp hi).2
  obtain ⟨y,V,fy,v,plain,card,price⟩ := seats R (half_pos pt) st
    (fun _ => inferInstance) flexible (unit_test (join ⁻¹' T)) low (budget _ many)
  haveI : ∀ i, IsProbabilityMeasure (y i) := fun i => (fy i).1
  have le : ((Measure.pi y).map join).real T ≤ 1/2 := by
    rw [test_mean] at price
    rwa [measureReal_def,Measure.map_apply (measurable_of_countable _) (measurable _)]
  have e : ∀ i, Good r (y i) := by
    intro i
    by_cases a : i ∈ V
    · exact (v i a).1
    obtain ⟨x,hx⟩ := plain i a
    rw [hx]
    exact Good.dirac h x
  obtain ⟨z,fz,cap,avoid⟩ := trim ((FiniteLaw.pi fy).map join) le
  exact ⟨z,fz,Good.outer pk fy e cap,
    next pn pk y V fy (fun i hi => (v i hi).2) plain card z fz cap,avoid⟩

end CutOverlaps.History.Junction.Layer
end

/-! Local reverse weights at a junction of two whole blocks.
Only the suffix before it and the prefix after it are used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open Bridge
variable {f : Word A r → Word A r → ℝ}

variable (nn : ∀ u v, 0 ≤ f u v)
variable (rows : ∀ v, (∫ x, f (collar r x).1 v ∂p.μ) = 1)
variable {G : (Fin (k+1+1) → Word A n) → ℝ}

def cutWeight (f : Word A r → Word A r → ℝ)
    (a : Word A r × Word A r) (w : Fin (k+1) → Word A r × Word A r) :=
  f a.2 (w 0).1

include rows in
theorem cut_row (h : r ≤ n) (v : Fin (k+1) → Word A r × Word A r) :
    (∫ a, cutWeight f (edge h a) v ∂source p n) = 1 := by
  rw [←previous_mean]
  simp only [cutWeight,edge_previous]
  exact rows _

include rows nn in
theorem split_int : Integrable
    (fun z : Path A × Path A => f (collar r z.1).1 (collar r z.2).2)
    (p.μ.prod p.μ) := by
  have m : Measurable (fun z : Path A × Path A => f (collar r z.1).1 (collar r z.2).2) :=
    (measurable_of_countable (Function.uncurry f)).comp
      (((collar_m _).fst.comp measurable_fst).prodMk ((collar_m _).snd.comp measurable_snd))
  apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun y => integrable_one p.μ (rows (collar r y).2)),?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (nn _ _),rows]
  exact integrable_const _

include rows nn in
theorem spliced_mean (h : r ≤ n) (g : UnitTest G) :
    (∫ x, f (collar r x).1 (collar r x).2 * G (across (k+1) n x) ∂joint p.μ 0) =
    ∫ x, strip (source p n) (edge h) (cutWeight f) G (blocks (k+1) n x) ∂p.μ := by
  have m := (measurable_of_countable G).comp (across_m (k+1) n)
  have c := (measurable_of_countable (Function.uncurry f)).comp (collar_m r)
  let L := fun z : Path A × Path A => G (across (k+1) n (splice 0 z))
  have i := (split_int p nn rows).mul_bdd (c := 1) (g := L)
    (m.comp (measurable_splice 0)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (g _).1]
      exact (g _).2)
  change (∫ x, (Function.uncurry f ∘ collar r) x * (G ∘ across (k+1) n) x
    ∂(p.μ.prod p.μ).map (splice 0)) = _
  rw [integral_map (measurable_splice _).aemeasurable (c.mul m).aestronglyMeasurable]
  have eq (z : Path A × Path A) := collar_splice (r := r) z.1 z.2
  simp only [Prod.mk.eta] at eq
  simp only [Function.comp_apply,Function.uncurry,eq]
  change (∫ z, f (collar r z.1).1 (collar r z.2).2 * L z ∂p.μ.prod p.μ) = _
  rw [integral_prod_symm _ i]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [strip]
  rw [←previous_mean]
  simp only [L,across_splice,cutWeight,Function.comp_apply,edge_previous,edge_following]

end CutOverlaps.History.Junction.Layer
end

/-! When one more word is added, the original and redrawn tests
each cost one local approximation. Their stripped versions are
the same test before and after redrawing on the shorter string. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open Bridge
variable {f : Word A r → Word A r → ℝ}

structure Local (f : Word A r → Word A r → ℝ) (ε : ℝ) : Prop where
  nn : ∀ u v, 0 ≤ f u v
  rows : ∀ v, (∫ x, f (collar r x).1 v ∂p.μ) = 1
  approx : ∀ F : Path A → ℝ, Measurable F → UnitTest F →
    |(∫ x, F x ∂p.μ) - (∫ x, f (collar r x).1 (collar r x).2 * F x ∂joint p.μ 0)| ≤ ε

theorem single_cut (h : r ≤ n) (q : Local p f ε)
    {G : (Fin (k+1+1) → Word A n) → ℝ} (g : UnitTest G) :
    |(∫ x, G (blocks (k+1+1) n x) ∂p.μ) -
      (∫ x, strip (source p n) (edge h) (cutWeight f) G (blocks (k+1) n x) ∂p.μ)| ≤ ε := by
  rw [←across_mean,←spliced_mean p q.nn q.rows h g]
  exact q.approx _ ((measurable_of_countable G).comp (across_m _ _)) (fun _ => g _)

theorem redraw_error (h : r ≤ n) (q : Local p f ε) (k : ℕ) :
    Redrawn p h (k+1) (k*(2*ε)) := by
  induction k with
  | zero => simpa using one p h
  | succ k ih =>
    intro G g
    have main := single_cut p h q g
    have other := single_cut p h q (redraw_unit (source p n) (edge h) g)
    have rr := cut_row (k := k) p q.rows h
    rw [strip_redraw _ _ rr g] at other
    have u := strip_unit (H := cutWeight (k := k) f) (source p n) (edge h) (fun _ _ => q.nn _ _) rr g
    have z := ih _ u
    rw [Nat.cast_succ]
    rw [abs_le] at main other z ⊢
    constructor <;> linarith only [main.1,main.2,other.1,other.2,z.1,z.2]

theorem uniform_redraw (k : ℕ) (pe : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ n (h : r ≤ n), Redrawn p h (k+1) ε := by
  let δ := ε / (2*((k:ℝ)+1))
  have pd : 0 < δ := by unfold δ; positivity
  have sm : (k:ℝ)*(2*δ) ≤ ε := by
    unfold δ
    have e : 0 < (k:ℝ)+1 := by positivity
    field_simp
    linarith
  filter_upwards [Bridge.local_density p pd] with r hr
  obtain ⟨f,nn,rows,close⟩ := hr
  have q : Local p f δ := ⟨nn,rows,close⟩
  exact fun _ h G g => (redraw_error p h q k G g).trans sm

end CutOverlaps.History.Junction.Layer
end

/-! One choice of scale, one collar width and one seed length
work at all depths. No junction pays an extra spacer word. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open CutOverlaps.Dictionary.MetricCode

omit [Countable A] [MeasurableSingletonClass A] in
theorem Rich.mono (h : Rich p r n t P) (le : s ≤ t) : Rich p r n s P :=
  fun T u => h T (u.trans le)

theorem scales (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    {P : ℕ → Property A} {l : ℕ} (seed : Seed p (P 0))
    (next : ∀ j, Advances (P j) (P (j+1)) l) :
    ∃ k n r : ℕ, 2 ≤ k ∧ 0 < n ∧ 2*r ≤ n ∧
      ∀ j, Rich p r (k^(j+1)*n) (1/8) (P (j+1)) := by
  obtain ⟨a,pa,start⟩ := seed
  let t := min a (1/8)
  have pt : 0 < t := lt_min pa (by norm_num)
  have st : t/2 ≤ 1 := by linarith only [show t ≤ 1/8 from min_le_right _ _]
  obtain ⟨m,bd⟩ := Offer.budget (half_pos pt) st l
  obtain ⟨k,pk,short⟩ := plan p tr pos (half_pos pt) st (Nat.succ_pos m)
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨d,hs⟩ := eventually_atTop.1 short
    obtain ⟨r,hr,dr⟩ :=
      ((uniform_redraw p k (by norm_num : (0:ℝ) < 1/16)).and
        (eventually_ge_atTop d)).exists
    obtain ⟨n,width,pn,initial⟩ := start r
    have step {b j : ℕ} (pb : 0 < b) (rb : r ≤ b) (yes : Rich p r b t (P j)) :
        Rich p r ((k+1)*b) (1/8) (P (j+1)) :=
      propagate p pb (Nat.succ_pos k) (hr b rb) pt st
        (fun c hc => bd c (Nat.le_of_succ_le hc)) (hs _ (dr.trans rb)) yes (next j)
    refine ⟨k+1,n,r,pk,pn,width,?_⟩
    intro j
    induction j with
    | zero =>
      rw [pow_one]
      exact step pn (by omega) (Rich.mono p initial (min_le_left _ _))
    | succ j ih =>
      rw [pow_succ',Nat.mul_assoc]
      have big : n ≤ (k+1)^(j+1)*n := Nat.le_mul_of_pos_left n (by positivity)
      exact step (pn.trans_le big) (by omega) (Rich.mono p ih (min_le_right _ _))

end CutOverlaps.History.Junction.Layer
end

/-! Countable stationary sources with a dominated reverse cut
and trivial common readout. The trials are finite and the
successive lengths form an exact geometric progression. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

theorem geometric (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    {P : ℕ → Property A} {l : ℕ} (seed : Seed p (P 0))
    (next : ∀ j, Advances (P j) (P (j+1)) l) :
    ∃ k n : ℕ, 2 ≤ k ∧ 0 < n ∧ ∀ j,
      Nonempty (Ensemble p (k^(j+1)*n) (P (j+1))) := by
  obtain ⟨k,n,_,big,pn,_,yes⟩ := scales p tr pos seed next
  exact ⟨k,n,big,pn,fun j => extract p (yes j)⟩

theorem realize (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    {P : ℕ → Property A} {l : ℕ} (seed : Seed p (P 0))
    (next : ∀ j, Advances (P j) (P (j+1)) l) :
    ∃ (b : ℕ → ℕ) (C : ℕ), 2 ≤ C ∧ (∀ j, 0 < b j ∧ b j ≤ C^(j+1)) ∧
      ∀ j, Nonempty (Ensemble p (b j) (P (j+1))) := by
  obtain ⟨k,n,big,pn,yes⟩ := geometric p tr pos seed next
  refine ⟨fun j => k^(j+1)*n,k*n,big.trans (Nat.le_mul_of_pos_right _ pn),?_,yes⟩
  intro j
  have pk : 0 < k := by omega
  refine ⟨by positivity,?_⟩
  rw [mul_pow,pow_succ n]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

end CutOverlaps.History.Junction.Layer
end
