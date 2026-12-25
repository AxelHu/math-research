import CutOverlaps.PairSliceOrdinary
import CutOverlaps.RotationPosterior

/-! A superlinear number of accurate bits at induction step j already
suffices to settle every logarithmic angle test of the source. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def superlinear (e : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ j : ℕ in atTop, d * (j+1) ≤ e j

theorem fits_of_superlinear {e : ℕ → ℕ} (fast : superlinear e) {C : ℕ} (big : 2 ≤ C) (l : ℕ) {D : ℝ} (pd : 0 < D) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ Rhythm.rangeAt D m →
      period (e (index C l m)) ≤ period (3*h) * period (3*h) := by
  obtain ⟨B,le⟩ := window big l pd
  obtain ⟨d,hd⟩ := exists_nat_gt (6*B)
  filter_upwards [(later big l).eventually (fast d),eventually_gt_atTop 0]
    with m large pos
  intro h low
  have hi := low.trans (le m pos)
  have grow := mul_le_mul_of_nonneg_right hd.le
    (show 0 ≤ (index C l m : ℝ)+1 by positivity)
  rw [← Orbit.mesh]
  apply tolerance_anti
  have hj : (d:ℝ) * ((index C l m:ℝ)+1) ≤ e (index C l m) := by exact_mod_cast large
  push_cast
  linarith only [hi,grow,hj]

def schedule (s : A → RatioMark K) (M : Set (Turn K)) (B : ℝ) :=
  ∃ (e : ℕ → ℕ) (P : ℕ → Property A) (d l n : ℕ) (q : Word A n → ℝ),
    superlinear e ∧ law q ∧ P 0 n q ∧ (∀ j, advances (P j) (P (j+1)) d) ∧
    ∀ j, smooths s M (P (j+1)) l B (period (e j))

theorem compare_of_schedule (hp : p.Positive)
    (input : schedule s (CompactTurn.kernel s : Set (Turn K)) (2*Probe.size K)) :
    Nearby.Comparison p s := by
  obtain ⟨e,P,d,l,n,q,fast,prob,ok,next,smooth⟩ := input
  obtain ⟨b,C,big,le,ens⟩ := realize p hp next prob ok
  have all := fun j => stage_of_smooth p (smooth j) (ens j).some
  obtain ⟨u,ctl,valid⟩ := stage_draw p (η := fun j => period (e j)) all
  have condition : Rhythm.Steady s ⊥ (CompactTurn.kernel s : Set (Turn K))
      (fun m => draw p (u (index C l m))) := by
    intro D pd
    filter_upwards [fit big l le,fits_of_superlinear fast big l pd] with m bound price
    exact fun h low => draw_stable p (valid _).2 bound (price h low)
  haveI : ∀ j, IsProbabilityMeasure (draw p (u (index C l j))) :=
    fun _ => draw_prob p (valid _).1
  exact CompactTurn.comparison p (ctl.reindex (later big l)) condition

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A sequence of radii for which each step admits smoothing and the
number of accurate bits per step tends to infinity. The cutoff for
any one gain can be arbitrarily small. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace Pool
open Orbit CompactTurn Cone

private def total (b : ℕ → ℕ) (j : ℕ) := ∑ i ∈ Finset.range j, b i

private theorem grow {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Offer.superlinear (fun j => total b (j+1)) := by
  intro d
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually (eventually_ge_atTop (2*d)))
  have slope (n : ℕ) (hn : N ≤ n) : 2*d*(n-N) ≤ total b n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [show n+1-N = n-N+1 by omega, Nat.mul_succ]
      exact (Nat.add_le_add ih (hN n hn)).trans_eq (Finset.sum_range_succ b n).symm
  filter_upwards [eventually_ge_atTop (2*N)] with j hj
  refine le_trans ?_ (slope (j+1) (by omega))
  rw [mul_comm 2 d,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem choice_of_gain (a : ℕ → ℝ) (pos : ∀ n, 0 < a n)
    {r : ℝ} (pr : 0 < r) (le : r ≤ a 0) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ j, 2 ≤ b j ∧
      r * period j ≤ a (b j - 2) := by
  let P (j k : ℕ) := r * period j ≤ a k
  let k (j : ℕ) := Nat.findGreatest (P j) j
  refine ⟨fun j => k j + 2,?_,fun j => ⟨Nat.le_add_left _ _,?_⟩⟩
  · have hz : Tendsto (fun j => r * period j) atTop (𝓝 0) := by
      simp only [period,tolerance_nat]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d,hz.eventually (gt_mem_nhds (pos d))] with j dj ok
    exact (Nat.le_findGreatest (P := P j) dj (le_of_lt ok)).trans (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel]
  by_cases h : k j = 0
  · rw [h]
    exact (mul_le_of_le_one_right pr.le (Orbit.small j)).trans le
  exact Nat.findGreatest_of_ne_zero (P := P j) rfl h

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem diagonal (input : Sieve.Input μ) {B : ℝ} (pb : 0 < B) :
    ∃ (r : ℕ → ℝ) (e : ℕ → ℕ), Offer.superlinear e ∧
      (∀ j, 0 < r j) ∧ (∀ j, Good μ (r j) (r (j+1))) ∧
      ∀ j, 4 * r (j+2) * B ≤ period (e j) := by
  have small (n : ℕ) : period (n+2) ≤ 1/4 := by
    rw [Orbit.mesh, show period 2 = 1/4 by rw [period,tolerance_nat]; norm_num]
    exact mul_le_of_le_one_left (by norm_num) (Orbit.small n)
  choose a pa good using fun n => gain input (period_pos _) (small n)
  let R := min (a 0) (1/(4*B))
  have pr : 0 < R := lt_min (pa _) (by positivity)
  obtain ⟨b,hb,step⟩ := choice_of_gain a pa pr (min_le_left _ _)
  have low (j : ℕ) : j ≤ total b j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have up := (step j).1
      rw [show total b (j+1) = total b j + b j from Finset.sum_range_succ _ _]
      omega
  refine ⟨fun j => R * period (total b j),_,grow hb,
    fun j => mul_pos pr (period_pos _),fun j => ?_,fun j => ?_⟩
  · obtain ⟨lo,ok⟩ := step j
    have bound := (mul_le_mul_of_nonneg_left
      (tolerance_anti (Nat.cast_le.mpr (low j))) pr.le).trans ok
    have hit := good (b j - 2) _ (mul_pos pr (period_pos _)) bound
    rw [Nat.sub_add_cancel lo] at hit
    dsimp only
    rw [show total b (j+1) = total b j + b j from Finset.sum_range_succ _ _,Orbit.mesh]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hit
  · have cap := (le_div_iff₀ (by positivity : (0:ℝ) < 4*B)).mp
      (show R ≤ 1/(4*B) from min_le_right _ _)
    have shrink : period (total b (j+2)) ≤ period (total b (j+1)) := by
      rw [show total b (j+2) = total b (j+1) + b (j+1) from Finset.sum_range_succ _ _]
      exact Book.smaller _ _
    apply le_trans _ shrink
    linarith only [mul_le_mul_of_nonneg_right cap (period_pos (total b (j+2))).le]

end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! The scalar and the right coset are fixed on the support of a word
law. Move the right factor past the next random rotation by conjugation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

theorem unit_mul (a b : RatioMark K) :
    (a*b).unitaryPart = a.unitaryPart * b.unitaryPart :=
  DFunLike.ext _ _ (fun x => compose_unitary _ _ x)

theorem unit_one : (1 : RatioMark K).unitaryPart = 1 :=
  DFunLike.ext _ _ (fun x => unitary_id x)

theorem word_mem (s : A → RatioMark K) (w : Word A n) :
    (readWord s w).unitaryPart ∈ hull s := by
  rw [readWord,Shuffle.turn]
  exact Shuffle.rotation_mem _ _

theorem read_append (s : A → RatioMark K) (u : Word A n) (v : Word A m) :
    readWord s (Fin.append u v) = readWord s u * readWord s v := by
  simp only [readWord,Shuffle.mark,List.ofFn_fin_append,List.map_append,List.prod_append]

def twist {U : Turn K} (hu : U ∈ hull s) :
    CompactTurn.kernel s →* CompactTurn.kernel s :=
  ((MulAut.conj U).toMonoidHom.comp (CompactTurn.kernel s).subtype).codRestrict
    (CompactTurn.kernel s) fun g => Shuffle.conjugate hu g.property

theorem twist_iso {U : Turn K} (hu : U ∈ hull s) :
    Isometry (twist hu) := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  change Rotor.gap (U*x.val*U⁻¹) (U*y.val*U⁻¹) = Rotor.gap x.val y.val
  rw [Rotor.right,Rotor.left]

theorem twist_onto {U : Turn K} (hu : U ∈ hull s) :
    Function.Surjective (twist hu) := by
  intro y
  refine ⟨twist ((hull s).inv_mem hu) y, Subtype.ext ?_⟩
  change U*(U⁻¹*y.val*(U⁻¹)⁻¹)*U⁻¹ = y.val
  group

variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}

variable [Fintype X]

def support (q : X → ℝ) (f : X → RatioMark K)
    (d : ℝ) (U : Turn K) (p : X → CompactTurn.kernel s) : Prop :=
  ∀ x, q x ≠ 0 → (f x).ratio = d ∧ (f x).unitaryPart = (p x).val * U

def label (μ : Measure (CompactTurn.kernel s)) (r : ℝ) (q : X → ℝ)
    (f : X → RatioMark K) : Prop :=
  ∃ (d : ℝ) (U : Turn K) (p : X → CompactTurn.kernel s),
    U ∈ hull s ∧ support q f d U p ∧ Spread μ r q p

def slot (μ : Measure (CompactTurn.kernel s)) (r : ℝ) (q : X → ℝ)
    (f : X → RatioMark K) (flag : Prop) : Prop :=
  ∀ L ∈ hull s, ∃ (d : ℝ) (U : Turn K) (p : X → CompactTurn.kernel s),
    U ∈ hull s ∧ (flag → Spread μ r q p) ∧
    ∀ x, q x ≠ 0 → (f x).ratio = d ∧ L * (f x).unitaryPart = (p x).val * U

variable {f : X → RatioMark K} {q : X → ℝ}

theorem fixed {flag : Prop} (no : ¬flag) (x : X)
    (mem : (f x).unitaryPart ∈ hull s) : slot μ r (Offer.point x) f flag := by
  intro L hl
  refine ⟨(f x).ratio,L*(f x).unitaryPart,fun _ => 1,(hull s).mul_mem hl mem,
    fun h => False.elim (no h),?_⟩
  intro y ny
  have e : x = y := by simpa [Offer.point] using ny
  subst y
  exact ⟨rfl,(one_mul _).symm⟩

theorem slot.frame {flag : Prop} (h : slot μ r q f flag) {a b : RatioMark K}
    (ha : a.unitaryPart ∈ hull s) (hb : b.unitaryPart ∈ hull s) :
    slot μ r q (fun x => a * f x * b) flag := by
  intro L hl
  obtain ⟨d,U,p,hu,ok,live⟩ := h _ ((hull s).mul_mem hl ha)
  refine ⟨a.ratio*d*b.ratio,U*b.unitaryPart,p,(hull s).mul_mem hu hb,ok,fun x nz => ⟨?_,?_⟩⟩
  · change a.ratio*(f x).ratio*b.ratio = _
    rw [(live x nz).1]
  rw [unit_mul,unit_mul,← mul_assoc,← mul_assoc,(live x nz).2,mul_assoc]

variable [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure]

theorem label.slot (h : label μ r q f) (flag : Prop) : slot μ r q f flag := by
  obtain ⟨d,U,p,hu,ok,spread⟩ := h
  intro L hl
  refine ⟨d,L*U,twist hl ∘ p,(hull s).mul_mem hl hu,
    fun _ => spread.turn _ (twist_iso hl) (twist_onto hl),fun x nz => ⟨(ok x nz).1,?_⟩⟩
  rw [(ok x nz).2]
  change L*((p x).val*U) = L*(p x).val*L⁻¹*(L*U)
  group

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! A sufficiently fine finite net supports a word law with bounded
double-kernel density. Choose a measurable cell at every Haar point. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace Cone
open Offer Sieve Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable {I : Type*} [Fintype I] {r : ℝ}

omit [Group Γ] [IsTopologicalGroup Γ] [Bi Γ] [CompactSpace Γ] in
private theorem select_net [MeasurableSpace I] (p : I → Γ) (δ : ℝ)
    (cover : ∀ x : Γ, ∃ i, dist x (p i) < δ) [Nonempty Γ] :
    ∃ f : Γ → I, Measurable f ∧ ∀ x, dist x (p (f x)) < δ := by
  haveI : Nonempty I := (cover (Classical.arbitrary Γ)).nonempty
  obtain ⟨g,hg⟩ := exists_surjective_nat I
  let P (n : ℕ) (x : Γ) := dist x (p (g n)) < δ
  have h (x : Γ) : ∃ n, P n x := by
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨n,rfl⟩ := hg i
    exact ⟨n,hi⟩
  exact ⟨fun x => g (Nat.find (h x)),Measurable.find
    (f := fun n _ => g n) (p := P) (fun n => measurable_const)
    (fun n => (Metric.isOpen_ball (x := p (g n)) (ε := δ)).measurableSet) h,
    fun x => Nat.find_spec (h x)⟩

theorem net_spread (pr : 0 < r) (p : I → Γ)
    (cover : ∀ x : Γ, ∃ i, dist x (p i) < r * weight μ r) :
    ∃ q, Spread μ r q p := by
  letI : MeasurableSpace I := ⊤
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  obtain ⟨f,hf,close⟩ := select_net p _ cover
  let ν := μ.map f
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  let q (i : I) := ν.real {i}
  have avg (F : I → ℝ) : mean q F = ∫ x, F (f x) ∂μ := by
    have int : Integrable F ν := Integrable.of_finite
    rw [← integral_map hf.aemeasurable int.aestronglyMeasurable,integral_fintype int]
    rfl
  refine ⟨q,⟨fun _ => measureReal_nonneg,?_⟩,fun y => ?_⟩
  · simpa [mean] using avg (fun _ => 1)
  rw [broad,avg]
  have dens := double_density μ r y
  have aux := integ μ dens.cont
  have integLeft : Integrable (fun x => double μ r (p (f x)) y) μ :=
    (integrable_map_measure (g := fun i => double μ r (p i) y)
      Integrable.of_finite.aestronglyMeasurable hf.aemeasurable).mp Integrable.of_finite
  have le (x : Γ) : double μ r (p (f x)) y ≤ double μ r y x + 1 := by
    rw [double_symm μ r _ y,add_comm,←sub_le_iff_le_add]
    refine (double_cost μ pr y (p (f x)) x).trans ?_
    rw [dist_comm]
    apply (div_le_iff₀ (weight_pos μ r)).mpr
    rw [one_mul,div_le_iff₀ pr,mul_comm]
    exact (close x).le
  have cmp := integral_mono integLeft (aux.add (integrable_const (1:ℝ))) le
  simp only [Pi.add_apply] at cmp
  rw [integral_add aux (integrable_const (1:ℝ)),dens.mean, integral_const,
    probReal_univ,one_smul] at cmp
  exact cmp.trans (by norm_num)

end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! Ordered products with a prescribed subset of spread factors. The
base coset passed to the next slot depends only on earlier labels. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

def compose (f : Fin k → X → RatioMark K) (w : Fin k → X) :=
  (List.ofFn (fun i => f i (w i))).prod

theorem compose_pack (s : A → RatioMark K) (w : Run A n k) :
    readRun s w = compose (fun _ => readWord s) w := by
  induction k with
  | zero => simp [readRun,readWord,Shuffle.mark,Bind.size,compose]
  | succ k ih =>
    change readWord s (pack A n (k+1) w) = _
    rw [pack_succ]
    refine (read_append s (w 0) (pack A n k (Fin.tail w))).trans ?_
    change readWord s (w 0) * readRun s (Fin.tail w) = _
    rw [ih,compose,compose,List.ofFn_succ,List.prod_cons]
    rfl

theorem compose_edges (s : A → RatioMark K) (E : Fin k → Edge A m) (w : Run A n k) :
    readWord s (Offer.word E w) =
      compose (fun i x => readWord s (E i).1 * readWord s x * readWord s (E i).2) w := by
  change readRun s (frames A k n m (E,w)) = _
  rw [compose_pack]
  simp only [compose,frames_eq,put_eq]
  congr 2
  funext i
  exact (read_append s (Fin.append (E i).1 (w i)) (E i).2).trans
    (congrArg (· * readWord s (E i).2) (read_append s (E i).1 (w i)))

variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}

variable [Fintype X]

theorem move (f : Fin k → X → RatioMark K) (q : Fin k → X → ℝ)
    (flag : Fin k → Prop) (ok : ∀ i, slot μ r (q i) (f i) (flag i))
    (L : Turn K) (hl : L ∈ hull s) :
    ∃ (d : ℝ) (U : Turn K) (p : Fin k → X → CompactTurn.kernel s),
      U ∈ hull s ∧ (∀ i, flag i → Spread μ r (q i) (p i)) ∧
      ∀ w, (∀ i, q i (w i) ≠ 0) → (compose f w).ratio = d ∧
        L * (compose f w).unitaryPart = (Pool.read p w).val * U := by
  induction k generalizing L with
  | zero =>
    refine ⟨1,L,fun _ _ => 1,hl,fun i => Fin.elim0 i,fun w _ => ?_⟩
    simp only [compose,Pool.read,List.ofFn_zero,List.prod_nil,unit_one,
      Subgroup.coe_one,mul_one,one_mul]
    exact ⟨rfl,trivial⟩
  | succ k ih =>
    obtain ⟨a,R,x,hR,hx,head⟩ := ok 0 L hl
    obtain ⟨d,U,p,hu,spread,tail⟩ := ih (Fin.tail f) (Fin.tail q) (Fin.tail flag)
      (fun i => ok i.succ) R hR
    refine ⟨a*d,U,Fin.cons x p,hu,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact hx
      | succ i => rw [Fin.cons_succ]; exact spread i
    intro w live
    obtain ⟨h1,h2⟩ := head _ (live 0)
    obtain ⟨t1,t2⟩ := tail (Fin.tail w) (fun i => live i.succ)
    have eq : compose f w = f 0 (w 0) * compose (Fin.tail f) (Fin.tail w) := by
      rw [compose,List.ofFn_succ,List.prod_cons]; rfl
    have read : Pool.read (Fin.cons x p) w = x (w 0) * Pool.read p (Fin.tail w) := by
      simpa only [Fin.cons_self_tail,Fin.cons_zero,Fin.cons_succ] using
        Pool.read_cons (Fin.cons x p) (w 0) (Fin.tail w)
    rw [eq,read,unit_mul,←mul_assoc,h2,mul_assoc (x _).val,t2,Subgroup.coe_mul,
      mul_assoc (x _).val]
    exact ⟨congrArg₂ (· * ·) h1 t1,rfl⟩

variable [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure]

variable [IsProbabilityMeasure μ] [PreconnectedSpace (CompactTurn.kernel s)]

theorem tighten (good : Pool.Good μ r t) (f : Fin k → X → RatioMark K) (q : Fin k → X → ℝ)
    (V : Finset (Fin k)) (many : 20 ≤ V.card)
    (law : ∀ i, Offer.law (q i)) (ok : ∀ i, slot μ r (q i) (f i) (i ∈ V))
    (fix : ∀ i, i ∉ V → ∃ x, q i = Offer.point x) :
    ∃ (d : ℝ) (U : Turn K) (p : (Fin k → X) → CompactTurn.kernel s),
      U ∈ hull s ∧ support (Offer.product q) (compose f) d U p ∧
      Pollen.Tight μ t (Offer.product q) p := by
  obtain ⟨d,U,p,hu,marked,move⟩ := move f q _ ok 1 (hull s).one_mem
  refine ⟨d,U,Pool.read p,hu,fun w live => ?_,
    product_law law,Pool.smooth good q p V many marked fix⟩
  have each := Finset.prod_ne_zero_iff.mp (show ∏ i, q i (w i) ≠ 0 from live)
  simpa only [one_mul] using move w (fun i => each i (Finset.mem_univ i))

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! Passing to word images can merge spellings. The kernel coordinate
is uniquely determined on each live fibre. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}

variable {Y : Type*} [Fintype X] [Fintype Y]
    {q : X → ℝ} {v : Y → ℝ} {p : X → CompactTurn.kernel s}
    {d : ℝ} {U : Turn K} {f : Y → RatioMark K}

omit [MeasurableSpace (CompactTurn.kernel s)] in
theorem descend (g : X → Y) (ok : support q (f ∘ g) d U p)
    (hv : Offer.law v) {C : ℝ} (dom : ∀ y, v y ≤ C * Offer.image g q y) :
    ∃ z : Y → CompactTurn.kernel s, support v f d U z ∧
      ∀ F : CompactTurn.kernel s → ℝ, (∀ y, 0 ≤ F y) →
        mean v (F ∘ z) ≤ C * mean q (F ∘ p) := by
  let z (y : Y) : CompactTurn.kernel s :=
    if h : ∃ x, q x ≠ 0 ∧ g x = y then p h.choose else 1
  have exactOn (x : X) (hx : q x ≠ 0) : z (g x) = p x := by
    have h : ∃ t, q t ≠ 0 ∧ g t = g x := ⟨x,hx,rfl⟩
    rw [show z (g x) = p h.choose by simp only [z,dif_pos h]]
    apply Subtype.ext
    apply mul_right_cancel (b := U)
    rw [← (ok _ h.choose_spec.1).2,← (ok x hx).2]
    simp only [Function.comp_apply,h.choose_spec.2]
  refine ⟨z,?_,?_⟩
  · intro y hy
    have pos := lt_of_le_of_ne (hv.1 y) (Ne.symm hy)
    have live := right_ne_zero_of_mul (ne_of_gt (pos.trans_le (dom y)))
    obtain ⟨x,hx,rfl⟩ := image_live g live
    rw [exactOn x hx]
    exact ok x hx
  intro F nn
  have same : mean (Offer.image g q) (F ∘ z) = mean q (F ∘ p) := by
    rw [image_mean]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : q x = 0
    · simp [hx]
    simp only [Function.comp_apply,exactOn x hx]
  rw [←same,mean,mean,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (dom y) (nn _)

variable [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure]

variable [IsProbabilityMeasure μ]

theorem relabel (g : X → Y) (hu : U ∈ hull s) (ok : support q (f ∘ g) d U p)
    (hv : Offer.law v) {C : ℝ}
    (dom : ∀ y, v y ≤ C * Offer.image g q y)
    (bound : ∀ x, C * broad μ r q p x ≤ 5/2) : label μ r v f := by
  obtain ⟨z,live,le⟩ := descend g ok hv dom
  refine ⟨d,U,z,hu,live,hv,fun x => ?_⟩
  exact (le (fun a => double μ r a x) (fun a => (double_density μ r a).nn x)).trans
    (bound x)

variable [PreconnectedSpace (CompactTurn.kernel s)] [Fintype A]

def property (μ : Measure (CompactTurn.kernel s)) (r : ℝ) : Property A :=
  fun _ q => label μ r q (readWord s)

theorem advance (good : Pool.Good μ r t) :
    advances (property μ r) (property μ t) 20 := by
  intro n m k E q V law settled many v hv dom
  let f (i : Fin k) (x : Word A n) :=
    readWord s (E i).1 * readWord s x * readWord s (E i).2
  have fixed := fun i => settled.2.2 i (Finset.mem_univ i)
  have valid (i : Fin k) : slot μ r (q i) (f i) (i ∈ V) := by
    apply slot.frame _ (word_mem s (E i).1) (word_mem s (E i).2)
    by_cases hi : i ∈ V
    · exact label.slot (settled.2.1 i hi) _
    obtain ⟨x,hx⟩ := fixed i hi
    rw [hx]
    exact WordTurn.fixed hi x (word_mem s x)
  obtain ⟨d,U,p,hu,live,tight⟩ := tighten good f q V many law valid fixed
  have e : readWord s ∘ (Offer.word E : Run A n k → _) = compose f :=
    funext (compose_edges s E)
  rw [← e] at live
  refine relabel _ hu live hv dom fun y => ?_
  linarith only [(abs_le.mp (tight.close y)).2]

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! Terminal self-coupling in the original word coordinates. A single
bias works for every test direction and every kernel translation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

theorem travel_estimate (a b U : Turn K) (x : Space K) :
    dist (a.symm x) (b.symm (U x)) ≤ dist (U*a) b * ‖x‖ := by
  have h := Rotor.gap_eval (U*a)⁻¹ b⁻¹ (U x)
  have e : ((U*a)⁻¹ : Turn K) (U x) = a.symm x := by
    rw [mul_inv_rev]
    change a.symm (U.symm (U x)) = _
    rw [U.symm_apply_apply]
  rw [e,← dist_gap,CompactTurn.inverse,U.norm_map] at h
  rw [dist_eq_norm]
  exact h

variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
variable [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure]
variable [IsProbabilityMeasure μ]

theorem couple [Fintype X] {q : X → ℝ} {f : X → RatioMark K}
    {d : ℝ} {R : Turn K} {p : X → CompactTurn.kernel s}
    (live : support q f d R p) (tight : Pollen.Tight μ t q p) (pt : 0 < t)
    {B η : ℝ} (cost : 4*t*B ≤ η) :
    ∃ u, Offer.law u ∧ (∀ z, u z ≤ 2 * q z) ∧
      mirrored f (CompactTurn.kernel s : Set (Turn K)) B η u := by
  obtain ⟨u,hu,le,couple⟩ := Pollen.couple tight pt
  refine ⟨u,hu,le,fun x hx U hU => ?_⟩
  obtain ⟨w,hw,left,right,near⟩ := couple ⟨U,hU⟩
  refine ⟨w,hw,left,right,?_,hw.mean_le ?_⟩
  · intro z nz
    obtain ⟨a,b,_⟩ := near z nz
    exact (live _ a).1.trans (live _ b).1.symm
  intro z nz
  obtain ⟨a,b,bound⟩ := near z nz
  have h : dist (U*(f z.1).unitaryPart) (f z.2).unitaryPart ≤ 4*t := by
    rw [(live _ a).2,(live _ b).2,←mul_assoc,dist_gap,Rotor.right]
    exact bound
  exact (travel_estimate (f z.1).unitaryPart (f z.2).unitaryPart U x).trans
    ((mul_le_mul h hx (norm_nonneg _) (by positivity)).trans cost)

variable [PreconnectedSpace (CompactTurn.kernel s)]

variable [Fintype A]

theorem terminal (good : Pool.Good μ r t) (pt : 0 < t)
    {B η : ℝ} (cost : 4*t*B ≤ η) :
    smooths s (CompactTurn.kernel s : Set (Turn K)) (property μ r) 20 B η := by
  intro n q law all
  have valid (i : Fin 20) : slot μ r (q i) (readWord s) (i ∈ (Finset.univ : Finset (Fin 20))) :=
    label.slot (all i) _
  obtain ⟨d,R,p,_,live,tight⟩ := tighten good (fun _ => readWord s) q Finset.univ (by simp) law valid
    (fun i h => False.elim (h (Finset.mem_univ i)))
  have same : (readRun s : Run A n 20 → _) = compose (fun _ => readWord s) :=
    funext (compose_pack s)
  rw [←same] at live
  exact couple live tight pt cost

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! Equal-length words make an initial net inside one right coset.
Choose the reference word near the identity. Its rotation need not
itself belong to the kernel. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

variable [Nonempty A]

theorem words (s : A → RatioMark K) [CompactSpace (CompactTurn.kernel s)]
    {δ : ℝ} (pos : 0 < δ) :
    ∃ (n : ℕ) (I : Set (CompactTurn.kernel s)) (_ : I.Finite) (w : I → Word A n)
      (p : I → CompactTurn.kernel s) (R : Turn K) (d : ℝ),
      R ∈ hull s ∧
      (∀ i, (readWord s (w i)).ratio = d ∧ (readWord s (w i)).unitaryPart = (p i).val * R) ∧
      ∀ y : CompactTurn.kernel s, ∃ i, dist y (p i) < δ := by
  let ε := δ/3
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨T,_,fin,cover⟩ := (isCompact_univ (X := CompactTurn.kernel s)).finite_cover_balls pe
  let I := insert 1 T
  let o : I := ⟨1,mem_insert _ _⟩
  letI : Nonempty I := ⟨o⟩
  have fi : I.Finite := fin.insert _
  letI := fi.fintype
  obtain ⟨n,_,w,_,same,coset,near⟩ :=
    Shuffle.simultaneous (s := s) (Y := fun i : I => i.val.val) (fun i => i.val.property) pe
  have eq (v : Word A n) : multiply s n (MobiusOverlaps.Cuts.extend v) = readWord s v := by
    rw [← Shuffle.product_path,read_extend]; rfl
  simp only [eq] at same coset near
  let R := (readWord s (w o)).unitaryPart
  let p (i : I) : CompactTurn.kernel s :=
    ⟨(readWord s (w i)).unitaryPart * R⁻¹,coset.2 i o⟩
  refine ⟨n,I,fi,w,p,R,(readWord s (w o)).ratio,word_mem _ _,
    fun i => ⟨same i o,(inv_mul_cancel_right _ _).symm⟩,fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (cover (mem_univ y))
  let i : I := ⟨x,mem_insert_of_mem 1 hx⟩
  refine ⟨i,lt_of_le_of_lt (dist_triangle y x (p i)) ?_⟩
  have aux : dist (1:Turn K) R⁻¹ < ε := by
    simpa only [inv_one] using
      (show dist ((1:Turn K)⁻¹) R⁻¹ < ε by rw [CompactTurn.inverse]; exact near o)
  have bound : dist x (p i) < ε + ε := by
    have h := lt_of_le_of_lt
      (mul_dist x.val 1 (readWord s (w i)).unitaryPart R⁻¹) (add_lt_add (near i) aux)
    rw [mul_one] at h
    exact h
  have hit : dist y x < ε := Metric.mem_ball.mp hy
  unfold ε at bound hit
  linarith only [bound,hit]

variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}

variable [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure]

variable [IsProbabilityMeasure μ] [Fintype A]

theorem initial (pr : 0 < r) :
    ∃ (n : ℕ) (q : Word A n → ℝ), Offer.law q ∧ property μ r n q := by
  obtain ⟨n,I,fi,w,p,R,d,mem,exactOn,cover⟩ := words s (mul_pos pr (weight_pos μ r))
  letI := fi.fintype
  obtain ⟨q,spread⟩ := net_spread pr p cover
  have h := image_law w spread.prob
  exact ⟨n,_,h,relabel w mem (fun i _ => exactOn i) h (C := 1)
    (fun _ => (one_mul _).symm.le) (fun x => by rw [one_mul];exact spread.high x)⟩

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! The rotation comparison for an arbitrary finite alphabet of
similarities, with no bound on the entropy of the orthogonal parts. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn
open Orbit CompactTurn Cone Offer Sieve Forecast LocalRatio Bind
variable {A K X : Type*} [Fintype K] {s : A → RatioMark K}
    {n k m : ℕ} {r t : ℝ}

variable [Fintype A] [Nonempty A]

theorem schedule (s : A → RatioMark K) {B : ℝ} (pb : 0 < B) :
    Offer.schedule s (CompactTurn.kernel s : Set (Turn K)) B := by
  let H := CompactTurn.kernel s
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (derived_closed (hull s)).isCompact
  letI : PreconnectedSpace H := isPreconnected_iff_preconnectedSpace.mp (kernel_connected s)
  let μ := Cone.haar H
  have input : Sieve.Input μ := ⟨Cone.ratios H μ,Covar.derived_speeds (hull s)⟩
  obtain ⟨a,e,fast,pos,good,price⟩ := Pool.diagonal input pb
  obtain ⟨n,q,hq,first⟩ := initial (μ := μ) (pos 0)
  exact ⟨e,fun j => property μ (a j),20,20,n,q,fast,hq,first,
    fun j => advance (good j),fun j => terminal (good (j+1)) (pos (j+2)) (price j)⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

theorem comparison (s : A → RatioMark K) (hp : p.Positive) :
    Nearby.Comparison p s :=
  compare_of_schedule p hp (schedule s (mul_pos (by norm_num) (Probe.size_pos K)))

theorem span_minimum (hp : p.Positive) (small : ∀ i, (s i).ratio < 1)
    {L : Plane K} (v : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    (span : L ≤ Submodule.span ℝ
      (Set.range fun z : Path A × Path A => coding s b z.1 - coding s b z.2)) :
    onSpan v into p := by
  obtain ⟨B,c,pos,norm,eq⟩ := rescale b small
  let clock := ClockRange.make s small
  apply Nearby.entry p clock norm small hp v into pos eq _ (comparison p s hp)
  refine Probe.full.of_span le_rfl (span.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨x,y⟩,rfl⟩
  dsimp only
  rw [coding_scale clock norm eq,coding_scale clock norm eq,← smul_sub]
  exact Submodule.smul_mem _ B (Submodule.subset_span ⟨(x,y),rfl⟩)

theorem full_minimum (hp : p.Positive) (small : ∀ i, (s i).ratio < 1)
    {b : A → Space K} (span : Submodule.span ℝ
      (Set.range fun z : Path A × Path A => coding s b z.1 - coding s b z.2) = ⊤) :
    ordinary s b p := by
  have h := report (b := b) p hp small
  have into : ∀ i, b i ∈ (⊤ : Plane K) := fun _ => Submodule.mem_top
  have minimum := span_minimum p hp small inv_top into span.ge
  rw [h.onSpan_iff inv_top into] at minimum
  exact (h.ordinary_iff_reduced inv_top into).mpr ⟨minimum,h.top⟩

end WordTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! Ordinary scores on the affine span of the attractor. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

namespace WordTurn

theorem span_differences {K X : Type*} [Fintype K] (Y : X → Space K)
    (span : affineSpan ℝ (Set.range Y) = ⊤) :
    Submodule.span ℝ (Set.range fun z : X × X => Y z.1 - Y z.2) = ⊤ := by
  have eq := direction_affineSpan ℝ (Set.range Y)
  rw [span,AffineSubspace.direction_top,vectorSpan_def] at eq
  apply top_unique
  refine eq.le.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨(x,y),rfl⟩

end WordTurn

variable {A K : Type*} [Fintype K] {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

/-- Theorem 1.3.1. Work in the affine span of the full attractor.
There is no restriction on the entropy of the orthogonal products. -/
theorem spanning_formula (hp : p.Positive) (b : A → Space K)
    (span : affineSpan ℝ (Set.range (coding (RatioMark.maps ρ U pos small iso) b)) = ⊤) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ ordinary s b p := by
  obtain ⟨h,f,_⟩ := general pos small iso p hp b
  exact ⟨h,f,WordTurn.full_minimum p hp small (WordTurn.span_differences _ span)⟩

end CutOverlaps.Dictionary.MetricCode
end
