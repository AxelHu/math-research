import CutOverlaps.ConformalPhases

/-! A deterministic formulation of the phase bound. A cost on a
very long word is uniformly approximated by the sum of charges on
all its cyclic windows of a fixed sufficiently large length. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def orbit (hn : 0 < n) (w : Word A n) : Aligned A n :=
  ⟨Measure.dirac (repeatPath hn w),measurable_shift _,by
    rw [Measure.map_dirac' (measurable_shift _),repeatPath_shift]⟩

theorem orbit_mean (hn : 0 < n) (w : Word A n) (i : ℕ) (F : Word A m → ℝ) :
    mean (segment (orbit hn w).μ i m) F = F (block i m (repeatPath hn w)) := by
  rw [segment_mean]
  change (∫ x, F (block i m x) ∂Measure.dirac (repeatPath hn w)) = _
  rw [integral_dirac]

theorem cyclic (f : Charge A) (r : Regular (per f)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ (hn : 0 < n) (w : Word A n),
      |f n w - ∑ i ∈ Finset.range n, per f m (block i m (repeatPath hn w))| ≤ n*ε := by
  filter_upwards [r (ε/2) (half_pos he),eventually_gt_atTop 0] with m hm pm
  filter_upwards [r (ε/2) (half_pos he)] with n h
  intro hn w
  have a := r.offset h hn (orbit hn w)
  have b := r.uniform hm pm ((orbit hn w).stationary hn)
  rw [value,(orbit hn w).mean_phase hn] at b
  simp only [orbit_mean] at b
  rw [orbit_mean,repeatPath_block] at a
  have le := (abs_sub_le _ _ _).trans (add_le_add a ((abs_sub_comm _ _).trans_le b))
  rw [per,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),
    div_le_iff₀ (Nat.cast_pos.mpr hn)] at le
  exact le.trans_eq (by ring)

def Padded (w : Word A n) (v : Word A m) :=
  ∃ l r : List A, List.ofFn v = l ++ List.ofFn w ++ r

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Padded.agree {w : Word A n} {v : Word A m} (h : Padded w v) (hn : 0 < n) (hm : 0 < m) :
    ∃ l r : ℕ, m = l+n+r ∧ ∀ i k : ℕ, i+k ≤ n →
      block (l+i) k (repeatPath hm v) = block i k (repeatPath hn w) := by
  obtain ⟨a,b,e⟩ := h
  have len := congrArg List.length e
  simp only [List.length_append,List.length_ofFn] at len
  refine ⟨a.length,b.length,len,?_⟩
  intro i k ik
  funext t
  let u : Fin n := ⟨i+t.val,by omega⟩
  let z : Fin m := ⟨a.length+i+t.val,by omega⟩
  have eq : v z = w u := by
    have a' := congrArg (fun s : List A => s[z.val]?) e
    dsimp only at a'
    rw [List.getElem?_ofFn,List.getElem?_append_left (by
      rw [List.length_append,List.length_ofFn]; unfold z; dsimp; omega),
      List.getElem?_append_right (by unfold z; dsimp; omega),List.getElem?_ofFn] at a'
    simpa [z,u,add_assoc,t.isLt,show i+t.val<n by omega,
      show a.length+(i+t.val)<m by omega] using a'
  have p := congrFun (repeatPath_block hm v) z
  have q := congrFun (repeatPath_block hn w) u
  simpa only [block,z,u,Nat.cast_zero,zero_add,Nat.cast_add] using (p.trans eq).trans q.symm

end CutOverlaps.Lorentz.Spectrum
end

/-! The phase average preserves ergodicity of an aligned law and
is unchanged under regrouping. This lets us bound both information
rates from below without cancelling end fragments. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Aligned
variable (p : Aligned A n)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem ergodic (hn : 0 < n) (h : Ergodic (shift n) p.μ) :
    Ergodic (shift 1) (p.stationary hn).μ := by
  refine ⟨(p.stationary hn).stationary,?_⟩
  constructor
  intro S hs e
  have shift_eq (i : ℕ) : shift i ⁻¹' S = S := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,shift_add,preimage_comp,e,ih]
  have eq : (p.stationary hn).μ S = 0 ∨ (p.stationary hn).μ Sᶜ = 0 := by
    rcases h.toPreErgodic.measure_self_or_compl_eq_zero hs (shift_eq n) with a|a
    · left
      change p.phases S = 0
      rw [p.phases_apply hs]
      simp only [shift_eq,a,Finset.sum_const_zero,mul_zero]
    right
    change p.phases Sᶜ = 0
    rw [p.phases_apply hs.compl]
    simp only [preimage_compl,shift_eq,a,Finset.sum_const_zero,mul_zero]
  simpa [eventuallyConst_set'] using eq

def multiple (j : ℕ) : Aligned A (j*n) :=
  ⟨p.μ,by
    simpa only [shift_iterate,Nat.cast_mul] using p.inv.iterate j⟩

theorem same (hn : 0 < n) {j : ℕ} (hj : 0 < j) (m : ℕ) :
    window ((p.multiple j).stationary (Nat.mul_pos hj hn)) m =
      window (p.stationary hn) m := by
  ext w
  rw [marginal_phase,marginal_phase]
  exact avg_repeat (f := fun i => segment p.μ i m w)
    (fun i => congrArg (fun q : Law (Word A m) => q w) (p.segment_period m i)) hj

theorem repeats (hn : 0 < n) : Windows
    (fun j => (p.multiple (j+1)).stationary (Nat.mul_pos (Nat.succ_pos _) hn))
    (p.stationary hn) := by
  intro m
  exact tendsto_const_nhds.congr (fun j => (p.same hn (Nat.succ_pos j) m).symm)

theorem rate [Nonempty A] (hn : 0 < n) (d : Spectrum.Reading A) (h : ℝ)
    (pay : ∀ j : ℕ, 0 < j → j*h ≤ d.cost p.μ 0 (j*n)) :
    h / n ≤ d.rate (p.stationary hn) := by
  have big : Tendsto (fun j : ℕ => (j+1)*n) atTop atTop :=
    (high hn).comp (tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id)
  apply ge_of_tendsto (d.tends (p.stationary hn))
  filter_upwards [eventually_gt_atTop 0] with m hm
  have l : Tendsto (fun j => (↑m*(3*(m:ℝ)*Reading.tariff A))/↑((j+1)*n:ℕ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp big)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
  have lim := (tendsto_const_nhds (x := d.raw (p.stationary hn) m)).add l
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [big.eventually (eventually_ge_atTop m)] with j hj
  have b := d.boundary (p.multiple (j+1)) (Nat.mul_pos (Nat.succ_pos j) hn) hm hj
  rw [Reading.raw,p.same hn (Nat.succ_pos j)] at b
  apply le_trans _ b
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have q := div_le_div_of_nonneg_right (pay (j+1) (Nat.succ_pos _))
    (Nat.cast_nonneg ((j+1)*n))
  rw [Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)),
    ←Nat.cast_mul] at q
  exact q

theorem charge_limit (hn : 0 < n) {F : Charge A} (a : Regular F) :
    Tendsto (fun j : ℕ => mean (segment p.μ 0 ((j+1)*n)) (F ((j+1)*n)))
      atTop (𝓝 (charge F (p.stationary hn))) := by
  have big : Tendsto (fun j : ℕ => (j+1)*n) atTop atTop :=
    (high hn).comp (tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id)
  exact a.track big _ (fun j => p.multiple (j+1)) (p.repeats hn)

end Aligned
end CutOverlaps.Lorentz.Spectrum
end

/-! The two charges in the variational principle. The reference
is on spellings, while the geometric scale is on the reports. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def referenceCharge (p : ∀ n : ℕ, Law (Word A n)) : Charge A :=
  fun n w => bits (p n w) / n

structure Reference (A : Type*) [Fintype A] where
  p : ∀ n, Law (Word A n)
  pos : ∀ n w, 0 < p n w
  regular : Regular (referenceCharge p)

def loss (d : Reading A) (scale : ∀ n, d.Out n → ℝ) : Charge A :=
  fun n w => bits (scale n (d.read n w)) / n

universe u v
structure Model (A : Type u) [Fintype A] where
  d : Reading.{u,v} A
  onto : ∀ n, Function.Surjective (d.read n)
  r : Reference A
  scale : ∀ n, d.Out n → ℝ
  pos : ∀ n y, 0 < scale n y
  regular : Regular (loss d scale)
  lower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ y, n*a ≤ bits (scale n y)
  upper : ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y, bits (scale n y) ≤ n*b

namespace Model
variable (M : Model A)

def L (n : ℕ) (y : M.d.Out n) := bits (M.scale n y)
def reports (n : ℕ) := map (M.d.read n) (M.r.p n)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem reports_pos (n : ℕ) (y : M.d.Out n) : 0 < M.reports n y := by
  obtain ⟨w,rfl⟩ := M.onto n y
  exact (M.r.pos n w).trans_le (marginal_le _ _ _)

def chi (ν : Stat A) := charge (loss M.d M.scale) ν
def R (ν : Stat A) := M.d.rate ν
def J (ν : Stat A) := charge (referenceCharge M.r.p) ν - (spelling A).rate ν

def clock {n : ℕ} (p : Law (Word A n)) := mean (map (M.d.read n) p) (M.L n) / n
def divergence {n : ℕ} (p : Law (Word A n)) := KL p (M.r.p n) / n

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem clock_eq (p : Law (Word A n)) :
    M.clock p = mean p (loss M.d M.scale n) := by
  rw [clock,mean_map]
  exact (mean_div p _ _).symm

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem divergence_eq (p : Law (Word A n)) :
    M.divergence p = mean p (referenceCharge M.r.p n) - (spelling A).norm p := by
  rw [divergence,KL,sub_div,spell_H,←mean_div]
  rfl

theorem chi_limit (ν : Stat A) :
    Tendsto (fun n => M.clock (window ν n)) atTop (𝓝 (M.chi ν)) := by
  simp only [clock_eq]
  exact M.regular.tends ν

theorem R_limit (ν : Stat A) :
    Tendsto (fun n => M.d.norm (window ν n)) atTop (𝓝 (M.R ν)) := M.d.tends ν

theorem J_limit (ν : Stat A) :
    Tendsto (fun n => M.divergence (window ν n)) atTop (𝓝 (M.J ν)) := by
  simp only [divergence_eq]
  exact (M.r.regular.tends ν).sub ((spelling A).tends ν)

theorem J_nn (ν : Stat A) : 0 ≤ M.J ν :=
  ge_of_tendsto' (M.J_limit ν) fun _ =>
    div_nonneg (KL_nonneg _ _ (fun _ _ => M.r.pos _ _)) (Nat.cast_nonneg _)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem growth : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ t : Law (M.d.Out n),
    a ≤ mean t (M.L n) / n := by
  obtain ⟨a,pa,h⟩ := M.lower
  refine ⟨a,pa,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n bound hn
  intro t
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact (mean_const t _).symm.trans_le (mean_le t (fun y _ => bound y))

theorem chi_lower : ∃ a : ℝ, 0 < a ∧ ∀ ν : Stat A, a ≤ M.chi ν := by
  obtain ⟨a,pa,h⟩ := M.growth
  refine ⟨a,pa,fun ν => ge_of_tendsto (M.chi_limit ν) ?_⟩
  filter_upwards [h] with n hn using hn _

theorem chi_pos (ν : Stat A) : 0 < M.chi ν := by
  obtain ⟨_,p,h⟩ := M.chi_lower
  exact p.trans_le (h ν)

theorem chi_upper : ∃ b : ℝ, ∀ ν : Stat A, M.chi ν ≤ b := by
  obtain ⟨b,h⟩ := M.upper
  refine ⟨b,fun ν => le_of_tendsto (M.chi_limit ν) ?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn pos
  rw [clock,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm]
  exact (mean_le _ (fun y _ => hn y)).trans_eq (mean_const _ _)

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Adding o(n) letters in two variable end fragments costs o(n),
uniformly over spellings and over the locations of both cuts. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ends {k l t : ℕ} (hm : m ≤ n) (len : k = l+n+t)
    {C : ℝ} {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ C) (hg : ∀ i, |g i| ≤ C)
    (e : ∀ i, i+m ≤ n → g (l+i) = f i) :
    |(∑ i ∈ Finset.range k, g i) - ∑ i ∈ Finset.range n, f i| ≤
      ((k:ℝ)-n+2*m)*C := by
  let j := n-m
  have a : n = j+m := by unfold j; omega
  have b : k = l+(j+(m+t)) := by omega
  have bound (f : ℕ → ℝ) (h : ∀ i, |f i| ≤ C) (s r : ℕ) :
      |∑ i ∈ Finset.range r, f (s+i)| ≤ r*C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range r) fun i _ => h (s+i)
  have pre : |∑ i ∈ Finset.range l, g i| ≤ l*C := by simpa using bound g hg 0 l
  have post := bound g hg (l+j) (m+t)
  have tail := bound f hf j m
  have same : ∑ i ∈ Finset.range j, g (l+i) = ∑ i ∈ Finset.range j, f i :=
    Finset.sum_congr rfl fun i hi => e i (by have := Finset.mem_range.mp hi; omega)
  rw [b,a,Finset.sum_range_add g l,Finset.sum_range_add f j,Finset.sum_range_add _ j,same]
  have ea : (∑ i ∈ Finset.range (m+t), g (l+(j+i))) =
      ∑ i ∈ Finset.range (m+t), g (l+j+i) := by simp only [add_assoc]
  rw [ea]
  push_cast at post ⊢
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp pre,abs_le.mp post,abs_le.mp tail])

theorem padding (f : Charge A) (reg : Regular (per f)) {d : ℕ → ℕ}
    (small : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (w : Word A n) (v : Word A (n+d n)), Padded w v →
      |f (n+d n) v - f n w| ≤ n*ε := by
  obtain ⟨m,good⟩ := (cyclic f reg (show 0 < ε/4 by positivity)).exists
  obtain ⟨C,hC⟩ := (Set.finite_range (fun w => |per f m w|)).bddAbove
  have c : Tendsto (fun n : ℕ => ((2:ℝ)*m)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (small.mul_const (ε/4+C)).add (c.mul_const C)
  rw [zero_mul,zero_mul,zero_add] at lim
  have high : Tendsto (fun n => n+d n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  filter_upwards [good,high.eventually good,eventually_ge_atTop m,eventually_gt_atTop 0,
    lim.eventually_lt_const (show 0 < ε/2 by positivity)] with n a b large pn e
  intro w v h
  have pk := Nat.add_pos_left pn (d n)
  obtain ⟨l,t,len,h⟩ := h.agree pn pk
  have u := a pn w
  have z := b pk v
  have y := ends large len (f := fun i => per f m (block i m (repeatPath pn w)))
    (g := fun i => per f m (block i m (repeatPath pk v)))
    (fun _ => hC (mem_range_self _)) (fun _ => hC (mem_range_self _))
    (fun i hi => congrArg (per f m) (h i m hi))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_lt_iff₀ (Nat.cast_pos.mpr pn)] at e
  push_cast at y z
  exact abs_le.mpr (by constructor <;> linarith only [e,abs_le.mp u,abs_le.mp z,abs_le.mp y])

end CutOverlaps.Lorentz.Spectrum
end

/-! Any sequence of finite spelling laws has accumulation rates
dominated by one stationary law, simultaneously for exact reports
and spellings. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A) [Nonempty A]

theorem control_periodic {N : ℕ → ℕ} (big : Tendsto N atTop atTop)
    (hn : ∀ i, 0 < N i) (p : ∀ i, Law (Word A (N i))) {ν : Stat A}
    (h : Windows (fun i => (periodic (hn i) (p i)).stationary (hn i)) ν)
    (d : Reading A) {x : ℝ} (l : Tendsto (fun i => d.norm (p i)) atTop (𝓝 x)) :
    x ≤ d.rate ν := by
  refine d.control big hn (fun i => periodic (hn i) (p i)) h ?_
  simpa only [periodic_start] using l

theorem capture {N : ℕ → ℕ} (big : Tendsto N atTop atTop)
    (hn : ∀ i, 0 < N i) (p : ∀ i, Law (Word A (N i))) :
    ∃ (ν : Stat A) (φ : ℕ → ℕ) (a b : ℝ), StrictMono φ ∧
      a ≤ M.R ν ∧ M.J ν ≤ b ∧
      Tendsto (fun i => M.d.norm (p (φ i))) atTop (𝓝 a) ∧
      Tendsto (fun i => M.divergence (p (φ i))) atTop (𝓝 b) ∧
      Tendsto (fun i => M.clock (p (φ i))) atTop (𝓝 (M.chi ν)) := by
  let u (i : ℕ) := periodic (hn i) (p i)
  let v (i : ℕ) := (u i).stationary (hn i)
  obtain ⟨ν,θ,t,e⟩ := compact v
  let f (i : ℕ) := (M.d.norm (p (θ i)), (spelling A).norm (p (θ i)))
  let S := Icc 0 (Reading.tariff A)
  have mem (i : ℕ) : f i ∈ S ×ˢ S :=
    ⟨M.d.bounded_norm _ (hn _),(spelling A).bounded_norm _ (hn _)⟩
  obtain ⟨⟨a,c⟩,_,ψ,s,h⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq mem
  let φ := θ ∘ ψ
  have fu : StrictMono φ := t.comp s
  have large := big.comp fu.tendsto_atTop
  have w : Windows (fun i => (u (φ i)).stationary (hn (φ i))) ν :=
    fun m => (e m).comp s.tendsto_atTop
  have a' : Tendsto (fun i => M.d.norm (p (φ i))) atTop (𝓝 a) := (continuous_fst.tendsto _).comp h
  have c' : Tendsto (fun i => (spelling A).norm (p (φ i))) atTop (𝓝 c) := (continuous_snd.tendsto _).comp h
  have lim (F : Charge A) (hf : Regular F) :
      Tendsto (fun i => mean (p (φ i)) (F (N (φ i)))) atTop (𝓝 (charge F ν)) := by
    simpa only [u,Function.comp_def,periodic_start] using
      hf.track large (fun i => hn (φ i)) (fun i => u (φ i)) w
  refine ⟨ν,φ,a,charge (referenceCharge M.r.p) ν - c,fu,?_,?_,a',?_,?_⟩
  · exact control_periodic large (fun i => hn (φ i)) (fun i => p (φ i)) w M.d a'
  · exact sub_le_sub_left (control_periodic large (fun i => hn (φ i)) (fun i => p (φ i)) w (spelling A) c') _
  · simp only [divergence_eq]
    exact (lim _ M.r.regular).sub c'
  · simp only [clock_eq]
    exact lim _ M.regular

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! One-sided references. The actual limsup is taken in the extended
nonnegative reals to avoid any implicit eventual boundedness assumption. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

open scoped ENNReal

def chunk {j m : ℕ} (w : Word A (j*m)) (i : Fin j) : Word A m :=
  fun t => w ⟨i.val*m+t.val,by
    have e := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at e
    omega⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem chunk_block {j : ℕ} (x : Path A) (i : Fin j) :
    chunk (block 0 (j*m) x) i = block (i.val*m) m x := by
  funext t
  simp [block,chunk]

def error (F : Charge A) (m j : ℕ) : ℝ≥0∞ :=
  ⨆ w : Word A (j*m), ENNReal.ofReal
    (|F (j*m) w - ∑ i : Fin j, F m (chunk w i)| / (j*m:ℕ))

def delta (F : Charge A) (m : ℕ) := limsup (error F m) atTop

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem of_delta {F : Charge A} (h : Tendsto (delta F) atTop (𝓝 0)) : Condition F := by
  intro ε hε
  filter_upwards [h.eventually_lt_const (ENNReal.ofReal_pos.mpr hε),eventually_gt_atTop 0]
    with m hm pos
  filter_upwards [eventually_lt_of_limsup_lt (show limsup (error F m) atTop < _
    from hm),eventually_gt_atTop 0] with j hj pj
  intro x
  have b := (le_iSup (fun w : Word A (j*m) => ENNReal.ofReal
    (|F (j*m) w - ∑ i : Fin j, F m (chunk w i)| / (j*m:ℕ))) (block 0 (j*m) x)).trans hj.le
  rw [ENNReal.ofReal_le_ofReal_iff hε.le,div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos pj pos))] at b
  simp only [chunk_block] at b
  rw [discrepancy,←Fin.sum_univ_eq_sum_range]
  exact b

def firstWord (n : ℕ) (x : ℕ → A) : Word A n := fun i => x i.val

omit [Fintype A] [MeasurableSingletonClass A] in
theorem first_measurable (n : ℕ) : Measurable (firstWord (A := A) n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ]

def prefixLaw (n : ℕ) : Law (Word A n) :=
  letI := Measure.isProbabilityMeasure_map (μ := ρ) (first_measurable n).aemeasurable
  atoms (ρ.map (firstWord n))

theorem prefix_eq (w : Word A n) :
    prefixLaw ρ n w = ρ.real {x | firstWord n x = w} :=
  map_measureReal_apply (μ := ρ) (first_measurable n) (measurableSet_singleton w)

def surprise : Charge A := fun n w => bits (prefixLaw ρ n w)

def LS : Prop :=
  (∀ n w, 0 < prefixLaw ρ n w) ∧ Tendsto (delta (surprise ρ)) atTop (𝓝 0)

def reference (h : LS ρ) : Reference A :=
  ⟨prefixLaw ρ,h.1,(condition_iff _).mp (of_delta h.2)⟩

end CutOverlaps.Lorentz.Spectrum
end

/-! Transfer an optimisation over finite reports to a maximum over
stationary laws. The cost of a lift is computed on spellings. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

abbrev Objective := ℝ → ℝ → ℝ → ℝ

structure Admissible (F : Objective) : Prop where
  mono : ∀ {a b c d z : ℝ}, 0 < z → a ≤ b → d ≤ c → F a c z ≤ F b d z
  converges : ∀ {f g h : ℕ → ℝ} {a b z : ℝ}, 0 < z →
    Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) → Tendsto h atTop (𝓝 z) →
    Tendsto (fun i => F (f i) (g i) (h i)) atTop (𝓝 (F a b z))

namespace Model
variable (M : Model A) {F : Objective}

def finite (F : Objective) (n : ℕ) (q : Law (M.d.Out n)) :=
  F (H q / n) (KL q (M.reports n) / n) (mean q (M.L n) / n)

def lifted (F : Objective) (n : ℕ) (p : Law (Word A n)) :=
  F (M.d.norm p) (M.divergence p) (M.clock p)

def limiting (F : Objective) (ν : Stat A) :=
  F (M.R ν) (M.J ν) (M.chi ν)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_max (a : Admissible F) :
    ∀ᶠ n in atTop, ∀ v : ℝ, IsGreatest (range (M.finite F n)) v →
      IsGreatest (range (M.lifted F n)) v := by
  obtain ⟨c,pc,hc⟩ := M.growth
  filter_upwards [hc] with n low
  rintro v ⟨⟨q,rfl⟩,high⟩
  have s : Supported q (map (M.d.read n) (M.r.p n)) := fun y _ => M.reports_pos n y
  refine ⟨⟨tilt _ _ _ s,?_⟩,?_⟩
  · unfold lifted finite Reading.norm obs clock divergence
    rw [tilt_map,KL_lift]
    rfl
  rintro _ ⟨p,rfl⟩
  have e := KL_map (M.r.p n) (M.d.read n) (p := p) (fun i _ => M.r.pos _ i)
  have b : M.lifted F n p ≤ M.finite F n (map (M.d.read n) p) :=
    a.mono (pc.trans_le (low _)) le_rfl (div_le_div_of_nonneg_right e (Nat.cast_nonneg _))
  exact b.trans (high (mem_range_self _))

theorem window_lim (a : Admissible F) (ν : Stat A) :
    Tendsto (fun n => M.lifted F n (window ν n)) atTop (𝓝 (M.limiting F ν)) :=
  a.converges (M.chi_pos ν) (M.R_limit ν) (M.J_limit ν) (M.chi_limit ν)

variable [Nonempty A] {v : ℕ → ℝ}

theorem subsequence (a : Admissible F)
    (opt : ∀ᶠ n in atTop, IsGreatest (range (M.finite F n)) (v n))
    (N : ℕ → ℕ) (big : Tendsto N atTop atTop) :
    ∃ (ν : Stat A) (ψ : ℕ → ℕ),
      IsGreatest (range (M.limiting F)) (M.limiting F ν) ∧
      Tendsto (fun i => v (N (ψ i))) atTop (𝓝 (M.limiting F ν)) := by
  have tail : ∀ᶠ i in atTop, 0 < N i ∧ IsGreatest (range (M.lifted F (N i))) (v (N i)) := by
    filter_upwards [big.eventually (eventually_gt_atTop 0),big.eventually (M.lift_max a),
      big.eventually opt] with i hi h e using ⟨hi,h _ e⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 tail
  let t := fun i => k+i
  let L := N ∘ t
  have inc : Tendsto L atTop atTop :=
    big.comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id)
  have good (i : ℕ) := hk (t i) (Nat.le_add_right _ _)
  choose p hp using fun i => (good i).2.1
  obtain ⟨ν,φ,x,y,m,hx,hy,h₁,h₂,h₃⟩ :=
    M.capture inc (fun i => (good i).1) p
  have lim : Tendsto (fun i => v (L (φ i))) atTop (𝓝 (F x y (M.chi ν))) :=
    (a.converges (M.chi_pos ν) h₁ h₂ h₃).congr (fun i => hp (φ i))
  have upper (μ : Stat A) : M.limiting F μ ≤ F x y (M.chi ν) :=
    le_of_tendsto_of_tendsto' ((M.window_lim a μ).comp (inc.comp m.tendsto_atTop)) lim
      fun i => (good (φ i)).2.2 (mem_range_self _)
  have eq : F x y (M.chi ν) = M.limiting F ν :=
    le_antisymm (a.mono (M.chi_pos ν) hx hy) (upper ν)
  rw [eq] at lim
  refine ⟨ν,t ∘ φ,⟨mem_range_self _,?_⟩,lim⟩
  rintro _ ⟨μ,rfl⟩
  exact (upper μ).trans_eq eq

theorem variational (a : Admissible F)
    (opt : ∀ᶠ n in atTop, IsGreatest (range (M.finite F n)) (v n)) :
    ∃ ν : Stat A, IsGreatest (range (M.limiting F)) (M.limiting F ν) ∧
      Tendsto v atTop (𝓝 (M.limiting F ν)) := by
  obtain ⟨ν,_,h,_⟩ := M.subsequence a opt id tendsto_id
  refine ⟨ν,h,tendsto_of_subseq_tendsto ?_⟩
  intro N big
  obtain ⟨μ,ψ,e,l⟩ := M.subsequence a opt N big
  rw [h.unique e]
  exact ⟨ψ,l⟩

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Fixed-length substitution on words and on bi-infinite streams. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A I J : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable {m n : ℕ}

variable {j : ℕ} (hm : 0 < m) (V : I → Word A m)

def stack (w : Word I j) : Word A (j*m) := fun t =>
  V (w ⟨t.val / m, (Nat.div_lt_iff_lt_mul hm).mpr t.isLt⟩) ⟨t.val%m,Nat.mod_lt _ hm⟩

theorem stack_at (w : Word I j) (i : Fin j) (s : Fin m)
    (h : i.val*m+s.val < j*m) :
    stack hm V w ⟨i.val*m+s.val,h⟩ = V (w i) s := by
  have hd : (i.val*m+s.val)/m = i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt s.isLt,zero_add]
  have hr : (i.val*m+s.val)%m = s.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s.isLt]
  exact congrArg₂ (fun a b => V (w a) b) (Fin.ext hd) (Fin.ext hr)

theorem stack_chunk (w : Word I j) (i : Fin j) :
    chunk (stack hm V w) i = V (w i) := funext fun s => stack_at hm V w i s _

theorem stack_inj (inj : Function.Injective V) :
    Function.Injective (stack (j := j) hm V) := by
  intro w z e
  funext i
  apply inj
  rw [←stack_chunk hm V w i,←stack_chunk hm V z i,e]

theorem stack_list (w : Word I j) :
    List.ofFn (stack hm V w) = (List.ofFn w).flatMap (fun i => List.ofFn (V i)) := by
  rw [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  simp only [stack_at,Function.comp_def]

theorem chunk_ext {w z : Word A (j*m)} (e : ∀ i : Fin j, chunk w i = chunk z i) :
    w = z := by
  apply List.ofFn_injective
  rw [List.ofFn_mul,List.ofFn_mul]
  exact congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (e i)))

def expand (x : Path I) : Path A := fun t =>
  V (x (t/m)) ⟨(t%m).toNat,by
    have h := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hm)
    omega⟩

theorem expand_shift (x : Path I) :
    expand hm V (shift 1 x) = shift m (expand hm V x) := by
  funext t
  simp only [expand,shift,Int.add_emod_right,Int.add_ediv_of_dvd_right (dvd_refl (m:ℤ)),
    Int.ediv_self (Nat.cast_ne_zero.mpr hm.ne')]

theorem expand_block (x : Path I) (i : ℕ) :
    block (i*m) m (expand hm V x) = V (x i) := by
  funext t
  have e : (↑(i*m:ℕ)+(t.val:ℤ)) = (t.val:ℤ)+i*m := by push_cast; ring
  have b : (t.val:ℤ) < m := Nat.cast_lt.mpr t.isLt
  have c : (0:ℤ) ≤ t.val := Nat.cast_nonneg _
  have d : (m:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [block,expand,e,Int.add_mul_ediv_right _ _ d,Int.ediv_eq_zero_of_lt c b,
    zero_add,Int.add_mul_emod_self_right,Int.emod_eq_of_lt c b,Int.toNat_natCast,Fin.eta]

theorem expand_prefix (x : Path I) (j : ℕ) :
    block 0 (j*m) (expand hm V x) = stack hm V (block 0 j x) := by
  apply chunk_ext
  intro i
  rw [chunk_block,stack_chunk,expand_block]
  simp only [block,Nat.cast_zero,zero_add]

theorem expand_measurable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace A] : Measurable (expand hm V) :=
  measurable_pi_lambda _ fun t =>
    (measurable_of_finite (fun i => V i ⟨(t%m).toNat,by
      have h := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hm)
      omega⟩)).comp (measurable_pi_apply (t/m))

end CutOverlaps.Lorentz.Spectrum
end

/-! The uncapped, capped and linear objectives. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

variable {k c u s : ℝ}

def straight (u s : ℝ) : Objective := fun a b z => a-u*b-s*z
def slope (u : ℝ) : Objective := fun a b z => (a-u*b)/z
def capped (k c : ℝ) : Objective := fun a b z => min k (a/z) - c*(b/z)

theorem straight_ok (hu : 0 ≤ u) (s : ℝ) : Admissible (straight u s) where
  mono := fun _ a b => sub_le_sub (sub_le_sub a (mul_le_mul_of_nonneg_left b hu)) le_rfl
  converges := fun _ a b e => (a.sub (b.const_mul u)).sub (e.const_mul s)

theorem slope_ok (hu : 0 ≤ u) : Admissible (slope u) where
  mono := fun hz a b => div_le_div_of_nonneg_right
    (sub_le_sub a (mul_le_mul_of_nonneg_left b hu)) hz.le
  converges := fun hz a b e => (a.sub (b.const_mul u)).div e hz.ne'

theorem capped_ok (k : ℝ) (hc : 0 ≤ c) : Admissible (capped k c) where
  mono := fun hz a b =>
    sub_le_sub (min_le_min le_rfl (div_le_div_of_nonneg_right a hz.le))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b hz.le) hc)
  converges := fun hz a b e =>
    (tendsto_const_nhds.min (a.div e hz.ne')).sub ((b.div e hz.ne').const_mul c)

namespace Model
variable (M : Model A)

def sn (u : ℝ) (n : ℕ) (q : Law (M.d.Out n)) : ℝ :=
  (H q - u*KL q (M.reports n)) / mean q (M.L n)

def bn (k c : ℝ) (n : ℕ) (q : Law (M.d.Out n)) : ℝ :=
  min k (H q / mean q (M.L n)) - c * (KL q (M.reports n) / mean q (M.L n))

def S (u : ℝ) := sSup (range (M.limiting (slope u)))
def B (k c : ℝ) := sSup (range (M.limiting (capped k c)))
def Sₙ (u : ℝ) (n : ℕ) := sSup (range (M.sn u n))
def Bₙ (k c : ℝ) (n : ℕ) := sSup (range (M.bn k c n))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sn_eq (hn : 0 < n) : M.finite (slope u) n = M.sn u n := by
  funext q
  unfold finite sn slope
  rw [←mul_div_assoc,←sub_div,div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne')]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bn_eq (hn : 0 < n) : M.finite (capped k c) n = M.bn k c n := by
  funext q
  unfold finite bn capped
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne'),
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne')]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem eventually_long :
    ∀ᶠ n in atTop, ∀ q : Law (M.d.Out n), 0 < mean q (M.L n) := by
  obtain ⟨a,h,b⟩ := M.growth
  filter_upwards [b,eventually_gt_atTop 0] with n hn pos
  exact fun q => (div_pos_iff_of_pos_right (Nat.cast_pos.mpr pos : (0:ℝ)<n)).mp
    (h.trans_le (hn q))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem max_of_continuous (F : Law (M.d.Out n) → ℝ) (h : Continuous F) :
    IsGreatest (range F) (sSup (range F)) := by
  haveI : Nonempty (Law (M.d.Out n)) := ⟨M.reports n⟩
  obtain ⟨q,_,great⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuousOn
  have t : IsGreatest (range F) (F q) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨y,rfl⟩
    exact great (mem_univ _)
  rwa [t.csSup_eq]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sn_max (u : ℝ) : ∀ᶠ n in atTop, IsGreatest (range (M.sn u n)) (M.Sₙ u n) := by
  filter_upwards [M.eventually_long] with n pos
  apply M.max_of_continuous
  exact (continuous_H.sub (continuous_const.mul (continuous_KL _))).div (continuous_mean _)
    fun q => (pos q).ne'

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bn_max (k c : ℝ) : ∀ᶠ n in atTop, IsGreatest (range (M.bn k c n)) (M.Bₙ k c n) := by
  filter_upwards [M.eventually_long] with n pos
  have ne := fun q => (pos q).ne'
  apply M.max_of_continuous
  exact (continuous_const.min (continuous_H.div (continuous_mean _) ne)).sub
    (continuous_const.mul ((continuous_KL _).div (continuous_mean _) ne))

end Model
end CutOverlaps.Lorentz.Spectrum
end
