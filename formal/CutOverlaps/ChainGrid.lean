import CutOverlaps.PacketGainReuseWindow
import CutOverlaps.PacketGainRowGrid
import CutOverlaps.PacketGainRowWindow
import CutOverlaps.PacketGainSampleSeed
import DistinctPressure.GuardedTail

/-! Exact floor readings on the unit interval. Two nearby points can differ only by crossing a dyadic endpoint, including the right endpoint at one. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

def ends (m : ℕ) := Finset.Icc (0:ℤ) (2^m)

def edgeSet (m v : ℕ) (i : ℤ) : Set ℝ :=
  Icc ((i:ℝ)*period m-period v) ((i:ℝ)*period m+period v)

def fringe (m v : ℕ) := ⋃ i ∈ ends m, edgeSet m v i

theorem end_count (m : ℕ) : (ends m).card = 2^m+1 := by
  rw [ends,Int.card_Icc]
  rw [show (2:ℤ)^m+1-0 = ↑((2:ℕ)^m+1) by simp,Int.toNat_natCast]

theorem ends_mem (m : ℕ) {x : ℝ} (hx : x ∈ unitInterval) : digit m 0 x ∈ ends m := by
  have z : digit m 0 0 = 0 := by simp [digit]
  have o : digit m 0 1 = 2^m := by
    rw [digit,period,tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simp
    simpa only [Int.cast_pow,Int.cast_ofNat] using Int.floor_intCast (R := ℝ) ((2:ℤ)^m)
  exact Finset.mem_Icc.mpr ⟨z.ge.trans (digit_mono m 0 hx.1),
    (digit_mono m 0 hx.2).trans o.le⟩

theorem greater {x y : ℝ} (hy : y ∈ unitInterval)
    (diff : digit m 0 x < digit m 0 y) (small : |x-y| ≤ period v) :
    x ∈ fringe m v ∧ y ∈ fringe m v := by
  have gap : (digit m 0 x:ℝ)+1 ≤ digit m 0 y := by
    exact_mod_cast (show digit m 0 x+1 ≤ digit m 0 y by omega)
  have one := (upper m 0 x).trans_le (mul_le_mul_of_nonneg_right gap (period_pos _).le)
  have two := lower m 0 y
  have mem := ends_mem m hy
  have le := (abs_le.mp small).1
  constructor <;> refine mem_iUnion₂.mpr ⟨_,mem,?_,?_⟩ <;>
    linarith only [one,two,le,period_pos v]

theorem no_crossing {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval)
    (far : x ∉ fringe m v) (small : |x-y| ≤ period v) : digit m 0 y = digit m 0 x := by
  rcases lt_trichotomy (digit m 0 x) (digit m 0 y) with h|h|h
  · exact (far (greater hy h small).1).elim
  · exact h.symm
  rw [abs_sub_comm] at small
  exact (far (greater hx h small).2).elim

end CutOverlaps.History.Ordinary
end

/-! The spare factor in the logarithmic precision swallows all dyadic endpoints and a loss exponential in n, uniformly over h at least n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

theorem half_bound (nn : 0 ≤ h) : h ≤ 4 * Scale.resolution (h/2) := by
  have a : ⌈h/2⌉₊ < (2:ℕ)^⌈h/2⌉₊ := Nat.lt_two_pow_self
  have b : (⌈h/2⌉₊:ℝ) ≤ (depth (h/2):ℝ) := Nat.cast_le.mpr a.le
  linarith only [Nat.le_ceil (h/2),b,depth_le (show 0 ≤ h/2 by positivity)]

theorem gap (pos : 0 < d) (cost : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop, ∀ ζ < (1:ℝ)/20,
      (precision (h/2):ℝ)+(C+3)*h ≤ d*(depth ((1-ζ)*h):ℝ) := by
  obtain ⟨L,big⟩ := pow_unbounded_of_one_lt ((1+4*(C+3))/d)
    (by norm_num : (1:ℝ) < 2)
  have room : 1+4*(C+3) ≤ d * Scale.resolution (L:ℝ) := by
    rw [Scale.resolution,Real.rpow_natCast,mul_comm d]
    exact ((div_lt_iff₀ pos).mp big).le
  filter_upwards [eventually_ge_atTop (4*(L:ℝ))] with h large
  intro ζ low
  have nn : 0 ≤ h := le_trans (by positivity) large
  have le : (L:ℝ)+h/2 ≤ (1-ζ)*h := by
    linarith only [large,nn,mul_le_mul_of_nonneg_right low.le nn]
  have small := (Scale.resolution_mono le).trans (depth_ge _)
  rw [Scale.resolution,Real.rpow_add (by norm_num : (0:ℝ) < 2)] at small
  have p : 0 ≤ Scale.resolution (h/2) := by unfold Scale.resolution; positivity
  have first : (precision (h/2):ℝ) ≤ Scale.resolution (h/2) := Nat.floor_le p
  have total : (1+4*(C+3)) * Scale.resolution (h/2) ≤ d*(depth ((1-ζ)*h):ℝ) := by
    refine (mul_le_mul_of_nonneg_right room p).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left small pos.le
  linarith only [first,total,mul_le_mul_of_nonneg_left (half_bound nn) (by positivity : 0 ≤ C+3)]

theorem endpoints {a : ℝ} (room : (m:ℝ)+2+a ≤ -(n:ℝ)) :
    ((2:ℝ)^m+1) * (2*(2:ℝ)^a) ≤ ((2:ℝ)^n)⁻¹ := by
  have one : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)^m+2^m) * (2*(2:ℝ)^a) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl one) (by positivity)
    _ = (2:ℝ)^((m:ℝ)+2+a) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_two]
      ring
    _ ≤ (2:ℝ)^(-(n:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) room
    _ = _ := by rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]

end CutOverlaps.History.Ordinary
end

/-! Keep the true initial scale in the telescoping step. Freezing the curve on the unused interval leaves every one-step inequality unchanged. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

open DistinctPressure.Scale CollisionSum

variable {s : ℕ} {r b I M : ℝ}

theorem first {A B R : ℝ → ℝ} {e j H l : ℝ}
    (hn : 0 < l) (hε : 0 < ε) (hm : Margins ε s r ζ)
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (ha : Monotone A) (hb : Monotone B) (hI : ∀ x, A x ≤ I)
    (hr : ∀ x, 0 ≤ R x) (hr' : ∀ x, R x ≤ j)
    (hfin : ∃ t : ℝ, ∀ x, t ≤ x → B x = H)
    (hstep : Step A B R l ε ζ C e) (hh : l ≤ h) :
    H - B (2 * h) ≤ (1 + 2 * ε) * (I - A ((1-ζ)*h)) +
      4 * C / (3 * h ^ 2) + e * j := by
  let A' := fun t => A (max t ((1-ζ)*h))
  have mono : Monotone A' := fun _ _ le => ha (max_le_max le le_rfl)
  have low := hm.2.2.2.2.2.1
  have pos := hn.trans_le hh
  have once : Step A' B R h ε ζ C e := by
    intro x hx
    have start : (1-ζ)*h ≤ (1-ζ)*x :=
      mul_le_mul_of_nonneg_left hx (by linarith only [low])
    have stop : (1-ζ)*h ≤ (2+6*ζ)*x := by
      refine start.trans (mul_le_mul_of_nonneg_right ?_ (pos.le.trans hx))
      linarith only [hm.2.2.2.2.1]
    unfold A'
    rw [max_eq_left start,max_eq_left stop]
    exact hstep _ (hh.trans hx)
  have pay := tail pos hε hm hC he mono hb (fun _ => hI _) hr hr' hfin once h le_rfl
  unfold A' at pay
  rw [max_eq_right (by nlinarith only [low,pos] : h/2 ≤ (1-ζ)*h)] at pay
  exact pay

end CutOverlaps.History.Ordinary
end

/-! An explicit tail price for replacing the translated grid by the ordinary floor grid on a coarser scale. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

theorem prob (q : Source K) {p : ℝ}
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period v)} ≤ p)
    (x : ℝ) : q.paths.real {z | q.output z ∈ Icc x (x+period v)} ≤ p := by
  have s : MeasurableSet {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)} :=
    measurable_subtype_coe measurableSet_Icc
  exact (q.seed_map.measureReal_preimage s.nullMeasurableSet).trans_le (power x)

theorem fringe_bound (q : Source K) (m : ℕ) {p : ℝ}
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period v)} ≤ p) :
    q.paths.real (q.output ⁻¹' fringe m v) ≤ ((2:ℝ)^m+1) * (2*p) := by
  have one (i : ℤ) (_ : i ∈ ends m) :
      q.paths.real (q.output ⁻¹' edgeSet m v i) ≤ 2*p := by
    let x := (i:ℝ)*period m
    have sub : q.output ⁻¹' edgeSet m v i ⊆
        {z | q.output z ∈ Icc (x-period v) (x-period v+period v)} ∪
        {z | q.output z ∈ Icc x (x+period v)} := by
      intro z hz
      rcases le_total (q.output z) x with le | le
      · exact Or.inl ⟨hz.1,by rw [sub_add_cancel]; exact le⟩
      · exact Or.inr ⟨le,hz.2⟩
    rw [two_mul]
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add (prob q power _) (prob q power _)))
  simp only [fringe,preimage_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum one).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,end_count]
  push_cast
  rfl

theorem gate_price (q : Source K) {p : ℝ}
    (coarse : precision t ≤ depth u)
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period (depth u))} ≤ p) :
    entropy q.paths univ (q.atScale t) (q.gate u) ≤
      ((2:ℝ)^(precision t)+1) * (2*p) * three := by
  have ls : Lists (q.atScale t) (q.gate u) 3 :=
    triple (location_at q.model (precision t)) (fun x y h =>
      (q.gate_size u x y h).trans (tolerance_anti (Nat.cast_le.mpr coarse)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_bound q (precision t) power)
    three_nonneg)
  apply ls.rare q.paths (by decide)
  intro x outside y hy
  exact (location_at q.model _ x y).mpr
    (no_crossing (q.output_in x) (q.output_in y) outside (q.gate_size u x y hy))

theorem grid_price (q : Source K) {p : ℝ}
    (coarse : precision t ≤ depth u)
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period (depth u))} ≤ p) :
    q.curve t ≤ q.track u + ((2:ℝ)^(precision t)+1) * (2*p) * three := by
  have h := exchange q.paths (words q.A 1) (blank _) (q.atScale t) (q.gate u)
  exact h.trans (add_le_add le_rfl
    ((entropy_mono _ MeasurableSet.univ _ (snd _ _)).trans (gate_price q coarse power)))

end CutOverlaps.History.Ordinary
end

/-! Uniformly over all larger logarithmic resolutions, the ordinary reading costs at most three times 2 to the minus n in the entropy comparison. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

def Power (q : Source K) (n : ℕ) (d C : ℝ) :=
  ∀ v : ℕ, ∀ x : ℝ, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period v)} ≤
    (2:ℝ)^(-d*v+C*n)

theorem change_grid (pos : 0 < d) (cost : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : Set unitInterval} (q : Source K), Power q n d C →
      ∀ ζ < (1:ℝ)/20, ∀ h : ℝ, n ≤ h →
        q.curve (h/2) ≤ q.track ((1-ζ)*h) + ((2:ℝ)^n)⁻¹ * three := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (gap pos cost)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop l),
    eventually_ge_atTop 1] with n large live
  intro K q power ζ small h hh
  have one : (1:ℝ) ≤ n := by exact_mod_cast live
  have hpos : 0 < h := lt_of_lt_of_le zero_lt_one (one.trans hh)
  have le : h/2 ≤ (1-ζ)*h := by nlinarith only [small,hpos]
  have coarse := (precision_le _).trans (depth_mono le)
  have price := grid_price q coarse (power _)
  refine price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (endpoints ?_) three_nonneg))
  have bound := hl h (large.trans hh) ζ small
  linarith only [bound,one,hh,mul_le_mul_of_nonneg_left hh cost]

open DistinctPressure.Scale CollisionSum

variable {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X]
    {p : X → ℝ} {A : ℝ → ℝ} {s : ℕ} {r b I M : ℝ}

theorem from_rows (hn : 0 < n) (hM : 0 < M)
    (hp : ∀ x, 0 < p x) (hp' : ∑ x, p x = 1)
    (hx : (Fintype.card X : ℝ) ≤ M ^ n)
    (ha : Monotone A) (hI : ∀ x, A x ≤ I)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Margins ε s r ζ) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hsmall : b ≤ ((M ^ 2 * 8) ^ n)⁻¹)
    (obs : ∀ x : ℝ, n ≤ x → Nonempty (RowTest p A (M ^ n) b ε ζ C x))
    (hh : n ≤ h) :
    CollisionSum.entropy p id - Scale.score p (M ^ n) (2 * h) ≤
      (1 + 2 * ε) * (I - A ((1-ζ)*h)) + 4 * (2 * C) / (3 * h ^ 2) +
        2 * ((8 : ℝ) ^ n)⁻¹ / Real.log 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := pow_pos hM n
  have hδ := penalty_nonneg (V := X) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
  refine le_trans ?_ (add_le_add_right
    ((mul_comm _ _).le.trans (dyadic_budget (X := X) (V := X) hM n hb hsmall hx hx)) _)
  refine first hn' hε hm (by positivity) hδ ha (score_mono hp hR) hI
    (count_lower (M ^ n)) (count_upper (M ^ n)) (score_exact p (M ^ n)) ?_ hh
  intro x hx'
  obtain ⟨o⟩ := obs x hx'
  exact o.charge hp hp' ha hR hb hb' hε hε' hm.2.2.2.2.1 hC (hn'.trans_le hx')

end CutOverlaps.History.Ordinary
end

/-! The real packet entropy on the left equals the difference of the finite scores. The entire error is uniform over all h at least n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

def error (ε C : ℝ) (n : ℕ) :=
  (1+2*ε) * (((2:ℝ)^n)⁻¹ * three) + 4*(2*C)/(3*(n:ℝ)^2) +
    2*((8:ℝ)^n)⁻¹ / Real.log 2

theorem error_zero (ε C : ℝ) : Tendsto (error ε C) atTop (𝓝 0) := by
  have p (b : ℝ) (hb : 1 < b) : Tendsto (fun n : ℕ => (b^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop
  have first := ((p 2 (by norm_num)).mul_const three).const_mul (1+2*ε)
  have last := ((p 8 (by norm_num)).const_mul 2).div_const (Real.log 2)
  have second := (tendsto_const_nhds (x := 4*(2*C))).div_atTop
    ((tendsto_const_mul_pow_atTop (by decide : 2 ≠ 0)
      (by norm_num : (0:ℝ) < 3)).comp tendsto_natCast_atTop_atTop)
  simpa only [error,zero_mul,mul_zero,zero_div,zero_add,Function.comp_apply] using (first.add second).add last

variable {X : Type*} [MetricSpace X] [Fintype X] {p : X → ℝ}

theorem conditional (q : Source K) (u : q.A → X) (R t : ℝ)
    (law : ∀ x, q.ν.real (u ⁻¹' {x}) = p x) :
    entropy q.paths univ (symbol u) (symbol (Scale.part R t ∘ u)) =
      CollisionSum.entropy p id - Scale.score p R t := by
  have ref : (symbol u).refines (symbol (Scale.part R t ∘ u)) := by
    intro w z same
    exact congrArg (Scale.part R t) (show u (z 0) = u (w 0) from same)
  have eq : entropy q.paths univ (symbol u) (blank _) = CollisionSum.entropy p id := by
    exact (symbol_price q.ν u).trans (price_on_support q.ν u law id)
  rw [refinement_cost _ ref,eq,Source.paths,component_price q.ν u law]

end CutOverlaps.History.Ordinary
end

/-! Corollary 4.9.1. The curve in the conclusion uses the genuine unshifted floor at depth floor(2^(h/2)). The hypotheses before the comparison are the power estimate and the finite layer tests generated by the packet construction. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

open Scale

variable {s : ℕ} {r M T : ℝ}

theorem tail (pos : 0 < d) (cost : 0 ≤ T)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Margins ε s r ζ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : Set unitInterval} (q : Source K)
      {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {G : Type} [Fintype G]
      (g : q.A → G) (u : q.A → X) (p : X → ℝ) {l : ℕ} {M b : ℝ},
      Power q n d T → 0 < M → (Fintype.card X:ℝ) ≤ M^n →
      (∀ x, 0 < p x) → (∑ x, p x = 1) →
      Factors q.ν g u (q.prior g) p →
      q.Sensitive g u → q.Inverse l → l ≤ n^2 →
      0 ≤ b → b ≤ 1 → b ≤ ((M^2*8)^n)⁻¹ →
      (∀ x : ℝ, n ≤ x → q.Layer g u (M^n) b ε ζ C x) →
      ∀ h : ℝ, n ≤ h →
        Cells.entropy q.paths univ (symbol u) (symbol (part (M^n) (2*h) ∘ u)) ≤
          (1+2*ε)*(q.data.information-q.curve (h/2)) + error ε (C+4*three) n := by
  have small := hm.2.2.2.2.2.1
  filter_upwards [change_grid pos cost,Source.eventual_room hm.2.2.2.2.1 small,
    eventually_ge_atTop 1] with n transfer fits hn
  intro K q X _ _ _ G _ g u p l M b power hM card hp hp' law sensitive inv per hb hb' tiny
    layers h hh
  have positive : 0 ≤ C+4*three :=
    add_nonneg hC (mul_nonneg (by norm_num) three_nonneg)
  have rows := q.layers g u law hp (pow_pos hM n) card sensitive inv per hε' small fits layers
  have bound := from_rows hn hM hp hp' card q.track_mono q.track_le hε hε' hm positive hb hb'
    tiny rows hh
  rw [conditional _ _ _ _ (q.target_marginal g u law)]
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have smaller := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*(2*(C+4*three)))
    (by positivity : (0:ℝ) < 3*(n:ℝ)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn.le hh 2) (by norm_num : (0:ℝ) ≤ 3))
  have grid := transfer q power ζ small h hh
  unfold error
  linarith only [bound,smaller,mul_le_mul_of_nonneg_left grid (by positivity : 0 ≤ 1+2*ε)]

end CutOverlaps.History.Ordinary
end

/-! Applying the tail comparison to the actual packet and its component metric, with arbitrary finite target probabilities. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

open TestGeometry Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {s : ℕ} {r T : ℝ}

def packetError (ε : ℝ) := error ε (6+4*three)

theorem packetError_zero (ε : ℝ) : Tendsto (packetError ε) atTop (𝓝 0) :=
  error_zero _ _

theorem packet (pos : 0 < d) (cost : 0 ≤ T)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Scale.Margins ε s r ζ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K) (o : Source K) (old : Original G o) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {w : LipEnd unitInterval → ℝ}
      (z : ThreeSegment G) (law : G.family.system.Target n w) (hn : 0 < n) (copies : 0 < m),
      letI := targetMetric G analytic z.d n
      let q := z.draw old analytic inv law hn copies
      let u := z.target old analytic inv law hn copies
      Power q n d T →
      (∀ (e : z.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
        ((z.render old e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ)) →
      z.rowChecks old analytic inv law hn copies ε ζ →
      ∀ h : ℝ, n ≤ h →
        Cells.entropy q.paths univ (symbol u) (classes q u (2*h)) ≤
          (1+2*ε)*(q.data.information-q.curve (h/2)) + packetError ε n := by
  filter_upwards [tail pos cost hε hε' hm (by norm_num : (0:ℝ) ≤ 6)] with n ready
  intro m w z law hn copies
  letI := targetMetric G analytic z.d n
  let q := z.draw old analytic inv law hn copies
  let u := z.target old analytic inv law hn copies
  let g := fun a : q.A => (z.extras old analytic inv law hn copies a,
    z.copies old analytic inv law hn copies a)
  letI := Scale.support_nonempty G.family.system n
  dsimp only
  intro power short checks
  obtain ⟨b,hb,cap,tiny,rows⟩ := checks
  have hM : (0:ℝ) < G.family.system.letters.card :=
    Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  exact ready q g u _ power hM (Scale.support_card G.family.system n)
    (Scale.law_positive law) (Scale.law_total law) (z.factors old analytic inv law hn copies)
    ((z.frame old analytic inv law hn copies).sensitive analytic)
    (z.inverse old analytic inv law hn copies short) le_rfl hb cap tiny
    (fun x large => q.probed_layer u g (rows x large))

end CutOverlaps.History.Ordinary
end
