import ClockSource
import Stability
import OneStatePair.PairRational
import OneStatePair.PairLine

/-!
# One bit of entropy per letter on the cyclic system

The map is x ↦ 2i + b + 2x/5. At a fixed phase the clock contributes
the same translation to both words. Cancelling it reduces separation to
the rational digit theorem of the two-phase example.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
open Alternating (Bit coin noise)

open Scheme
variable {d : ℕ} [NeZero d]

def systemData (d : ℕ) : SimInput (Letter d) ℝ where
  b a := 2 * (a.1.val : ℝ) + a.2.val
  U _ := LinearIsometryEquiv.refl ℝ ℝ
  r _ := 2/5
  pos _ := by norm_num
  small _ := by norm_num

abbrev sys (d : ℕ) [NeZero d] := (systemData d).system
abbrev base (d : ℕ) [NeZero d] := (sys d).bottom (law d)
abbrev report (d : ℕ) [NeZero d] := (sys d).scheme (base d)

private def plain (x : Path Bit) : Path Alternating.Letter := fun k => (0,x k)

private theorem cancel (i : Fin d) (x y : Path Bit) (m : ℕ)
    (z w u v : ℝ) (eq : z - w = u - v) :
    let A := Alternating.input (2/5) (by norm_num) (by norm_num)
    points (sys d).f (chunk m (mark i x)) z - points (sys d).f (chunk m (mark i y)) w =
      points A.system.f (chunk m (plain x)) u - points A.system.f (chunk m (plain y)) v := by
  induction m generalizing z w u v with
  | zero => exact eq
  | succ m ih =>
    dsimp only
    simp only [chunk_add,chunk_one,points,move_append]
    apply ih
    change 2 * ((mark i x (0+(m:ℤ))).1.val:ℝ) + (x (0+(m:ℤ))).val + (2/5:ℝ) * z -
        (2 * ((mark i y (0+(m:ℤ))).1.val:ℝ) + (y (0+(m:ℤ))).val + (2/5:ℝ) * w) =
      2 * ((0:Bit).val:ℝ) + (x (0+(m:ℤ))).val + (2/5:ℝ) * u -
        (2 * ((0:Bit).val:ℝ) + (y (0+(m:ℤ))).val + (2/5:ℝ) * v)
    simp only [mark]
    linarith only [eq]

theorem unique_bits (i : Fin d) (x y : Path Bit) (m : ℕ) (z : ℝ)
    (e : points (sys d).f (chunk m (mark i x)) z = points (sys d).f (chunk m (mark i y)) z) :
    block 0 m x = block 0 m y := by
  have h := cancel i x y m z z z z rfl
  have digits := Alternating.late_unique (r := 2/5) (n := 2) (by norm_num) (by norm_num)
    le_rfl (by norm_num)
    (sub_eq_zero.mp (h.symm.trans (sub_eq_zero.mpr e)))
  funext j
  exact congrArg Prod.snd (congrFun digits j)

private theorem uniform {m : ℕ} (w : Word Bit m) :
    noise.real (MobiusOverlaps.Cuts.cylinder 0 w) = (1/2:ℝ)^m := by
  have single (j : Bit) : coin.real {j} = 1/2 := by
    rw [Alternating.coin,measureReal_def,Tail.Digit.single]
    norm_num
  rw [Alternating.noise,Line.Iid.probability,Line.Iid.weight]
  simp only [single,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable {F : Fin d → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, (law d).state (mark i x) = F i)

include inj ph in
theorem bits (i j : Fin d) (m : ℕ) (ok : i + (m:Fin d) = j) :
    (report d).free (ProbabilityTheory.cond (law d).μ
      (edge (law d) (F i) (F j) m)) m = m := by
  subst j
  rw [condition inj ph]
  let R := (report d).representative m
  obtain ⟨z,hz⟩ := ((law d).room_carries (sys d).measurable _).live
    (active inj ph (i+(m:Fin d)))
  have exact_mass : ∀ᵐ x ∂noise, Report.mass (phase i) R (R (mark i x)) = (1/2:ℝ)^m := by
    filter_upwards [ends ph i m] with x hx
    rw [Report.mass,phase,measureReal_def,Measure.map_apply (mark_m i) (R.fibre_m _),
      ←measureReal_def,←uniform (block 0 m x)]
    apply measureReal_congr
    filter_upwards [ends ph i m] with y hy
    change (R (mark i y) = R (mark i x)) = (block 0 m y = block 0 m x)
    have same : Scheme.ends (law d) m (mark i y) = Scheme.ends (law d) m (mark i x) := by
      rw [Scheme.ends_val,Scheme.ends_val,hx.1,hx.2,hy.1,hy.2]
    apply propext
    rw [show R = (report d).representative m from rfl,(report d).representative_eq m same,hy.2]
    constructor
    · intro sameMap
      have eq : points (sys d).f (chunk m (mark i y)) z -
          points (sys d).f (chunk m (mark i x)) z = 0 := (report d).same_iff.mp sameMap z hz
      exact unique_bits i y x m z (sub_eq_zero.mp eq)
    · intro eq
      have sameWord : block 0 m (mark i y) = block 0 m (mark i x) := by
        funext k
        exact Prod.ext rfl (congrFun eq k)
      rw [← Scheme.letters,← Scheme.letters,sameWord]
      rfl
  change (∫ x, Report.info (phase i) R x ∂noise.map (mark i)) = _
  rw [integral_map (mark_m i).aemeasurable (Report.info_m _ _).aestronglyMeasurable]
  calc
    _ = ∫ _ : Path Bit, (m:ℝ) ∂noise := by
      apply integral_congr_ae
      filter_upwards [exact_mass] with x hx
      rw [Report.info,hx,CutOverlaps.bits,Real.log_pow,one_div,Real.log_inv]
      have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
      field_simp
    _ = (m:ℝ) := by rw [integral_const,probReal_univ,one_smul]

include inj ph in
theorem row_cost (i j : Fin d) (m : ℕ) :
    row (report d) (F i) (F j) m = Rows.mass (law d) (F i) (F j) m * m := by
  change Rows.mass (law d) (F i) (F j) m * (report d).free
    (ProbabilityTheory.cond (law d).μ (edge (law d) (F i) (F j) m)) m = _
  by_cases ok : i + (m:Fin d) = j
  · rw [bits inj ph i j m ok]
  rw [mass inj ph,if_neg ok,zero_mul,zero_mul]

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
end


/-!
# The true dimension and the price of each of the two possible families
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
open Alternating (Bit coin noise)

open Scheme
variable {d : ℕ} [NeZero d]

def alpha : ℝ := Real.log 2 / Real.log (5/2)

theorem bounds : 2/3 < alpha ∧ alpha < 1 := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 5/2)
  have cmp := Real.log_lt_log (by norm_num : (0:ℝ) < (5/2)^2)
    (by norm_num : (5/2:ℝ)^2 < 2^3)
  rw [Real.log_pow,Real.log_pow] at cmp
  norm_num at cmp
  refine ⟨(lt_div_iff₀ p).mpr ?_,(div_lt_one p).mpr ?_⟩
  · linarith only [cmp]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem scaling (d : ℕ) [NeZero d] : factor (law d) (sys d) = alpha := by
  have exponent : Trip.chi (law d) (sys d).ρ = Real.log (5/2) := by
    change (∫ _ : Path (Letter d), -Real.log (2/5) ∂(law d).μ) = _
    rw [integral_const,probReal_univ,one_smul,← Real.log_inv]
    norm_num
  rw [factor,exponent,alpha]

theorem rate (d : ℕ) [NeZero d] : (report d).rate = 1 := by
  obtain ⟨F,inj,ph⟩ := phases d
  have yes := active inj ph 0
  haveI := Rows.often yes yes
  apply tendsto_nhds_unique (Rows.conditional_rate (report d) yes yes)
  apply tendsto_const_nhds.congr'
  filter_upwards [Rows.live (law d) (F 0) (F 0),
    (Rows.large (law d) (F 0) (F 0)).eventually (eventually_gt_atTop (0:ℕ))] with m h hm
  have ok : 0 + (m:Fin d) = 0 := by
    by_contra no
    rw [mass inj ph,if_neg no] at h
    exact lt_irrefl _ h
  change 0 < m at hm
  rw [bits inj ph 0 0 m ok,div_self (by positivity)]

theorem dimension (d : ℕ) [NeZero d] :
    Ball.Hausdorff ((sys d).measure (law d)) alpha := by
  obtain ⟨F,inj,ph⟩ := phases d
  have yes := active inj ph 0
  have compatible := (systemData d).compatible (law d)
  have least := (compatible.relative (base d) _ yes).1
  have val := short_value yes (line_bound (base d) _) least
  change (sys d).relative (base d) = min 1 ((report d).rate * factor (law d) (sys d)) at val
  rw [rate,one_mul,scaling,min_eq_right bounds.2.le] at val
  rw [← val]
  exact compatible.exact

abbrev full (d : ℕ) [NeZero d] := entire (law d) (sys d)

theorem proper (d : ℕ) [NeZero d] : base d < full d := by
  apply lt_of_le_of_ne (le_entire (base d))
  obtain ⟨F,inj,ph⟩ := phases d
  have h := row_cost inj ph 0 1 1
  rw [mass inj ph,if_pos (by simp),Nat.cast_one,mul_one] at h
  intro eq
  unfold report at h
  rw [eq,row_entire] at h
  exact (one_div_pos.mpr (show (0:ℝ) < d by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))).ne h

variable {F : Fin d → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, (law d).state (mark i x) = F i)

include inj ph in
theorem prices (i j : Fin d) (n L : ℕ) (z : ℝ) :
    Centre.price (F i) (F j) (base d) n L z (base d) =
      letters (law d) (F i) (F j) n L / z * alpha ∧
    Centre.price (F i) (F j) (base d) n L z (full d) = 1 := by
  have yes := active inj ph i
  have dim : (height (F i) (full d) : ℝ) = (height (F i) (base d) : ℝ) + 1 := by
    have upper := line_bound (base d) (F i)
    have lower := height_strict yes (proper d)
    exact_mod_cast le_antisymm upper (Nat.succ_le_of_lt lower)
  constructor
  · simp only [Centre.price,sub_self,zero_add,scaling]
    have each := row_cost inj ph i j
    unfold report at each
    simp only [each,letters]
  · simp only [Centre.price,full,row_entire,Finset.sum_const_zero,zero_div,zero_mul,add_zero]
    unfold full at dim
    linarith only [dim]

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
end


/-!
# Sharpness examples for the moving-window denominators

The two cut positions are moved independently. The true normalization is
the letter mass Z. At period three, KW fails already on the first
nontrivial window, while K L² π_s π_t can make the wrong decision at
arbitrarily large centres when the width stays at one.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
open Alternating (Bit coin noise)

abbrev index (k : ℕ) := 3*k+2
abbrev process := law 3
abbrev zeroFamily := base 3
abbrev whole := full 3

def cost (s n L : ℕ) (z : ℝ) := Centre.price s s zeroFamily n L z

/-- The choices over the zero base are exactly the two displayed ones. -/
theorem two_families {s : ℕ} (live : s ∈ process.active) :
    zeroFamily < whole ∧ ∀ V, zeroFamily ≤ V → V = zeroFamily ∨ V = whole :=
  ⟨proper 3,fun _ tv => alternatives live (line_bound zeroFamily s) tv⟩

variable {F : Fin 3 → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, process.state (mark i x) = F i)

include inj ph

theorem small_window (i : Fin 3) :
    visits process (F i) (F i) 0 2 = 1/3 ∧ letters process (F i) (F i) 0 2 = 1 := by
  have congruent (k : ℕ) : i + (k : Fin 3) = i ↔ (k:Fin 3) = 0 := by
    exact ⟨fun h => add_left_cancel (h.trans (add_zero i).symm),
      fun h => by rw [h,add_zero]⟩
  unfold process
  simp only [visits, letters, pairs, Finset.sum_product, Finset.sum_range_succ,
    Finset.sum_range_zero, length, mass inj ph, congruent]
  norm_num [show (2:Fin 3) ≠ 0 by decide, show (3:Fin 3) = 0 by decide]
  decide

theorem thin_window (i : Fin 3) (k : ℕ) :
    visits process (F i) (F i) (index k) 1 = 1/3 ∧
    letters process (F i) (F i) (index k) 1 = ((index k : ℝ) + 1)/3 ∧
    share process (F i) (F i) = 1/9 := by
  have ok : i + (↑(1 + index k) : Fin 3) = i := by
    have step : 1 + index k = 3*(k+1) := by unfold index; omega
    rw [step,Nat.cast_mul,Fin.natCast_self,
      zero_mul,add_zero]
  unfold process
  simp only [visits,letters,pairs,Finset.sum_product,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,add_zero,length,Nat.sub_zero,mass inj ph,if_pos ok,
    share,marginal inj ph]
  norm_num [ok]
  ring

omit inj ph in
theorem centres_grow : Tendsto (fun k => index k + 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  unfold index
  omega

def Reversal (s n L : ℕ) (z multiplier : ℝ) : Prop :=
  let Z := letters process s s n L
  0 < visits process s s n L ∧ 0 < z ∧
  cost s n L Z zeroFamily = alpha ∧ cost s n L Z whole = 1 ∧
  cost s n L z zeroFamily = multiplier * alpha ∧ cost s n L z whole = 1 ∧
  cost s n L Z zeroFamily < cost s n L Z whole ∧
  cost s n L z whole < cost s n L z zeroFamily

private theorem reversal (i : Fin 3) (n L : ℕ) {z r : ℝ}
    (hit : 0 < visits process (F i) (F i) n L)
    (pos : 0 < z)
    (ratio : letters process (F i) (F i) n L / z = r)
    (large : 3/2 ≤ r) : Reversal (F i) n L z r := by
  have zpos : 0 < letters process (F i) (F i) n L := by
    rw [div_eq_iff pos.ne' |>.mp ratio]
    exact mul_pos (by linarith only [large]) pos
  have strict : 1 < r * alpha :=
    lt_of_lt_of_le (show 1 < (3/2)*alpha by linarith only [bounds.1])
      (mul_le_mul_of_nonneg_right large (by linarith only [bounds.1]))
  have actual := prices inj ph i i n L (letters process (F i) (F i) n L)
  have alt := prices inj ph i i n L z
  change _ = letters process (F i) (F i) n L / z * alpha ∧ _ at alt
  change _ = letters process (F i) (F i) n L / letters process (F i) (F i) n L * alpha ∧ _ at actual
  rw [ratio] at alt
  rw [div_self zpos.ne',one_mul] at actual
  refine ⟨hit,pos,actual.1,actual.2,alt.1,alt.2,?_,?_⟩
  · exact actual.1.trans_lt (bounds.2.trans_eq actual.2.symm)
  · exact alt.2.trans_lt (strict.trans_eq alt.1.symm)

/-- Replacing Z by the central length times the visit mass can fail at a finite window. -/
theorem nominal (i : Fin 3) :
    Reversal (F i) 0 2 (2 * visits process (F i) (F i) 0 2) (3/2) := by
  obtain ⟨v,z⟩ := small_window inj ph i
  apply reversal inj ph i 0 2
  · rw [v]; norm_num
  · rw [v]; norm_num
  · rw [v,z]; norm_num
  exact le_rfl

/-- Direct replacement by the product of the state probabilities fails
at arbitrarily large central lengths with width one. -/
theorem product (i : Fin 3) (k : ℕ) :
    Reversal (F i) (index k) 1
      (((index k : ℝ)+1) * (1:ℝ)^2 * share process (F i) (F i)) 3 := by
  obtain ⟨v,z,p⟩ := thin_window inj ph i k
  apply reversal inj ph i (index k) 1
  · rw [v]; norm_num
  · rw [p]; positivity
  · rw [p,z]
    have h : 0 < (index k : ℝ) + 1 := by positivity
    field_simp
    ring
  norm_num

omit inj ph in
/-- Both failures for one system of six real similarities, using the same
fixed state pair. No conditional entropy or row mass is an input. -/
theorem counterexample :
    Ball.Hausdorff ((sys 3).measure process) alpha ∧
    Tendsto (fun k => index k + 1) atTop atTop ∧
    ∃ s ∈ process.active, zeroFamily < whole ∧
      (∀ V, zeroFamily ≤ V → V = zeroFamily ∨ V = whole) ∧
      Reversal s 0 2 (2 * visits process s s 0 2) (3/2) ∧
      ∀ k, Reversal s (index k) 1 (((index k : ℝ)+1) * 1^2 * share process s s) 3 := by
  obtain ⟨F,one,read⟩ := phases 3
  have yes := active one read 0
  exact ⟨dimension 3,centres_grow,F 0,yes,(two_families yes).1,(two_families yes).2,
    nominal one read 0, product one read 0⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic
end
