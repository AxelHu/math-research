import CutOverlaps.ConformalDerivative
import CutOverlaps.ConformalSampling

/-! The sup distance of the sample images and the full discrepancy agree up to a factor of two. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} [Fintype J] (v : J → Path A) (norm : normsProducts f o v 2)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem height_le {K : Set E} {a : ℝ} {F G : Lift E} (small : SectionForm.bounded K F G a)
    (x : E) (hx : x ∈ K) (peak : heightDiff K F G = ‖delta F G x‖) :
    heightDiff K F G ≤ a := peak.trans_le (small.norm hx)

include q ho norm in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem compare_height (u w : Word A n) :
    dist (measuresAt f o v u) (measuresAt f o v w) ≤
      heightDiff K₀ (Pulse.word f u) (Pulse.word f w) ∧
    heightDiff K₀ (Pulse.word f u) (Pulse.word f w) ≤
      2 * dist (measuresAt f o v u) (measuresAt f o v w) := by
  obtain ⟨x,hx,bd⟩ := peaks ho (Pulse.insideU q u) (Pulse.insideU q w)
  have nn := Core.height_nonneg ho (Pulse.insideU q u) (Pulse.insideU q w)
  refine ⟨(dist_pi_le_iff nn).mpr fun _ => bd _ (mem_range_self _),?_⟩
  have a := norm n (extend u) (extend w)
    (dist (measuresAt f o v u) (measuresAt f o v w)) dist_nonneg
  rw [←product_path,←product_path,read_extend,read_extend] at a
  exact height_le (a ((dist_pi_le_iff dist_nonneg).mp le_rfl)) _
    (mem_range_self x) hx

theorem two_margin {l : ℕ} (pos : 1 ≤ l) : period l * 2 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (shorter pos) zero_le_two).trans ?_
  rw [period,tolerance_nat]
  norm_num

theorem four_margin {l : ℕ} (pos : 2 ≤ l) : period l * 4 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (shorter pos) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [period,tolerance_nat]
  norm_num

end Bearing
end CutOverlaps.Lorentz
end

/-! The number of spellings costs a linear number of dyadic levels. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

open Step
variable {A : Type*} [Fintype A] [Nonempty A] {l b n : ℕ}

def times (A : Type*) [Fintype A] := 2*Fintype.card A+3

theorem times_pos (A : Type*) [Fintype A] : 0 < times A := by unfold times; omega

theorem dyadic_div (A : Type*) [Fintype A] [Nonempty A] (n b l : ℕ)
    (le : b+Fintype.card A*n ≤ l) :
    period l ≤ period b / (Fintype.card (Word A n) : ℝ) := by
  apply (shorter le).trans
  rw [Angles.period_add,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_of_le_one_right (period_pos _).le
  rw [period,tolerance_nat,div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact card_bound A n

theorem slack_mesh (hn : 0 < n) (hi : times A*n ≤ l) :
    period (b+l) ≤ mesh (Word A n) b := by
  apply dyadic_div
  unfold times at hi
  rw [Nat.add_mul,Nat.mul_assoc] at hi
  omega

theorem slack_union (A : Type*) [Fintype A] [Nonempty A] (hn : 0 < n) :
    2*period (times A*n) ≤ period (reserve A n) / (Fintype.card (Word A n) : ℝ) := by
  let j := reserve A n + Fintype.card A*n
  have hi : j+1 ≤ times A*n := by
    unfold times j reserve
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  apply (mul_le_mul_of_nonneg_left (shorter hi) zero_le_two).trans
  rw [←Phase.finer]
  exact dyadic_div A n (reserve A n) j le_rfl

theorem slack_one (A : Type*) [Fintype A] [Nonempty A] (n b : ℕ) :
    mesh (Word A n) b ≤ period (b+1) :=
  div_le_self (period_pos _).le (by exact_mod_cast Fintype.card_pos (α := Word A n))

end Bearing
end CutOverlaps.Lorentz
end

/-! Uniform tests on the small distance shells of successive metric cuts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} [Fintype J] (v : J → Path A) (norm : normsProducts f o v 2)

include q ho norm in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shell (u w : Word A n) (hn : 0 < n) (hi : times A*n ≤ l)
    (lo : mesh (Word A n) b < dist (measuresAt f o v w) (measuresAt f o v u))
    (up : dist (measuresAt f o v w) (measuresAt f o v u) ≤ tolerance b) :
    annulus (0+b) l (heightDiff K₀ (Pulse.word f u) (Pulse.word f w)) := by
  obtain ⟨left,right⟩ := compare_height (q := q) (ho := ho) v norm u w
  rw [dist_comm] at lo up
  rw [Nat.zero_add]
  have pos := (Nat.mul_pos (times_pos A) hn).trans_le hi
  refine ⟨(slack_mesh hn hi).trans (lo.le.trans left),?_⟩
  apply (mul_le_mul_of_nonneg_left (right.trans (mul_le_mul_of_nonneg_left up zero_le_two))
    (period_pos _).le).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le (two_margin pos)

omit [Nonempty ι] in
theorem Stage.hit_word {w : Word A n} (x : Path A) (eq : block 0 n x = w) :
    β/2 * (r.trial n).real ((words A n).atPoint x) ≤
      (r.trial n).real (r.test n (Pulse.word f w) i b ∩ (words A n).atPoint x) := by
  rw [r.mass,eq,mul_comm (β/2)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply r.correct (Pulse.insideU q _) (Pulse.insideU q _)
  intro y _
  rw [dist_self]
  exact div_nonneg (period_pos _).le (by norm_num)

include norm in
theorem Stage.miss_word (x : Path A) (w : Word A n)
    (hn : 0 < n) (hi : times A*n ≤ l) (deep : n*clk.upper+clk.margin ≤ l)
    (scale : j = times A*n) (long : z ≤ b)
    (lo : mesh (Word A n) b < dist (measuresAt f o v w) (measuresAt f o v (block 0 n x)))
    (up : dist (measuresAt f o v w) (measuresAt f o v (block 0 n x)) ≤ tolerance b) :
    (r.trial n).real (r.test n (Pulse.word f w) 0 b ∩ (words A n).atPoint x) ≤
      (period (reserve A n) / Fintype.card (Word A n)) * (r.trial n).real ((words A n).atPoint x) := by
  have a := Pulse.insideU q (block 0 n x)
  have h : (Pulse.word f w).forward K₀ := product_forward _ (q.range_forward ho) _
  have ann := shell (q := q) (ho := ho) v norm _ _ hn hi lo up
  have sz := (clk.rate n w).lower.enlarge
    ((Nat.add_le_add_right (clk.cap _ w) clk.margin).trans deep)
  rw [r.mass,mul_comm _ ((r.trial n).real _)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  refine le_trans ?_ (slack_union A hn)
  rw [←scale]
  apply r.incorrect a a (Pulse.insideU q _) h long _ ann sz
  intro y _
  rw [dist_self]
  exact div_nonneg (period_pos _).le (by norm_num)

end Bearing
end CutOverlaps.Lorentz
end

/-! One independent continuation for all occupied cuts. No minimum spacing or word length bound on the depth is used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} [Fintype J] (v : J → Path A) (norm : normsProducts f o v 2)

open Decision

include norm in
theorem Stage.all_bands (hn : 0 < n) (hi : times A*n ≤ l) (deep : n*clk.upper+clk.margin ≤ l)
    (scale : j = times A*n) {O : Cells (Path A)} (reads : r.reads n O) (long : z ≤ b)
    (used : occupied (block 0 n) (measuresAt f o v) b) :
    AtBand (r.trial n) (words A n) O univ (block 0 n) (measuresAt f o v) b
      (β/2) (period (reserve A n)) := by
  obtain ⟨x,y,lo,up⟩ := used
  have hit : potential f o n (0+b) l :=
    ⟨_,_,shell (q := q) (ho := ho) v norm (block 0 n y) (block 0 n x) hn hi
      ((slack_one A n b).trans_lt lo) up⟩
  intro w _
  refine ⟨⟨r.test n (Pulse.word f w) 0 b,r.meas,reads 0 b hit w,?_,?_⟩⟩
  · exact fun x _ eq => r.hit_word x eq
  exact fun x _ => r.miss_word v norm x w hn hi deep scale long

variable {a Z : ℕ}

def calibrated (clk : Clock f o) (a : ℕ) :=
  2 ≤ a ∧ clk.upper+clk.margin ≤ a

include norm in
theorem exact_tests (pos : 0 < β) (large : calibrated clk a)
    (stage : ∀ᶠ j : ℕ in atTop, Nonempty (Stage ho e p N T s clk k j (a*j) (Z*j) β)) :
    q.exactTests ho p v := by
  have tend : Tendsto (fun n => times A*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (times_pos A)) tendsto_id
  refine ⟨k+3,Z*times A,Z*times A,β,pos,?_⟩
  filter_upwards [eventually_gt_atTop 0,tend.eventually stage] with n hn has
  obtain ⟨r⟩ := has
  obtain ⟨O,vis,read⟩ := r.monitor n
  have ge := Nat.le_mul_of_pos_left n (times_pos A)
  have hi := Nat.le_mul_of_pos_left (times A*n) (show 0 < a from lt_of_lt_of_le (by decide) large.1)
  have deep : n*clk.upper+clk.margin ≤ a*(times A*n) := by
    apply le_trans _ (Nat.mul_le_mul large.2 ge)
    rw [Nat.add_mul,Nat.mul_comm n]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
  rw [Nat.mul_assoc]
  exact ⟨_,r.length,r.trial n,O,r.woven n,r.covers n,vis,fun _ long =>
    r.all_bands v norm hn hi deep rfl read long⟩

end Bearing
end CutOverlaps.Lorentz
end

/-! Test probabilities on complete spellings pass to both child cells, with no lower bound on their masses. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

open Decision Step Cells
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {P O Q : Cells X} {B : Set X} {β ε : ℝ}

theorem separation (x y : X) (m : MeasurableSet B) (read : O.refines (flag B m))
    (fine : P.refines Q) (px : 0 < μ.real (Q.atPoint x)) (py : 0 < μ.real (Q.atPoint y))
    (good : ∀ u ∈ Q.atPoint x, β*μ.real (P.atPoint u) ≤ μ.real (B ∩ P.atPoint u))
    (bad : ∀ u ∈ Q.atPoint y, μ.real (B ∩ P.atPoint u) ≤ ε*μ.real (P.atPoint u))
    (small : ε ≤ β/2) : gapTest μ O Q (β/2) x y := by
  let g := B.indicator (fun _ => (1:ℝ))
  have seen : O.Known g := by
    intro v w h
    simp only [g,Set.indicator,(flag_equal _ v w).mp (read v h)]
  refine ⟨g,seen,fun v => ?_,?_⟩
  · by_cases h : v ∈ B <;> simp [g,h]
  have stable (v : X) : Stable P (Q.atPoint v) := by
    intro u hu
    rw [←Q.stable hu]
    exact fine u
  have all : ∀ᵐ u ∂μ, u ∈ univ := ae_of_all _ fun _ => trivial
  have a := (stable x).aggregate (u := β) (v := 1) (Q.meas x) MeasurableSet.univ m all
    (fun u h _ => by simpa using good u h)
  have b := (stable y).aggregate (u := 1) (v := ε) (Q.meas y) m MeasurableSet.univ all
    (fun u h _ => by simpa using bad u h)
  simp only [one_mul,univ_inter] at a b
  have eq (v : X) : mean μ (Q.atPoint v) g = μ.real (B ∩ Q.atPoint v) / μ.real (Q.atPoint v) := by
    rw [mean,show g = B.indicator (fun _ => (1:ℝ)) from rfl,setIntegral_indicator m,
      setIntegral_const,smul_eq_mul,mul_one,inter_comm]
  rw [eq,eq]
  apply le_trans _ (le_abs_self _)
  linarith only [small,(le_div_iff₀ px).mpr a,(div_le_iff₀ py).mpr b]

end Bearing
end CutOverlaps.Lorentz
end

/-! A common coarse sample label controls the whole map on the attractor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} (v : J → Path A) (norm : normsProducts f o v 2)
variable {a d : ℕ} {x y : Path A} (fine : Core.resolves T)
local notation "L₀" => Core.level f o n
local notation "F₀" => multiply f n
local notation "R₀" => q.positions ho N T v n

include fine norm in
theorem neighbors (same : y ∈ (R₀ b).atPoint x) :
    L₀ y = L₀ x ∧
    SectionForm.bounded K₀ (F₀ y) (F₀ x) (4*period (L₀ x+b)) := by
  obtain ⟨e,h⟩ := q.samples_close ho fine v N n b x y same
  refine ⟨e,?_⟩
  rw [show (4:ℝ)*period (L₀ x+b) = 2*(2*period (L₀ x+b)) by ring]
  exact norm n y x _ (mul_nonneg zero_le_two (period_pos _).le)
    fun j => (dist_comm _ _).trans_le (h j)

theorem small_error {i b w M d : ℕ} (depth : w+M+6 ≤ d) :
    4*period (i+(b+d)) ≤ accuracy i b w M / 4 := by
  let r := i+b+(w+1)+M
  have le : r+4 ≤ i+(b+d) := by unfold r; omega
  refine (mul_le_mul_of_nonneg_left (shorter le) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  change _ ≤ period r / 4
  rw [Angles.period_add]
  have aux : period 4 = 1/16 := by rw [period,tolerance_nat]; norm_num
  rw [aux]
  linarith

include norm in
omit [Nonempty ι] in
theorem Stage.near (hd : z ≤ d) (eq : L₀ x = i) (same : y ∈ (R₀ (b+d)).atPoint x) :
    SectionForm.bounded K₀ (Pulse.word f (block 0 n y)) (F₀ x) (accuracy i b r.w r.M / 4) := by
  rw [Pulse.word,product_path,←eq]
  exact fun _ h => ((neighbors v norm r.fine same).2 _ h).trans
    (small_error (r.depth.trans hd))

end Bearing
end CutOverlaps.Lorentz
end

/-! A separated coordinate puts the full discrepancy in one controlled shell. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} (v : J → Path A) (norm : normsProducts f o v 2)
variable {a d : ℕ} {x y : Path A} (fine : Core.resolves T)
local notation "L₀" => Core.level f o n
local notation "F₀" => multiply f n
local notation "R₀" => q.positions ho N T v n

include fine norm in
theorem difference (same : y ∈ (R₀ b).atPoint x) (hl : 2 ≤ l)
    (loss : period a * q.c.constant ≤ 1) (enough : d+a ≤ l)
    (j : J) (u : Core.Short A N × ↥T)
    (large : period (L₀ x+b+d) <
      |(d₀).value (insertTail n x (v j)) u - (d₀).value (insertTail n y (v j)) u|) :
    annulus (L₀ x+b) l (heightDiff K₀ (F₀ y) (F₀ x)) := by
  have bd := (neighbors v norm fine same).2
  have h := large.le.trans (q.grid_coordinate ho N T _ _ u)
  rw [q.insert_point ho,q.insert_point ho,dist_comm] at h
  obtain ⟨w,pw,top⟩ := peaks ho (q.admissible n y) (q.admissible n x)
  have le := top _ (mem_range_self (v j))
  constructor
  · apply (shorter (Nat.add_le_add_left enough _)).trans
    rw [←Nat.add_assoc,Angles.period_add (L₀ x+b+d),mul_comm]
    apply (mul_le_mul_of_nonneg_left h (period_pos a).le).trans
    rw [←mul_assoc]
    exact (mul_le_of_le_one_left dist_nonneg loss).trans le
  have ub := height_le bd _ (mem_range_self w) pw
  apply (mul_le_mul_of_nonneg_left ub (period_pos _).le).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le (four_margin hl)

omit [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem at_tag (clk : Clock f o) (hi : clk.margin ≤ l) (x : Path A) :
    scales K₀ (Pulse.word f (block 0 n x)) (L₀ x) l := by
  have e : tag f o (block 0 n x) = L₀ x :=
    level_depends f o n (read_extend _)
  rw [←e]
  exact (clk.rate _ _).enlarge hi

end Bearing
end CutOverlaps.Lorentz
end

/-! Both child distributions are tested against a single representative of the first. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} (v : J → Path A) (norm : normsProducts f o v 2)
variable {a d : ℕ} {x y : Path A} (fine : Core.resolves T)
local notation "L₀" => Core.level f o n
local notation "F₀" => multiply f n
local notation "R₀" => q.positions ho N T v n

include norm in
theorem Stage.two_rows {O : Cells (Path A)} (read : r.reads n O)
    (pos : 2 ≤ l) (top : clk.margin ≤ l) (slack : 2*period j ≤ β/2/2)
    (loss : period a * q.c.constant ≤ 1) (enough : d+a ≤ l)
    (long : z ≤ b) (deep : z ≤ w) (same : y ∈ (R₀ b).atPoint x)
    (px : 0 < (r.trial n).real ((R₀ (b+w)).atPoint x))
    (py : 0 < (r.trial n).real ((R₀ (b+w)).atPoint y))
    (u : J) (c : Core.Short A N × ↥T)
    (large : period (L₀ x+b+d) <
      |(d₀).value (insertTail n x (v u)) c - (d₀).value (insertTail n y (v u)) c|) :
    gapTest (r.trial n) O (R₀ (b+w)) (β/2/2) x y := by
  letI := (r.woven n).prob
  have ann := difference v norm r.fine same pos loss enough u c large
  have occ : potential f o n (L₀ x+b) l := by
    refine ⟨block 0 n y,block 0 n x,?_⟩
    rw [Pulse.word,Pulse.word,product_path,product_path]
    exact ann
  have letter : Pulse.word f (block 0 n x) = F₀ x := product_path _ _ _
  have seen := read _ _ occ (block 0 n x)
  refine separation x y _ seen (q.positions_seen ho v N T n (b+w)) px py ?_ ?_ slack
  · intro t ht
    rw [r.mass,mul_comm (β/2)]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    rw [letter]
    exact r.correct (Pulse.insideU q _) (q.admissible _ _) (r.near v norm deep rfl ht)
  intro t ht
  rw [r.mass,mul_comm (2*period j)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have act : (Pulse.word f (block 0 n x)).forward K₀ := product_forward _ (q.range_forward ho) _
  have sz := at_tag (n := n) clk top x
  rw [letter] at act sz ⊢
  exact r.incorrect (Pulse.insideU q _) (q.admissible _ _) (q.admissible _ _) act long
    (r.near v norm deep (neighbors v norm r.fine same).1 ht) ann sz

end Bearing
end CutOverlaps.Lorentz
end

/-! One bounded continuation per grid width, independent of the initial length and all subsequent refinements. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

open Core
variable {J : Type*} (v : J → Path A) (norm : normsProducts f o v 2)
variable {a d : ℕ} {x y : Path A} (fine : Core.resolves T)
local notation "L₀" => Core.level f o n
local notation "F₀" => multiply f n
local notation "R₀" => q.positions ho N T v n

variable {Z : ℕ}

include norm in
theorem fixed_tests (pos : 0 < β) (small : β ≤ 1) (large : calibrated clk a)
    (stage : ∀ᶠ j : ℕ in atTop, Nonempty (Stage ho e p N T s clk k j (a*j) (Z*j) β)) :
    q.fixedTests ho p N T v := by
  intro d hd
  obtain ⟨c,loss⟩ := allowance q.c.constant
  have lim := Ball.periods_zero.const_mul (2:ℝ)
  rw [mul_zero] at lim
  obtain ⟨j,has,le,slack⟩ := (stage.and ((eventually_ge_atTop (d+c)).and
    (lim.eventually (ge_mem_nhds (show 0 < β/2/2 by positivity))))).exists
  obtain ⟨r⟩ := has
  have hj : 0 < j := by omega
  have a1 := (show 0 < a from lt_of_lt_of_le (by decide) large.1)
  have high := Nat.le_mul_of_pos_right a hj
  have size := Nat.le_mul_of_pos_left j a1
  have top : clk.margin ≤ a*j := (Nat.le_add_left _ _).trans (large.2.trans high)
  refine ⟨k+3,r.h+r.m.m,Z*j,Z*j,β/2/2,by positivity,by linarith,Eventually.of_forall ?_⟩
  intro n
  obtain ⟨O,vis,read⟩ := r.monitor n
  refine ⟨r.trial n,O,r.woven n,r.covers n,vis,?_⟩
  intro b long x y same px py u t gap
  exact r.two_rows v norm read (large.1.trans high) top slack loss (le.trans size)
    long (Nat.le_mul_of_pos_right _ hd) same px py u t gap

end Bearing
end CutOverlaps.Lorentz
end

/-! Exact dimension on the full spherical span for the original positive process. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

open Module Bearing

include q ho in
theorem full_measure (p : Process A) (hp : p.Positive)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x) :
    Ball.Hausdorff (p.law.map (point f o))
      (min (finrank ℝ E : ℝ) (rateOf (ambient f) p / exponent f o p)) := by
  apply q.by_defect ho p span moves
  intro lt δ pd loss
  let e := stdOrthonormalBasis ℝ E
  haveI : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨ex⟩ := Angles.choose_exponents (q.local_formula ho p).2
    (show q.localDimension ho p < (Fintype.card (Fin (finrank ℝ E)) : ℝ) by simpa using lt)
  obtain ⟨k,C,mark⟩ := q.marker ho span moves e p hp (sub_pos.mpr ex.below) ex.hit
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := directions E
  obtain ⟨s⟩ := q.sampling ho
  obtain ⟨clk⟩ := clock (q := q) ho
  let a := max 2 (clk.upper+clk.margin)
  have large : calibrated clk a := ⟨le_max_left _ _,le_max_right _ _⟩
  obtain ⟨Z,stage⟩ := stages ho clk s hp fine (q.grid_estimates ho late fine p).1 ex mark a
  have norm := s.norming ho
  exact q.exclude ho _ p late fine span moves zero_lt_two norm
    (fixed_tests _ norm ex.hit ex.small large stage)
    (exact_tests _ norm ex.hit large stage) pd loss

end Core
end CutOverlaps.Lorentz
end
