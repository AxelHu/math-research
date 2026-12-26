import CutOverlaps.CompanionMaps
import DistinctPressure.PressureGenerators
import Mathlib.Algebra.Order.Field.GeomSum

/-! The two actual derivative pressure systems. A marker of type b acts as a square of marker a in the monoid of interval maps. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

def includeBasic : Base → Sym := Sum.elim Sum.inl (fun _ => .inr false)

theorem basic_eq (a : Base) : basic a = maps (includeBasic a) := by
  cases a <;> rfl

theorem lower_slope (a : Sym) {x : ℝ} (hx : x ∈ Line.segment) :
    1/64 ≤ deriv (maps a) x := by
  rcases a with ⟨_ | _⟩ | ⟨_ | _⟩
  · rw [(zero_deriv x).deriv]
    norm_num
  · rw [(one_deriv x).deriv]
    norm_num
  · change 1/64 ≤ deriv H x
    rw [(H_deriv x).deriv]
    linarith only [hx.1]
  change 1/64 ≤ deriv (H ∘ H) x
  rw [deriv_comp x (H_deriv _).differentiableAt (H_deriv _).differentiableAt,
    (H_deriv (H x)).deriv,(H_deriv x).deriv]
  have u : 1/8 ≤ 1/8 + H x /16 := by linarith only [(H_forward hx).1]
  have v : 1/8 ≤ 1/8 + x /16 := by linarith only [hx.1]
  rw [show (1:ℝ)/64 = 1/8 * (1/8) by norm_num]
  exact mul_le_mul u v (by norm_num) (by linarith only [u])

def four : Generators (Bool ⊕ Bool) where
  map := maps
  mapsTo := maps_forward
  diff a x hx := (maps_analytic a x hx).differentiableAt
  lo := 1/64
  hi := 1/4
  lo_pos := by norm_num
  hi_lt := by norm_num
  bounds a x hx := by
    rw [abs_of_pos (maps_slope a hx).1]
    exact ⟨lower_slope a hx,(maps_slope a hx).2⟩

def three : Generators (Bool ⊕ Unit) where
  map := basic
  mapsTo a := by rw [basic_eq]; exact four.mapsTo _
  diff a := by rw [basic_eq]; exact four.diff _
  lo := four.lo
  hi := four.hi
  lo_pos := four.lo_pos
  hi_lt := four.hi_lt
  bounds a := by rw [basic_eq]; exact four.bounds _

abbrev original := three.family.system
abbrev enlarged := four.family.system

theorem letter_basic (a : Base) : three.letter a = four.letter (includeBasic a) := by
  apply LipEnd.extensional.mpr
  intro z
  exact Subtype.ext (congrFun (basic_eq a) z)

theorem letter_square :
    four.letter (.inr true) = three.letter (.inr ()) * three.letter (.inr ()) := by
  apply LipEnd.extensional.mpr
  intro z
  rfl

local instance endDecidable : DecidableEq (LipEnd unitInterval) :=
  fun x y => Classical.propDecidable (x = y)

theorem included (n : ℕ) : original.maps n ⊆ enlarged.maps n := by
  induction n with
  | zero => simp [System.maps]
  | succ n ih =>
    intro x hx
    rw [System.maps,pow_succ] at hx ⊢
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a,rfl⟩ := (three.mem_letters).mp hv
    exact Finset.mem_mul.mpr ⟨_,ih hu,_,four.mem_letters.mpr ⟨_,(letter_basic a).symm⟩,rfl⟩

theorem letter_depth (v : LipEnd unitInterval) (hv : v ∈ enlarged.letters) :
    ∃ j ∈ Finset.Icc 1 2, v ∈ original.maps j := by
  obtain ⟨a,rfl⟩ := four.mem_letters.mp hv
  have step (u : Base) : four.letter (includeBasic u) ∈ original.maps 1 := by
    rw [System.maps,pow_one]
    exact three.mem_letters.mpr ⟨u,letter_basic u⟩
  rcases a with b | ⟨_ | _⟩
  · exact ⟨1,by simp,step (.inl b)⟩
  · exact ⟨1,by simp,step (.inr ())⟩
  refine ⟨2,by simp,?_⟩
  rw [show 2 = 1+1 from rfl,System.maps_add,letter_square]
  have k : three.letter (.inr ()) ∈ original.maps 1 := by
    rw [System.maps,pow_one]
    exact three.mem_letters.mpr ⟨_,rfl⟩
  exact Finset.mem_mul.mpr ⟨_,k,_,k,rfl⟩

theorem expansion_depth (n : ℕ) {x : LipEnd unitInterval} (hx : x ∈ enlarged.maps n) :
    ∃ j ∈ Finset.Icc n (2*n), x ∈ original.maps j := by
  induction n generalizing x with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simpa only [System.maps,pow_zero] using hx
  | succ n ih =>
    rw [System.maps,pow_succ] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨i,hi,hui⟩ := ih hu
    obtain ⟨j,hj,hvj⟩ := letter_depth v hv
    rw [Finset.mem_Icc] at hi hj
    refine ⟨i+j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [System.maps_add]
    exact Finset.mem_mul.mpr ⟨_,hui,_,hvj,rfl⟩

end CutOverlaps.Renewal
end

/-! The derivative partition sums compare without multiplicities. Different expanded lengths may overcount a map in the upper bound. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

theorem sums (s : ℝ) (n : ℕ) :
    original.Z s n ≤ enlarged.Z s n ∧
    enlarged.Z s n ≤ ∑ j ∈ Finset.Icc n (2*n), original.Z s j := by
  let weight (x : LipEnd unitInterval) := LipEnd.scale x ^ s
  have nn (x : LipEnd unitInterval) : 0 ≤ weight x :=
    Real.rpow_nonneg (LipEnd.scale_nonneg x) _
  change (∑ x ∈ original.maps n, weight x) ≤ ∑ x ∈ enlarged.maps n, weight x ∧
    (∑ x ∈ enlarged.maps n, weight x) ≤
      ∑ j ∈ Finset.Icc n (2*n), ∑ x ∈ original.maps j, weight x
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (included n) (fun x _ _ => nn x),?_⟩
  let J := Finset.Icc n (2*n)
  let Q := J.sigma (fun j => original.maps j)
  let proj : (Σ _ : ℕ, LipEnd unitInterval) → LipEnd unitInterval := fun x => x.2
  have sub : enlarged.maps n ⊆ Q.image proj := by
    intro x hx
    obtain ⟨j,hj,e⟩ := expansion_depth n hx
    exact Finset.mem_image.mpr ⟨⟨j,x⟩,Finset.mem_sigma.mpr ⟨hj,e⟩,rfl⟩
  rw [Finset.sum_sigma']
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x)).trans
    (Finset.sum_image_le_of_nonneg (fun x _ => nn x))

theorem derivative_sums (s : ℝ) (n : ℕ) :
    (∑ g ∈ original.maps n, derivativeNorm g ^ s) ≤
      ∑ g ∈ enlarged.maps n, derivativeNorm g ^ s ∧
    (∑ g ∈ enlarged.maps n, derivativeNorm g ^ s) ≤
      ∑ j ∈ Finset.Icc n (2*n), ∑ g ∈ original.maps j, derivativeNorm g ^ s := by
  have h := sums s n
  simpa only [original,enlarged,three.sum_derivatives,four.sum_derivatives] using h

end CutOverlaps.Renewal
end

/-! The genuine derivative pressures have the same unique nonnegative zero. Summability above the original zero suffices for the upper comparison. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

open Filter Topology

theorem pressure_le {s : ℝ} (hs : 0 ≤ s) :
    original.pressure s ≤ enlarged.pressure s := by
  refine le_of_tendsto_of_tendsto (original.tendsto_pressure hs)
    (enlarged.tendsto_pressure hs) ?_
  filter_upwards with n
  exact div_le_div_of_nonneg_right
    (bits_le (original.Z_pos s n) (sums s n).1) (Nat.cast_nonneg n)

theorem nonpositive_above {r s : ℝ} (hr : 0 ≤ r)
    (root : original.pressure r = 0) (above : r < s) :
    enlarged.pressure s ≤ 0 := by
  have series := original.Z_summable_above hr root above
  let K := ∑' i, original.Z s i
  have u (n : ℕ) : enlarged.Z s n ≤ K :=
    (sums s n).2.trans (series.sum_le_tsum _ (fun i _ => (original.Z_pos s i).le))
  have lim := (tendsto_const_nhds (x := DistinctPressure.Pressure.bits K)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine le_of_tendsto_of_tendsto (enlarged.tendsto_pressure (hr.trans above.le)) lim ?_
  filter_upwards with n
  exact div_le_div_of_nonneg_right (bits_le (enlarged.Z_pos s n) (u n)) (Nat.cast_nonneg n)

private theorem roots_equal {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (orig : original.pressure r = 0) (wide : enlarged.pressure s = 0) : r = s := by
  rcases lt_trichotomy r s with lt | eq | lt
  · obtain ⟨u,ru,us⟩ := exists_between lt
    exact False.elim ((enlarged.pressure_pos_below wide (hr.trans ru.le) us).not_ge
      (nonpositive_above hr orig ru))
  · exact eq
  exact False.elim ((original.pressure_pos_below orig hs lt).not_ge
    ((pressure_le hs).trans_eq wide))

theorem zero_iff (s : ℝ) (hs : 0 ≤ s) :
    original.pressure s = 0 ↔ enlarged.pressure s = 0 := by
  constructor
  · intro h
    obtain ⟨r,⟨hr,d⟩,_⟩ := enlarged.pressure_root
    rw [roots_equal hs hr h d,d]
  intro h
  obtain ⟨r,⟨hr,d⟩,_⟩ := original.pressure_root
  rw [←roots_equal hr hs d h,d]

theorem pressure_same : ∃! s : ℝ,
    0 ≤ s ∧ original.pressure s = 0 ∧ enlarged.pressure s = 0 := by
  obtain ⟨s,⟨hs,e⟩,unique⟩ := original.pressure_root
  exact ⟨s,⟨hs,e,(zero_iff s hs).mp e⟩,fun t h => unique t ⟨h.1,h.2.1⟩⟩

end CutOverlaps.Renewal
end

/-! Exponential bounds on the two sides of the zero, despite a strict change of the first partition sum. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

open Filter

theorem below {r t : ℝ} (root : original.pressure r = 0)
    (nonneg : 0 ≤ t) (lt : t < r) :
    ∃ q > (1:ℝ), ∀ n : ℕ, 0 < n → q^n ≤ original.Z t n := by
  refine ⟨2 ^ original.pressure t,Real.one_lt_rpow (by norm_num)
    (original.pressure_pos_below root nonneg lt),?_⟩
  intro n pn
  apply (bits_le_iff (by positivity) (original.Z_pos t n)).mp
  rw [bits_pow,bits_two_rpow,mul_comm]
  exact original.pressure_le_level nonneg pn

theorem above {r t : ℝ} (nonneg : 0 ≤ r) (root : original.pressure r = 0)
    (lt : r < t) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.Icc n (2*n), original.Z t j) ≤ q^n / (1-q) := by
  have h := original.pressure_neg_above nonneg root lt
  let q := (2:ℝ) ^ (original.pressure t/2)
  have lo : 0 < q := by unfold q; positivity
  have hi : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos h two_pos)
  refine ⟨q,lo,hi,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (original.Z_eventually_geometric (nonneg.trans lt.le) h)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans (b := ∑ j ∈ Finset.Icc n (2*n), q^j) (Finset.sum_le_sum ?_) ?_
  · intro j hj
    exact hN j (hn.trans (Finset.mem_Icc.mp hj).1)
  rw [←Finset.Ico_add_one_right_eq_Icc]
  exact geom_sum_Ico_le_of_lt_one lo.le hi

private theorem extra_marker :
    four.letter (.inr true) ∈ enlarged.letters ∧ four.letter (.inr true) ∉ original.letters := by
  refine ⟨four.mem_letters.mpr ⟨_,rfl⟩,?_⟩
  intro h
  obtain ⟨i,hi⟩ := three.mem_letters.mp h
  have e := congrArg Subtype.val (LipEnd.extensional.mp hi (⟨0,Line.origin⟩ : unitInterval))
  change basic i 0 = H (H 0) at e
  rcases i with ⟨_ | _⟩ | ⟨⟨⟩⟩ <;> norm_num [basic,maps,H] at e

theorem first_sum_strict (t : ℝ) : original.Z t 1 < enlarged.Z t 1 := by
  let g := four.letter (.inr true)
  let w (u : LipEnd unitInterval) := LipEnd.scale u ^ t
  have at_one (S : System (LipEnd unitInterval)) : S.maps 1 = S.letters := by
    letI : DecidableEq (LipEnd unitInterval) := fun a b => Classical.propDecidable (a = b)
    rw [System.maps,pow_one]
  have hg : g ∈ enlarged.maps 1 := by rw [at_one]; exact extra_marker.1
  have gone : g ∉ original.maps 1 := by rw [at_one]; exact extra_marker.2
  have new : 0 < w g := Real.rpow_pos_of_pos (enlarged.scale_pos hg) t
  have sub : insert g (original.maps 1) ⊆ enlarged.maps 1 :=
    Finset.insert_subset hg (included 1)
  change (∑ u ∈ original.maps 1, w u) < ∑ u ∈ enlarged.maps 1, w u
  refine lt_of_lt_of_le ?_
    (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun u _ _ => Real.rpow_nonneg (LipEnd.scale_nonneg u) t))
  rw [Finset.sum_insert gone]
  exact lt_add_of_pos_left _ new

end CutOverlaps.Renewal
end
