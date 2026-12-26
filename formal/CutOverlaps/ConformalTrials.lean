import CutOverlaps.ConformalCovering
import CutOverlaps.ConformalDuality

/-! Use the original spelling of each restricted map as the body
of its codeword. The headers are fixed once the restriction is known. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {A : Type u}
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open Transmit PlaceSelect.Flags
namespace Distinct.Source.Book
variable {r : Distinct.Source Ω f K} (b : r.Book)

def extendList (hn : 0 < n) (w : Word A n) :=
  let i := letter hn (token f K n w)
  b.s.left i ++ List.ofFn w ++ b.s.right i

theorem extend_length (hn : 0 < n) (w : Word A n) :
    (b.extendList hn w).length = n+b.s.extra n := by
  have t := b.length hn (token f K n w)
  rw [word,b.s.padded,List.length_append,List.length_append,Token.spell_size] at t
  simp only [extendList,List.length_append,List.length_ofFn]
  exact t

def extend (hn : 0 < n) (w : Word A n) : Word A (n+b.s.extra n) :=
  fun i => (b.extendList hn w).get (Fin.cast (b.extend_length hn w).symm i)

theorem toList (hn : 0 < n) (w : Word A n) :
    List.ofFn (b.extend hn w) = b.extendList hn w := by
  have aux {m : ℕ} (v : List A) (h : v.length = m) :
      List.ofFn (fun i : Fin m => v.get (Fin.cast h.symm i)) = v := by
    subst m
    exact List.ofFn_get v
  exact aux _ (b.extend_length hn w)

theorem padded (hn : 0 < n) (w : Word A n) : Padded w (b.extend hn w) := by
  rw [Padded,b.toList]
  exact ⟨_,_,rfl⟩

theorem extends_value (hn : 0 < n) (w : Word A n) :
    r.value (List.ofFn (b.extend hn w)) = r.value (b.word hn (token f K n w)) := by
  let i := letter hn (token f K n w)
  have e : r.value (i.spell b.d r.forward) = r.value (List.ofFn w) :=
    (r.value_eq _ _).mpr (b.s.spelling i)
  rw [b.toList,word,b.s.padded]
  unfold extendList
  dsimp only
  rw [r.value_mul,r.value_mul,r.value_mul,r.value_mul,e]

theorem injective (hn : 0 < n) : Function.Injective (b.extend hn) := by
  intro w v eq
  have e : token f K n w = token f K n v := by
    have t : r.value (b.word hn (token f K n w)) = r.value (b.word hn (token f K n v)) := by
      rw [←b.extends_value,←b.extends_value,eq]
    have h : [token f K n w] = [token f K n v] := b.free hn
      (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        (r.value_eq _ _).mp t)
    exact List.cons.inj h |>.1
  have h := congrArg List.ofFn eq
  rw [b.toList,b.toList,extendList,extendList,e] at h
  exact List.ofFn_injective (List.append_cancel_left (List.append_cancel_right h))

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! The sequence of exact maps is recovered from the restricted
product of the extended spellings at complete block boundaries. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {A : Type u}
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open Transmit PlaceSelect.Flags
namespace Distinct.Source.Book
variable {r : Distinct.Source Ω f K} (b : r.Book)

theorem list_value (hn : 0 < n) (w : List (Word A n)) :
    r.value (w.flatMap (fun a => List.ofFn (b.extend hn a))) =
      r.value ((w.map (token f K n)).flatMap (b.word hn)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,r.value_mul,r.value_mul,
      b.extends_value,ih]

theorem stack_value (hn : 0 < n) (w : Word (Word A n) m) :
    r.value (List.ofFn (stack (Nat.add_pos_left hn _) (b.extend hn) w)) =
      r.value ((List.ofFn (token f K n ∘ w)).flatMap (b.word hn)) := by
  rw [stack_list,b.list_value,List.map_ofFn]

theorem recover (hn : 0 < n) (j : ℕ) (w v : Word (Word A n) j)
    (e : token f K _ (stack (Nat.add_pos_left hn _) (b.extend hn) w) =
      token f K _ (stack (Nat.add_pos_left hn _) (b.extend hn) v)) :
    token f K n ∘ w = token f K n ∘ v := by
  have a := congrArg r.entry e
  rw [r.entry_token,r.entry_token,b.stack_value,b.stack_value] at a
  exact List.ofFn_injective (b.free hn ((r.value_eq _ _).mp a))

theorem spell_recover (hn : 0 < n) (j : ℕ) (w v : Word (Word A n) j)
    (e : stack (Nat.add_pos_left hn _) (b.extend hn) w =
      stack (Nat.add_pos_left hn _) (b.extend hn) v) :
    id ∘ w = id ∘ v := stack_inj _ _ (b.injective hn) e

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! The ergodic approximation recovers the same supremum as all
stationary laws. End fragments do not require invertibility. -/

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
variable (M : Model A)

variable [Nonempty A] {k c ε : ℝ}

theorem Packet.objective {M : Model A} (P : M.Packet n m)
    (hn : 0 < n) (he : 0 < ε) (a : M.ready n m ε)
    (q : Law (Word A n)) (hq : ∀ w, 0 < q w) (high : ε < M.clock q)
    (k : ℝ) (hc : 0 ≤ c) :
    M.trial k c ε q ≤ M.limiting (capped k c) (P.law q) := by
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr P.positive
  have C := M.chi_pos (P.law q)
  have x := P.R_bound q hn hq
  have y := P.J_bound q hn he a hq
  have z := abs_le.mp (P.chi_bound q hn he a)
  have u : m*M.chi (P.law q) ≤ n*(M.clock q+ε) := by linarith only [z]
  have v : n*(M.clock q-ε) ≤ m*M.chi (P.law q) := by linarith only [z]
  unfold trial slack limiting capped
  apply sub_le_sub
  · apply min_le_min le_rfl
    rw [←mul_div_mul_left _ _ pn.ne',←mul_div_mul_left (M.R _) _ pm.ne']
    exact div_le_div₀ (mul_nonneg pm.le (M.d.rate_nn _)) x (mul_pos pm C) u
  apply mul_le_mul_of_nonneg_left _ hc
  rw [←mul_div_mul_left _ _ pm.ne',←mul_div_mul_left (M.divergence q+ε) _ pn.ne']
  exact div_le_div₀ ((mul_nonneg pm.le (M.J_nn _)).trans y) y (mul_pos pn (sub_pos.mpr high)) v

def ergodicValues (k c : ℝ) : Set ℝ :=
  {z | ∃ ν : Stat A, Ergodic (shift 1) ν.μ ∧
    z = min k (M.R ν / M.chi ν) - c * (M.J ν / M.chi ν)}

theorem ergodic_sup {d : ℕ → ℕ}
    (light : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 0))
    (books : ∀ n, 0 < n → M.Packet n (n+d n)) (k : ℝ) (hc : 0 ≤ c) :
    IsLUB (M.ergodicValues k c) (M.B k c) := by
  constructor
  · rintro _ ⟨ν,_,rfl⟩
    exact (M.B_max k hc).2 (mem_range_self ν)
  intro t high
  by_contra! lt
  obtain ⟨ε,he,g⟩ := M.trials hc lt
  obtain ⟨n,⟨q,hq,b,e⟩,pn,a⟩ := (g.and ((eventually_gt_atTop 0).and
    (M.prepare light he))).exists
  let P := books n pn
  exact (e.trans_le (P.objective pn he a q hq b k hc)).not_ge
    (high ⟨P.law q,P.ergodic q,rfl⟩)

end Model
end CutOverlaps.Lorentz.Spectrum

namespace CutOverlaps.Lorentz.Distinct.Source
open Spectrum MobiusOverlaps.Cuts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {Ω K : Set E} {f : A → Lift E}

def Book.packet {r : Source Ω f K} (b : r.Book) (p : Reference A) (n : ℕ) (hn : 0 < n) :
    (r.model p).Packet n (n+b.s.extra n) where
  positive := Nat.add_pos_left hn _
  V := b.extend hn
  padded := b.padded hn
  injective := b.injective hn
  recover := b.recover hn

theorem ergodic_spectrum (r : Source Ω f K) (p : Reference A) {c : ℝ} (hc : 0 ≤ c) :
    IsLUB ((r.model p).ergodicValues (dimension K) c) ((r.model p).B (dimension K) c) := by
  obtain ⟨b⟩ := r.book
  exact (r.model p).ergodic_sup (negligible b.s.cost) (b.packet p) _ hc

end CutOverlaps.Lorentz.Distinct.Source
end

/-! Transfer positive pressure to a finite coded alphabet. The
Gibbs law uses the original suprema; the comparison is pointwise
on the whole attractor of the new subsystem. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

open DistinctPressure.Pressure
variable [Nontrivial E] [Fintype A] [Nonempty A]

variable [MeasurableSpace E] [BorelSpace E]

/-- The only analytic dependence of the set lower bound is the
Bernoulli measure formula, used on the finite level alphabets. -/
theorem lower (measure : ∀ n : ℕ, 0 < n → BernoulliFormula Ω r.o (Maps f K n))
    (hs : 0 < s) (cap : s < dimension K) (high : 0 < r.pressure s) :
    ENNReal.ofReal s ≤ dimH K := by
  obtain ⟨b⟩ := r.book
  obtain ⟨D,B,hd,hb,compare⟩ := b.compare
  have pd : 0 < D := one_pos.trans_le hd
  have pb : 0 < B := one_pos.trans_le hb
  obtain ⟨n,pay,hn⟩ := ((r.pays b.s.cost hs.le high pd pb).and (eventually_gt_atTop 0)).exists
  letI : Nontrivial (Maps f K n) := r.many hn
  let w (i : Maps f K n) := (sizeOn f K i)^s / r.Z s n
  have pos (i : Maps f K n) := sizeOn_pos f r.forward r.rich r.compact i
  have live (i : Maps f K n) : 0 < w i :=
    div_pos (Real.rpow_pos_of_pos (pos i) _) (r.Z_pos _ _)
  have total : ∑ i, w i = 1 := by
    unfold w
    rw [←Finset.sum_div,←r.sum,div_self (r.Z_pos _ _).ne']
  refine le_trans ?_ (dimH_mono (b.subset hn))
  have dim : s ≤ dimension (b.small hn) := by rw [b.dimension_eq]; exact cap.le
  apply weights_lower (b.core hn) r.ho (b.forward hn) (b.moves hn) (b.free_on_small hn)
    (measure n hn) w live total dim
  intro i x hx
  have bound := (compare n hn i x (b.subset hn hx)).1
  have scale := (b.maps hn i).scale_pos (some x)
  unfold w
  rw [div_le_iff₀ (r.Z_pos _ _)]
  refine (Real.rpow_le_rpow (pos i).le bound hs.le).trans ?_
  rw [Real.mul_rpow (by positivity) scale.le,mul_comm]
  exact mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg scale.le _)

theorem dimensions (measure : ∀ n : ℕ, 0 < n → BernoulliFormula Ω r.o (Maps f K n))
    (hs : 0 ≤ s) (zero : r.pressure s = 0) :
    Dimensions K (min (dimension K : ℝ) s) :=
  r.of_lower hs zero (fun _ => r.lower measure)

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Intrinsic pressure and the set formula. Pressure, uniqueness
of the root and the upper bound do not use a measure theorem.
The lower bound calls the intrinsic Bernoulli formula once. -/

noncomputable section
open Set Filter Topology Module
open scoped Classical ENNReal
namespace CutOverlaps.Lorentz

open Distinct DistinctPressure.Pressure.Covers
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type*} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}

omit [Nontrivial E] in
theorem full_dimension (top : hull K = ⊤) : dimension K = finrank ℝ E := by
  rw [dimension,top,finrank_top,finrank_prod,finrank_prod,finrank_self]
  omega

theorem OpenFamily.source (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) :
    ∃ (f : A → Lift E) (r : Source Ω f (attractor g o)),
      (∀ i, ⇑(f i).act = g i) ∧ r.o = o := by
  obtain ⟨f,fg,⟨q⟩⟩ := family.realize
  have eq : attractor g o = range (Core.point f o) := by rw [attractor,code_eq fg]
  have fm : ¬ ∃ p : Option E, ∀ i, (f i).act p = p := by simpa only [fg] using moves
  exact ⟨f,⟨q,o,ho,eq,q.rich ho eq fm,fm⟩,fg,rfl⟩

def originalSum (g : A → Option E → Option E) (K : Set E) (s : ℝ) (n : ℕ) :=
  ∑ X ∈ Finset.univ.image (MobiusOverlaps.Small.word g (n := n)), (size K X)^s

theorem Distinct.Source.intrinsic_limit (r : Source Ω f K) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => Real.log (∑ x : Maps f K n, (sizeOn f K x)^s) / Real.log 2 / n)
      atTop (𝓝 (r.pressure s)) := by
  simpa only [DistinctPressure.Pressure.bits,r.sum] using r.limit hs

theorem Distinct.Source.original_limit (r : Source Ω f K) (fg : ∀ i, ⇑(f i).act = g i)
    (cod : codimension K ≤ 2) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n)
      atTop (𝓝 (r.pressure s)) := by
  have lim := (ordinary_iff f r.forward r.rich r.compact cod s _).mp (r.intrinsic_limit hs)
  have e (n : ℕ) : full f (n := n) = MobiusOverlaps.Small.word g := funext (full_word g f fg)
  simpa only [e,originalSum] using lim

theorem OpenFamily.distinct_sets [MeasurableSpace E] [BorelSpace E]
    (family : OpenFamily Ω g) (ho : o ∈ Ω) (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) :
    let K := attractor g o
    ∃ (f : A → Lift E) (P : ℝ → ℝ) (s₀ : ℝ),
      (∀ i, ⇑(f i).act = g i) ∧
      (∀ s, 0 ≤ s → Tendsto
        (fun n : ℕ => Real.log (∑ x : Maps f K n, (sizeOn f K x)^s) / Real.log 2 / n)
        atTop (𝓝 (P s))) ∧
      (codimension K ≤ 2 → ∀ s, 0 ≤ s → Tendsto
        (fun n : ℕ => Real.log (originalSum g K s n) / Real.log 2 / n) atTop (𝓝 (P s))) ∧
      StrictAntiOn P (Ici 0) ∧ 0 ≤ s₀ ∧ P s₀ = 0 ∧
      (∀ s, 0 ≤ s → P s = 0 → s = s₀) ∧
      upperBox K ≤ ENNReal.ofReal (min (dimension K : ℝ) s₀) ∧
      ((∀ n : ℕ, 0 < n → BernoulliFormula Ω o (Maps f K n)) →
        Dimensions K (min (dimension K : ℝ) s₀)) := by
  obtain ⟨f,r,fg,eq⟩ := family.source ho moves
  obtain ⟨s,⟨hs,hz⟩,only⟩ := r.root
  refine ⟨f,r.pressure,s,fg,fun _ => r.intrinsic_limit,
    fun cod _ => r.original_limit fg cod,r.strict,hs,hz,
    fun t ht h => only t ⟨ht,h⟩,r.upper hs hz,?_⟩
  intro measure
  exact r.dimensions (fun n hn => by rw [eq]; exact measure n hn) hs hz

end CutOverlaps.Lorentz
end

/-! The stationary and pressure parts of the low-order theorem
on the intrinsic maps. No spatial dimension formula is used here. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u : ℝ}

namespace Distinct.Source
variable (r : Source Ω f K) (p : Reference A)

theorem weighted_pressure (hu : 0 ≤ u) (s : ℝ) :
    Tendsto (fun n : ℕ =>
      Real.log (∑ x : Maps f K n,
        (stdSimplex.map (token f K n) (p.p n) x)^(order u) *
        (sizeOn f K x)^((1-order u)*s)) / Real.log 2 / n)
      atTop (𝓝 ((r.model p).pressure u s)) :=
  ((r.model p).weighted hu s).2

theorem zero_order (hs : 0 ≤ s) : (r.model p).pressure 0 s = r.pressure s := by
  have h := r.weighted_pressure p le_rfl s
  apply tendsto_nhds_unique _ (r.intrinsic_limit hs)
  simpa only [order,zero_div,sub_zero,one_mul,Real.rpow_zero] using h

theorem first_root (hs : 0 ≤ s) (hz : r.pressure s = 0) :
    (r.model p).S 0 = s :=
  (((r.model p).zero_iff le_rfl).mp ((r.zero_order p hs).trans hz)).symm

theorem stationary_spectrum (hc : 0 < c) :
    let M := r.model p
    let k : ℝ := dimension K
    (∀ ν : Stat A, 0 < M.chi ν ∧
      Tendsto (fun n => M.clock (Spectrum.window ν n)) atTop (𝓝 (M.chi ν)) ∧
      Tendsto (fun n => M.d.norm (Spectrum.window ν n)) atTop (𝓝 (M.R ν)) ∧
      Tendsto (fun n => M.divergence (Spectrum.window ν n)) atTop (𝓝 (M.J ν))) ∧
    (∀ u, 0 ≤ u → StrictAnti (M.pressure u) ∧
      (∀ s, M.pressure u s = 0 ↔ s = M.S u) ∧
      IsGreatest (range (fun ν : Stat A => (M.R ν-u*M.J ν)/M.chi ν)) (M.S u)) ∧
    (∀ᶠ n in atTop, IsGreatest (range (M.bn k c n)) (M.Bₙ k c n)) ∧
    Tendsto (M.Bₙ k c) atTop (𝓝 (M.B k c)) ∧
    IsGreatest (range (fun ν : Stat A =>
      min k (M.R ν / M.chi ν) - c * (M.J ν / M.chi ν))) (M.B k c) ∧
    M.B k c = k - c * sSup ((fun u => (k-M.S u) / u) '' Ici c) := by
  intro M k
  exact ⟨fun ν => ⟨M.chi_pos ν,M.chi_limit ν,M.R_limit ν,M.J_limit ν⟩,
    fun _ hu => ⟨M.weighted_strict hu,fun _ => M.zero_iff hu,M.S_max hu⟩,
    M.bn_max k c,(M.B_limit k hc.le).2,M.B_max k hc.le,M.dual k hc⟩

end Distinct.Source
end CutOverlaps.Lorentz
end
