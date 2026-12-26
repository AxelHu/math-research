import CutOverlaps.ConformalGrid
import CutOverlaps.ConformalReference
import CutOverlaps.ConformalTrials

/-! The ceiling in the number of packets costs only a constant
in the final logarithmic comparison. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

variable {a b c T r Q : ℝ}

theorem step_cost (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    steps a t * b ≤ t*(b/a)+b := by
  have h := Nat.ceil_lt_add_one (div_nonneg ht.le ha.le)
  exact (mul_le_mul_of_nonneg_right h.le hb).trans_eq (by ring)

theorem margin (F : ℝ → ℝ) (pos : ∀ t, 0 < F t)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (pQ : 0 < Q) (lt : T < r-c*(b/a))
    (cost : ∀ᶠ t : ℝ in atTop,
      mesh (steps a t*b)^(order c) * (1/2) ≤
        mesh (r*t)^(1-order c) * (Q * F t)) :
    ∀ᶠ t : ℝ in atTop, T < -bits (F t) / (1-order c) / t := by
  have pq := order_pos hc
  have pu := sub_pos.mpr (order_lt hc.le)
  have identity := (div_eq_iff pu.ne').mp (order_ratio hc)
  have gap : 0 < (r-T)*(1-order c)-order c*(b/a) := by
    linarith only [mul_lt_mul_of_pos_right lt pu,
      congrArg (fun z => z*(b/a)) identity]
  have H := (tendsto_const_nhds (x := order c*b + bits (1/2)-bits Q)).div_atTop
    (tendsto_id (α := ℝ))
  filter_upwards [cost,H.eventually_lt_const gap,eventually_gt_atTop 0] with t le l ht
  have s := bits_le (mul_pos (Real.rpow_pos_of_pos (mesh_pos _) _) (by norm_num)) le
  rw [bits_mul (Real.rpow_pos_of_pos (mesh_pos _) _) (by norm_num : (0:ℝ)<1/2),
    bits_mul (Real.rpow_pos_of_pos (mesh_pos _) _) (mul_pos pQ (pos t)),
    bits_mul pQ (pos t),bits_pow (mesh_pos _),bits_pow (mesh_pos _),mesh_bits,mesh_bits] at s
  rw [lt_div_iff₀ ht,lt_div_iff₀ pu]
  have u := mul_le_mul_of_nonneg_left (step_cost ha hb ht) pq.le
  linarith only [s,u,(div_lt_iff₀ ht).mp l]

end CutOverlaps.Lorentz.Spectrum
end

/-! From almost all trial paths to an ambient energy bound. A typical
point controls its whole trial cell. Disjointness is used only on
spelling cylinders of the reference, never on geometric pieces. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
variable [MeasurableSpace J] [MeasurableSingletonClass J]
variable [MeasurableSpace E] [BorelSpace E]
variable (e : Axes E d) (hK : IsCompact K)
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (A : X → E) (B : Y → E) {a q u : ℝ}

def reach (e : Axes E d) := ‖e.symm.toContinuousLinearMap‖+2

theorem push (inA : ∀ x, A x ∈ K) (inB : ∀ y, B y ∈ K) (ma : Measurable A)
    (U : X → I) (V : Y → J) (mv : Measurable V)
    (φ : I → J) (inj : Function.Injective φ)
    (hq : 0 < q) (sq : q < 1) (pu : 0 < u) (ha : 0 < a)
    (G : Set X) (live : 1/2 ≤ μ.real G)
    (small : ∀ x ∈ G, (μ.map A).real (ball (A x) (reach e*mesh t)) ≤ u)
    (mass : ∀ x ∈ G, a*μ.real {x' | U x' = U x} ≤ ρ.real {y | V y = φ (U x)})
    (hit : ∀ x ∈ G, ∀ y, V y = φ (U x) → dist (A x) (B y) ≤ C*mesh t) :
    a^q * (1/2) ≤ u^(1-q) * ((neighbours e C).card * energyGrid e hK ρ B q t) := by
  let S := labels e hK t
  let R (z i : Tag d) := z ∈ neighbourhood e C i
  let W (z : Tag d) := {x | x ∈ G ∧ tag e t (A x) = z}
  let α := fun z => μ.real (W z)
  have bound (i) : (S.filter (fun z => R z i)).card ≤ (neighbours e C).card :=
    (Finset.card_le_card (fun _ hz => (Finset.mem_filter.mp hz).2)).trans (near_size e C i)
  have high : 1/2 ≤ ∑ z ∈ S, α z := by
    have sub : G ⊆ ⋃ z ∈ S, W z := fun x hx =>
      mem_iUnion₂.mpr ⟨_,labelled e hK (inA x) t,hx,rfl⟩
    exact live.trans ((measureReal_mono sub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le S W))
  have low (z) : α z ≤ u := by
    rcases (W z).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simpa only [α,h,measureReal_empty] using pu.le
    have b := small x hx.1
    rw [map_measureReal_apply ma measurableSet_ball] at b
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans b
    intro x' hx'
    exact mem_ball.mpr ((same_tag e (hx'.2.trans hx.2.symm)).trans_lt
      (mul_lt_mul_of_pos_right (by unfold reach; linarith) (mesh_pos _)))
  have transfer (z) : a*α z ≤ ∑ i ∈ S.filter (R z), cell e ρ B t i := by
    let H := fun i => {y | tag e t (B y) = i}
    apply le_trans _ (measureReal_biUnion_finset_le (S.filter (R z)) H)
    apply transfer_event μ ρ U V mv φ inj (W z) _ a ha.le (fun x hx => mass _ hx.1)
    intro x hx y hy
    have r := nearby e (hit x hx.1 y hy)
    rw [hx.2] at r
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨labelled e hK (inB y) t,r⟩,rfl⟩
  refine low_count S S R (neighbours e C).card ?_ α (cell e ρ B t) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) hq sq pu ha high low ?_
  · intro i
    convert bound i using 1
    congr 1
    ext
    simp
  · intro z
    convert transfer z using 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp

end CutOverlaps.Lorentz.Spectrum
end

/-! Transfer from an exact-dimensional trial law. The reference
need not have conditional probabilities on the trial subshift. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {I J : ℕ → Type*} [∀ j, Fintype (I j)]
    [∀ j, MeasurableSpace (I j)] [∀ j, MeasurableSingletonClass (I j)]
variable [∀ j, MeasurableSpace (J j)] [∀ j, MeasurableSingletonClass (J j)]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (e : Axes E d) (hK : IsCompact K)
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (A : X → E) (B : Y → E) {a b c T D : ℝ}

theorem lower_from_trial (inA : ∀ x, A x ∈ K) (inB : ∀ y, B y ∈ K)
    (ma : Measurable A) (ex : Ball.Exact (μ.map A) D)
    (U : ∀ j, X → I j) (V : ∀ j, Y → J j) (mu : ∀ j, Measurable (U j))
    (mv : ∀ j, Measurable (V j))
    (φ : ∀ j, I j → J j) (inj : ∀ j, Function.Injective (φ j))
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (pC : 0 ≤ C) (lt : T < D-c*(b/a))
    (good : ∀ j, I j → Prop)
    (typ : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, good j (U j x))
    (mass : ∀ j x, good j (U j x) →
      mesh (j*b) * μ.real {x' | U j x' = U j x} ≤ ρ.real {y | V j y = φ j (U j x)})
    (hit : ∀ j x, good j (U j x) → ∀ y, V j y = φ j (U j x) →
      dist (A x) (B y) ≤ C*mesh (j*a)) :
    ∀ᶠ t : ℝ in atTop, T < spectrum e hK ρ B (order c) t := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ma.aemeasurable
  obtain ⟨r,high,rs⟩ := exists_between (lt_sub_iff_add_lt.mp lt)
  have pR : 0 < reach e := by unfold reach; positivity
  let G (t : ℝ) := {x | good (steps a t) (U (steps a t) x) ∧
      (μ.map A).real (ball (A x) (reach e*mesh t)) ≤ mesh (r*t)}
  have known (t : ℝ) : MeasurableSet (G t) := by
    unfold G
    rw [setOf_and]
    exact (mu _ (Set.toFinite {w | good (steps a t) w}).measurableSet).inter
      (measurableSet_le ((Ball.measurable_mass _ _).comp ma) measurable_const)
  have live : ∀ᵐ x ∂μ, ∀ᶠ t in atTop, x ∈ G t := by
    filter_upwards [typ,ae_of_ae_map ma.aemeasurable (ball_small ex rs pR)] with x hx hy
    exact ((steps_large ha).eventually hx).and hy
  have pQ : 0 < ((neighbours e C).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offsets_live _))
  have pq := order_pos hc
  have sq := order_lt hc.le
  have pos (t) := one_pos.trans_le (energy_ge e hK ρ B inB pq sq.le t)
  apply margin (energyGrid e hK ρ B (order c)) pos ha hb hc pQ (lt_sub_iff_add_lt.mpr high)
  filter_upwards [(event_limit μ G known live).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)]
    with t ht
  let j := steps a t
  apply push e hK μ ρ A B inA inB ma (U j) (V j) (mv j) (φ j) (inj j) pq sq
    (mesh_pos _) (mesh_pos _) (G t) ht.le (fun x hx => hx.2) (fun x hx => mass j x hx.1)
  intro x hx y h
  apply (hit j x hx.1 y h).trans
  apply mul_le_mul_of_nonneg_left _ pC
  rw [unit_cost (mesh_pos _) (mesh_pos _),mesh_bits,mesh_bits]
  exact enough_steps ha t

end CutOverlaps.Lorentz.Spectrum
end

/-! The actual one-sided coding point and the diameter of one
restricted cylinder. The terminal suffix remains arbitrary. -/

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

namespace Distinct.Source
open Transmit
variable (r : Source Ω f K)

def stream (x : ℕ → A) : Path A := fun i => x i.toNat
def output (x : ℕ → A) := Core.point f r.o (stream x)

theorem stream_block (x : ℕ → A) (n : ℕ) :
    block 0 n (stream x) = firstWord n x := by
  funext i
  simp [block,stream,firstWord]

omit [FiniteDimensional ℝ E] in
theorem output_mem (x : ℕ → A) : r.output x ∈ K := by
  exact (Set.ext_iff.mp r.eq _).mpr (mem_range_self _)

theorem output_measurable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] :
    Measurable r.output :=
  (r.q.point_measurable r.ho).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem has_suffix (n : ℕ) (x : ℕ → A) : ∃ z : K,
    ((r.entry (token f K n (firstWord n x))).val z).val = r.output x := by
  let z := Core.point f r.o (shift n (stream x))
  have iz : z ∈ K := by rw [r.eq]; exact mem_range_self _
  refine ⟨⟨z,iz⟩,?_⟩
  rw [r.entry_token,←stream_block]
  change evaluate (product f (List.ofFn _)).act z = _
  rw [product_path]
  exact r.q.prefix_point r.ho n (stream x)

variable [Fintype A] [Nontrivial E]

theorem ball_bound (x : ℕ → A) (y : Maps f K n)
    (h : token f K n (firstWord n x) = y) (w : K) :
    dist (r.output x) ((r.entry y).val w).val ≤ sizeOn f K y * r.radius := by
  obtain ⟨z,e⟩ := r.has_suffix n x
  rw [h] at e
  rw [←e,←r.entry_scale]
  exact r.diameter _ _ _

def contraction (x : ℕ → A) (n : ℕ) := sizeOn f K (token f K n (firstWord n x))

include r in
omit [Fintype A] in
theorem contraction_eq (x : ℕ → A) (n : ℕ) :
    contraction (K := K) (f := f) x n = size K (product f (List.ofFn (firstWord n x))).act :=
  sizeOn_eq f r.forward r.rich _ _ rfl

variable [Nonempty A]

include r in
theorem cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
      ∀ x : ℕ → A, ∃ n ∈ Finset.range N,
        contraction (K := K) (f := f) x n ∈ Icc (mesh t) (C * mesh t) := by
  obtain ⟨b,pb,_,lo⟩ := r.q.size_lower r.rich.1 r.compact r.inside r.forward
  let D := r.q.c.distortion
  have pd : 0 < D := r.q.c.distortion_pos
  refine ⟨D/b,div_pos pd pb,?_⟩
  intro t ht
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one r.q.c.ratio_pos.le
    r.q.c.ratio_lt).const_mul r.q.c.constant
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := (h.eventually_lt_const (mesh_pos t)).exists
  refine ⟨N,?_⟩
  intro x
  let s := contraction (K := K) (f := f) x
  have endpt : s N ≤ mesh t := by
    have v := r.q.size_upper r.rich.1 r.compact r.inside r.forward (List.ofFn (firstWord N x))
    rw [List.length_ofFn,←r.contraction_eq] at v
    exact v.trans hN.le
  have start : s 0 = 1 := by
    unfold s
    rw [r.contraction_eq,List.ofFn_zero,←r.scale_value,r.value_one,r.scale_one]
  have crossed : ∃ j, s j ≤ mesh t := ⟨N,endpt⟩
  have first := Nat.find_spec crossed
  have bound := Nat.find_min' crossed endpt
  generalize e : Nat.find crossed = k at first bound
  cases k with
  | zero => exact False.elim ((mesh_small ht).not_ge (start.symm.trans_le first))
  | succ i =>
    have prev : mesh t < s i := lt_of_not_ge (Nat.find_min crossed (by omega))
    refine ⟨i,Finset.mem_range.mpr (by omega),prev.le,?_⟩
    have a := lo [x i]
    simp only [List.length_cons,List.length_nil,zero_add,pow_one] at a
    have eq : List.ofFn (firstWord (i+1) x) = List.ofFn (firstWord i x) ++ [x i] := by
      rw [List.ofFn_succ',List.concat_eq_append]
      rfl
    have u := r.q.reverse_product r.rich.1 r.compact r.inside r.forward
      (List.ofFn (firstWord i x)) [x i]
    rw [←eq,←r.contraction_eq,←r.contraction_eq] at u
    change s i ≤ D/b * mesh t
    rw [div_mul_eq_mul_div,le_div_iff₀ pb]
    exact (mul_le_mul_of_nonneg_left a ((mesh_pos t).trans prev).le).trans
      (u.trans (mul_le_mul_of_nonneg_left first pd.le))

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! A single map-valued reading of the independent spelling process.
Actual and trial suffixes may be chosen independently. -/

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

open MeasureTheory hiding cylinder
variable [Fintype A]

def sample (hn : 0 < n) (x : Path (Word A n)) : E :=
  Core.point (b.maps hn) r.o (token f K n ∘ x)

theorem sample_mem (hn : 0 < n) (x) : b.sample hn x ∈ K :=
  b.subset hn (mem_range_self _)

theorem sample_measurable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] (hn : 0 < n) : Measurable (b.sample hn) := by
  letI : MeasurableSpace (Maps f K n) := ⊤
  letI : MeasurableSingletonClass (Maps f K n) := ⟨fun _ => trivial⟩
  exact ((b.core hn).point_measurable r.ho).comp
    (measurable_pi_lambda _ fun i => (measurable_of_finite _).comp (measurable_pi_apply i))

theorem sample_suffix (hn : 0 < n) (x : Path (Word A n)) (j : ℕ) :
    ∃ z : K, ((r.entry (token f K _ (stack (Nat.add_pos_left hn _) (b.extend hn)
      (block 0 j x)))).val z).val = b.sample hn x := by
  let y := token f K n ∘ x
  let u := Core.point (b.maps hn) r.o (shift j y)
  have iu : u ∈ K := b.subset hn (mem_range_self _)
  refine ⟨⟨u,iu⟩,?_⟩
  rw [r.entry_token,b.stack_value]
  change evaluate (product f ((List.ofFn (block 0 j y)).flatMap (b.word hn))).act u = _
  rw [←b.flatten,product_path]
  exact (b.core hn).prefix_point r.ho j y

variable [Nontrivial E]

theorem paired (hn : 0 < n) (x : Path (Word A n)) (j : ℕ)
    (y : ℕ → A) (e : firstWord (j*(n+b.s.extra n)) y =
      stack (Nat.add_pos_left hn _) (b.extend hn) (block 0 j x)) :
    dist (b.sample hn x) (r.output y) ≤ r.radius * sizeOn f K
      (token f K _ (stack (Nat.add_pos_left hn _) (b.extend hn) (block 0 j x))) := by
  obtain ⟨z,hz⟩ := b.sample_suffix hn x j
  rw [←hz,dist_comm,mul_comm r.radius]
  exact r.ball_bound _ _ (congrArg (token f K _) e) _

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! Each admissible trial spelling has a nearby reference cylinder
whose mass has the required relative lower bound. -/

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

open MeasureTheory hiding cylinder
variable [Fintype A]
variable [Nonempty A] [Nontrivial E] {ε : ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable {a c : ℝ} {j : ℕ}

theorem matched_money (hn : 0 < n) (q : Law (Word A n)) (hq : ∀ i, 0 < q i)
    (x : Path (Word A n))
    (ad : (b.packet (reference ρ h) n hn).admissible q a c j (block 0 j x)) :
    mesh (j*c) * (iid q).μ.real {x' | block 0 j x' = block 0 j x} ≤
      ρ.real {y | firstWord (j*(n+b.s.extra n)) y =
        stack (Nat.add_pos_left hn _) (b.extend hn) (block 0 j x)} := by
  let w := block 0 j x
  let v := stack (Nat.add_pos_left hn _) (b.extend hn) w
  have pos : 0 < Spectrum.window (iid q) j w := by
    rw [iid_weight]
    exact Finset.prod_pos fun _ _ => hq _
  change mesh (j*c) * (iid q).μ.real (cylinder 0 w) ≤ ρ.real {y | firstWord _ y = v}
  rw [←Spectrum.window_eq,←Spectrum.prefix_eq,unit_cost (mul_pos (mesh_pos _) pos) (h.1 _ _),
    bits_mul (mesh_pos _) pos,mesh_bits,add_comm ((j:ℝ)*c)]
  exact ad.2

theorem matched_ball (hn : 0 < n) (q : Law (Word A n)) (x : Path (Word A n))
    (ad : (b.packet (reference ρ h) n hn).admissible q a c j (block 0 j x))
    (y : ℕ → A) (e : firstWord (j*(n+b.s.extra n)) y =
        stack (Nat.add_pos_left hn _) (b.extend hn) (block 0 j x)) :
    dist (b.sample hn x) (r.output y) ≤ r.radius*mesh (j*a) := by
  apply (b.paired hn x j y e).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans r.wide)
  rw [unit_cost (sizeOn_pos f r.forward r.rich r.compact _) (mesh_pos _),mesh_bits]
  exact ad.1

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! Exponent of a trial. The cost of distortion and of the two
extra words vanishes uniformly over all choices of the trial law. -/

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

open MeasureTheory hiding cylinder
variable [Fintype A]
variable [Nonempty A] [Nontrivial E] {ε : ℝ}

def affordable (ε : ℝ) (n : ℕ) := ∀ (hn : 0 < n) (i : Maps f K n) (x : E), x ∈ K →
    bits ((b.maps hn i).scale (some x)) ≤ bits (sizeOn f K i) + n*ε

theorem affordable_eventually (he : 0 < ε) : ∀ᶠ n in atTop, b.affordable ε n := by
  obtain ⟨D,B,hD,hB,h⟩ := b.compare
  have pd := one_pos.trans_le hD
  have pb := one_pos.trans_le hB
  have low := fee b.s.cost 1 pd pb
  filter_upwards [low.eventually_lt_const he,eventually_gt_atTop 0] with n l pn
  intro hn i x hx
  have e := (div_lt_iff₀ (Nat.cast_pos.mpr pn)).mp l
  rw [Real.rpow_one,DistinctPressure.Pressure.bits,←neg_neg (Real.log _ / _),
    ←neg_div,←bits] at e
  have z := bits_le (sizeOn_pos f r.forward r.rich r.compact i) (h n hn i x hx).1
  rw [bits_mul (mul_pos pd (pow_pos pb _)) (Lift.scale_pos _ _)] at z
  linarith only [e,z]

theorem exponent_le (p : Reference A) (hn : 0 < n) (small : b.affordable ε n)
    [MeasurableSpace (Maps f K n)] [MeasurableSingletonClass (Maps f K n)]
    (q : Law (Word A n)) :
    Core.exponent (b.maps hn) r.o
      (Line.bernoulli (realize (stdSimplex.map (token f K n) q))) ≤
      n*((r.model p).clock q+ε) := by
  let v := stdSimplex.map (token f K n) q
  let L : Maps f K n → ℝ := fun i => bits (sizeOn f K i)
  let a : Maps f K n → ℝ := fun i => L i + n*ε
  have high : n*((r.model p).clock q+ε) = mean v a := by
    change (n:ℝ)*(mean v L / n + ε) = mean v (fun i => L i + n*ε)
    rw [mean_add,mean_const,mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne']
  rw [high,←eval_iid_mean,Core.exponent]
  apply integral_mono ((b.core hn).speed_integrable r.ho _)
    ((eval_iid v).integrable_comp_of_integrable (Integrable.of_finite (f := a)))
  intro w
  exact small hn _ _ (b.subset hn (mem_range_self _))

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! The one use of the positive Bernoulli dimension formula in the
low-order argument. The trial is sampled on spellings but the
independent coded map law sees only their exact restrictions. -/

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

open MeasureTheory hiding cylinder
variable [Fintype A]
variable [Nonempty A] [Nontrivial E] {ε : ℝ}

open Components TestGeometry
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem sample_exact (p : Reference A) (hn : 0 < n) (small : b.affordable ε n)
    (q : Law (Word A n)) (hq : ∀ i, 0 < q i)
    (formula : Distinct.BernoulliFormula Ω r.o (Maps f K n)) :
    ∃ D : ℝ, min (dimension K : ℝ)
        ((r.model p).d.norm q / ((r.model p).clock q+ε)) ≤ D ∧
      Ball.Exact ((iid q).μ.map (b.sample hn)) D := by
  letI : Nontrivial (Maps f K n) := r.many hn
  letI : MeasurableSpace (Maps f K n) := ⊤
  letI : MeasurableSingletonClass (Maps f K n) := ⟨fun _ => trivial⟩
  let v := stdSimplex.map (token f K n) q
  let μ := realize v
  let P := Line.bernoulli μ
  have positive (i) : 0 < μ.real {i} :=
    ((r.model p).live q hq i).trans_eq (realized v i).symm
  have free : Distinct.Free (b.maps hn) (b.small hn) := b.free_on_small hn
  have rate : rateOf (intrinsic (b.maps hn) (b.forward hn)) P = H v := by
    rw [free.rate (b.forward hn) μ positive]
    have e : History.Sets.surprise μ = fun w => bits (v (w 0)) :=
      funext fun w => congrArg bits (realized v (w 0))
    rw [e]
    exact eval_iid_mean v (fun i => bits (v i))
  have h := formula (b.maps hn) (b.core hn) r.ho (b.forward hn) (b.moves hn) μ positive
  have point : Ball.Exact (P.law.map (Core.point (b.maps hn) r.o))
      (min (dimension (b.small hn) : ℝ)
        (rateOf (intrinsic (b.maps hn) (b.forward hn)) P /
          Core.exponent (b.maps hn) r.o P)) := h.pointwise
  have sampleLaw : (iid q).μ.map (b.sample hn) = P.law.map (Core.point (b.maps hn) r.o) := by
    have g := iid_map q (token f K n)
    change _ = (iid v).μ.map _
    rw [show (iid v).μ = _ from g.map_eq.symm,
      Measure.map_map ((b.core hn).point_measurable r.ho) g.measurable]
    rfl
  rw [b.dimension_eq,rate,←sampleLaw] at point
  refine ⟨_,min_le_min le_rfl ?_,point⟩
  change H v / n / _ ≤ _
  rw [div_div]
  exact div_le_div_of_nonneg_left (H_nonneg _) ((b.core hn).positive r.ho P)
    (b.exponent_le p hn small q)

end Distinct.Source.Book
end CutOverlaps.Lorentz
end

/-! Spatial lower bound. The trial words are evaluated against their
own likelihood ratio, with the geometric loss treated by the same
uniform block lemma. There is no stopping-time independence assumption. -/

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

open MeasureTheory hiding cylinder
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u t T : ℝ} {d : ℕ}

namespace Distinct.Source
variable (r : Source Ω f K) (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Spectrum.Axes E d)
variable [MeasurableSpace E] [BorelSpace E]
variable (formula : ∀ n : ℕ, 0 < n → BernoulliFormula Ω r.o (Maps f K n))

include formula in
theorem lower_grid (hc : 0 < c) (ht : T < (r.model (reference ρ h)).B (dimension K) c) :
    ∀ᶠ t : ℝ in atTop, T < spectrum e r.compact ρ r.output (order c) t := by
  obtain ⟨b⟩ := r.book
  let M := r.model (reference ρ h)
  obtain ⟨ε,he,trials⟩ := M.trials hc.le ht
  obtain ⟨n,⟨q,hq,fast,gain⟩,hn,ready,cheap⟩ := (trials.and ((eventually_gt_atTop 0).and
    ((M.prepare (negligible b.s.cost) he).and (b.affordable_eventually he)))).exists
  obtain ⟨D,above,ex⟩ := b.sample_exact (reference ρ h) hn cheap q hq (formula n hn)
  let P := b.packet (reference ρ h) n hn
  let a := n*(M.clock q-ε)
  let J := n*(M.divergence q+ε)
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 < a := mul_pos pn (sub_pos.mpr fast)
  have nn : 0 ≤ M.divergence q :=
    div_nonneg (KL_nonneg _ _ (fun i _ => M.r.pos _ i)) pn.le
  have hJ : 0 ≤ J := mul_nonneg pn.le (add_nonneg nn he.le)
  have low : T < D - c*(J/a) := by
    unfold J a
    rw [mul_div_mul_left _ _ pn.ne']
    exact gain.trans_le (sub_le_sub above le_rfl)
  exact lower_from_trial e r.compact (iid q).μ ρ (b.sample hn) r.output (b.sample_mem hn)
    r.output_mem (b.sample_measurable hn) ex (fun j => block 0 j)
    (fun j => firstWord (j*(n+b.s.extra n))) (fun _ => measurable_block _ _)
    (fun _ => first_measurable _) (fun _ => stack P.positive P.V)
    (fun _ => stack_inj _ _ P.injective) ha hJ hc (zero_le_one.trans r.wide) low
    (P.admissible q a J) (P.typical q hq hn he ready)
    (fun j x => b.matched_money ρ h hn q hq x) (fun j x => b.matched_ball ρ h hn q x)

end Distinct.Source
end CutOverlaps.Lorentz
end
