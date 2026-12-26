import CutOverlaps.AtlasObservation
import CutOverlaps.AtlasProfiles
import CutOverlaps.ChainOrientation

/-! Use the rounded marker and clock lengths, with the lower packet-length scale rescaled by a fixed integer. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Scan.Sampled (markerSize clockSize unit choose_unit clock_large unit_spec)

variable [MeasurableSpace A] {ν : Measure A} {Q : ℕ → Pack A} {i : A}
    {ε c C E : ℝ}

structure Packets (Q : ℕ → Pack A) (i : A) (ν : Measure A) (ε c C E : ℝ) : Prop where
  positive : 0 < ε
  slope : 0 < c
  packets : ∀ᶠ n in atTop, Nonempty (Draw (Q n) i ν (markerSize n) (clockSize ε n))
  lengths : ∀ᶠ n in atTop, ∀ a,
    c*n ≤ (((Q n).word a).length:ℝ) ∧ (((Q n).word a).length:ℝ) ≤ C*n
  entropy : ∀ᶠ n in atTop, Dictionary.price (Q n).ν id ≤ E*n

omit [Fintype A] [Nonempty A] in
theorem Packets.ready (data : Packets Q i ν ε c C E) :
    ∃ B L N : ℕ, 0 < B ∧
      (∀ᶠ n in atTop, unit B n ≤ L * clockSize ε n) ∧
      (∀ᶠ n in atTop, Prepared (Q n) i ν N (unit B n) (markerSize n) (clockSize ε n)) := by
  obtain ⟨B,pb,b⟩ := choose_unit data.slope
  obtain ⟨L,l⟩ := clock_large data.positive
  obtain ⟨N,upper⟩ := exists_nat_gt (max C E)
  refine ⟨B,L,N*B,pb,?_,?_⟩
  · filter_upwards [l] with n hn
    exact (unit_spec pb n).2.2.trans hn
  filter_upwards [b,data.packets,data.lengths,data.entropy] with n lower packet limits cost
  have cap : (N:ℝ)*n ≤ ((N*B:ℕ):ℝ)*unit B n := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (unit_spec pb n).1) (Nat.cast_nonneg N)
  have expense := (mul_le_mul_of_nonneg_right ((le_max_right C E).trans upper.le)
    (Nat.cast_nonneg n)).trans cap
  refine ⟨packet,?_,cost.trans expense⟩
  intro a
  have size := (limits a).2.trans ((mul_le_mul_of_nonneg_right
    ((le_max_left C E).trans upper.le) (Nat.cast_nonneg n)).trans cap)
  exact ⟨Nat.cast_le.mp (lower.trans (limits a).1),by exact_mod_cast size⟩

end CutOverlaps.Chime
end

/-! A positive fraction of the independent clock choices spend time at useful scales. Restrict the marker only to a fixed prefix. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock
open History.Tail (toll)

variable {b J N c v : ℕ} {η δ : ℝ} (l : Base G K)
    (D : Distortion.Data G.map Line.segment)

def gain (D : Distortion.Data G.map Line.segment) (δ : ℝ) (m N : ℕ) (η : ℝ) :=
  (δ/4)^m * Clock.fraction D m N η

omit [Fintype A] [Nonempty A] in
theorem gain_pos (pd : 0 < δ) (m N : ℕ) (pe : 0 < η) : 0 < gain D δ m N η := by
  unfold gain Clock.fraction
  positivity

theorem success (p : Dial q f h) (win : Clock.Window D m b J h n)
    (freq : Frequent (l.source q) b n η) (e : 0 < η) (hn : 1 ≤ n) (short : h ≤ N*n)
    (le : ∀ a, ((l.raw q).piece a).length ≤ N*n) (small : 2*toll D+1 ≤ n)
    {U : List A} (pd : 0 ≤ δ) (mass : δ ≤ p.μ.real (p.markSet U))
    (P : Piece G) (high : P.cost + lead G N m b c*n ≤ v) (T : Set (Word q.R m))
    (same : ∀ u v, q.row u = q.row v → (u ∈ T ↔ v ∈ T))
    (keep : ∀ w ∈ p.ready m U 0, ∀ t j, c ≤ j → Good (l.source q) η j →
      crossing c (tick D m) v j (depth D P (l.raw q) (sweep p t w)) → sweep p t w ∈ T) :
    gain D δ m N η ≤ (Clock.row (l.source q) m).real T := by
  have pos : 0 ≤ Clock.fraction D m N η := by unfold Clock.fraction; positivity
  apply payment p T pos pd mass same
  intro w hw
  let Y := fun t => depth D P (l.raw q) (sweep p t w)
  have bound := visit freq Y (one_tick l D p hw P) (reaches l D p win hw P)
    (Clock.Draw.room D P _ hn le small high) {t | sweep p t w ∈ T} (keep w hw)
  have big : (h:ℝ)+1 ≤ ((N:ℝ)+1)*n := by
    have sh := Nat.cast_le (α := ℝ) |>.mpr short
    rw [Nat.cast_mul] at sh
    linarith only [sh,show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_left big pos).trans
  rw [Clock.fraction,←mul_assoc,←div_div,div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr bound

end CutOverlaps.Chime
end

/-! Convert the entropy bounds at real resolutions to the record estimates at the chosen integer scale, maintaining one reverse threshold for all row lengths. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Scan.Sampled (unit unit_spec)
variable {δf δr τ : ℝ} {Z : ℕ → Type} {Q : ℕ → Pack A}
    {L : ∀ n, (Q n).R → Z n}

variable (a : Base G K)

theorem Supplies.scaled (f : Supplies G Q L δf) (df : 0 ≤ δf)
    {B : ℕ} (pb : 0 < B) (pos : 0 < τ) (d : ℕ) :
    ∀ᶠ n in atTop, Clock.LowCost (a.source (Q n)) (L n) (d*unit B n)
      ((B*δf+B*τ)*unit B n) := by
  filter_upwards [f (d+1) (by positivity) τ pos] with n fn
  obtain ⟨P,acc,bill⟩ := fn
  refine ⟨P,?_,(first (Q n) P (L n)).le.trans (bill.trans ?_)⟩
  · intro u v h z hz
    have eq (j : (Q n).R) :
        (a.source (Q n)).f j z = ((spell G ((Q n).word j)).act ⟨z,hz⟩ : ℝ) :=
      (a.raw (Q n)).action j ⟨z,hz⟩
    rw [eq,eq]
    refine (acc u v h ⟨z,hz⟩).trans (tolerance_anti ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (Nat.cast_le.mpr (unit_spec pb n).2.2)
      (Nat.cast_nonneg _) (by positivity)
  have sm : (n:ℝ) ≤ B*(unit B n:ℝ) := by exact_mod_cast (unit_spec pb n).1
  exact (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ δf+τ)).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem Requires.scaled (rev : Requires G Q L δr) (dr : 0 ≤ δr)
    {B : ℕ} (pb : 0 < B) (pos : 0 < τ) :
    ∃ C : ℕ, ∀ l : ℕ, 0 < l → ∀ᶠ n in atTop, ∀ R : Word (Q n).R l → ℕ,
      Clock.report (a.source (Q n)) R (C*l*unit B n) →
      Clock.FromRight (a.source (Q n)) (L n) R ((B*δr+B*τ)*l*unit B n) := by
  obtain ⟨c,pc,req⟩ := rev
  obtain ⟨C,hc⟩ := exists_nat_gt c
  refine ⟨C*B,?_⟩
  intro l pl
  filter_upwards [req l pl τ pos] with n hn
  intro R acc
  have sm : (n:ℝ) ≤ B*(unit B n:ℝ) := by exact_mod_cast (unit_spec pb n).1
  refine reverse_price (Q₀:=a.source (Q n)) (L n) R _ (le_trans (sub_le_sub_left ?_ _) (hn R ?_))
  · exact (mul_le_mul_of_nonneg_left sm
      (by positivity : 0 ≤ (δr+τ)*l)).trans_eq (by ring)
  intro u v eq z
  have close := acc u v eq z z.property
  rw [(a.raw (Q n)).row_action u z,(a.raw (Q n)).row_action v z,
    a.row (Q n) u,a.row (Q n) v] at close
  refine close.trans (tolerance_anti ?_)
  push_cast
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg l)) sm
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end CutOverlaps.Chime
end

/-! The response event only depends on the spelling of the row. Compressed clock sampling therefore has exactly the required probability. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock

variable {d v c L N b J : ℕ} {B u η α δ x β : ℝ} (l : Base G K)
    (D : Distortion.Data G.map Line.segment)

theorem response (p : Dial q f h) (win : Clock.Window D m b J h n)
    (freq : Frequent (l.source q) b n η) (hn : 1 ≤ n) (hm : 1 ≤ m) (short : h ≤ N*n)
    (le : ∀ a, ((l.raw q).piece a).length ≤ N*n) (small : 2*History.Tail.toll D+1 ≤ n)
    (set : Settings B u η α c) (regular : Smooth D B)
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (pd : 0 ≤ δ)
    (marks : ∀ i : Fin d, δ ≤ p.μ.real (p.markSet (initial f g k d i)))
    (ready : B*G.hi^(k-d) ≤ u/4)
    (P Q : Piece G) (high : P.cost + lead G N m b c*n ≤ v)
    (fine : period L ≤ u*period v/8) (i : Fin d)
    (low : α*period v ≤ |line Q (Clock.nodes G f x d i) - line P (Clock.nodes G f x d i)|)
    (upper : |line Q (Clock.nodes G f x d i) - line P (Clock.nodes G f x d i)| ≤ B*period v)
    (lip : ∀ a ∈ Line.segment, ∀ b ∈ Line.segment,
      |(line Q a - line P a) - (line Q b - line P b)| ≤ B*period v*|a-b|) :
    gain D δ m N η ≤ (Clock.row (l.source q) m).real
      (Clock.successful (l.raw q) m L (u*period v/8) (margin D B η α c m) P Q) := by
  let z := Clock.nodes G f x d i
  have hz : z ∈ Line.segment := line_maps _ hx
  let shift := (line Q z - line P z) / period v
  have ep := period_pos v
  have eq : |shift| = |line Q z - line P z| / period v := by
    unfold shift
    rw [abs_div,abs_of_pos ep]
  apply success l D p win freq set.signal hn short le small pd (marks i) P high
  · intro y z e
    simp only [Clock.successful,Clock.shifted,l.row]
    exact iff_of_eq (congrArg (fun W => Clock.Responds (l.source q)
      (line (P.join (spell G W))) (line (Q.join (spell G W))) L (u*period v/8)
      (margin D B η α c m)) e)
  intro w hw t ℓ cl good hit
  refine Clock.target D set regular P Q _ (d := shift) (by rw [eq];exact (le_div_iff₀ ep).mpr low)
    (by rw [eq];exact (div_le_iff₀ ep).mpr upper) ?_ fine cl good hit
  intro y hy
  let a := line ((l.raw q).row (sweep p t w)) y
  have ha : a ∈ Line.segment := line_maps _ hy
  have near : |a-z| ≤ G.hi^(k-d) := near l p hm hx gx i hw t hy
  have h := (lip a ha z hz).trans
    (mul_le_mul_of_nonneg_left near (mul_nonneg (zero_le_one.trans set.big) ep.le))
  have cap : B*period v*G.hi^(k-d) ≤ u/4*period v := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ready ep.le
  rw [show line P a/period v + shift - line Q a/period v =
    ((line Q z - line P z) - (line Q a - line P a)) / period v by unfold shift; ring,
    abs_div,abs_of_pos ep,abs_sub_comm,div_le_iff₀ ep]
  exact h.trans cap

end CutOverlaps.Chime
end

/-! The existing precision test now applies uniformly to all independent positive markers. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock

variable {d v c L N b J : ℕ} {B u η α δ x β : ℝ} (l : Base G K)
    (D : Distortion.Data G.map Line.segment)

theorem focus (p : Dial q f h)
    {R J : ℕ} (win : Clock.Window D m R J h n)
    (freq : Frequent (l.source q) R n η) (hn : 1 ≤ n) (hm : 1 ≤ m) (short : h ≤ N*n)
    (le : ∀ a, ((l.raw q).piece a).length ≤ N*n) (small : 2*History.Tail.toll D+1 ≤ n)
    (set : Settings B u η (period b) c) (regular : Smooth D B)
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (pd : 0 ≤ δ)
    (marks : ∀ i : Fin d, δ ≤ p.μ.real (p.markSet (initial f g k d i)))
    (ready : B*G.hi^(k-d) ≤ u/4)
    (enough : β ≤ gain D δ m N η * margin D B η (period b) c m)
    {F : ℕ} (room : lead G N m R c * n ≤ F) (fine : period F ≤ u/8) :
    Clock.Focus (l.raw q) (Clock.nodes G f x d) B u β m b F := by
  intro v L reach P Q high i low up lip
  have pay : P.cost + lead G N m R c*n ≤ v := by
    rw [← Nat.cast_mul]
    exact (add_le_add le_rfl (Nat.cast_le.mpr room)).trans high
  have end' : period L ≤ u*period v/8 := by
    have z : period L ≤ period (v+F) := tolerance_anti (by exact_mod_cast reach)
    rw [split_period] at z
    linarith only [z,mul_le_mul_of_nonneg_left fine (period_pos v).le]
  rw [split_period,mul_comm,abs_sub_comm] at low
  exact ⟨_,enough.trans (mul_le_mul_of_nonneg_right
    (response l D p win freq hn hm short le small set regular hx gx pd marks ready P Q pay
      end' i low.le up lip)
    (margin_pos D set (period_pos _) _).le)⟩

end CutOverlaps.Chime
end

/-! Choose the prefix length before the packet scale, so the positive lower bound survives even though the full marker length diverges. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock
open History.Tail (toll)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : Measure A} [IsProbabilityMeasure ν] {x B η : ℝ} {c b J N R : ℕ}
    {D : Distortion.Data G.map Line.segment} {n₀ s₀ h₀ : ℕ → ℕ}
    {Q : ℕ → Pack A}

theorem fixed (l : Base G K) (full : ∀ a, 0 < ν.real {a}) (hx : x ∈ Line.segment)
    (gx : G.map g x = x) (reg : Smooth D B)
    (d : ℕ) (rule : Settings B (period c) η (period b) c)
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s₀ atTop atTop)
    (low : ∀ᶠ i in atTop, n₀ i ≤ J*h₀ i)
    (made : ∀ᶠ i in atTop, Prepared (Q i) f ν N (n₀ i) (s₀ i) (h₀ i))
    (freq : ∀ᶠ i in atTop, Frequent (l.source (Q i)) R (n₀ i) η) :
    ∃ (m L : ℕ) (β : ℝ), 0 < β ∧ β ≤ 1 ∧
    ∀ᶠ i in atTop, ∃ r : Original G (l.source (Q i)),
      (∀ a, n₀ i ≤ (r.piece a).length) ∧
      Clock.Focus r (Clock.nodes G f x d) B (period c) β m b (L*n₀ i) := by
  obtain ⟨m,hm,v⟩ := travel G R J
  obtain ⟨k,dk,hit⟩ := (mark_small G d B (period_pos c)).exists
  obtain ⟨δ,pd,price⟩ := uniform_chance full (initial f g k d)
  let β := min 1 (gain D δ m N η * margin D B η (period b) c m)
  let L := lead G N m R c + 1
  have p := period_pos c
  refine ⟨m,L,β,lt_min one_pos (mul_pos (gain_pos D pd _ _ rule.signal)
    (margin_pos D rule (period_pos b) m)),min_le_left _ _,?_⟩
  filter_upwards [low,made,freq,pn.eventually (eventually_ge_atTop 1),
    pn.eventually (Clock.nat_large (tollBound D m)),pn.eventually (Clock.nat_large (2*toll D+1)),
    pn.eventually (period_small (by positivity : 0 < period c / 8)),
    ps.eventually (eventually_ge_atTop k)] with i lo prep fr nn budget fee fine long
  obtain ⟨draw⟩ := prep.1
  have enough : period (L*n₀ i) ≤ period c/8 :=
    (show period (L*n₀ i) ≤ period (n₀ i) from tolerance_anti
      (by exact_mod_cast Nat.le_mul_of_pos_left (n₀ i) (show 0 < L by unfold L; omega))).trans fine
  have cap := clock_fits (draw.dial full) (fun a => (prep.2.1 a).2)
  have price' (j : Fin d) : δ ≤ (draw.dial full).μ.real
      ((draw.dial full).markSet (initial f g k d j)) :=
    (price j).trans (draw.starts full _ ((initial_length j dk).le.trans long))
  exact ⟨l.raw (Q i),fun a => (prep.size l a).1,
    focus l D (draw.dial full) (J := J) ⟨v,lo,budget⟩ fr nn hm cap
      (fun a => (prep.size l a).2) fee rule reg hx gx pd.le price' hit (min_le_right _ _)
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) enough⟩

end CutOverlaps.Chime
end

/-! Derive the row comparison hypotheses from the original interval system, its dimension gap, and the independent packet law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock Angles

structure Setting (G : Generators A) (K : Set unitInterval) : Prop extends Base G K where
  moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x
  compact : IsCompact K
  live : K.Nonempty
  small : (dimH K).toReal < 1

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : Measure A} [IsProbabilityMeasure ν] {N J : ℕ}
    {n₀ s₀ h₀ : ℕ → ℕ} {Q : ℕ → Pack A} {τ : ℝ}

theorem geometry (l : Setting G K) (full : ∀ a, 0 < ν.real {a})
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s₀ atTop atTop)
    (low : ∀ᶠ i in atTop, n₀ i ≤ J*h₀ i)
    (prep : ∀ᶠ i in atTop, Prepared (Q i) f ν N (n₀ i) (s₀ i) (h₀ i))
    (C : ℕ) (pt : 0 < τ) :
    Clock.Rows (fun i => l.source (Q i)) n₀ (fun i => Clock.width (l.source (Q i))) C τ := by
  obtain ⟨g,moves⟩ := Stage.different G f l.moves
  obtain ⟨D⟩ := History.Jet.data G.mapsTo l.analytic (History.Markers.interval G l.analytic).slope
  let A₀ := scaleCap G N
  let E := Pressure.bits D.maximum
  have system : ∀ᶠ i in atTop, Costs (l.source (Q i)) E (2*Clock.rate G*n₀ i) (A₀*n₀ i) :=
    prep.mono fun _ h => h.costs l.toBase D
  have prices : ∀ᶠ i in atTop, Dictionary.price (l.source (Q i)).ν id ≤ N*n₀ i :=
    prep.mono fun _ h => h.2.2
  obtain ⟨R,η,pη,good⟩ := at_all_scales E A₀ (Clock.rate_pos G) l.compact l.live l.small
  have freq : ∀ᶠ i in atTop, Frequent (l.source (Q i)) R (n₀ i) η := by
    filter_upwards [system,pn.eventually good] with i costs sure
    exact sure _ costs
  obtain ⟨M,pm,deep⟩ := large_multiplier (totalDepth A₀ C) (Clock.rate_pos G)
  obtain ⟨U,pu,cheap⟩ := large_multiplier N (by positivity : 0 < τ/4)
  have slack : (N:ℝ) ≤ τ/4*U := by rw [mul_comm]; linarith only [cheap]
  obtain ⟨x,hx,gx,d,B,reg,acc⟩ := Clock.setup D l.analytic moves U (totalDepth A₀ C)
  obtain ⟨a,b,c,width,rule,precise,layers⟩ := tune reg.1 pη pt C d
  obtain ⟨m,L,β,pb,ub,ready⟩ := fixed l.toBase full hx gx reg d rule pn ps low prep freq
  have loc (i : Fin d) : Clock.nodes G f x d i ∈ Line.segment := line_maps _ hx
  exact rows_all pn (Clock.rate_pos G) pt C N A₀ prices system loc reg.1 precise slack pu deep pm
    width layers pb ub acc ready

end CutOverlaps.Chime
end

/-! Uniform conditional entropy control at all sufficiently fine resolutions. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Scan.Sampled (unit unit_spec unit_large marker_large absorb)
variable {δf δr τ : ℝ} {Z : ℕ → Type} {Q : ℕ → Pack A}
    {L : ∀ n, (Q n).R → Z n}
variable [MeasurableSpace A] [MeasurableSingletonClass A] {ν : Measure A}
    [IsProbabilityMeasure ν] {ε c C E : ℝ}

theorem fine (a : Setting G K) (full : ∀ i, 0 < ν.real {i})
    (data : Packets Q f ν ε c C E) (df : 0 ≤ δf) (dr : 0 ≤ δr)
    (forward : Supplies G Q L δf) (reverse : Requires G Q L δr) (pt : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ, R*n ≤ v →
      Clock.FromLeft (a.source (Q n)) (L n) v ≤ (δf+δr+τ)*n := by
  obtain ⟨B,J,N,pb,clock,steps⟩ := data.ready
  let η := τ/10
  have pe : 0 < η := by unfold η; positivity
  have slack : 0 < (B:ℝ)*η := by positivity
  obtain ⟨C',back⟩ := reverse.scaled a.toBase dr pb pe
  have geom := geometry a full (unit_large pb) marker_large clock steps C' slack
  obtain ⟨R,rows⟩ := Clock.single (fun n => a.source (Q n)) (unit B) L
    (δf:=B*δf) (δr:=B*δr) slack (unit_large pb)
    (forward.scaled a.toBase df pb pe) back geom
  refine ⟨R,?_⟩
  filter_upwards [rows,absorb (by positivity : 0 < τ/2) ((δf+δr+5*η)*B)] with n hn small
  intro v large
  have high := (Nat.mul_le_mul_left R (unit_spec pb n).2.2).trans large
  have rhs : (B:ℝ)*unit B n ≤ (n:ℝ)+B := by exact_mod_cast (unit_spec pb n).2.1
  have h := mul_le_mul_of_nonneg_left rhs (by positivity : 0 ≤ δf+δr+5*η)
  have eq : 5*η = τ/2 := by unfold η; ring
  linarith only [hn v high,small,h,congrArg (fun x : ℝ => x*n) eq]

end CutOverlaps.Chime
end

/-! The clock transfer theorem for the original interval packets, with a genuine iterated limit over real grid exponents. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

variable {δf δr τ : ℝ} {Z : ℕ → Type} {Q : ℕ → Pack A}
    {L : ∀ n, (Q n).R → Z n}
variable [MeasurableSpace A] [MeasurableSingletonClass A] {ν : Measure A}
    [IsProbabilityMeasure ν] {ε c C E : ℝ}

theorem transfer (a : Setting G K) (full : ∀ i, 0 < ν.real {i})
    (data : Packets Q f ν ε c C E) (df : 0 ≤ δf) (dr : 0 ≤ δr)
    (forward : Supplies G Q L δf) (reverse : Requires G Q L δr) :
    ∃ b : ℝ, b ≤ δf+δr ∧ Tendsto (fun R : ℝ =>
      limsup (fun n : ℕ =>
        entropy (Q n).paths univ (symbol (L n)) (a.grid (Q n) ⌈R*n⌉₊) / n) atTop)
      atTop (𝓝 b) := by
  refine Scan.Sampled.iterated_of_fine
    (g := fun n => Clock.FromLeft (a.source (Q n)) (L n)) ?_ ?_ ?_
  · exact fun _ _ => entropy_nonneg _ MeasurableSet.univ _ _
  · exact fun _ _ _ h => Clock.cheaper _ _ h
  · exact fun _ => fine a full data df dr forward reverse

end CutOverlaps.Chime
end
