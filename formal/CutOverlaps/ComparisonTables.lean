import CutOverlaps.CoastExtensions
import CutOverlaps.CoastGaps

/-! Apply the fractional cover of §3.10 directly to the mass of the two partial matchings.
Vertices outside the support of all arrows need no witness. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy

variable {V : Type*} [Fintype V] {w : V → ℝ}

private theorem weighted_edge (f : PartialEquiv V V) (hw : ∀ x, 0 ≤ w x)
    (p q : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x ∈ f.source, 1 ≤ p x + q (f x)) :
    (∑ x, share f w w x) ≤ (∑ x, w x * p x) + ∑ x, w x * q x := by
  have arrow (x) (hx : x ∈ f.source) :
      min (w x) (w (f x)) ≤ w x * p x + w (f x) * q (f x) := by
    have z := mul_le_mul_of_nonneg_left (h x hx) (le_min (hw x) (hw (f x)))
    rw [mul_one, mul_add] at z
    exact z.trans (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp x))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hq _)))
  unfold AnalyticOverlaps.Guard.share
  rw [← Finset.sum_filter]
  apply le_trans (Finset.sum_le_sum fun x hx => arrow x (Finset.mem_filter.mp hx).2)
  rw [Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hw x) (hp x))
    (sum_source_le f (b := fun x => w x * q x) fun x => mul_nonneg (hw x) (hq x))

theorem obstruct [Fintype κ] (ports : Ports b u)
    (c : Cover Ω K A b g t δ (1/2) ε)
    (F : κ → PartialEquiv V V) (R : V → ℂ → ℂ)
    (rev : ∀ s, F (b s) = (F s).symm)
    (ok : ∀ s x, x ∈ (F s).source → Good Ω K t δ (R x))
    (step : ∀ s x, x ∈ (F s).source → Edge A b g s ε (R x) (R (F s x)))
    (hw : ∀ x, 0 ≤ w x) (one : ∑ x, w x = 1) :
    ¬ ∀ i, loss (F (u i)) w w ≤ 1/10 := by
  let p (x : V) (i : κ) := if Good Ω K t δ (R x) then c.pay (R x) i else 0
  let q (i : κ) := ∑ x, w x * p x i
  have nn (x i) : 0 ≤ p x i := by
    unfold p
    split
    · exact c.nonneg _ _
    · exact le_rfl
  have cap (x) : ∑ i, p x i ≤ 1 + 1/2 := by
    by_cases h : Good Ω K t δ (R x)
    · simpa [p,h] using c.budget _ h
    · norm_num [p,h]
  have part (s : κ) : ∑ x, share (F s) w w x ≤ q s + q (b s) := by
    apply weighted_edge (F s) hw (fun x => p x s) (fun x => p x (b s))
      (fun x => nn x _) (fun x => nn x _)
    intro x hx
    have back : F s x ∈ (F (b s)).source := by rw [rev]; exact (F s).map_source hx
    have y := step (b s) _ back
    rw [rev, (F s).left_inv hx] at y
    have left := ok s x hx
    have right := ok (b s) _ back
    simp only [p, left, right, if_true]
    exact c.covers _ _ s left right (step s x hx) y
  have total : ∑ i, q i ≤ 1 + 1/2 := by
    unfold q
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ x, w x * (1+1/2) := Finset.sum_le_sum fun x _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cap x) (hw x)
      _ = _ := by rw [← Finset.sum_mul,one,one_mul]
  have prices : ∑ ij, q (side b u ij) ≤ 1 + 1/2 := by
    rw [← Finset.sum_image (ports.four.injOn)]
    apply le_trans _ total
    exact Finset.sum_le_univ_sum_of_nonneg fun i =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (nn x i)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, side, Bool.false_eq_true, if_false,
    if_true] at prices
  intro small
  have paid (j) : 1 - ∑ x, share (F (u j)) w w x ≤ 1/10 := by
    simpa only [AnalyticOverlaps.Guard.loss, one] using small j
  linarith only [prices, part (u true), part (u false), paid true, paid false]

end CutOverlaps.Tandem
end

/-! A supplied comparison table at one length. Only the two word identities
along the designated paths are used. The individual comparisons need not be
near the identity on the full domain, or even extend there as holomorphic maps. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy
open HolomorphicOverlaps.Packet

/-- A comparison path in the chart. The positive words are in execution order. -/
def Route (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (m : ℕ) : List (Packet ι) → ℂ → Prop
  | [], x => x ∈ Ω
  | p :: w, x => x ∈ Ω ∧ p.den.length = m ∧ p.num.length = m ∧
      AnalyticOverlaps.Field.word φ p.den (p.act x) = AnalyticOverlaps.Field.word φ p.num x ∧ Route Ω φ m w (p.act x)

def entries (w : List (Packet ι)) := w.map fun p => (p.den,p.num)

/-- A common collar fixes the meaning of "room for small perturbations".
Reversal refers to the signed words, not to arbitrary choices of extensions
of the inverse branches away from the designated inputs. -/
structure Table (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) (m : ℕ) (A : Layout κ)
    (b : κ → κ) (u : Bool → κ) (W : κ → List (Packet ι)) (e : ℝ) : Prop where
  ports : Ports b u
  disks : Disks Ω K A b (fun s => eval (W s))
  reverse : ∀ s, entries (W (b s)) = entries (turn (W s))
  collar : 0 < e
  route : ∀ s x, x ∈ A.allowed (b s) e → Route Ω φ m (W s) x

theorem Table.nonempty (d : Table Ω K φ m A b u W e) (s : κ) : W s ≠ [] := by
  intro h
  have small := d.disks.strict s s (d.ports.distinct s).symm _ (d.disks.center s)
  rw [h] at small
  change ‖deriv (id : ℂ → ℂ) (A.center s)‖ < 1 at small
  norm_num at small

variable {U V : Type*} {c : Coding ι U m} {f : U → PartialEquiv V V}
    {S R : V → ℂ → ℂ} {w : List (Packet ι)}

theorem Table.symmetry (d : Table Ω K φ m A b u W e)
    (c : Coding ι U m) (f : U → PartialEquiv V V) (s : κ) :
    Packet.graph W c f (b s) = (Packet.graph W c f s).symm := by
  have labels (w : List (Packet ι)) :
      reports c w = (entries w).map (fun p => (c.encode p.1,c.encode p.2)) := by
    rw [entries,List.map_map]
    rfl
  rw [Packet.graph,labels,d.reverse,← labels,travel_turn]
  rfl

theorem Route.start {x : ℂ} (p : Route Ω φ m w x) : x ∈ Ω := by
  cases w with
  | nil => exact p
  | cons a w => exact p.1

theorem Route.error (hd : Ω ⊆ L) (hs : Secants L (c.map φ) B)
    (h : Witness Ω L (c.map φ) f S R ε)
    {y : V} (hy : y ∈ (travel f (reports c w)).source)
    {x z : ℂ} (hx : Route Ω φ m w x) (hz : Route Ω φ m w z) :
    ε + ‖R (travel f (reports c w) y) (eval w x) - eval w z‖ ≤
      HolomorphicOverlaps.cost B ^ w.length * (ε + ‖R y x - z‖) := by
  induction w generalizing x z y with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact le_rfl
  | cons a w ih =>
    rw [Route] at hx hz
    have h₁ : y ∈ (compareMap f (report c a)).source := hy.1
    have h₂ : compareMap f (report c a) y ∈ (travel f (reports c w)).source := hy.2
    have eq (x) (q : AnalyticOverlaps.Field.word φ a.den (a.act x) = AnalyticOverlaps.Field.word φ a.num x) :
        c.map φ (report c a).1 (a.act x) = c.map φ (report c a).2 x := by
      simp only [Coding.map,report,c.recover a.den hx.2.1,c.recover a.num hx.2.2.1,q]
    have px := hx.2.2.2.2
    have pz := hz.2.2.2.2
    have hstep := h.compare hs hd h₁ hx.1 px.start hz.1 pz.start
      (eq _ hx.2.2.2.1) (eq _ hz.2.2.2.1)
    have hb := hs.positive
    have hc : 0 ≤ HolomorphicOverlaps.cost B := by unfold HolomorphicOverlaps.cost; positivity
    rw [List.length_cons, pow_succ, mul_assoc]
    exact (ih h₂ px pz).trans (mul_le_mul_of_nonneg_left hstep (pow_nonneg hc _))

theorem Table.edges (d : Table Ω K φ m A b u W e)
    (hd : Ω ⊆ L) (hs : Secants L (c.map φ) B)
    (h : Witness Ω L (c.map φ) f S R ε) (near : CloseOn Ω R η) (buffer : η ≤ e)
    (s : κ) (y : V) (hy : y ∈ (Packet.graph W c f s).source) :
    Edge A b (fun i => eval (W i)) s (HolomorphicOverlaps.cost B ^ (W s).length * ε)
      (R y) (R (Packet.graph W c f s y)) := by
  intro i hi x hx
  have px := d.route s x (A.into_allowed hi _ (A.disk_mono _ d.collar.le hx))
  have dev : R y x ∈ closedBall x e := by
    rw [mem_closedBall,dist_eq_norm]
    exact (near y x px.start).trans buffer
  have hz := A.allowed_thicken _ (A.into_allowed hi _ hx) _ dev
  rw [zero_add] at hz
  have bound := Route.error hd hs h (y := y) hy px (d.route s _ hz)
  rw [sub_self,norm_zero,add_zero] at bound
  exact (le_add_of_nonneg_left h.nonneg).trans bound

end CutOverlaps.Tandem
end

/-! The disk actions constructed in §§3.8–3.9 furnish the external
comparison-table input without further requirements on the positive words. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

private theorem valid_route {w : List (Packet ι)} (h : valid Δ φ L δ m w)
    (sub : Ω ⊆ L) {x : ℂ} (hx : x ∈ Packet.domain Ω w) : Route Ω φ m w x := by
  induction w generalizing x with
  | nil =>
    change Keeps Ω [] x at hx
    exact hx.start
  | cons p w ih =>
    change Keeps Ω (p.act :: Packet.steps w) x at hx
    have hp := h p List.mem_cons_self
    rw [Route]
    exact ⟨hx.start,hp.denominator,hp.numerator,hp.identity x (sub hx.start),ih h.tail hx.tail⟩

theorem of_action {p : ℂ} {r : ℝ}
    (d : DiskAction Δ φ Ω L δ m A b e a W) (ports : Ports b u)
    (room : A.Room p r e) (pos : 0 < e)
    (region : closedBall p r ⊆ Ω) (guard : Ω ⊆ L)
    (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (compact : IsCompact K) (live : K.Nonempty) (vis : K ⊆ Ω) :
    Table Ω K φ m A b u W e := by
  have packing := room.smaller pos.le
  have inner (s i) (hi : i ≠ b s) : A.disk i e ⊆ Packet.domain Ω (W s) :=
    fun _ hz => (d.disks s).inside (A.into_allowed hi e hz)
  refine ⟨ports,⟨op,conn,compact,live,vis,packing.pos,
    fun i => (packing.inside i).trans (ball_subset_closedBall.trans region),
    packing.apart,?_,?_,?_,?_⟩,?_,pos,?_⟩
  · intro s i hi
    let B := ball (A.center i) (A.radius i + e)
    have ok : B ⊆ Packet.domain Ω (W s) := ball_subset_closedBall.trans (inner s i hi)
    have open_disk : A.disk i 0 ⊆ B :=
      closedBall_subset_ball (by linarith : A.radius i + 0 < A.radius i + e)
    exact ⟨B,isOpen_ball,open_disk,((d.analytic s).mono ok).differentiableOn,
      (d.reverse s).injOn.mono ok⟩
  · intro s i hi z hz
    exact ((d.disks s).upper _ (A.into_allowed hi _ (A.disk_mono i pos.le hz))).trans_lt
      (by norm_num)
  · intro s i hi z hz
    rw [Layout.disk,add_zero]
    exact ball_subset_closedBall ((d.disks s).image
      (A.into_allowed hi _ (A.disk_mono i pos.le hz)))
  · intro s i j hi hj ne
    exact (d.distinct s i j hi hj ne).mono (image_mono (A.disk_mono i pos.le))
      (image_mono (A.disk_mono j pos.le))
  · intro s
    rw [d.inverse]
  intro s x hx
  exact valid_route (d.words s) guard ((d.disks s).inside hx)

/-- Pointwise validity near the compact designated inputs already suffices.
There is no need to prescribe one common perturbation radius. -/
theorem of_local [Finite κ] (ports : Ports b u)
    (disks : Canopy.Disks Ω K A b (fun s => eval (W s)))
    (reverse : ∀ s, entries (W (b s)) = entries (turn (W s)))
    (paths : ∀ s i, i ≠ b s → ∀ x ∈ A.disk i 0, ∀ᶠ y in 𝓝 x, Route Ω φ m (W s) y) :
    ∃ e, Table Ω K φ m A b u W e := by
  have near (s i : κ) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, i ≠ b s → ∀ x ∈ A.disk i r, Route Ω φ m (W s) x := by
    by_cases h : i = b s
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    let U := {x | Route Ω φ m (W s) x}
    have sub : A.disk i 0 ⊆ interior U :=
      fun x hx => mem_interior_iff_mem_nhds.mpr (paths s i h x hx)
    obtain ⟨r,pos,large⟩ := disks.enlarge i isOpen_interior sub
    filter_upwards [Ioo_mem_nhdsGT pos] with t ht _ x hx
    exact interior_subset (large (A.disk_mono i ht.2.le hx))
  have all := eventually_all.mpr fun s => eventually_all.mpr (near s)
  obtain ⟨r,pr,ok⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and all).exists
  refine ⟨r,ports,disks,reverse,pr,?_⟩
  intro s x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ok s i i.property x hi

end CutOverlaps.Tandem
end

/-! Choose the two changes of scale in advance, so the edge test has
a single linear loss in the displacement exponent, including all small exponents. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy
open HolomorphicOverlaps.Packet

private theorem inverse_power (n : ℕ) : (1/2 : ℝ)^n = (2:ℝ)^(-(n:ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,inv_pow]

theorem cover_precision (ha : 0 < a) (hM : 0 < M) (pt : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → ∃ h : ℝ, 1 ≤ h ∧
      (2:ℝ)^(-h) ≤ a * (1/2)^k ∧
      M * (1/2)^(n*k) ≤ 4 * Canopy.tolerance t h (1/2) := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨N,hN⟩ := exists_nat_gt (t * ((d:ℝ) + 3))
  obtain ⟨n,pn,rate⟩ := absorb_power M (by norm_num : (0:ℝ) < 1/2) N
  refine ⟨n,pn,?_⟩
  intro k hk
  obtain ⟨j,hj,small⟩ := rate k hk
  have big : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨((d+k:ℕ):ℝ),?_,?_,?_⟩
  · push_cast
    exact big.trans (le_add_of_nonneg_left (by positivity))
  · rw [← inverse_power,pow_add]
    exact mul_le_mul_of_nonneg_right hd.le (by positivity)
  apply (mul_le_mul_of_nonneg_left hj hM.le).trans
  refine small.trans ?_
  have ht : t * (((d+k:ℕ):ℝ) + 1/(1/2)) ≤ ((N*k:ℕ):ℝ) := by
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hN.le (by positivity : (0:ℝ) ≤ k))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pt.le
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) d)]
  rw [inverse_power]
  apply le_trans _ (le_mul_of_one_le_left (Canopy.tolerance_pos t _ _).le
    (by norm_num : (1:ℝ) ≤ 4))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)

end CutOverlaps.Tandem
end

/-! From a supported partial matching to the two oriented estimates in the
graph coordinate. The unused labels of a matching may have arbitrary states. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy
open HolomorphicOverlaps.Packet

variable {U : Type} {c : Coding ι U m}
    [Fintype κ]
    {X Y : ℝ} {k n : ℕ}

theorem Table.prevents {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq U]
    {w₀ : I → ℝ} {E : I → Prop} {C N : Cut I} {T : Transition w₀ E C N U}
    {P Q : I → ℂ → ℂ}
    (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (dom : Neighborhood Ω Δ φ) (chart : ConformalMap Δ H) (sub : K ⊆ Ω)
    (guard : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ))
    (control : Control (H '' Ω) L (reindex Δ H φ) c W e η B M)
    (margin : Margin Ω Δ H η σ X a)
    (cover : Cover (H '' Ω) (H '' K) A b (fun i => eval (W i)) t δ (1/2) ε)
    (near : η ≤ δ)
    (step : Realized T Ω (c.map φ) P Q σ Y)
    (moves : ∀ i, E i → Moves Ω K (Q i) ((1/2 : ℝ)^k))
    (seen : (2:ℝ)^(-t) ≤ a * (1/2)^k)
    (cost : M * X * Y ≤ ε) : Prevents T W c u := by
  obtain ⟨S, R, selected, close, reps⟩ := step.chart dom chart margin control
  intro f hf w hw total
  have living' := living c f hf d.nonempty
  have maps (y : I) : MapsTo (R y) (H '' Ω) L := by
    intro x hx
    apply control.guard x hx
    rw [mem_closedBall,dist_eq_norm]
    exact close _ _ hx
  have cert := reps.witness control.secants (fun v => word_maps guard.returns (c.decode v))
    maps f hf
  apply obstruct d.ports cover (Packet.graph W c f) R (d.symmetry c f) _ _ hw total
  · intro s x hx
    obtain ⟨an,z,hz,moved⟩ :=
      selected.moves step.output moves sub margin chart dom.sub x (living' s x hx)
    exact ⟨an.differentiableOn,fun y hy => (close _ _ hy).trans near,
      z,hz,seen.trans moved.le⟩
  · intro s x hx
    have gap := control.half.trans (half_le_self d.collar.le)
    apply (d.edges guard.inner control.secants cert close gap s x hx).mono
    rw [← mul_assoc,← mul_assoc]
    apply le_trans _ cost
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (control.bound s) margin.upper_pos.le) step.nonneg

end CutOverlaps.Tandem
end

/-! Positive information cost for an externally supplied comparison table.
There is no quantifier over other lengths and no exponential separation hypothesis. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy
open HolomorphicOverlaps.Packet

variable [Fintype κ]

theorem Table.charge (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (dom : Neighborhood Ω Δ φ) (chart : ConformalMap Δ H) (sub : K ⊆ Ω)
    {U : Type} [Fintype U] [Nonempty U] [DecidableEq U] (c : Coding ι U m) :
    ∃ σ > 0, ∃ n : ℕ, 0 < n ∧ ∃ r > 0, Charge Ω K (c.map φ) σ n r := by
  haveI : Nonempty κ := ⟨u true⟩
  have live : Ω.Nonempty := by
    obtain ⟨_,x,hx,rfl⟩ := d.disks.live
    exact ⟨x,sub hx⟩
  obtain ⟨L,compact,pad,inner⟩ := dom.guard chart
  have guard : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ) :=
    dom.guardDomain chart live compact pad inner
  obtain ⟨geom⟩ := d.disks.geometry
  obtain ⟨C,pc,covers⟩ := geom.payments d.ports.inverse
  obtain ⟨η,B,M,h⟩ := Packet.control guard c W d.collar
  have pos : 0 < min η geom.e := lt_min h.positive geom.pos
  have shrink := min_le_left η geom.e
  have ctl : Control (H '' Ω) L (reindex Δ H φ) c W e (min η geom.e) B M :=
    ⟨pos,shrink.trans h.half,fun x hx =>
      (closedBall_subset_closedBall shrink).trans (h.guard x hx),
      h.secants,h.constant,h.bound⟩
  obtain ⟨σ,X,a,margin⟩ := dom.margin chart live pos
  obtain ⟨n,pn,precision⟩ :=
    cover_precision margin.lower_pos (mul_pos ctl.constant margin.upper_pos) pc
  obtain ⟨z₀,price⟩ := Packet.threshold W (by norm_num : (0:ℝ) < 1)
  let D := 6*(Fintype.card U:ℝ)
  have hp : 0 < D := by unfold D; positivity
  let r := min (1/2) (z₀/D)
  have hr : 0 < r := lt_min (by norm_num) (div_pos price.positive hp)
  have cap : r ≤ 1/2 := min_le_left _ _
  have budget : D*r ≤ z₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨σ,margin.radius,n,pn,r^2,by positivity,?_⟩
  intro I fi di ne E z sym p q P Q k hz one hk inp out step moves
  by_contra! small
  obtain ⟨t,ht,seen,cost⟩ := precision k hk
  obtain ⟨cover⟩ := covers t (1/2) ht (by norm_num)
  let a₀ := Classical.arbitrary U
  obtain ⟨pairs⟩ := pairs E sym p q a₀
  have known := pairs.realized (by positivity) inp out step
  have no := d.prevents dom chart sub guard ctl margin cover (min_le_right _ _)
    known (fun i hi => moves _ (pairs.witness hi).1) seen cost
  apply no _ pairs.supported (layer (token E a₀) z) (layer_nonneg _ hz) (token_total a₀ p one)
  intro s
  have fit (j : U) := (pairs.balance hz one hr cap small.le j).trans budget
  refine (travel_loss (layer_nonneg (token E a₀) hz) (layer_nonneg (token E a₀) hz)
    rfl fit (reports c (W (u s)))).trans ?_
  simpa only [reports, List.length_map] using price.length (u s)

theorem Table.every (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (dom : Neighborhood Ω Δ φ) (chart : ConformalMap Δ H) (sub : K ⊆ Ω)
    (i : ι) (lens : ∀ σ > 0, Nonempty (Lens φ K Ω Δ σ)) :
    Every φ K Δ m := by
  intro U _ _ sp q h
  obtain ⟨σ,pσ,n,pn,r,pr,fee⟩ := d.charge dom chart sub (History.codec i sp)
  obtain ⟨v⟩ := lens σ pσ
  have eq : (History.codec i sp).map φ =
      fun u => RealMultipliers.word φ (List.ofFn (sp.symm u)) := by
    ext u z
    simp only [Coding.map,History.codec,RealMultipliers.OpenFamily.field_word,List.reverse_reverse]
  rw [eq] at fee
  exact v.bound h fee pn pr

end CutOverlaps.Tandem
end

/-! A common outer prefix on both positive words leaves a comparison
unchanged. Thus every successful length gives all longer lengths as well. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

variable {p : Packet ι} {w : List (Packet ι)}

lemma Route.zero {x : ℂ} (hx : Route Ω φ 0 w x) : eval w x = x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rw [Route] at hx
    have eq := hx.2.2.2.1
    rw [List.length_eq_zero_iff.mp hx.2.1, List.length_eq_zero_iff.mp hx.2.2.1] at eq
    exact (ih hx.2.2.2.2).trans eq

theorem Table.positive (d : Table Ω K φ m A b u W e) : 0 < m := by
  by_contra! h
  have hz : m = 0 := Nat.eq_zero_of_le_zero h
  subst m
  have ne : u true ≠ u false := d.ports.four.ne
    (show (false,true) ≠ (false,false) by decide)
  have ok : u true ≠ b (u false) := d.ports.four.ne
    (show (false,true) ≠ (true,false) by decide)
  have center := d.disks.center (u true)
  have listed := d.route _ _ (A.into_allowed ok _ (A.disk_mono _ d.collar.le center))
  have image := d.disks.image _ _ ok center
  rw [listed.zero] at image
  exact disjoint_left.mp (d.disks.disjoint _ _ ne) center image

def prepend (v : List ι) (p : Packet ι) : Packet ι :=
  ⟨p.act,p.undo,p.den ++ v,p.num ++ v⟩

lemma Route.prepend {x : ℂ} (hx : Route Ω φ m w x) (v : List ι) :
    Route Ω φ (m + v.length) (w.map (Tandem.prepend v)) x := by
  induction w generalizing x with
  | nil => exact hx
  | cons p w ih =>
    rw [Route] at hx
    rw [List.map_cons,Route]
    refine ⟨hx.1,?_,?_,?_,ih hx.2.2.2.2⟩
    · simp only [Tandem.prepend, List.length_append, hx.2.1]
    · simp only [Tandem.prepend, List.length_append, hx.2.2.1]
    · simp only [Tandem.prepend, AnalyticOverlaps.Field.word_append,
        Function.comp_apply,hx.2.2.2.1]

lemma Table.pad (d : Table Ω K φ m A b u W e) (v : List ι) :
    Table Ω K φ (m+v.length) A b u (fun i => (W i).map (prepend v)) e := by
  refine ⟨d.ports,?_,?_,d.collar,fun s x hx => (d.route s x hx).prepend v⟩
  · have same (w : List (Packet ι)) : eval (w.map (prepend v)) = eval w := by
      rw [eval,Packet.steps,List.map_map]
      rfl
    simp only [same]
    exact d.disks
  intro s
  have read (w : List (Packet ι)) :
      entries (w.map (prepend v)) = (entries w).map (fun p => (p.1 ++ v,p.2 ++ v)) := by
    rw [entries,entries,List.map_map,List.map_map]
    rfl
  have swap (w : List (Packet ι)) : turn (w.map (prepend v)) = (turn w).map (prepend v) := by
    rw [turn,turn,←List.map_reverse,List.map_map,List.map_map]
    rfl
  rw [swap,read,read,d.reverse]

theorem Table.longer [Nonempty ι] (d : Table Ω K φ m A b u W e)
    {n : ℕ} (le : m ≤ n) :
    ∃ W' : κ → List (Packet ι), Table Ω K φ n A b u W' e := by
  have h := d.pad (List.replicate (n-m) (Classical.arbitrary ι))
  rw [List.length_replicate,Nat.add_sub_of_le le] at h
  exact ⟨_,h⟩

theorem Table.charges [Fintype κ] [Nonempty ι]
    (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (dom : Neighborhood Ω Δ φ) (chart : ConformalMap Δ H) (sub : K ⊆ Ω) :
    Charges Ω K φ := by
  filter_upwards [eventually_ge_atTop m] with n le
  obtain ⟨W',h⟩ := d.longer le
  intro U _ _ _ c
  exact h.charge dom chart sub c

end CutOverlaps.Tandem
end
