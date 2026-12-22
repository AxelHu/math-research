import CutOverlaps.HistoryTransport

/-! Transfer between the observation domain and the complex domain
of the inverse branches. The transfer price K is independent of the
prefix length and of the observation precision. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

open Filter Topology
variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
  {f : A → Action X} {g : Extension f Y} {φ : A → ℂ → ℂ}
  {Ω O U V : Set ℂ} [CompactSpace U] {q : RegularSystem φ U V}
  {K D n s l b N J : ℕ} {B : ℝ} {x y : Path A}

structure Bridge (f : A → Action X) (q : RegularSystem φ U V) (Ω : Set ℂ) (K : ℕ) : Prop where
  pos : 0 < K
  read : ∀ n x y, ∀ ε : ℝ, 0 ≤ ε →
    (∀ z ∈ closure Ω, dist (composeMaps φ n x z) (composeMaps φ n y z) ≤ ε) →
    dist (multiply f n x) (multiply f n y) ≤ ε
  transfer : ∀ n x y, ∀ j : ℕ, 0 < j →
    dist (multiply f n x) (multiply f n y) ≤ tolerance (K*j:ℕ) →
    dist (multiply q.inner n x) (multiply q.inner n y) ≤ tolerance j

theorem PairTest.close (h : PairTest g B N n s l x y) (hn : 0 < n) (hs : n ≤ s)
    (length : spanLength n s (l+2) ≤ N) (hb : Allowed n s l b) :
    dist (multiply f b x) (multiply f b y) ≤ (N:ℝ)*tolerance (magnitude N) := by
  have len : n+(l+1)*s ≤ N := by simpa [spanLength] using length
  have top : l+2 ≤ N := by
    have := Nat.le_mul_of_pos_right (l+1) (hn.trans_le hs)
    omega
  have target (i : ℕ) (hi : i ≤ l+1) :
      dist (multiply f (n+i*s) x) (multiply f (n+i*s) y) ≤ (N:ℝ)*tolerance (magnitude N) :=
    (joined (Action.compatible X) hs (fun j hj => h.targets j (by omega))
      (fun j hj => h.guards j (by omega))).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (tolerance_pos _).le)
  rcases hb with rfl|rfl|⟨i,hi,lo,up⟩
  · rw [multiply,multiply,dist_self]
    exact mul_nonneg (Nat.cast_nonneg _) (tolerance_pos _).le
  · simpa [spanLength] using target (l+1) le_rfl
  · rw [Nat.succ_mul] at up
    let d := b-(n+i*s)
    have eq : b = n+i*s+d := by unfold d; omega
    have same : block (i*s+n) d x = block (i*s+n) d y :=
      spelling fun j hj ht => letter (h.guards i hi) hj (by unfold d at *; omega)
    have shiftEq := part_eq (f := f) same
    rw [show i*s+n = n+i*s from Nat.add_comm _ _,part,part] at shiftEq
    rw [eq,multiply_add f _ d x,multiply_add f _ d y,shiftEq]
    let q := multiply f d (MobiusOverlaps.Cuts.shift ((n+i*s:ℕ):ℤ) y)
    have c := Action.compatible X (multiply f (n+i*s) x) (multiply f (n+i*s) y) q q
    rw [dist_self,add_zero] at c
    exact c.trans (target i hi.le)

theorem PairTest.lift (h : PairTest g B N n s l x y) (hn : 0 < n) (hs : n ≤ s)
    (length : spanLength n s (l+2) ≤ N) (hb : Allowed n s l b)
    (link : Bridge f q Ω K) (room : Room q.extension D) (a : Ample K D J N) (hJ : 0 < J) :
    ∃ R, Solution φ U V b x y R ∧ ∀ z ∈ U, ‖R z - z‖ ≤ tolerance J := by
  have size := hb.bounded.trans length
  have close := link.transfer b x y (D*b+J) (by omega)
    ((h.close hn hs length hb).trans (ample_early a le_rfl size))
  apply solve q
  apply room.branch
  · exact close.trans (tolerance_anti (Nat.cast_le.mpr (by omega)))
  refine (mul_le_mul_of_nonneg_left close (by positivity)).trans_eq ?_
  rw [tolerance_cost,Nat.cast_add,add_sub_cancel_left]

theorem PairTest.last (h : PairTest g B N n s l x y)
    (length : spanLength n s (l+2) ≤ N) (hB : 1 ≤ B)
    (link : Bridge f q Ω K) (room : Room q.extension D) (a : Ample K D J N) (hJ : 0 < J)
    {R : ℂ → ℂ} (sol : Solution φ U V (spanLength n s (l+2)) x y R)
    (z : ℂ) (hz : z ∈ U) :
    ‖R z - z‖ ≤ tolerance (2*(B^spanLength n s (l+2)*budget K N)) := by
  let m := spanLength n s (l+2)
  have last : Branch g m x y (tolerance (2 * B^m * magnitude N^3)) := h.first.1
  have close := link.transfer m x y (D*m+need B m N K)
    (Nat.add_pos_right _ (need_pos hB link.pos _ _))
    ((last.near (tolerance_pos _).le).trans (tolerance_anti (a.last hJ link.pos hB length)))
  have low := room.word_lower m y ⟨R z,sol.maps hz⟩ ⟨z,q.sub hz⟩
  change dist (R z) z ≤ (2:ℝ)^(D*m) *
    dist (((multiply q.outer m y).map ⟨R z,sol.maps hz⟩):ℂ)
      (((multiply q.outer m y).map ⟨z,q.sub hz⟩):ℂ) at low
  rw [value_outer,value_outer,dist_eq_norm (R z)] at low
  have e : composeMaps φ m y (R z) = composeMaps φ m x z := sol.identifies z hz
  rw [e] at low
  refine low.trans ((mul_le_mul_of_nonneg_left
    ((q.close m x y (tolerance_pos _).le).mp close _ hz) (by positivity)).trans ?_)
  rw [tolerance_cost,Nat.cast_add,add_sub_cancel_left]
  exact tolerance_anti (Nat.le_ceil _)

end CutOverlaps.History
