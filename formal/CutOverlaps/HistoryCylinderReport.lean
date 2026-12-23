import CutOverlaps.HistoryCylinderPieces

/-! Uniform precision on the restricted and full cylinders.
The common suffix can vary in both spelling and length. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {x y : ℝ} {U V : Piece G}

theorem same_gap {f g : ℝ → ℝ} (eq : EqOn f g seg) : gap f = gap g :=
  congrArg₂ (· - ·) (eq one) (eq zero)

theorem length_gap (G : Generators σ) (B : ℕ) :
    ∃ P : ℕ, ∀ N : ℕ, ∀ U : Piece G,
      U.length ≤ B*N → period (P*N) ≤ |gap (line U)| := by
  obtain ⟨p,_,all⟩ := Jet.power_slope G.lo_pos
  refine ⟨p*B,fun N U short => ?_⟩
  rw [Nat.mul_assoc]
  exact (Jet.anti (Nat.mul_le_mul_left _ short)).trans ((all _).trans (gap_lower U))

theorem compare (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (a : ℕ → Piece G) (fast : Fast (fun m => G.hi^(a m).length))
    (B E : ℕ) :
    ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ N ≥ m, ∀ f g S : Piece G,
      (a m).length ≤ B*m → ((a m).join S).length ≤ B*N →
      (g.join (a m)).length ≤ B*N →
      (∀ t ∈ seg, |line ((f.join (a m)).join S) t -
        line ((g.join (a m)).join S) t| ≤ period (C*N)) →
      ∀ t ∈ seg, |line (f.join (a m)) t - line (g.join (a m)) t| ≤
        period (E*m)*|gap (line (g.join (a m)))| := by
  obtain ⟨P,lower⟩ := length_gap G B
  obtain ⟨n,cost⟩ := budget fast P E
  obtain ⟨M,big,normalized⟩ := Jet.normalized G hol (n+1)
  refine ⟨precision P E n,?_⟩
  filter_upwards [cost M big] with m hm
  intro N ge f g S la ls lg close
  let A := a m
  let h := period (widthExponent P E * N)
  have pay := hm N ge
  obtain ⟨F,hF,an,est⟩ := normalized f.value.property
  obtain ⟨H,hH,an',est'⟩ := normalized g.value.property
  have left : EqOn (line (f.join A)) (F ∘ line A) seg :=
    fun _ ht => (line_join _ _ ht).trans (agrees (U := f) hF (line_maps A ht))
  have right : EqOn (line (g.join A)) (H ∘ line A) seg :=
    fun _ ht => (line_join _ _ ht).trans (agrees (U := g) hH (line_maps A ht))
  have eq : EqOn (line (A.join S)) (line A ∘ line S) seg := fun _ ht => line_join A S ht
  have lA := lower m A la
  have lS := (lower N _ ls).trans_eq (congrArg abs (same_gap eq))
  have lG := (lower N _ lg).trans_eq (congrArg abs (same_gap right))
  have pos : 0 < period (E*m) := period_pos _
  have ph : 0 < h := period_pos _
  have obs (t) (ht : t ∈ seg) :
      |F (line A (line S t)) - H (line A (line S t))| ≤
        top (F ∘ line A) (H ∘ line A) * h^(2^n) := by
    have hv := close t ht
    rw [line_join _ S ht,line_join _ S ht,left (line_maps S ht),right (line_maps S ht),
      pay.measured] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (lG.trans (le_max_right _ _)) (by positivity))
  intro t ht
  rw [left ht,right ht,same_gap right]
  exact transfer big an an' est est' (line_maps A) (line_maps S)
    ((continuous A).comp (continuous S) (line_maps S)) ((period_pos _).trans_le lA)
    (fast.1 m).2 (span A) ph (Jet.unit _) (pay.room.trans lS) pos.le (Jet.unit _)
    (pay.bill.trans (mul_le_mul_of_nonneg_left lA (by positivity))) obs t ht

end CutOverlaps.History.Cylinder
