import CutOverlaps.HistoryOrientOffset

/-! Each group contributes two changes of input to the derivative
chain rule. Both changes are measured at the original family. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} (P : X → List A) (R : Y → List A) (B : Z → List A)
    (L : Bool → List A) (T : ℕ → Bool → List A)

def Approx (D : ℝ) (u t : ℂ) (a : ℝ) : Prop :=
  ∃ w, Represents D w u ∧ dist w t ≤ a

theorem Approx.add {u v t s : ℂ} {b : ℝ} (h : Approx D u t a) (k : Approx D v s b) :
    Approx D (u*v) (t+s) (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨x+y,hx.add hy,(dist_add_add_le _ _ _ _).trans (add_le_add ex ey)⟩

include d in
theorem near_read (sm : Smooth φ K N C) (U : List A)
    (hz : z ∈ K) (hw : w ∈ K) (close : dist z w ≤ period N)
    {u : ℂ} (h : Represents D u (deriv (W U) w)) :
    Approx D (deriv (W U) z) u (C * period N) := by
  refine ⟨_,move d U hz hw h,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left]
  exact sm U _ hz _ hw close

variable {L} (p : LogPair φ V L)

include d in
theorem single (sm : Smooth φ K N C) (last : Short φ I N R)
    (s : Env X Y J × Bool) (v : Z) (hz : z ∈ K) (hw : w ∈ K)
    (close : dist z w ≤ period N) :
    Approx D (deriv (W (segment P R B L T s v)) z)
      (signal P R B T D p s.1 s.2 v +
        Complex.log (deriv (W (R s.1.1.1.2)) w)) (C*period N + C*period N) := by
  have l := near_read d sm (front P B L T s.1 s.2 v)
    (maps d (R s.1.1.1.2) hz) (maps d (R s.1.1.1.2) d.base.zero)
    (last _ _ (interior_subset (d.base.sub hz)) 0 d.origin)
    (represents d P R B T p s.1 s.2 v)
  have e := near_read d sm (R s.1.1.1.2) hz hw close
    (Represents.of_eq (Complex.exp_log (nonzero d _ hw)))
  rw [segment,chain d _ _ hz]
  exact l.add e

include d in
theorem chain_bound (sm : Smooth φ K N C) (first : Short φ I N P)
    (last : Short φ I N R) (hz : z ∈ K) (u : Record X Y Z J m) :
    Approx D (deriv (W (composite P R B L T m u)) z)
      (PlaneGain.selected (signal P R B T D p) m u + offset φ P R z u.1)
      (2*m*C*period N) := by
  induction m with
  | zero =>
    refine ⟨0,Represents.of_eq ?_,?_⟩
    · change Complex.exp 0 = deriv id z
      simp
    simp [PlaneGain.selected,offset]
  | succ m ih =>
    let v := rest u
    have h := single d P R B T p sm last (u.1 0) (u.2 0)
      (maps d (composite P R B L T m v) hz) (ahead_mem d P v.1 hz)
      (ahead_dist d P R B L T first v (interior_subset (d.base.sub hz)))
    rw [composite_step,chain d _ _ hz,head_term,offset,Nat.cast_succ]
    rw [show 2*((m:ℝ)+1)*C*period N = C*period N + C*period N + 2*m*C*period N by ring,
      add_add_add_comm]
    exact h.add (ih v)

end CutOverlaps.History.Oriented
