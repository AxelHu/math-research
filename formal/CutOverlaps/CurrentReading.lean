import CutOverlaps.CurrentWindow

/-! The prefix-sum random variable is evaluated on the same tuple as
the current row. The anchor keeps the physical shift fixed, even when
different rows or starting depths are compared. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

variable (θ : K → Fin 3) (D t : ℕ) (x : Samples q)

def through := univ.filter fun i : Fin m => a.tickAt s c q i.val x ≤ t

def target := (a.frames s c).partialValue q (a.through s c q t x) x

def physical (θ : K → Fin 3) : Space K :=
  WithLp.toLp 2 (fun k => ((θ k).val:ℝ)/3)

def anchor (j : Fin m) :=
  (2:ℝ)^t • physical θ +
    Packet.lattice ((Reference.grid θ).cell t (a.location s c q j x))

def debit (j : Fin m) := Packet.charge q (a.mark s) ((a.frames s c).field q x)
  θ t x j (a.anchor s c q θ t x j) D

def outlay :=
  Packet.localH (Narrow.copies q) ((a.frames s c).history q θ t)
    (a.target s c q t) (t+D) x

def rebate :=
  ∑ j, if a.current s c q x D t j then a.debit s c q θ D t x j else 0

def gain := a.outlay s c q θ D t x - a.rebate s c q θ D t x

theorem shift_label (u : ℕ) (z : Space K) :
    (Reference.grid θ).cell u z = (Natural.grid K).cell u (z - physical θ) := by
  funext k
  rw [Natural.label]
  exact (Dyadic.euclidean K).label _ _ _ _

theorem residue (j : Fin m) (z : Space K) :
    (Natural.grid K).cell D ((2:ℝ)^t • z - a.anchor s c q θ t x j) =
    fun i => (Reference.grid θ).cell (t+D) z i -
      (2:ℤ)^D * (Reference.grid θ).cell t (a.location s c q j x) i := by
  funext i
  rw [anchor,←sub_sub,←smul_sub,shift_label θ (t+D),Natural.label,Natural.label]
  change ⌊(2:ℝ)^D*((2:ℝ)^t*(z-physical θ) i -
    (((Reference.grid θ).cell t (a.location s c q j x) i:ℤ):ℝ))⌋ = _
  rw [mul_sub,←Int.floor_sub_intCast,pow_add]
  push_cast
  rw [←mul_assoc,mul_comm ((2:ℝ)^D)]

variable {a s c q D t x} {j : Fin m}

theorem current.through_eq (h : a.current s c q x D t j) :
    a.through s c q t x = firstRows m (j.val+1) := by
  have mono := a.tick_mono s c q x
  ext i
  simp only [through,firstRows,mem_filter,mem_univ,true_and]
  refine ⟨fun l => ?_,fun l => (mono (show i.val ≤ j.val by omega)).trans h.1⟩
  by_contra! bad
  exact (not_le_of_gt (Nat.le_add_right t D |>.trans_lt h.2)) ((mono bad).trans l)

theorem current.target_eq (h : a.current s c q x D t j) :
    a.target s c q t x = a.totalAt s c q (j.val+1) x := by
  rw [target,h.through_eq]
  rfl

theorem current.known (h : a.current s c q x D t j)
    {y : Samples q} {n : ℕ} (hy : y ∈ ((a.frames s c).history q θ n).atPoint x) :
    a.current s c q y D t j := by
  unfold current tickAt productAt
  rw [(a.frames s c).same q θ hy]
  exact h

theorem current.rebate_eq (h : a.current s c q x D t j) :
    a.rebate s c q θ D t x = a.debit s c q θ D t x j := by
  rw [rebate,sum_eq_single j,if_pos h]
  · exact fun i _ hi => if_neg fun b => hi (b.unique h)
  exact fun hi => (hi (mem_univ _)).elim

theorem current.outlay_eq (h : a.current s c q x D t j) :
    a.outlay s c q θ D t x =
      (a.frames s c).endCharge q θ t x (insert j ((a.frames s c).old q t x)) D := by
  rw [outlay,Frames.endCharge,h.partial]
  unfold Packet.localH
  congr 1
  funext z
  exact (h.known θ (Kernel.supported _ _ ((a.frames s c).history_live q θ t x) z)).target_eq

theorem current.due (h : a.current s c q x D t j)
    (b : Frames.Pace (Fintype.card K)) (eq : b.span = D)
    {f : ℕ → Fin (((a.frames s c).currentRows q θ t x) j).size → ℝ}
    (ok : Packet.tests q (a.mark s) ((a.frames s c).field q x)
      θ t x j (a.anchor s c q θ t x j) b.q b.k b.δ f)
    {e : ℝ} (room : Packet.errors q (a.mark s) ((a.frames s c).field q x)
      θ t x j b.q f ≤ e) :
    (a.frames s c).due q θ b t x e (a.gain s c q θ D t x) := by
  refine ⟨j,h.fresh,_,f,ok,room,?_⟩
  rw [eq,gain,h.rebate_eq θ,h.outlay_eq θ]
  exact le_rfl

end CutOverlaps.Dictionary.Layout
