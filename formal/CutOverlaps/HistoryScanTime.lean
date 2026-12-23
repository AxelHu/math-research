import CutOverlaps.HistoryScanVisits

/-! Select a fixed fresh row long enough to reach every
required crossing and pay all bounded distortion terms. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

namespace Draw
variable (p : Draw q i b s h)

open Disks
open Shield (toll)
open Frame (depth)
local notation "W" => RealMultipliers.word φ
variable {j : Fin (s+1)} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

variable [Fintype A] (g : Ground F K D I V i r)
variable {R J c H v L : ℕ} {η : ℝ}
open Clock (half)
include g

def tick (g : Ground F K D I V i r) (m : ℕ) :=
  ⌈((m:ℝ)+1)*bits ‖r‖ + 2*error g m⌉₊

def tolls (g : Ground F K D I V i r) (m : ℕ) :=
  ((m:ℝ)+1)*bits ‖r‖ + 2*error g m + 1

def lead (g : Ground F K D I V i r) (N m R c J : ℕ) :=
  (m+1)*g.P*N + R + c + J + 2

theorem travel (R L : ℕ) :
    ∃ m : ℕ, 2*((R:ℝ)+1)*L ≤ ((m:ℝ)+1)*bits ‖r‖ := by
  obtain ⟨m,h⟩ := exists_nat_gt (2*((R:ℝ)+1)*L/bits ‖r‖)
  exact ⟨m,(div_le_iff₀ (Frame.rate_pos g)).mp (h.le.trans
    (le_add_of_nonneg_right zero_le_one))⟩

theorem one_tick (P : List A) (hw : w ∈ p.ready (m+1) j)
    (u t : Fin (h+1)) (ht : t.val ≤ h/2) (eq : t.val = u.val+1) :
    p.level φ r P w t ≤ p.level φ r P w u + tick g m := by
  have x := (abs_le.mp (p.accurate g P hw ht)).2
  have y := (abs_le.mp (p.accurate g P hw (show u.val ≤ h/2 by omega))).1
  have a : ((m:ℝ)+1)*bits ‖r‖ + 2*error g m ≤ tick g m := Nat.le_ceil _
  unfold expected at x y
  rw [eq,Nat.cast_add,Nat.cast_one] at x
  linarith only [x,y,a]

theorem reaches (P : List A) (hw : w ∈ p.ready (m+1) j)
    (enough : 2*((R:ℝ)+1)*L ≤ ((m:ℝ)+1)*bits ‖r‖)
    (live : n ≤ L*h) (small : tolls g m ≤ n) :
    p.level φ r P w 0 + R*n + 1 ≤ p.level φ r P w (half h) := by
  have x := (abs_le.mp (p.accurate g P hw (show (0 : Fin (h+1)).val ≤ h/2 by simp))).2
  have y := (abs_le.mp (p.accurate g P hw (show (half h).val ≤ h/2 from le_rfl))).1
  have lo : (h:ℝ) ≤ 2*((half h).val:ℝ)+1 :=
    by exact_mod_cast (show h ≤ 2*(half h).val+1 by unfold half; simp only; omega)
  have h₁ := mul_le_mul_of_nonneg_left lo
    (mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (Frame.rate_pos g).le)
  have h₂ := mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α:=ℝ) h)
  have l : (n:ℝ) ≤ L*(h:ℝ) := by exact_mod_cast live
  have h₃ := mul_le_mul_of_nonneg_left l (show 0 ≤ (R:ℝ)+1 by positivity)
  have e : 0 ≤ error g m := mul_nonneg (by positivity) (Shield.toll_nonneg g.data)
  unfold expected at x y
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at x
  unfold tolls at small
  have rate := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (Frame.rate_pos g).le
  linarith only [h₁,h₂,h₃,x,y,small,e,rate]

theorem room (P : List A) (hw : w ∈ p.ready (m+1) j) (hn : 1 ≤ n)
    (short : ∀ a, (q.word a).length ≤ N*n) (small : error g m ≤ n)
    (high : Frame.charge φ P + lead g N m R c J*n ≤ v) :
    p.level φ r P w 0 + R*n + c + J + 1 ≤ v := by
  have x := (abs_le.mp (p.accurate g P hw (show (0 : Fin (h+1)).val ≤ h/2 by simp))).2
  have each (a) : Frame.charge φ (q.word a) ≤ g.P*(N:ℝ)*n := by
    have k : ((q.word a).length:ℝ) ≤ N*(n:ℝ) := by exact_mod_cast short a
    rw [mul_assoc]
    exact (expense g (q.word a) g.center).2.trans
      (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _))
  have h := Finset.sum_le_sum (s := Finset.univ) fun j => fun _ => each (p.read (w j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
  have sn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_left sn (show 0 ≤ (c:ℝ)+J+1 by positivity)
  unfold expected initial at x
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at x
  unfold lead at high
  push_cast at high
  linarith only [x,h,small,a,high]

end Draw

end CutOverlaps.History.Sets.Scan
