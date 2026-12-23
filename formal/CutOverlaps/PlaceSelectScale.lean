import CutOverlaps.PlaceSelectHit

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {D : Finset Mat} {v : Place} {X : Mat} {n : ℕ}

theorem Short.value (x : Short D n X) (M : ℕ)
    (h : ∀ Y ∈ D, 2 * mag v Y ≤ (2:ℝ)^M) : mag v X ≤ (2:ℝ)^(M*n) := by
  obtain ⟨l,hl,len,rfl⟩ := x
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left M len))
  clear len
  induction l with
  | nil => simp [mag_one]
  | cons Y w ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
    exact (mag_mul _ _ _).trans (mul_le_mul (h Y (hl Y List.mem_cons_self))
      (ih fun Z hz => hl Z (List.mem_cons_of_mem _ hz)) (mag_nn _ _) (by positivity))

namespace Chart

def normed (q : Chart v) (X : Mat) := (2*q.C) * q.first X

theorem low (q : Chart v) (sx : Signed X) (g : Controlled v q.C (q.reading X)) :
    1 ≤ q.normed X := by
  unfold normed first
  linarith [(q.sign_reading sx).lower v, g.bound]

theorem high (q : Chart v) (D : Finset Mat) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ X : Mat, Short D n X →
      q.normed X < (2:ℝ)^(M*(n+1)) := by
  let C := 8*q.C*mag v q.L*mag v q.R
  let t := insert C (D.image fun Y => 2 * mag v Y)
  obtain ⟨M,b⟩ := pow_unbounded_of_one_lt (t.max' (Finset.insert_nonempty _ _))
    (by norm_num : (1:ℝ) < 2)
  have bound (z : ℝ) (hz : z ∈ t) : z < (2:ℝ)^(M+1) :=
    ((Finset.le_max' _ z hz).trans_lt b).trans (pow_lt_pow_right₀ (by norm_num) (by omega))
  refine ⟨M+1,by omega,fun n X x => ?_⟩
  have factor := x.value (v:=v) (M+1) (fun Y hy =>
    (bound _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Y,hy,rfl⟩))).le)
  have p := mag_prod (mag_prod (le_refl (mag v q.L)) factor) (le_refl (mag v q.R))
  have f := mag_le.mp p 0 0
  have cp : 0 ≤ q.C := zero_le_one.trans q.axis.big
  have small := mul_le_mul_of_nonneg_left f (show 0 ≤ 2*q.C by linarith)
  have k := bound C (Finset.mem_insert_self _ _)
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left k (by positivity))
  unfold normed first reading C
  linarith

def Bin (q : Chart v) (k : ℕ) (X : Mat) : Prop :=
  (2:ℝ)^k ≤ q.normed X ∧ q.normed X < (2:ℝ)^(k+1)

theorem Bin.compare {q : Chart v} {k : ℕ} {Y : Mat} (x : q.Bin k X) (y : q.Bin k Y) :
    q.first X ≤ 2*q.first Y := by
  have p : 0 < 2*q.C := by linarith [q.axis.big]
  apply le_of_mul_le_mul_left _ p
  have b := x.2
  rw [pow_succ] at b
  have a := y.1
  unfold normed at a b
  linarith

end Chart

end CutOverlaps.PlaceSelect
