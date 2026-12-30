module

public import PricePlane.Detour

/-!
# Total expenses of a moving-program circuit

The final two-end tag is subtracted once. The individual program tags
are already subtracted at each station, as in program_charge.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane
open Real

structure Layout (Z : Type*) (m : ℕ) where
  q : Z → ℕ
  z : Z → Point
  d : Fin m → ℕ
  t : Fin m → Point
  qpos : ∀ j, 0 < q j
  dpos : ∀ i, 0 < d i

namespace Layout

variable {Z : Type*} {m : ℕ} [Fintype Z] (L : Layout Z m)

def records := ∏ j, L.q j

def previous (i : Fin m) : ℝ :=
  if 0 < i.val then (L.t ⟨i.val-1,by omega⟩).2 else 0

def start (A : ℝ) :=
  ∑ j, (length (L.z j) (west A 1 0) + length (L.z j) (east A 1 0)) * log (L.q j)

def moves (A : ℝ) :=
  ∑ i, (length (west A (i.val+1) (L.previous i)) (west A (i.val+2) (L.t i).2) +
    length (east A (i.val+1) (L.previous i)) (east A (i.val+2) (L.t i).2))

def vertical := ∑ i, ((L.t i).2 - L.previous i)^2

def spread := ∑ j, 2*(L.z j).2^2 * log (L.q j)

def output := ∑ i, log (L.d i)

def setup (m : ℕ) := ∑ i : Fin m, 2 * (i.val + 2 : ℝ) * log 2

def net (A lam : ℝ) (n h : ℕ) :=
  n * L.start A + L.moves A * log h +
  (∑ i, ((length (west A (i.val+2) (L.t i).2) (L.t i) +
     length (L.t i) (east A (i.val+2) (L.t i).2)) * log 2 +
     (3/2)*lam*n*log (L.d i))) +
  lam/2 * deficit L.records n h - 2*((m : ℝ)+1)*A*log h

theorem records_pos : 0 < L.records := Finset.prod_pos fun j _ => L.qpos j

theorem start_le {A : ℝ} (hA : 0 < A) (hs : ∀ j, |(L.z j).1| ≤ A/2) :
    L.start A ≤ 2*A * log L.records + L.spread / A := by
  rw [records,Nat.cast_prod,log_prod
    (fun j _ => Nat.cast_ne_zero.mpr (L.qpos j).ne'),spread,
    div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_right (start_distance hA (L.z j) (hs j))
    (log_natCast_nonneg _)).trans_eq (by ring)

omit [Fintype Z] in
theorem moves_le {A : ℝ} (hA : 0 < A) :
    L.moves A ≤ m * (2*A) + L.vertical / A := by
  have he (i : Fin m) := step_distance hA (i.val+1) (L.previous i) (L.t i).2
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [add_assoc,one_add_one_eq_two,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,← Finset.sum_mul] at h
  simpa only [moves,vertical,Finset.sum_add_distrib,div_eq_mul_inv] using h

theorem net_le {A : ℝ} (hA : 0 < A) (hs : ∀ j, |(L.z j).1| ≤ A/2)
    (ht : ∀ i, |(L.t i).1| ≤ (i.val+2)*A)
    (lam : ℝ) (n h : ℕ) (hh : 0 ≤ deficit L.records n h) :
    L.net A lam n h ≤
      n * ((3/2)*lam*L.output + (L.spread + L.vertical*log L.records)/A) +
      (2*A+lam/2)*deficit L.records n h + A*setup m := by
  have hv : 0 ≤ L.vertical / A :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hA.le
  have hu : L.moves A * log h ≤ m * (2*A) * log h +
      L.vertical / A * (n * log L.records) := by
    apply (mul_le_mul_of_nonneg_right (L.moves_le hA) (log_natCast_nonneg _)).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) hv)
  have hw : (∑ i, ((length (west A (i.val+2) (L.t i).2) (L.t i) +
      length (L.t i) (east A (i.val+2) (L.t i).2)) * log 2 +
      (3/2)*lam*n*log (L.d i))) = A * setup m + (3/2)*lam*n*L.output := by
    rw [setup,output,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [on_line _ (ht i)]
    ring
  rw [net,hw]
  have ha := mul_le_mul_of_nonneg_left (L.start_le hA hs) (Nat.cast_nonneg (α := ℝ) n)
  exact (sub_le_sub (add_le_add (add_le_add (add_le_add ha hu) le_rfl) le_rfl) le_rfl).trans_eq (by unfold deficit; ring)

end Layout

end PhasePrices.Plane
