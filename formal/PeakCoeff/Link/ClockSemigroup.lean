import PeakFlat.Bridge.PositiveQuotients

/-! Positive words eventually fill every fiber of the integer clock.
A bounded correction of any stopped product can therefore prescribe
both the total time and the final orthogonal factor. -/

noncomputable section
namespace PeakLink
open Filter Topology

structure ClockSemigroup (G : Type*) [Group G] where
  S : Submonoid G
  time : G → ℤ
  time_one : time 1 = 0
  time_mul : ∀ g h, time (g*h) = time g+time h
  nonneg : ∀ g ∈ S, 0 ≤ time g
  positive : ∃ g ∈ S, 0 < time g
  finite : ∀ a b : ℤ, {g | a ≤ time g ∧ time g ≤ b}.Finite
  clear : ∀ g, ∃ d ∈ S, g*d ∈ S
  meet : ∀ g ∈ S, ∀ h ∈ S, time g=time h → ∃ n : ℕ, 0<n ∧ g^n=h^n

namespace ClockSemigroup
variable {G : Type*} [Group G] (C : ClockSemigroup G)

theorem time_pow (g : G) (n : ℕ) : C.time (g^n) = (n:ℤ)*C.time g := by
  induction n with
  | zero => rw [pow_zero,C.time_one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,C.time_mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem time_inv (g : G) : C.time g⁻¹ = -C.time g := by
  have h := C.time_mul g g⁻¹
  rw [mul_inv_cancel,C.time_one] at h
  omega

theorem enter {z : G} (hz : z ∈ C.S) {k : ℕ} (hk : 0<k) (he : C.time z=k)
    (g : G) : ∀ᶠ n : ℕ in atTop, g*z^n ∈ C.S := by
  obtain ⟨d,hd,hgd⟩ := C.clear g
  let m := (C.time d).toNat
  have hm : C.time d = (m:ℤ) := (Int.toNat_of_nonneg (C.nonneg d hd)).symm
  have ht : C.time (d^k) = C.time (z^m) := by
    rw [C.time_pow,C.time_pow,hm,he,mul_comm]
  obtain ⟨a,ha,h⟩ := C.meet _ (C.S.pow_mem hd k) _ (C.S.pow_mem hz m) ht
  rw [← pow_mul,← pow_mul] at h
  have hpos := Nat.mul_pos hk ha
  have hb : g*z^(m*a) ∈ C.S := by
    rw [← h,← Nat.succ_pred_eq_of_pos hpos,pow_succ',← mul_assoc]
    exact C.S.mul_mem hgd (C.S.pow_mem hd _)
  filter_upwards [eventually_ge_atTop (m*a)] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,← mul_assoc]
  exact C.S.mul_mem hb (C.S.pow_mem hz _)

theorem saturate : ∃ D : ℕ, ∀ g, (D:ℤ) ≤ C.time g → g ∈ C.S := by
  obtain ⟨z,hz,hpos⟩ := C.positive
  let k := (C.time z).toNat
  have hk : 0<k := by dsimp [k]; omega
  have he : C.time z=k := (Int.toNat_of_nonneg hpos.le).symm
  have hi : ∀ᶠ n : ℕ in atTop, ∀ g ∈ {g | 0 ≤ C.time g ∧ C.time g ≤ (k:ℤ)}, g*z^n ∈ C.S :=
    (C.finite 0 k).eventually_all.mpr (fun g _ => C.enter hz hk he g)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  refine ⟨N*k,fun g hg => ?_⟩
  let m := (C.time g).toNat
  have hm : C.time g = (m:ℤ) := (Int.toNat_of_nonneg (by omega : 0 ≤ C.time g)).symm
  rw [hm] at hg
  have hmN : N*k ≤ m := by exact_mod_cast hg
  let n := m/k
  have hn : N ≤ n := (Nat.le_div_iff_mul_le hk).mpr hmN
  have hl : n*k ≤ m := Nat.div_mul_le_self _ _
  have hu : m < (n+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hr : g*(z^n)⁻¹ ∈ {x | 0 ≤ C.time x ∧ C.time x ≤ (k:ℤ)} := by
    simp only [Set.mem_setOf_eq,C.time_mul,C.time_inv,C.time_pow,he,hm]
    have hl' : (n:ℤ)*k ≤ m := by exact_mod_cast hl
    have hu' : (m:ℤ) < ((n:ℤ)+1)*k := by exact_mod_cast hu
    rw [add_mul,one_mul] at hu'
    omega
  simpa only [inv_mul_cancel_right] using hN n hn _ hr

end ClockSemigroup
end PeakLink
