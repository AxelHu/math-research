import CutOverlaps.HistoryCylinderCompare

/-! Propagation at the exact value of the observed cylinder
secant, uniformly in the lengths of the outer and inner words. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open Scaled
open Phase (period period_pos)
variable {U V A S : ℝ → ℝ}

def fee (n : ℕ) (M h w : ℝ) := ((n+1:ℝ)*3^n*h + w^(n+1)) * (2*M)

theorem transfer {w : ℝ} (big : 1 ≤ M)
    (an : AnalyticOnNhd ℝ F seg) (an' : AnalyticOnNhd ℝ G seg)
    (est : ∀ x ∈ seg, ∀ y ∈ seg, Bound F x (n+1) (M * |deriv F y|))
    (est' : ∀ x ∈ seg, ∀ y ∈ seg, Bound G x (n+1) (M * |deriv G y|))
    (loc : MapsTo A seg seg) (loc' : MapsTo S seg seg)
    (cont : ContinuousOn (A ∘ S) seg) (p : 0 < |gap A|) (short : w ≤ 1)
    (span : ∀ x ∈ seg, ∀ y ∈ seg, |A x - A y| ≤ w)
    (ph : 0 < h) (unit : h ≤ 1) (room : n*h ≤ |gap (A ∘ S)|)
    (nn : 0 ≤ η) (small : η ≤ 1) (bill : fee n M h w ≤ η/4 * |gap A|)
    (value : ∀ t ∈ seg, |F (A (S t)) - G (A (S t))| ≤
      top (F ∘ A) (G ∘ A) * h^(2^n)) :
    ∀ t ∈ seg, |F (A t) - G (A t)| ≤ η * |gap (G ∘ A)| := by
  let T := top (F ∘ A) (G ∘ A)
  let Q := 2*M*T / |gap A|
  let H (x : ℝ) := F x - G x
  have t0 : 0 ≤ T := (abs_nonneg _).trans (le_max_left _ _)
  have m0 := zero_le_one.trans big
  have hi : |gap A| ≤ 1 := (span _ one _ zero).trans short
  have low : T ≤ Q := by
    unfold Q
    rw [le_div_iff₀ p]
    exact (mul_le_of_le_one_right t0 hi).trans
      (le_mul_of_one_le_left t0 (by linarith))
  have reg : AnalyticOnNhd ℝ H seg := fun x hx => (an _ hx).sub (an' _ hx)
  have bd (x) (hx : x ∈ seg) : Bound H x (n+1) Q := by
    intro j hj le
    rw [show H = (fun x => F x - G x) from rfl,
      iteratedDeriv_fun_sub (an _ hx).contDiffAt (an' _ hx).contDiffAt]
    have tri := abs_sub_le (iteratedDeriv j F x) 0 (iteratedDeriv j G x)
    rw [sub_zero,zero_sub,abs_neg] at tri
    have l := (bound p loc an est x hx j hj le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show |gap (F ∘ A)| ≤ T from le_max_left _ _) m0) p.le)
    have r := (bound p loc an' est' x hx j hj le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show |gap (G ∘ A)| ≤ T from le_max_right _ _) m0) p.le)
    exact tri.trans ((add_le_add l r).trans_eq (by unfold Q; ring))
  obtain ⟨a,b,len,inside⟩ := width cont room
  have ab : a ≤ b := (le_add_of_nonneg_right (by positivity)).trans len
  have sub : Icc a b ⊆ seg := inside.trans (loc.comp loc').image_subset
  have measured (x) (hx : x ∈ Icc a b) : |H x| ≤ Q * h^(2^n) := by
    obtain ⟨t,ht,rfl⟩ := inside hx
    exact (value t ht).trans (mul_le_mul_of_nonneg_right low (by positivity))
  have left : a ∈ A '' seg := by
    obtain ⟨t,ht,rfl⟩ := inside (left_mem_Icc.mpr ab)
    exact mem_image_of_mem _ (loc' ht)
  apply relative (U := F ∘ A) (V := G ∘ A) nn small
  intro t ht
  have dist : |A t - a| ≤ w := by
    obtain ⟨u,hu,rfl⟩ := left
    exact span _ ht _ hu
  have reach := uIcc_subset_Icc (sub (left_mem_Icc.mpr ab)) (loc ht)
  refine (Jet.propagate n (t0.trans low) ph unit len sub reg bd measured reach dist short).trans ?_
  unfold Q
  rw [←mul_div_assoc,div_le_iff₀ p]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right bill t0).trans_eq (by unfold T; ring))
  unfold fee
  exact le_of_eq (by ring)

end CutOverlaps.History.Cylinder
