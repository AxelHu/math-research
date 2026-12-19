import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic

/-! The original finite similarity system provides a genuine stopped
cylinder through each selected net point. Nearby images are uniformly
small while every retained contraction keeps a fixed lower scale bound. -/
noncomputable section
namespace MultiplicativeConvolutions.SeparatedSubsystemCylinders
open Filter Metric Set Topology

variable {I V : Type*} [PseudoMetricSpace V]

structure Similarity (E : Set V) where
  map : V→V
  ratio : ℝ
  stays : MapsTo map E E
  dist_mul : ∀ x y,dist (map x) (map y)=ratio*dist x y

def Similarity.id (E : Set V) : Similarity E :=
  ⟨fun x=>x,1,fun _ h=>h,by simp⟩

def Similarity.comp {E : Set V} (A B : Similarity E) : Similarity E where
  map := A.map ∘ B.map
  ratio := A.ratio*B.ratio
  stays := A.stays.comp B.stays
  dist_mul := by intro x y; simp only [Function.comp_apply,A.dist_mul,B.dist_mul,mul_assoc]

theorem existence_stopped_cylinder {E : Set V} (S : I→Similarity E)
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1) (hρ : 0<ρ) (hρ₁ : ρ<1)
    (hS : ∀ i,a≤(S i).ratio ∧ (S i).ratio≤β)
    (hCover : ∀ x∈E,∃ i y,y∈E ∧ (S i).map y=x) (x : V) (hx : x∈E) :
    ∃ F : Similarity E, (∃ y∈E,F.map y=x) ∧ a*ρ<F.ratio ∧ F.ratio≤ρ := by
  have hStep (x' : E) : ∃ (i : I) (y : E),(S i).map y=x' := by
    obtain ⟨i,y,hy,hEq⟩ := hCover x' x'.2
    exact ⟨i,⟨y,hy⟩,hEq⟩
  choose i y hxy using hStep
  let z (n : ℕ) : E := (y^[n]) ⟨x,hx⟩
  let F (n : ℕ) : Similarity E :=
    Nat.rec (Similarity.id E) (fun j B=>B.comp (S (i (z j)))) n
  have hF (n : ℕ) : (F n).map (z n)=x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (F n).map ((S (i (z n))).map ((y^[n+1]) ⟨x,hx⟩))=x
      rw [Function.iterate_succ_apply',hxy]
      exact ih
  have hP (n : ℕ) : 0<(F n).ratio ∧ (F n).ratio≤β^n := by
    induction n with
    | zero => simp [F,Similarity.id]
    | succ n ih =>
      change 0<(F n).ratio*(S (i (z n))).ratio ∧ _≤_
      refine ⟨mul_pos ih.1 (ha.trans_le (hS _).1),?_⟩
      rw [pow_succ]
      exact mul_le_mul ih.2 (hS _).2 (ha.le.trans (hS _).1) (by positivity)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ₁).eventually_lt_const hρ).exists
  have H : ∃ n,(F n).ratio≤ρ := ⟨n,(hP n).2.trans hn.le⟩
  let n := Nat.find H
  have hn : (F n).ratio≤ρ := Nat.find_spec H
  have h0 : n≠0 := by
    intro e
    rw [e] at hn
    exact (not_le_of_gt hρ₁) hn
  have hpred : n-1<n := by omega
  have hPrev : ρ<(F (n-1)).ratio := lt_of_not_ge (Nat.find_min H hpred)
  have hLast : (F n).ratio=(F (n-1)).ratio*(S (i (z (n-1)))).ratio := by
    conv_lhs => rw [show n=n-1+1 by omega]
    rfl
  refine ⟨F n,⟨z n,(z n).2,hF n⟩,?_,hn⟩
  rw [hLast,mul_comm a]
  exact (mul_lt_mul_of_pos_right hPrev ha).trans_le
    (mul_le_mul_of_nonneg_left (hS _).1 (hP (n-1)).1.le)

theorem separated_subsystem_of_net {E : Set V} (S : I→Similarity E)
    {a β D η ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hρ : 0<ρ) (hρ₁ : ρ<1) (hS : ∀ i,a≤(S i).ratio ∧ (S i).ratio≤β)
    (hCover : ∀ x∈E,∃ i y,y∈E ∧ (S i).map y=x)
    (hDiam : ∀ x∈E,∀ y∈E,dist x y≤D) (hSmall : ρ*D≤η/4)
    {J : Type*} (x : J→V) (hX : ∀ j,x j∈E) (hSep : ∀ i j,i≠j → η≤dist (x i) (x j)) :
    ∃ F : J→Similarity E,(∀ j,a*ρ<(F j).ratio ∧ (F j).ratio≤ρ ∧ x j∈(F j).map '' E) ∧
      ∀ i j,i≠j → ∀ u∈E,∀ v∈E, η/2≤dist ((F i).map u) ((F j).map v) := by
  choose F hP hL hU using fun j=>existence_stopped_cylinder S ha hβ hβ₁ hρ hρ₁ hS hCover (x j) (hX j)
  have hNear (j : J) (u : V) (hu : u∈E) : dist ((F j).map u) (x j)≤η/4 := by
    obtain ⟨v,hv,hv'⟩ := hP j
    rw [←hv',(F j).dist_mul]
    have hF : 0≤(F j).ratio := ((mul_pos ha hρ).trans (hL j)).le
    exact (mul_le_mul (hU j) (hDiam _ hu _ hv) dist_nonneg hρ.le).trans hSmall
  refine ⟨F,fun j=>⟨hL j,hU j,hP j⟩,?_⟩
  intro i j hij u hu v hv
  have A := hNear i u hu
  have B := hNear j v hv
  have H := (dist_triangle (x i) ((F i).map u) (x j)).trans (add_le_add_right
    (dist_triangle ((F i).map u) ((F j).map v) (x j)) _)
  rw [dist_comm (x i) ((F i).map u)] at H
  linarith only [A,B,hSep i j hij,H]

end MultiplicativeConvolutions.SeparatedSubsystemCylinders
