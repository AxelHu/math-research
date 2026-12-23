import CutOverlaps.PlaceSelectMeshRates
import CutOverlaps.PlaceSelectMeshDeduction

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {ε ζ C x : ℝ}

structure Ready (p : Normal F K D I V i r) (W : Plan φ I M) (L n : ℕ) (ζ : ℝ) : Prop where
  positive : 0 < n
  inverse : ∃ B, Room p.sys.extension B ∧ B*(L*n)+1 ≤ n^2
  fits : ∀ x : ℝ, n ≤ x → 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ)
  price : ∀ x : ℝ, n ≤ x →
    let m := L*n*⌈x^2⌉₊
    W.C*m ≤ depth x ∧ W.C*(m+1)^2*(depth (2*x)+n+1) ≤ depth ((2+ζ)*x)

theorem ready (W : Plan φ I M) (L : ℕ) (pos : 0 < ζ) (small : ζ < 1/20) :
    ∀ᶠ n : ℕ in atTop, Ready p W L n ζ := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  letI : CompactSpace V := isCompact_iff_compactSpace.mp p.sys.compact
  obtain ⟨B,hB⟩ := p.sys.extension.room
  obtain ⟨T,high⟩ := eventually_atTop.1 (PacketGain.room pos small)
  filter_upwards [eventually_ge_atTop (B*L+1),guard_room pos W.C L,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n big guard ht
  have hn : 0 < n := (Nat.succ_pos _).trans_le big
  refine ⟨hn,⟨B,hB,?_⟩,fun x hx => high _ (ht.trans hx),guard⟩
  have h := Nat.mul_le_mul_right n big
  rw [Nat.add_mul,one_mul] at h
  rw [← Nat.mul_assoc,sq]
  omega

namespace Layout

variable (s : Layout W a q μ l L)

/-- A single observation on each actual row, at a fixed deterministic
translation across all resolutions. -/
def Detects (ε ζ C : ℝ) : Prop :=
  ∀ x : ℝ, n ≤ x →
    let k := ⌈x^2⌉₊
    ∃ j : ℕ, (j:ℝ) ≤ ε/10*k ∧
      (1-ε/10) * Cells.entropy q.paths univ (s.actual p k (depth ((2+ζ)*x)))
        (s.reveal k (depth x)) ≤
      q.rowInfo p k j (s.reveal k (depth x)) ((2+5*ζ)*x) + C

theorem step (live : 1 ≤ M) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (eps : 0 < ε) (small : ε < 1/2) (hz : 0 < ζ) (tiny : ζ < 1/20) (nn : 0 ≤ C)
    (ok : Ready p W L n ζ) (test : s.Detects p ε ζ C) :
    Scale.Step (q.track p) (a.score μ) a.classes n ε ζ (2*(C+5*nine)) (slack M n) := by
  intro x hx
  obtain ⟨B,room,cost⟩ := ok.inverse
  have per : ((B*(L*n):ℕ):ℝ)+1 ≤ x^2 :=
    (show _ ≤ (n:ℝ)^2 by exact_mod_cast cost).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hx _)
  have high := ok.fits x hx
  have above : 0 < x := by linarith only [high.1]
  have hd : 0 < ⌈x^2⌉₊ := Nat.ceil_pos.mpr (sq_pos_of_pos above)
  obtain ⟨low,late⟩ := ok.price x hx
  obtain ⟨j,extra,read⟩ := test x hx
  exact q.charge p a eps small hz tiny nn high (q.inverse p room s.bound) per extra
    (s.known _ _) (s.diameter p live _ x)
    (s.price p live ok.positive hd pos total low
      (depth_mono (by linarith only [above])) late) read

theorem tail {j : ℕ} {b : ℝ}
    (live : 1 ≤ M) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (eps : 0 < ε) (small : ε < 1/2) (nn : 0 ≤ C) (margins : Scale.Margins ε j b ζ)
    (ok : Ready p W L n ζ) (test : s.Detects p ε ζ C) (h : ℝ) (large : n ≤ h) :
    conditional μ (a.tag (depth (2*h))) id ≤
      (1+2*ε) * (q.limit p - q.track p (h/2)) +
        8*(C+5*nine)/(3*h^2) + ((4:ℝ)^n)⁻¹ := by
  have hz := margins.2.2.2.2
  exact q.tail p a live ok.positive pos eps nn margins
    (s.step p live pos total eps small hz.1 hz.2.1 nn ok test) h large

end Layout
end Shield

end CutOverlaps.History.Sets
