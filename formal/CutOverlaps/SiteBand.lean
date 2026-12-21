import CutOverlaps.SiteInequality

/-! The spatial index at a single site. The same index is
used for every rival and all terminal words at that site. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {I : Set 𝕜}
    {d : Distortion.Data g I} {z : I} {x y : Path A}
    {R n m L B k : ℕ} {a b h : ℝ}

def price (g : A → 𝕜 → 𝕜) (z : 𝕜) (n : ℕ) (x : Path A) (H : Word A m) :=
  anchor g (block 0 n x) H z

def location (g : A → 𝕜 → 𝕜) (z : 𝕜) (n : ℕ) (x : Path A) (H : Word A m) (h : ℝ) :=
  Distortion.index (price g z n x H*h)

structure Band (R B L n : ℕ) (V h : ℝ) (j : ℕ) : Prop where
  early : (B+2)*L ≤ j
  late : j ≤ R*n
  upper : V*h ≤ period j
  lower : period j ≤ 2*(V*h)

theorem band (H : Word A m) (retained : x ∈ kept g z a n)
    (cost : d.C^(n+m) ≤ (2:ℝ)^k)
    (size : d.C^m*tolerance ((b-a)*n) ≤ period ((B+2)*L))
    (low : period (R*n) < h) (small : h ≤ tolerance (b*n)) :
    Band R B L n (price g z n x H) h (location g z n x H h) := by
  have pos := (period_pos _).trans low
  have big := (anchor_bounds d (block 0 n x) H z.property cost).1
  have bot := low.trans_le (le_mul_of_one_le_left pos.le big)
  obtain ⟨first,last,top,bottom⟩ := dyadic_band bot (span d H retained small size)
  exact ⟨first,last,top,bottom⟩

end CutOverlaps.Guarded
