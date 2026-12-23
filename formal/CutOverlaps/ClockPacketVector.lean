import CutOverlaps.ClockPacketScaleBill

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {d u k L : ℕ}
    {P Q R : Cells Ω} {g : Ω → Fin d → ℝ}

def Inspect (P Q : Cells Ω) (g : Ω → Fin d → ℝ) (L : ℕ) :=
  ∀ x y, y ∈ Q.atPoint x ↔ y ∈ P.atPoint x ∧ ∀ i, digit L 0 (g y i) = digit L 0 (g x i)

theorem Inspect.finer (s : Inspect P Q g L) : Q.refines P :=
  fun x y h => ((s x y).mp h).1

theorem Inspect.range (s : Inspect P Q g L) {x y : Ω} (h : y ∈ Q.atPoint x)
    (i : Fin d) : |g x i - g y i| ≤ period L :=
  Phase.close (((s x y).mp h).2 i).symm

theorem Inspect.nested (a : Inspect P Q g u) (b : Inspect P R g L) (p : u ≤ L) :
    Inspect Q R g L := by
  intro x y
  rw [b,a]
  exact ⟨fun h => ⟨⟨h.1,fun i => Phase.nested p (h.2 i)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem vector_list (read : Inspect P Q g (u+k)) (r : R.refines P)
    (wide : ∀ x y, y ∈ R.atPoint x → ∀ i, |g x i - g y i| ≤ period u) :
    Lists Q R (2^((k+2)*d)) := by
  intro x
  let b z i := digit (u+k) 0 (g z i)
  let a (i : Fin d) : ℤ := b x i - ↑(2^k:ℕ)
  let part (v : Fin d → Fin (2^(k+2))) :=
    {z | z ∈ P.atPoint x ∧ ∀ i, b z i = a i + (v i).val}
  refine ⟨Finset.univ.image part,Finset.card_image_le.trans (by
    simp [pow_mul]),?_⟩
  intro y hy
  have coord (i : Fin d) : ∃ j : Fin (2^(k+2)), a i + (j.val:ℤ) = b y i := by
    have h := wide x y hy i
    have low : b x i ≤ b y i + ↑(2^k:ℕ) := digit_jump h
    rw [abs_sub_comm] at h
    have high : b y i ≤ b x i + ↑(2^k:ℕ) := digit_jump h
    have p : 0 < (2:ℕ)^k := by positivity
    refine ⟨⟨(b y i-a i).toNat,?_⟩,?_⟩
    · dsimp only [a]
      rw [pow_add]
      change _ < (2:ℕ)^k * 4
      omega
    dsimp only [a]
    omega
  choose v eq using coord
  refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩
  ext z
  rw [read,P.stable (r x hy)]
  change (_ ∧ ∀ i, b z i = a i + (v i).val) ↔ _ ∧ ∀ i, b z i = b y i
  simp only [eq]

end DistinctPressure.PacketGain.Clock
