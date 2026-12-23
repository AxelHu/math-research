import CutOverlaps.PlaceSelectComplexWave
import CutOverlaps.PlaceSelectComplexZeros

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

def Ample (f : ℕ → ℂ) : Prop := ∀ s : Finset ℕ, (s.filter fun n => f n = 0).card ≤ 2

def crop (s : Finset ℕ) (f : ℕ → ℂ) := s.filter fun n => f n ≠ 0

theorem Ample.crop_bound {f : ℕ → ℂ} (h : Ample f) (s : Finset ℕ) :
    s.card ≤ (crop s f).card + 2 := by
  have z := Finset.card_filter_add_card_filter_not (s:=s) (fun i => f i = 0)
  unfold crop
  rw [← z,add_comm]
  exact Nat.add_le_add_left (h s) _

theorem four {a b c d : ℕ → ℂ} (ha : Ample a) (hb : Ample b)
    (hc : Ample c) (hd : Ample d) :
    ∃ n : ℕ, n < 9 ∧ a n ≠ 0 ∧ b n ≠ 0 ∧ c n ≠ 0 ∧ d n ≠ 0 := by
  let S := Finset.range 9
  have p : 0 < (crop (crop (crop (crop S a) b) c) d).card := by
    have s : S.card = 9 := Finset.card_range _
    have f := ha.crop_bound S
    have g := hb.crop_bound (crop S a)
    have h := hc.crop_bound (crop (crop S a) b)
    have i := hd.crop_bound (crop (crop (crop S a) b) c)
    omega
  obtain ⟨n,hn⟩ := Finset.card_pos.mp p
  simp only [crop,S,Finset.mem_filter,Finset.mem_range] at hn
  exact ⟨n,hn.1.1.1.1,hn.1.1.1.2,hn.1.1.2,hn.1.2,hn.2⟩

theorem forty_five {t c d : ℂ} (large : 1 < ‖t‖) (nr : t.im ≠ 0)
    (nc : c ≠ 0) (nd : d ≠ 0) (e : ℂ) {f g : ℕ → ℂ}
    (a : Ample f) (b : Ample g) :
    ∃ j : ℕ, j < 45 ∧ (wave t c d e j ^ 2).im ≠ 0 ∧ f j ≠ 0 ∧ g j ≠ 0 := by
  choose k h good using fun m => block large nr nc nd e (9*m)
  let w (m : ℕ) := 9*m+k m
  have inj : Function.Injective w := by
    intro m n eq
    dsimp [w] at eq
    have := h m
    have := h n
    omega
  let S := (Finset.range 5).image w
  have p : 0 < (crop (crop S f) g).card := by
    have s : S.card = 5 := (Finset.card_image_of_injective _ inj).trans (Finset.card_range _)
    have u := a.crop_bound S
    have v := b.crop_bound (crop S f)
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp p
  simp only [crop,S,Finset.mem_filter,Finset.mem_image,Finset.mem_range] at hj
  obtain ⟨⟨⟨m,hm,rfl⟩,p⟩,q⟩ := hj
  refine ⟨_,?_,good m,p,q⟩
  have := h m
  omega

end Twist

end CutOverlaps.PlaceSelect
