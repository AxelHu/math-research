import CornerDensity

/-! At the critical ratio, a positive-length projection of the
difference dust would force spacing of all its words. The four-letter
words embed in the nine-letter words, so the same holes suffice. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
open MultiplicativeConvolutions CompactSubsystemCoding
variable (p : Ratio)

def tangent (t : ℝ) := {z : ℝ | ∃ x ∈ p.F, ∃ y ∈ p.F, z = y-t*x}

theorem tangent_compact (t : ℝ) : IsCompact (p.tangent t) := by
  have he : p.tangent t = (fun z : ℝ × ℝ => z.2 - t*z.1) '' (p.F ×ˢ p.F) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
  rw [he]
  exact (p.compactF.prod p.compactF).image (by fun_prop)

def ternary : (n : ℕ) → Block n → ℝ
  | 0, _ => 0
  | n+1, w => p.digit (w 0) + p.d * ternary n (fun j => w j.succ)

theorem split_code (n : ℕ) (w : Stream) :
    ∃ y ∈ p.F, p.model.code w = p.ternary n (first n w) + p.d^n*y := by
  induction n generalizing w with
  | zero => exact ⟨_,⟨w,rfl⟩,by simp [ternary]⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih (tail w)
    refine ⟨y,hy,?_⟩
    rw [p.diff_step,he,ternary,pow_succ']
    change p.digit (w 0) + p.d*(p.ternary n (first n (tail w)) + p.d^n*y) =
      p.digit (w 0) + p.d*p.ternary n (first n (tail w)) + p.d*p.d^n*y
    ring

abbrev Tile (n : ℕ) := Block n × Block n

def intercept (t : ℝ) (n : ℕ) (b : Tile n) := p.ternary n b.2 - t*p.ternary n b.1

theorem tangent_cover (t : ℝ) (n : ℕ) :
    ∀ z ∈ p.tangent t, ∃ b : Tile n, ∃ a ∈ p.tangent t,
      z = p.intercept t n b + p.d^n*a := by
  rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := p.split_code n u
  obtain ⟨y,hy,hf⟩ := p.split_code n v
  refine ⟨(first n u,first n v),_,⟨x,hx,y,hy,rfl⟩,?_⟩
  rw [he,hf]
  simp only [intercept]
  ring

def minusBit (i : Fin 2) : Fin 3 := if i = 0 then 1 else 0
def plusBit (i : Fin 2) : Fin 3 := i.succ

def embed {n : ℕ} (w : Word n) : Tile n :=
  (fun i => minusBit (digits (w i)).2, fun i => plusBit (digits (w i)).1)

theorem embed_injective (n : ℕ) : Function.Injective (embed (n:=n)) := by
  have hp : ∀ a b, plusBit a = plusBit b → a = b := by decide
  have hm : ∀ a b, minusBit a = minusBit b → a = b := by decide
  intro u v he
  apply funext
  intro i
  exact digits.injective (Prod.ext (hp _ _ (congrFun (congrArg Prod.snd he) i))
    (hm _ _ (congrFun (congrArg Prod.fst he) i)))

theorem embedded_origin (t : ℝ) (n : ℕ) (w : Word n) :
    p.intercept t n (embed w) = p.start t n w := by
  have hp (a) : p.digit (plusBit a) = p.bit a := by fin_cases a <;> norm_num [plusBit,digit,bit]
  have hm (a) : p.digit (minusBit a) = -p.bit a := by fin_cases a <;> norm_num [minusBit,digit,bit]
  induction n with
  | zero => simp [intercept,ternary,start]
  | succ n ih =>
    let v : Word n := fun i => w i.succ
    rw [start,← ih v]
    simp only [intercept,embed,ternary,piece,offset,hp,hm,v]
    ring

theorem nine_price (hd : p.d = 1/9) (n : ℕ) :
    (Fintype.card (Tile n) : ℝ)*(p.d^n) = 1 := by
  have hc : Fintype.card (Tile n) = 9^n := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← mul_pow]
    rfl
  rw [hc,hd,Nat.cast_pow,← mul_pow]
  norm_num

theorem spaced_of_tangent (hd : p.d = 1/9) {t : ℝ} (ht : 0 < volume (p.tangent t)) :
    ∃ c > 0, t ∈ p.spaced c := by
  have hm := Tent.positive (p.tangent_compact t) ht (s:=1)
    (fun U hU => (measure_mono hU).trans U.length)
  obtain ⟨c,hc,h⟩ := Tent.separation (p.tangent_compact t) hm
  refine ⟨c,hc,fun n i j hij => ?_⟩
  have hn : (Fintype.card (Tile n):ℝ) * (p.d^n)^(1:ℝ) = 1 := by
    rw [Real.rpow_one,p.nine_price hd]
  rw [← p.embedded_origin,← p.embedded_origin]
  exact h (p.intercept t n) (pow_pos p.pos _) hn (p.tangent_cover t n)
    _ _ ((embed_injective n).ne hij)

theorem tangent_ae (hd : p.d = 1/9) :
    ∀ᵐ t : ℝ, t ∈ p.collisions → volume (p.tangent t) = 0 := by
  filter_upwards [p.almost_no_spacing] with t ht
  intro h
  exact nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => ht h (p.spaced_of_tangent hd hp))

end Ratio
end CornerProjection
