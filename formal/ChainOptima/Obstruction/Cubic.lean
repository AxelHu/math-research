import ChainOptima.Obstruction.Coordinates
import Mathlib.Data.Set.Finite.Lattice

/-! No finite menu of linear forms, even with unrestricted switching,
can produce the value function. On the sample parameters a linear
form agrees with the distance at no more than three indices. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain MeasureTheory

def hit (a b c t : ℝ) : Prop := peak t = a + t * b + t^2 * c

variable {a b c x y z : ℝ}

theorem hit.slope (hx : hit a b c x) (hy : hit a b c y) (hne : x ≠ y) :
    x^2+x*y+y^2 = 4*(b-1+c*(x+y)) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold hit peak at hx hy
  linarith only [hx,hy]

theorem hit.triple (hx : hit a b c x) (hy : hit a b c y) (hz : hit a b c z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x+y+z = 4*c := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linarith only [hx.slope hy hxy,hx.slope hz hxz]

theorem finite_hit (a b c : ℝ) : {i : ℕ | hit a b c (u i)}.Finite := by
  by_contra hin
  change {i : ℕ | hit a b c (u i)}.Infinite at hin
  obtain ⟨i,hi⟩ := hin.nonempty
  obtain ⟨j,hj,hji⟩ := hin.exists_notMem_finset {i}
  obtain ⟨k,hk,hkk⟩ := hin.exists_notMem_finset {i,j}
  obtain ⟨l,hl,hll⟩ := hin.exists_notMem_finset {i,j,k}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hji hkk hll
  have hu := u_anti.injective
  have ha := hit.triple hi hj hk (hu.ne (Ne.symm hji)) (hu.ne (Ne.symm hkk.1)) (hu.ne (Ne.symm hkk.2))
  have hb := hit.triple hi hj hl (hu.ne (Ne.symm hji)) (hu.ne (Ne.symm hll.1)) (hu.ne (Ne.symm hll.2.1))
  exact hu.ne hll.2.2 (add_left_cancel (hb.trans ha.symm))

theorem finite_contact (a b c : ℝ) :
    {i : ℕ | chainDistance (sample i) = a + u i * b + u i ^ 2 * c}.Finite := by
  apply (finite_hit (ca Set.univ - a) (cb Set.univ - b) (cc Set.univ - c)).subset
  intro i hi
  change chainDistance (sample i) = a + u i * b + u i ^ 2 * c at hi
  change hit _ _ _ _
  rw [sample_distance] at hi
  unfold hit
  linarith only [hi]

theorem no_finite_menu {ι : Type*} [Finite ι] (a b c : ι → ℝ) :
    ∃ n, ∀ i, chainDistance (sample n) ≠ a i + u n * b i + u n ^ 2 * c i := by
  obtain ⟨n,_,hn⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finite
    (Set.finite_iUnion (fun i => finite_contact (a i) (b i) (c i)))
  exact ⟨n,fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)⟩

theorem no_finite_formula {ι : Type*} [Finite ι] (A B C : ι → ℝ) :
    ¬ ∀ a b c, Legal a b c → ∃ i, chainDistance (law a b c) =
      a * A i + b * B i + c * C i := by
  intro h
  obtain ⟨n,hn⟩ := no_finite_menu A B C
  obtain ⟨i,hi⟩ := h _ _ _ (legal_curve (u_pos n).le)
  rw [one_mul] at hi
  exact hn i hi

end ChainOptima.Obstruction
