module
public import CommutingLifts.CommonGraphsProfile
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Every positive summand obeys the observed supports
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {ι : Type} [Fintype ι] {F : Labels n → ℤ[X]} {G : ι → Multi n} {a : ι → R}

def Fits (F : Labels n → ℤ[X]) (G : Multi n) : Prop :=
  ∀ c, (F c).coeff (G.score c) ≠ 0

theorem fits (ha : ∀ i, 0 < a i) (he : ∀ c : Labels n,
    (F c).map (Int.castRingHom R) = ∑ i, C (a i) * X ^ (G i).score c) (i : ι) :
    Fits F (G i) := by
  intro c hc
  have h := congrArg (fun p : R[X] => p.coeff ((G i).score c)) (he c)
  simp only [coeff_map,hc,map_zero,finsetSum_coeff,coeff_C_mul_X_pow] at h
  have hle := single_le_sum (s := univ)
    (f := fun j => if (G i).score c = (G j).score c then a j else 0)
    (fun j _ => by split; exact (ha _).le; exact le_rfl) (mem_univ i)
  rw [← h,ite_eq_left rfl] at hle
  exact (ha i).not_ge hle

theorem Expansion.hit (h : Expansion R F) (c : Labels n) (d : ℕ)
    (hd : (F c).coeff d ≠ 0) : ∃ G, Fits F G ∧ G.score c = d := by
  obtain ⟨ι,inst,G,a,ha,he⟩ := h
  by_contra hn
  have ht := congrArg (fun p : R[X] => p.coeff d) (he c)
  simp only [coeff_map,finsetSum_coeff,coeff_C_mul_X_pow] at ht
  rw [sum_eq_zero] at ht
  · exact hd (by simpa using ht)
  intro i _
  exact ite_eq_right (fun e => hn ⟨G i,fits ha he _,e.symm⟩)

/-- The only two vertices with a common label are u and v. -/
def pair (u v : Fin n) : Labels n := fun i => if i = v then u.val else i.val

theorem pair_iff {i j u v : Fin n} (h : u < v) :
    i < j ∧ pair u v i = pair u v j ↔ i = u ∧ j = v := by
  unfold pair
  split_ifs <;> omega

theorem internal_pair (E : Fin n → Fin n → ℕ) {u v : Fin n} (h : u < v) :
    internal (pair u v) E = E u v := by
  simp only [internal,pair_iff h,ite_and]
  simp

theorem slice_bound {A : Attacks n} {c : Labels n} {d : ℕ}
    (h : ∀ w : Binary n, inv A c w ≠ d) (k : ℕ) : (slice A c k).coeff d = 0 := by
  rw [slice,finsetSum_coeff]
  refine sum_eq_zero fun w _ => ?_
  split
  · rw [coeff_X_pow,ite_eq_right (h _).symm]
  exact coeff_zero _

theorem profile_bound {A : Attacks n} {c : Labels n} {d : ℕ}
    (h : ∀ w : Binary n, inv A c w ≠ d) (k : ℕ) : (profile A k c).coeff d = 0 := by
  rw [profile,coeff_sub,slice_bound h]
  split
  · simp
  rw [slice_bound h,sub_zero]

variable {A : Attacks n} {k : ℕ} {H : Multi n}

theorem Fits.loopless (hf : Fits (profile A k) H) : H.loops = 0 := by
  by_contra hn
  apply hf (discrete n)
  apply profile_bound
  intro w
  unfold inv
  rw [discrete_score]
  have he := discrete_score (Multi.mk 0
    (fun i j : Fin n => if A i j = true ∧ w j < w i then 1 else 0))
  simpa only [Multi.score,zero_add] using he.trans_ne (Ne.symm hn)

theorem Fits.simple (hf : Fits (profile A k) H) {u v : Fin n} (h : u < v) :
    H.edge u v ≤ 1 := by
  by_contra hn
  apply hf (pair u v)
  apply profile_bound
  intro w
  rw [Multi.score,hf.loopless,zero_add,inv,internal_pair _ h,internal_pair _ h]
  split <;> omega

theorem Fits.absent (hf : Fits (profile A k) H) {u v : Fin n} (h : u < v)
    (hA : A u v = false) : H.edge u v = 0 := by
  by_contra hn
  apply hf (pair u v)
  apply profile_bound
  intro w
  rw [Multi.score,hf.loopless,zero_add,inv,internal_pair _ h,internal_pair _ h]
  simp [hA,Ne.symm hn]

end CommonGraphs

end
end CommutingLifts
