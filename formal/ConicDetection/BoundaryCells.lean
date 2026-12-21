import ConicDetection.NearRigidity

/-!
# At the lower boundary of the rigidity interval

Two full cells in one column give coordinates. For a nonrigid system
their kernels must be different lines in the translation quotient.
-/

namespace ConicDetection.Near

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def gap (i j : I) : Tables I V →ₗ[K] V where
  toFun z := z.1 i - z.2 j
  map_add' _ _ := by simp [add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

def flat (v : V) : Tables I V := (fun _ => v, fun _ => v)

@[simp] theorem flat_gap (i j : I) (v : V) :
    gap (K := K) i j (flat v) = 0 := sub_self v

variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}

theorem flat_mem (v : V) : flat v ∈ matchingSpace L π τ :=
  fun _ _ => ⟨rfl,rfl⟩

variable [Fintype J] [Fintype I] [DecidableEq K]
variable {Q : QuadraticForm K V} {x u : Tables I V} {r : ℕ}

theorem gap_nonzero (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (hm : x ∈ matchingSpace L π τ) (hd : defectForm I Q x ≠ 0) (i j : I) :
    gap (K := K) i j x ≠ 0 := by
  rw [defectForm_apply] at hd
  exact sub_ne_zero.mpr (disjoint hL hn hm (f := Q) (sub_ne_zero.mp hd) i j)

theorem two_zero (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (hsep : r < Fintype.card J)
    (hm : x ∈ matchingSpace L π τ) (hd : defectForm I Q x ≠ 0)
    (hw : u ∈ matchingSpace L π τ) {a b j : I} (hab : a ≠ b)
    (ha : gap (K := K) a j u = 0) (hb : gap (K := K) b j u = 0) :
    ∃ v, u = flat v := by
  rw [defectForm_apply] at hd
  have he : u.1 a = u.1 b := (sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm
  obtain ⟨v,hu,hv⟩ := repeated hL hn hsep hm (f := Q) (sub_ne_zero.mp hd) hw hab he
  exact ⟨v,Prod.ext (funext hu) (funext hv)⟩

variable [DecidableEq I]

def full (π : J → Equiv.Perm I) (r : ℕ) (j : I) : Finset I :=
  univ.filter (fun i => r ≤ #{t | π t j = i})

theorem two_full (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 1 < Fintype.card J)
    (hm : x ∈ matchingSpace L π τ) (hd : defectForm I Q x ≠ 0) (j : I) :
    1 < #(full π r j) := by
  apply many (fun t => π t j) _ ht
  intro i
  have sub : (univ.filter fun t => π t j = i) ⊆ hits L (x.1 i) (x.2 j) := by
    intro t h
    have he : π t j = i := (mem_filter.mp h).2
    exact mem_hits.mpr (by rw [← he, (hm t j).1])
  exact (card_le_card sub).trans (hL _ _ (sub_ne_zero.mp (gap_nonzero hL hn hm hd i j)))

theorem gap_line (hL : Agreement L r) (hsep : r < Fintype.card J)
    {a j : I} (ha : a ∈ full π r j)
    (hx : x ∈ matchingSpace L π τ) (hx0 : gap (K := K) a j x ≠ 0)
    (hu : u ∈ matchingSpace L π τ) :
    ∃ t : K, gap (K := K) a j u = t • gap (K := K) a j x := by
  have vanishes (z : Tables I V) (hz : z ∈ matchingSpace L π τ)
      (i : J) (hi : π i j = a) : L i (gap (K := K) a j z) = 0 := by
    change L i (z.1 a - z.2 j) = 0
    rw [← hi, map_sub, (hz i j).1, sub_self]
  exact hL.common_line hsep _ (mem_filter.mp ha).2 hx0
    (fun i hi => vanishes _ hx i (mem_filter.mp hi).2) _
    (fun i hi => vanishes _ hu i (mem_filter.mp hi).2)

end ConicDetection.Near
