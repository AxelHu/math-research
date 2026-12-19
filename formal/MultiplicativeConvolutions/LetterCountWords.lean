import MultiplicativeConvolutions.ClockActualWordCut

/-! Build actual finite words with prescribed multiplicities and a
prescribed final letter. The last-letter guard is essential for reaching
a positive-delay state under the true first-cut convention. -/
noncomputable section
namespace MultiplicativeConvolutions.LetterCountWords

open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.FirstClockCut
open scoped Classical BigOperators

variable {m : ℕ}

def arrangedWord (q : Fin m→ℕ) (b : Fin m) : List (Fin m) :=
  (List.ofFn fun j=>List.replicate (if j=b then 0 else q j) j).flatten ++ List.replicate (q b) b

theorem last_arrangedWord (q : Fin m→ℕ) (b : Fin m) (hb : 0<q b) :
    (arrangedWord q b).reverse.head?=some b := by
  rw [arrangedWord,List.reverse_append,List.reverse_replicate]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [hk,List.replicate_succ]
  rfl

theorem sum_arrangedWord {M : Type*} [AddCommMonoid M] (q : Fin m→ℕ) (b : Fin m)
    (f : Fin m→M) : ((arrangedWord q b).map f).sum=∑ j,q j • f j := by
  simp only [arrangedWord,List.map_append,List.sum_append,List.map_flatten,List.sum_flatten,
    List.map_ofFn,List.map_replicate,List.sum_ofFn,List.sum_replicate,Function.comp_def]
  have he : (∑ j : Fin m,(if j=b then 0 else q j) • f j)=
      ∑ j∈Finset.univ.erase b,q j • f j := by
    rw [←Finset.sum_erase (Finset.univ : Finset (Fin m)) (f:=fun j=>(if j=b then 0 else q j) • f j) (show (if b=b then 0 else q b) • f b=0 by simp)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [he,Finset.sum_erase_add _ _ (Finset.mem_univ b)]

theorem arranged_duration (d : Fin m→ℝ) (q : Fin m→ℕ) (b : Fin m) :
    duration d (arrangedWord q b)=∑ j,(q j:ℝ)*d j := by
  rw [duration,sum_arrangedWord]
  simp only [nsmul_eq_mul]

def pathOfWord (w : List (Fin m)) (b : Fin m) (k : ℕ) : Fin m :=
  w[k]?.getD b

theorem prefix_pathOfWord (w : List (Fin m)) (b : Fin m) :
    prefixList (pathOfWord w b) w.length=w := by
  calc
    _ = List.ofFn (fun j : Fin w.length=>w[j.val]) := by
      unfold prefixList
      congr 1
      funext j
      simp [pathOfWord,j.isLt]
    _ = _ := List.ofFn_getElem

theorem arranged_is_consumed_prefix (d : Fin m→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ j,a≤d j) (q : Fin m→ℕ) (b : Fin m) (hb : 0<q b) (c t : ℝ)
    (h0 : 0≤c+(∑ j,(q j:ℝ)*d j)-t)
    (hu : c+(∑ j,(q j:ℝ)*d j)-t<d b) :
    let w := arrangedWord q b
    firstCut d ha hA (pathOfWord w b) (t-c)=w.length := by
  intro w
  apply (guard_prefix_iff_cut d ha hA (pathOfWord w b) w.length c t).mp
  rw [prefix_pathOfWord]
  change cutGuard d c t (arrangedWord q b)
  rw [cutGuard,last_arrangedWord q b hb,arranged_duration]
  simp only [Option.some.injEq,forall_eq']
  exact ⟨by linarith,by linarith⟩

end MultiplicativeConvolutions.LetterCountWords
