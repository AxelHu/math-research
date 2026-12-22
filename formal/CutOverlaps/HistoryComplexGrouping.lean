import CutOverlaps.PairOpenWords
import CutOverlaps.AngleProducts

/-! Composition order for the planar block system. The alphabet is
the actual finite-word alphabet used by the observation and process.
No conjugacy or change of coordinates enters this identification. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word block read_extend)
open Components (composeMaps)
open TestGeometry (product)

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem composed_word (φ : A → ℂ → ℂ) (n : ℕ) (x : MobiusOverlaps.Cuts.Path A) :
    composeMaps φ n x = RealMultipliers.word φ (List.ofFn (block 0 n x)) := by
  induction n with
  | zero => simp [composeMaps,RealMultipliers.word]
  | succ n ih =>
    rw [composeMaps,ih,List.ofFn_succ',List.concat_eq_append,word_append]
    have last : block 0 (n+1) x (Fin.last n) = x n := by simp [block]
    rw [last]
    rfl

theorem repeat_word (φ : A → ℂ → ℂ) (i : A) (n : ℕ) :
    RealMultipliers.word φ (List.replicate n i) = (φ i)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,RealMultipliers.word,ih,iterate_succ']

theorem iterate_word (φ : A → ℂ → ℂ) (w : List A) (n : ℕ) :
    ∃ u : List A, u.length = w.length * n ∧ RealMultipliers.word φ u = (RealMultipliers.word φ w)^[n] := by
  induction n with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨u,len,eq⟩ := ih
    exact ⟨u ++ w, by rw [List.length_append,len,Nat.mul_succ],
      by rw [word_append,eq,iterate_succ]⟩

variable [Nonempty A]

theorem product_word (φ : A → ℂ → ℂ) (u : Word A L) :
    product φ u = RealMultipliers.word φ (List.ofFn u) := by
  rw [product,composed_word,read_extend]

theorem one_block (φ : A → ℂ → ℂ) (len : w.length = L) :
    ∃ u : Word A L, product φ u = RealMultipliers.word φ w := by
  subst L
  exact ⟨w.get,by rw [product_word,List.ofFn_get]⟩

theorem repeat_block (φ : A → ℂ → ℂ) (i : A) (L : ℕ) :
    ∃ u : Word A L, product φ u = (φ i)^[L] := by
  rw [← repeat_word]
  exact one_block φ (List.length_replicate ..)

theorem group_blocks (φ : A → ℂ → ℂ) (len : w.length = n * L) :
    ∃ v : List (Word A L), v.length = n ∧ RealMultipliers.word (product φ) v = RealMultipliers.word φ w := by
  induction n generalizing w with
  | zero =>
    have h : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨u,eq⟩ := one_block (w := w.take L) φ
      (by rw [List.length_take,min_eq_left (by omega)])
    obtain ⟨v,lv,ev⟩ := ih (w := w.drop L) (by rw [List.length_drop,len]; omega)
    exact ⟨u :: v,by rw [List.length_cons,lv],
      by rw [RealMultipliers.word,eq,ev,← word_append,List.take_append_drop]⟩

theorem group_iterate (φ : A → ℂ → ℂ) (w : List A) (L : ℕ) :
    ∃ v : List (Word A L), v.length = w.length ∧
      RealMultipliers.word (product φ) v = (RealMultipliers.word φ w)^[L] := by
  obtain ⟨u,len,eq⟩ := iterate_word φ w L
  rw [← eq]
  exact group_blocks φ len

end CutOverlaps.History
