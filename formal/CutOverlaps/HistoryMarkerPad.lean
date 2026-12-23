import CutOverlaps.HistoryMarkerAvoid

/-! A single return of the starting space supplies exact padding.
The equal length may be chosen arbitrarily large after the markers. -/

noncomputable section
open Set Filter Topology Module DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : ι → V →ₗ[K] V) {W : Submodule K V} {i : ι}

theorem repeat_fixed (fix : W.map (T i) = W) (n : ℕ) :
    visit T W (List.replicate n i) = W := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,visit,ih,fix]

theorem pad (fix : W.map (T i) = W) {w : List ι} {n : ℕ} (le : w.length ≤ n) :
    ∃ b : Fin n → ι, visit T W (List.ofFn b) = visit T W w := by
  let v := w ++ List.replicate (n - w.length) i
  have len : v.length = n := by simp [v,Nat.add_sub_of_le le]
  have same : visit T W v = visit T W w := by
    unfold v
    rw [visit_append,repeat_fixed T fix]
  rw [←len]
  exact ⟨v.get,by rw [List.ofFn_get,same]⟩

theorem long [Fintype ι] (ht : ∀ j, Function.Injective (T j))
    (hf : NoFiniteInvariant T) (finite : FiniteDimensional K W)
    (fix : W.map (T i) = W) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ b : Fin s → Fin (n+1) → ι,
      iSupIndep (fun j => visit T W (List.ofFn (b j))) := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨B,_,ind⟩ := independent T ht hf finite s
  have enough : ∀ᶠ n : ℕ in atTop, ∀ j, (B j).length ≤ n :=
    eventually_all.mpr (fun j => eventually_ge_atTop _)
  filter_upwards [enough] with n hn
  choose b same using fun j => pad T fix (Nat.le_succ_of_le (hn j))
  refine ⟨b,?_⟩
  simp_rw [same]
  exact ind

end CutOverlaps.History.Markers
