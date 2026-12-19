import EntropyIncidence.Split

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rows (w : ι → κ → ℝ) (i : ι) := ∑ j, w i j

def cols (w : ι → κ → ℝ) (j : κ) := ∑ i, w i j

structure Joint (w : ι → κ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  sum : ∑ i, ∑ j, w i j = 1

variable {w : ι → κ → ℝ} {m q : ℝ}

theorem Joint.rowLaw (h : Joint w) : Law (rows w) :=
  ⟨fun i => Finset.sum_nonneg fun j _ => h.nonneg i j, h.sum⟩

theorem Joint.colLaw (h : Joint w) : Law (cols w) :=
  ⟨fun j => Finset.sum_nonneg fun i _ => h.nonneg i j, Finset.sum_comm.trans h.sum⟩

theorem Joint.incidence_finite (h : Joint w) (hm : 0 < m)
    (hn : ∀ i, ((active (w i)).card : ℝ) ≤ m) (hq : 0 ≤ q) :
    renyi q (cols w) ≤ renyi q (rows w) + log m := by
  apply (encode_strict q).le_iff_le.mp
  rw [h.colLaw.encode_renyi, h.rowLaw.encode_add]
  apply (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    split_lower (fun i => h.nonneg i j) q).trans
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => split_upper (h.nonneg i) hq hm (hn i)

def peak (p : ι → ℝ) : ℝ := sSup (Set.range p)

variable {p : ι → ℝ}

theorem le_peak (p : ι → ℝ) (i : ι) : p i ≤ peak p :=
  le_csSup (Set.finite_range p).bddAbove (Set.mem_range_self i)

theorem Law.attain (hp : Law p) : ∃ i, peak p = p i := by
  obtain ⟨a, _⟩ := hp.exists_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p ⟨a, Finset.mem_univ _⟩
  refine ⟨i, le_antisymm (csSup_le ⟨p i, Set.mem_range_self i⟩ ?_) (le_peak p i)⟩
  rintro z ⟨j, rfl⟩
  exact hi j (Finset.mem_univ _)

theorem Law.peak_pos (hp : Law p) : 0 < peak p := by
  obtain ⟨i, hi⟩ := hp.exists_pos
  exact hi.trans_le (le_peak p i)

theorem Joint.peak_bound (h : Joint w) (hn : ∀ i, ((active (w i)).card : ℝ) ≤ m) :
    peak (rows w) ≤ m * peak (cols w) := by
  obtain ⟨i, hi⟩ := h.rowLaw.attain
  rw [hi, rows, show (∑ j, w i j) = ∑ j ∈ active (w i), w i j from
    (sum_active (h.nonneg i) id rfl).symm]
  have hb (j : κ) (_ : j ∈ active (w i)) : w i j ≤ peak (cols w) :=
    (Finset.single_le_sum (f := fun x => w x j) (fun x _ => h.nonneg x j)
       (Finset.mem_univ i)).trans (le_peak (cols w) j)
  exact (Finset.sum_le_sum hb).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hn i) h.colLaw.peak_pos.le)

end EntropyIncidence
