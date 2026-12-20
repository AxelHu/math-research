import ExactProfiles

/-! Independent uses of the principal formal statements of Preprint 284. -/

open ExactProfiles

section Words

example {A B n e d : ℕ} (hc : A.Coprime B) (ha : 2 ≤ A) (hb : 2 ≤ B)
    (p : Fin d → Walk A n e) (y t : Fin d → ℝ) :
    Function.Injective (fun w : Fin d → Fin n → Fin B => fun i =>
      ⌊(B : ℝ) ^ n * (Walk.applyWord (p i) (w i) (y i) + t i)⌋) :=
  Walk.vector_grid hc ha hb p y t

example {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : (Fin d → ℝ) →ₗ[ℝ] E) (hf : Function.Surjective F) :
    ∃ I : Finset (Fin d), I.card = Module.finrank ℝ E ∧
      ∀ (A B n e : ℕ), A.Coprime B → 2 ≤ A → 2 ≤ B →
        ∀ (p : Fin d → Walk A n e) (y fixed : Fin d → ℝ),
          Function.Injective (fun w : I → Fin n → Fin B =>
            F (Vectors.place I (fun i c => Walk.applyWord (p i) c (y i)) fixed w)) :=
  Walk.quotient_words F hf

example (r : ℝ) (n : ℕ) :
    ((fun t => Masks.word r t n) '' Set.Ico 0 1).ncard ≤ n + 1 :=
  (Masks.prefixes_card r n).2

example {E : Type*} {w : E → ℝ} {s : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hs : HasSum w s) (hlt : s < 1) :
    HasSum (fun l : List E => (l.map w).prod) (1 / (1 - s)) :=
  Summation.hasSum_list_weight hw hs hlt

end Words

section Mixing

open Finset

example {a b u W : ℕ → ℝ} {κ : ℝ}
    (hb : b 0 = 0) (hu : u 0 = 1)
    (hrec : ∀ n, u (n + 1) = ∑ j ∈ range (n + 1), b (j + 1) * u (n - j))
    (ha : ∀ n, a n = 1 - ∑ j ∈ range (n + 1), b j)
    (h0 : W 0 = 1) (hm : Monotone W)
    (hs : ∀ i j, W (i + j) ≤ W i * W j)
    (ht : Summable (fun i => |a (i + 1)| * W (i + 1)))
    (he : (∑' i, |a (i + 1)| * W (i + 1)) ≤ κ) (hk : κ < 1) (n : ℕ) :
    |u n - (∑' i, a i)⁻¹| ≤ (1 - κ)⁻¹ / W (n + 1) :=
  Renewal.renewal_from_tail hb hu hrec ha h0 hm hs ht he hk n

end Mixing

example {F B : ℝ → ℝ} {d a u v : ℝ} (hd : 0 < d) (ha : 0 < a) (hu : 0 < u)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hF : Corner F d (d * lowRate a v) (d * (1 - (1 - a) * lowRate a v) / u))
    (hB : Corner B d (d * lowRate a v) (d * (1 - lowRate a v) / u)) :
    (∀ c, 0 < c → (F c < B c ↔ c < u)) ∧
    B (v * u) - F (v * u) = peak d a v ∧
    ∀ c, 0 ≤ c → c ≠ v * u → B c - F c < peak d a v :=
  place_corner hd ha hu hv hF hB

example {d b v : ℝ} (hd : 0 < d) (hb : 0 < b) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    peak d (b ^ 2) v ≤ d * b ^ 2 / (1 + b) ^ 2 ∧
    (peak d (b ^ 2) v = d * b ^ 2 / (1 + b) ^ 2 ↔ v = 1 / (1 + b)) :=
  peak_maximizer hd hb hv

#print axioms ExactProfiles.Digits.floor_injOn
#print axioms ExactProfiles.Walk.grid_injective
#print axioms ExactProfiles.Walk.quotient_words
#print axioms ExactProfiles.Masks.floor_prefixes
#print axioms ExactProfiles.Masks.floor_window
#print axioms ExactProfiles.Masks.floor_restart
#print axioms ExactProfiles.Summation.exists_scale
#print axioms ExactProfiles.Summation.hasSum_list_weight
#print axioms ExactProfiles.Renewal.renewal_from_tail
#print axioms ExactProfiles.place_corner
#print axioms ExactProfiles.peak_maximizer
