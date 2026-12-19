import SidonTransfer.Transfer
noncomputable section
open Finset Filter Topology
namespace SidonTransfer.Transfer
open Density
lemma source_diff {X : Set ℤ} (hs : Sidon (fun a : X => a.1)) :
    ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  intro a ha b hb c hc d hd h
  rcases hs ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ h with e|e
  · exact Or.inl ⟨congrArg Subtype.val e.1,congrArg Subtype.val e.2⟩
  · exact Or.inr ⟨congrArg Subtype.val e.1,congrArg Subtype.val e.2⟩

/-- A geometric majorant suffices for the discarded small shells; choosing
3/4 in place of the optimal 1/√2 keeps the proof rational. -/
lemma decays {X : Set ℤ} (hs : Sidon (fun a : X => a.1))
    {n j : ℕ} (hn : 2^j ≤ n) : ratio X n ≤ 2*(3/4:ℝ)^j := by
  let a := (initial X n).card
  have d := diff_bound (source_diff hs) n
  have all : a ≤ n := by
    have ce := Finset.card_le_card (s:=initial X n) (t:=Finset.Icc (1:ℤ) n)
      (fun i hi => Finset.mem_Icc.mpr ⟨(mem_prefix.mp hi).1,(mem_prefix.mp hi).2.1⟩)
    simpa [a] using ce
  have hn0 : 0 < n := (Nat.two_pow_pos j).trans_le hn
  have ca : a*a ≤ 4*n := by change a*a-a ≤ 2*n+1 at d; omega
  have cr : (a:ℝ)*a ≤ 4*(n:ℝ) := by exact_mod_cast ca
  let q := (3/4:ℝ)^j
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h1 : (1:ℝ) ≤ (2:ℝ)^j*q^2 := by
    have h : (1:ℝ) ≤ (2*(3/4:ℝ)^2)^j := one_le_pow₀ (by norm_num)
    simpa [q,mul_pow,← pow_mul,Nat.mul_comm] using h
  have h2 : (1:ℝ) ≤ (n:ℝ)*q^2 := h1.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _))
  have hrn : (0:ℝ) < n := by exact_mod_cast hn0
  have ha : (a:ℝ)^2 ≤ (2*q*(n:ℝ))^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hrn.le]
  apply (div_le_iff₀ hrn).2
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 ha

def small (j : ℕ) : ℝ := (j+1:ℕ)^6 * (3/4:ℝ)^j
lemma small_nonneg (j : ℕ) : 0 ≤ small j := by unfold small; positivity
lemma small_sum : Summable small := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 6
    (r:=(3/4:ℝ)) (by norm_num [Real.norm_eq_abs]))
  have h' := h.mul_right (4/3 : ℝ)
  apply h'.congr
  intro n; simp [small,pow_succ]; ring

/-- The discarded targets either lie below the finite cutoff, or are
polynomially small in shells with geometrically decaying source density. -/
theorem discarded {X : Set ℤ} (hs : Sidon (fun a : X => a.1))
    (hl : Tendsto (ratio X) atTop (𝓝 0)) (s : ℕ → ℕ) (N : ℕ) :
    let D := fun i => ratio X (Y X hl i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ℕ),
      (∑ i ∈ F.filter (fun i => i<N ∨ s i < (i+1)^6), (s i:ℝ)*D i) ≤ C := by
  classical
  let D (i : ℕ) := ratio X (Y X hl i)
  let a (i : ℕ) := if i<N then (s i:ℝ)*D i else 0
  have ha (i : ℕ) : 0 ≤ a i := by
    unfold a; split
    · exact mul_nonneg (by positivity) (ratio_nonneg _ _)
    · exact le_rfl
  have haS : Summable a := summable_of_hasFiniteSupport (by
    apply Set.Finite.subset (Finset.range N).finite_toSet
    intro i hi; change i ∈ Finset.range N; rw [Finset.mem_range]; by_contra h
    exact hi (by simp [a,h]))
  let g (i : ℕ) := a i+2*small i
  have hg : Summable g := haS.add (small_sum.mul_left 2)
  have gp (i : ℕ) : 0 ≤ g i := by dsimp [g]; linarith [ha i,small_nonneg i]
  refine ⟨∑' i, g i, tsum_nonneg gp,?_⟩
  intro F
  apply le_trans _ (hg.sum_le_tsum (F.filter (fun i => i<N ∨ s i < (i+1)^6)) (fun i _ => gp i))
  apply Finset.sum_le_sum
  intro i hi
  by_cases he : i<N
  · dsimp [g,a,D]; rw [if_pos he]; linarith [small_nonneg i]
  · have ht := (Finset.mem_filter.mp hi).2.resolve_left he
    have e := decays hs (Y_ge X hl i)
    have hD : 0 ≤ D i := ratio_nonneg _ _
    calc
      _ ≤ (((i+1)^6:ℕ):ℝ) * D i := mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hD
      _ ≤ (((i+1)^6:ℕ):ℝ) * (2*(3/4:ℝ)^i) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = g i := by simp [g,a,he,small]; ring


theorem pref_cards (S : Set ℤ) (n x : ℕ) (hx : x < 2^n) :
    (initial S x).card ≤ ∑ i ∈ Finset.range n, (shell S i).card := by
  classical
  let L (j : ℕ) := (Finset.Ico 1 ((2:ℤ)^j)).filter (·∈S)
  have e (j : ℕ) : L (j+1) = L j ∪ shell S j := by
    ext b
    have h0 : (1:ℤ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have h1 : (2:ℤ)^j ≤ 2^(j+1) := by rw [pow_succ]; omega
    simp only [L,mem_filter,mem_Ico,mem_union,mem_shell]
    by_cases hs : b∈S <;> simp [hs]
    omega
  have le (j : ℕ) : (L j).card ≤ ∑ i ∈ Finset.range j, (shell S i).card := by
    induction j with
    | zero => simp [L]
    | succ j ih =>
      rw [e,Finset.sum_range_succ]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ih _)
  apply le_trans _ (le n)
  apply Finset.card_le_card
  intro b hb
  obtain ⟨h1,h2,h3⟩ := mem_prefix.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,h2.trans_lt (by exact_mod_cast hx)⟩,h3⟩

lemma density_anti (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0)) :
    Antitone (fun j => ratio X (Y X hl j)) := by
  intro i j hij
  apply (peak_spec (ratio_nonneg X) hl (2^i)).2
  exact (Nat.pow_le_pow_right (by omega) hij).trans (Y_ge X hl j)

theorem summed {X : Set ℤ} (hX : Sidon (fun a : X => a.1)) (S : Set ℤ)
    (hl : Tendsto (ratio X) atTop (𝓝 0)) {r : ℝ} (hr : 1 < r) (N : ℕ) :
    let s := fun j => (shell S j).card
    let D := fun j => ratio X (Y X hl j)
    let w := Weights.w r
    let J := {j | j ∈ Set.range (Separated.target s) ∧ N≤j ∧ (j+1)^6 ≤ s j}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x : ℕ, x<2^(n+1) →
        w (n+2)*D (n+2)*(initial S x).card ≤ 4*(32*quotaMass w D s J (n+3) + C) := by
  classical
  let s (j : ℕ) := (shell S j).card
  let D (j : ℕ) := ratio X (Y X hl j)
  let w := Weights.w r
  let J := {j | j ∈ Set.range (Separated.target s) ∧ N≤j ∧ (j+1)^6 ≤ s j}
  obtain ⟨hw,hm,hs⟩ := Weights.normalized hr
  obtain ⟨C,hC,hdis⟩ := discarded hX hl s N
  have hd (i : ℕ) : 0 ≤ D i := ratio_nonneg _ _
  have hda : Antitone D := density_anti X hl
  let g (i : ℕ) : ℝ := if i∈J then w i*(s i)*D i/32 else 0
  have gp (i : ℕ) : 0 ≤ g i := by
    dsimp [g]; split
    · exact div_nonneg (mul_nonneg (mul_nonneg (hw i).le (by positivity)) (hd _)) (by norm_num)
    · exact le_rfl
  refine ⟨C,hC,fun n x hx => ?_⟩
  let F := (range (n+1)).image (Separated.target s)
  have hF {i} (hi : i∈F) : i ∈ Set.range (Separated.target s) ∧ i≤n+2 := by
    obtain ⟨u,hm,rfl⟩ := mem_image.mp hi
    exact ⟨⟨u,rfl⟩,by have ht := (Separated.target_close s u).1; have hb := mem_range.mp hm; omega⟩
  have cov : (initial S x).card ≤ 4*∑ j ∈ F,s j :=
    (pref_cards S (n+1) x hx).trans (Separated.coverage s (range (n+1)))
  have ww : w (n+2) ≤ 1 := by
    have hh := hs (n+3)
    rw [show n+3=(n+2)+1 by omega,sum_range_succ] at hh
    have hn := Finset.sum_nonneg (s:=range (n+2)) (fun i _ => (hw i).le)
    change Weights.w r (n+2) ≤ 1; linarith
  let k := w (n+2)*D (n+2)
  have hk : 0 ≤ k := mul_nonneg (hw _).le (hd _)
  let bad (i : ℕ) := i<N ∨ s i < (i+1)^6
  have one (i : ℕ) (hi : i∈F) :
      k*(s i) ≤ 32*g i + (if bad i then (s i:ℝ)*D i else 0) := by
    obtain ⟨hrg,hle⟩ := hF hi
    have hdle := hda hle
    by_cases hbad : bad i
    · rw [if_pos hbad]
      have h1 : k ≤ D i := (mul_le_mul_of_nonneg_right ww (hd _)).trans (by simpa using hdle)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (s i))
      nlinarith [gp i]
    · have hj : i∈J := ⟨hrg,by dsimp [bad] at hbad; omega,by dsimp [bad] at hbad; omega⟩
      simp only [g,hj,if_pos,hbad,if_false,add_zero]
      have hk' : k ≤ w i*D i := mul_le_mul (hm hle) hdle (hd _) (hw i).le
      have h2 := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) (s i))
      nlinarith
  have hsums := sum_le_sum one
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hsums
  have eg : ∑ i ∈ F,g i ≤ quotaMass w D s J (n+3) := by
    have eq : quotaMass w D s J (n+3) = ∑ i ∈ range (n+3),g i := by
      unfold quotaMass
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i∈J <;> simp [g,he]
    rw [eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; apply mem_range.mpr; have := (hF hi).2; omega
    · exact fun i _ _ => gp i
  have bnd := hdis F
  change (∑ i ∈ F.filter bad, (s i:ℝ)*D i) ≤ C at bnd
  have hcr : ((initial S x).card:ℝ) ≤ 4*∑ i ∈ F,(s i:ℝ) := by exact_mod_cast cov
  have h := mul_le_mul_of_nonneg_left hcr hk
  rw [Finset.sum_filter] at bnd
  change k * _ ≤ 4*(32*quotaMass w D s J (n+3) + C)
  linarith only [h,hsums,eg,bnd]

end SidonTransfer.Transfer
