import SidonTransfer.Allocation
import SidonTransfer.Density

noncomputable section
open Finset Filter Topology
namespace SidonTransfer.Transfer
open Density
/-- Dyadic source cutoff at the smallest later attaining maximum. -/
def Y (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0)) (j : ℕ) :=
  peak (ratio_nonneg X) hl (2^j)
lemma Y_ge (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0)) (j : ℕ) :
    2^j ≤ Y X hl j := (peak_spec _ _ _).1
lemma Y_pos (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0)) (j : ℕ) :
    0 < Y X hl j := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^j) (Y_ge X hl j)
lemma Y_mono (X : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0)) : Monotone (Y X hl) := by
  intro i j h; apply peak_mono; exact Nat.pow_le_pow_right (by omega) h

/-- The accumulated real mass for selected shells, before rounding once. -/
def quotaMass (w D : ℕ → ℝ) (s : ℕ → ℕ) (J : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ range n, (if i ∈ J then w i*(s i)*D i/32 else 0)

lemma quota_zero (w D : ℕ → ℝ) (s : ℕ → ℕ) (J : Set ℕ) :
    quotaMass w D s J 0 = 0 := by simp [quotaMass]

lemma quota_succ (w D : ℕ → ℝ) (s : ℕ → ℕ) (J : Set ℕ) (n : ℕ) [Decidable (n∈J)] :
    quotaMass w D s J (n+1) = quotaMass w D s J n +
      (if n ∈ J then w n*(s n)*D n/32 else 0) := by classical simp [quotaMass,sum_range_succ]

lemma quota_mono {w D : ℕ → ℝ} (hw : ∀i,0 ≤ w i) (hD : ∀i,0 ≤ D i) (s : ℕ → ℕ)
    (J : Set ℕ) : Monotone (quotaMass w D s J) := by
  classical
  apply monotone_nat_of_le_succ
  intro n; rw [quota_succ]; apply le_add_of_nonneg_right; split
  · exact div_nonneg (mul_nonneg (mul_nonneg (hw n) (by positivity)) (hD n)) (by norm_num)
  · exact le_rfl

lemma quota_nonneg {w D : ℕ → ℝ} (hw : ∀i,0 ≤ w i) (hD : ∀i,0 ≤ D i) (s : ℕ → ℕ)
    (J : Set ℕ) (n : ℕ) : 0 ≤ quotaMass w D s J n :=
  (quota_zero w D s J) ▸ quota_mono hw hD s J (Nat.zero_le n)

lemma mass_fits (X S : Set ℤ) (hl : Tendsto (ratio X) atTop (𝓝 0))
    {w : ℕ → ℝ} (hw : ∀i, 0 ≤ w i) (hwcap : ∀n, ∑ i ∈ range n,w i ≤ 1/16)
    (J : Set ℕ) (n : ℕ) :
    let A := fun i => initial X (Y X hl i)
    let D := fun i => ratio X (Y X hl i)
    let s := fun i => (shell S i).card
    2 * ⌊quotaMass w D s J n⌋₊ ≤ (A n).card := by
  classical
  dsimp only
  let C := ((initial X (Y X hl n)).card:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have bound (i : ℕ) (hi : i ∈ range n) :
      ((shell S i).card:ℝ) * ratio X (Y X hl i) ≤ C := by
    have hij := Y_mono X hl (Finset.mem_range.mp hi).le
    have hcnt := card_le_card (initial_mono X hij)
    apply le_trans _ (by dsimp [C]; exact_mod_cast hcnt : ((initial X (Y X hl i)).card:ℝ) ≤ C)
    unfold ratio
    have hy : (0:ℝ) < Y X hl i := by exact_mod_cast Y_pos X hl i
    rw [← mul_div_assoc,div_le_iff₀ hy,mul_comm _ (Y X hl i : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (shell_card_le S i).trans (Y_ge X hl i)) (by positivity)
  have cq : quotaMass w (fun i => ratio X (Y X hl i)) (fun i => (shell S i).card) J n ≤ C/2 := by
    unfold quotaMass
    calc
      _ ≤ ∑ i ∈ range n, w i*C := by
        apply sum_le_sum; intro i hi; split
        · have h := mul_le_mul_of_nonneg_left (bound i hi) (hw i)
          have h' : 0 ≤ w i*C := mul_nonneg (hw i) hC
          nlinarith
        · exact mul_nonneg (hw i) hC
      _ = (∑ i ∈ range n,w i)*C := by rw [Finset.sum_mul]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hwcap n) hC]
  have hn := Nat.floor_le (quota_nonneg hw (fun i => ratio_nonneg X (Y X hl i)) (fun i => (shell S i).card) J n)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  change 2*(⌊quotaMass w (fun i => ratio X (Y X hl i)) (fun i => (shell S i).card) J n⌋₊:ℝ) ≤ C
  linarith


/-- Concrete shell assembly.  All fields are now instantiated on the given
Sidon source and target, not an abstract oracle giving translations or quotas. -/
theorem selected_pieces (X S : Set ℤ) (hX : Sidon (fun a : X => a.1))
    (hl : Tendsto (ratio X) atTop (𝓝 0)) (r : ℝ) (hr : 1<r) :
    let s := fun j => (shell S j).card
    let D := fun j => ratio X (Y X hl j)
    let w := Weights.w r
    ∃ N : ℕ, let J := {j | j ∈ Set.range (Separated.target s) ∧ N≤j ∧ (j+1)^6 ≤ s j}
      ∃ (P : ℕ → Finset ℤ) (t : ℕ → ℤ),
        (∀ j a, a∈P j → a∈X ∧ a+t j ∈ shell S j) ∧
        (∀ n, ∑ j ∈ Finset.range n,(P j).card = ⌊quotaMass w D s J n⌋₊) ∧
        Sidon (fun v : {na : ℕ × ℤ // na.2 ∈ P na.1} => v.1.2+t v.1.1) := by
  classical
  let s (j : ℕ) := (shell S j).card
  let D (j : ℕ) := ratio X (Y X hl j)
  let w := Weights.w r
  obtain ⟨hw,hm,hs⟩ := Weights.normalized hr
  have wm (j : ℕ) : 0 < w j := hw j
  obtain ⟨_,coord,wd,apart⟩ := Affine.stripe_data hw hm hs
  obtain ⟨z,hz⟩ := Affine.weighted_shells r hr (shell S)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  refine ⟨N,?_⟩
  let J := {j | j ∈ Set.range (Separated.target s) ∧ N≤j ∧ (j+1)^6 ≤ s j}
  let U (j : ℕ) := if j∈J then Affine.selected (shell S j) (Affine.stripe w j) z else ∅
  let A (j : ℕ) := initial X (Y X hl j)
  let V (j : ℕ) := Finset.Ico (-(Y X hl j:ℤ)) (2*(Y X hl j:ℤ))
  let q := quotaMass w D s J
  let K (j : ℕ) := ⌊q j⌋₊
  have sU {j : ℕ} {u : ℤ} (h : u∈U j) : j∈J ∧ u∈shell S j ∧
      Affine.phase u z ∈ Affine.stripe w j := by
    by_cases hj : j∈J
    · simpa [U,hj,Affine.selected] using h
    · simp [U,hj] at h
  have huc {j : ℕ} (h : j∈J) : s j *w j/2 ≤ ((U j).card:ℝ) := by
    simpa [U,h,w,s] using hN j h.2.1 h.2.2
  have hqn (n : ℕ) : 0 ≤ q n :=
    quota_nonneg (fun i => (wm i).le) (fun i => ratio_nonneg X (Y X hl i)) s J n
  have hKm : Monotone K := (fun _ _ h => Nat.floor_le_floor
    (quota_mono (fun i => (wm i).le) (fun i => ratio_nonneg X (Y X hl i)) s J h))
  have hv (n : ℕ) : ((V n).card:ℝ) ≤ 3*(Y X hl n:ℕ) := by
    dsimp [V]; rw [Int.card_Ico]
    have a : (2*(Y X hl n:ℤ)- -(Y X hl n:ℤ)).toNat = 3*Y X hl n := by omega
    rw [a]; norm_num
  have budget (n : ℕ) (hinc : K n<K (n+1)) :
      (V n).card * (K (n+1)-K n-1) < ((A n).card-K n) * (U n).card := by
    have hj : n∈J := by
      by_contra h
      have e : q (n+1)=q n := by dsimp only [q]; rw [quota_succ,if_neg h,add_zero]
      change ⌊q n⌋₊ < ⌊q (n+1)⌋₊ at hinc
      rw [e] at hinc; omega
    have e : q (n+1)=q n+w n*s n*D n/32 := by dsimp only [q]; rw [quota_succ,if_pos hj]
    have dpos := ratio_nonneg X (Y X hl n)
    have wi := wm n
    have inc := floor_increment (hqn n)
      (show 0 ≤ w n*s n*D n/32 by exact div_nonneg (mul_nonneg (mul_nonneg wi.le (by positivity)) dpos) (by norm_num))
      (by rw [←e]; exact hinc)
    apply shell_budget (Y:=Y X hl n) (W:=w n*s n) (by exact_mod_cast Y_pos X hl n)
      (by positivity) (mass_fits X S hl (fun i => (wm i).le) hs J n) (hv n)
      (by
        calc w n * s n = 2 * ((s n:ℝ)*w n/2) := by ring
             _ ≤ 2*((U n).card:ℝ) := mul_le_mul_of_nonneg_left (huc hj) (by norm_num)
             _ ≤ 4*((U n).card:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    change ((⌊q (n+1)⌋₊-⌊q n⌋₊-1 : ℕ):ℝ) < _
    rw [e]
    convert inc using 1
    dsimp [A,D,ratio]
    ring
  obtain ⟨P,t,hp,hcount,hsidon⟩ := quota_sidon X hX A U V K
    (fun _ _ ha => (mem_prefix.mp ha).2.2) (by simp [K,q,quotaMass]) hKm
    (by
      intro j a ha u hu
      obtain ⟨al,au,_⟩ := mem_prefix.mp ha
      obtain ⟨ul,uu,_⟩ := mem_shell.mp (sU hu).2.1
      have hY : (2:ℤ)^j ≤ Y X hl j := by exact_mod_cast Y_ge X hl j
      change u-a ∈ Finset.Ico _ _
      apply Finset.mem_Ico.mpr
      rw [pow_succ] at uu
      have hp2 : (0:ℤ)<2^j := by positivity
      omega) budget z (fun u => Affine.coord (Affine.phase u z)) w
    (fun _ _ hu => le_trans (by positivity) (mem_shell.mp (sU hu).2.1).1)
    (by
      intro i j a b ha hb hij
      obtain ⟨m,hm'⟩ := (sU ha).1.1
      obtain ⟨n,hn'⟩ := (sU hb).1.1
      have gap : i+2 ≤ j := by subst i; subst j; exact Separated.target_gap s hij
      have lb := (mem_shell.mp (sU hb).2.1).1
      have ub := (mem_shell.mp (sU ha).2.1).2.1
      have hpow : (2:ℤ)^(i+2) ≤ 2^j := pow_le_pow_right₀ (by norm_num) gap
      rw [pow_succ (2:ℤ) (i+1)] at hpow
      omega)
    (fun _ _ _ => Affine.coord_rep _) (fun _ _ hu => coord _ _ (sU hu).2.2)
    (fun _ _ _ ha hb => wd _ _ _ (sU ha).2.2 (sU hb).2.2)
    (fun _ _ _ _ _ ha hb h h' => apart _ _ _ _ _ (sU ha).2.2 (sU hb).2.2 h h')
  exact ⟨P,t,fun j a ha => ⟨(mem_prefix.mp ((hp j).1 ha)).2.2,(sU ((hp j).2 a ha)).2.1⟩,
    hcount,hsidon⟩

/-- Package the globally Sidon indexed family as a single subset of the original
target, retaining its finite cumulative counts. -/
theorem image_set {X S : Set ℤ} {P : ℕ → Finset ℤ} {t : ℕ → ℤ}
    (hp : ∀ j a, a∈P j → a∈X ∧ a+t j ∈ shell S j)
    (hy : Sidon (fun v : {na : ℕ × ℤ // na.2 ∈ P na.1} => v.1.2+t v.1.1)) :
    ∃ B : Set ℤ, B ⊆ S ∧ Sidon (fun b : B => b.1) ∧
      ∀ n, ∑ i ∈ Finset.range n, (P i).card ≤ (initial B (2^n)).card := by
  classical
  let I := {na : ℕ × ℤ // na.2 ∈ P na.1}
  let y (v : I) := v.1.2+t v.1.1
  let B := Set.range y
  have inj : Function.Injective y := by
    intro a b h
    have e : y a+y a=y b+y b := by rw [h]
    exact (hy a a b b e).elim And.left And.left
  refine ⟨B,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact (mem_shell.mp ((hp _ _ v.property).2)).2.2
  · intro a b c d h
    obtain ⟨i,hi⟩ := a.property
    obtain ⟨j,hj⟩ := b.property
    obtain ⟨k,hk⟩ := c.property
    obtain ⟨l,hl⟩ := d.property
    have e : y i+y j=y k+y l := by rwa [hi,hj,hk,hl]
    rcases hy i j k l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨Subtype.ext (hi.symm.trans hk),Subtype.ext (hj.symm.trans hl)⟩
    · exact Or.inr ⟨Subtype.ext (hi.symm.trans hl),Subtype.ext (hj.symm.trans hk)⟩
  · intro n
    let T := (Finset.range n).sigma P
    have cv : T.card = ∑ i ∈ Finset.range n, (P i).card := Finset.card_sigma _ _
    rw [←cv]
    apply Finset.card_le_card_of_injOn (fun v : (Σ _ : ℕ, ℤ) => v.2 + t v.1)
    · intro v hv
      obtain ⟨hn,hm⟩ := Finset.mem_sigma.mp hv
      obtain ⟨ha,hb,_⟩ := mem_shell.mp (hp _ _ hm).2
      refine mem_prefix.mpr ⟨le_trans (one_le_pow₀ (by norm_num)) ha,?_,⟨⟨(v.1,v.2),hm⟩,rfl⟩⟩
      apply hb.le.trans
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < 2) (Finset.mem_range.mp hn))
    · intro a ha b hb he
      obtain ⟨_,hap⟩ := Finset.mem_sigma.mp ha
      obtain ⟨_,hbp⟩ := Finset.mem_sigma.mp hb
      have e : (⟨(a.1,a.2),hap⟩ : I) = ⟨(b.1,b.2),hbp⟩ := inj he
      obtain ⟨a₁,a₂⟩ := a; obtain ⟨b₁,b₂⟩ := b
      have he' := congrArg Subtype.val e
      change (a₁,a₂)=(b₁,b₂) at he'
      cases he'
      rfl

end SidonTransfer.Transfer
