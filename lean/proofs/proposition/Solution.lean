import Mathlib.Data.Nat.Digits.Lemmas
import Target

private def dsum4 (n : ℕ) : ℕ :=
  n % 10 + (n / 10) % 10 + (n / 100) % 10 + (n / 1000) % 10

private lemma digits_sum_step (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h : n = 0
  · subst h; simp
  · rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]

private lemma dsum4_eq_digits_sum (n : ℕ) (hn : n < 10000) :
    dsum4 n = (Nat.digits 10 n).sum := by
  have h1 := digits_sum_step n
  have h2 := digits_sum_step (n / 10)
  have h3 := digits_sum_step (n / 100)
  have h4 := digits_sum_step (n / 1000)
  have hd2 : n / 10 / 10 = n / 100 := by omega
  have hd3 : n / 100 / 10 = n / 1000 := by omega
  have hd4 : n / 1000 / 10 = 0 := by omega
  rw [hd2] at h2
  rw [hd3] at h3
  rw [hd4, Nat.digits_zero, List.sum_nil, Nat.add_zero] at h4
  unfold dsum4
  omega

private lemma precedingDigitTotal_zero : precedingDigitTotal 0 = 0 := rfl

private lemma precedingDigitTotal_succ (k : ℕ) (hk : k < 10000) :
    precedingDigitTotal (k + 1) = precedingDigitTotal k + dsum4 k := by
  unfold precedingDigitTotal
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [dsum4_eq_digits_sum k hk]

private def checkOne (k acc : ℕ) (rem : List ℕ) : Option (ℕ × List ℕ) :=
  let isDiv := decide (1 ≤ k) && (acc % k == 0)
  match rem with
  | r :: rs =>
    if k == r then
      if isDiv then some (acc + dsum4 k, rs) else none
    else
      if !isDiv then some (acc + dsum4 k, r :: rs) else none
  | [] =>
    if !isDiv then some (acc + dsum4 k, []) else none

private def checkRange : ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _, acc, rem => some (acc, rem)
  | m + 1, k, acc, rem =>
    match checkOne k acc rem with
    | none => none
    | some (acc', rem') => checkRange m (k + 1) acc' rem'

private def checkBlocks : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _, _, acc, rem => some (acc, rem)
  | b + 1, s, k, acc, rem =>
    match checkRange s k acc rem with
    | none => none
    | some (acc', rem') => checkBlocks b s (k + s) acc' rem'

private lemma checkOne_sound {k acc acc' : ℕ} {rem rem' : List ℕ}
    (hk : k < 10000)
    (hacc : acc = precedingDigitTotal k)
    (hpw : rem.Pairwise (· < ·))
    (hle : ∀ y ∈ rem, k ≤ y)
    (hres : checkOne k acc rem = some (acc', rem')) :
    acc' = precedingDigitTotal (k + 1) ∧
    rem'.Pairwise (· < ·) ∧
    (∀ y ∈ rem', k + 1 ≤ y) ∧
    (dividesDigitTotal k ↔ k ∈ rem) ∧
    (∀ x, k + 1 ≤ x → (x ∈ rem ↔ x ∈ rem')) := by
  unfold checkOne at hres
  have hdiv : (decide (1 ≤ k) && (acc % k == 0)) = true ↔ dividesDigitTotal k := by
    simp [dividesDigitTotal, hacc, Nat.dvd_iff_mod_eq_zero]
  cases rem with
  | nil =>
    simp only [Bool.not_eq_true'] at hres
    split at hres
    · next hfalse =>
      injection hres with hpair
      have ha : acc' = acc + dsum4 k := congrArg Prod.fst hpair.symm
      have hr : rem' = [] := congrArg Prod.snd hpair.symm
      subst hr
      refine ⟨?_, List.Pairwise.nil, by simp, ?_, by intro x _; rfl⟩
      · rw [ha, hacc, precedingDigitTotal_succ k hk]
      · constructor
        · intro hd
          have ht := hdiv.mpr hd
          simp [ht] at hfalse
        · intro hmem; simp at hmem
    · simp at hres
  | cons r rs =>
    simp only at hres
    have hpw_cons := List.pairwise_cons.mp hpw
    split at hres
    · next heq =>
      have hkr : k = r := beq_iff_eq.mp heq
      split at hres
      · next htrue =>
        injection hres with hpair
        have ha : acc' = acc + dsum4 k := congrArg Prod.fst hpair.symm
        have hr : rem' = rs := congrArg Prod.snd hpair.symm
        subst hr
        refine ⟨?_, hpw_cons.2, ?_, ?_, ?_⟩
        · rw [ha, hacc, precedingDigitTotal_succ k hk]
        · intro y hy
          have := hpw_cons.1 y hy
          omega
        · constructor
          · intro _; simp [hkr]
          · intro _; exact hdiv.mp htrue
        · intro x hx
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hx')
            · omega
            · exact hx'
          · exact Or.inr
      · simp at hres
    · next hne =>
      have hkr : k ≠ r := fun h => hne (beq_iff_eq.mpr h)
      have hkr_le : k ≤ r := hle r (by simp)
      split at hres
      · next hfalse =>
        injection hres with hpair
        have ha : acc' = acc + dsum4 k := congrArg Prod.fst hpair.symm
        have hr : rem' = r :: rs := congrArg Prod.snd hpair.symm
        subst hr
        refine ⟨?_, hpw, ?_, ?_, fun _ _ => Iff.rfl⟩
        · rw [ha, hacc, precedingDigitTotal_succ k hk]
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · have := hpw_cons.1 y hy'
            omega
        · constructor
          · intro hd
            have ht := hdiv.mpr hd
            simp [ht] at hfalse
          · intro hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact absurd rfl hkr
            · have := hpw_cons.1 k hmem'
              omega
      · simp at hres

private lemma checkRange_sound :
    ∀ (m k acc acc' : ℕ) (rem rem' : List ℕ),
      k + m ≤ 10000 →
      acc = precedingDigitTotal k →
      rem.Pairwise (· < ·) →
      (∀ y ∈ rem, k ≤ y) →
      checkRange m k acc rem = some (acc', rem') →
      acc' = precedingDigitTotal (k + m) ∧
      rem'.Pairwise (· < ·) ∧
      (∀ y ∈ rem', k + m ≤ y) ∧
      (∀ x, k ≤ x → x < k + m → (dividesDigitTotal x ↔ x ∈ rem)) ∧
      (∀ x, k + m ≤ x → (x ∈ rem ↔ x ∈ rem'))
  | 0, k, acc, acc', rem, rem', _, hacc, hpw, hle, hres => by
    unfold checkRange at hres
    injection hres with hpair
    have ha : acc' = acc := congrArg Prod.fst hpair.symm
    have hr : rem' = rem := congrArg Prod.snd hpair.symm
    subst hr
    refine ⟨by rw [ha, hacc, Nat.add_zero], hpw, by simpa using hle, ?_, fun _ _ => Iff.rfl⟩
    intro x hx1 hx2; omega
  | m + 1, k, acc, acc', rem, rem', hkm, hacc, hpw, hle, hres => by
    unfold checkRange at hres
    cases h1 : checkOne k acc rem with
    | none => rw [h1] at hres; simp at hres
    | some p =>
      rcases p with ⟨acc1, rem1⟩
      rw [h1] at hres
      have ⟨ha1, hpw1, hle1, hdiv1, hmem1⟩ := checkOne_sound (by omega) hacc hpw hle h1
      have ⟨ha2, hpw2, hle2, hdiv2, hmem2⟩ :=
        checkRange_sound m (k + 1) acc1 acc' rem1 rem' (by omega) ha1 hpw1 hle1 hres
      have hadd : k + 1 + m = k + (m + 1) := by omega
      rw [hadd] at ha2 hle2 hdiv2 hmem2
      refine ⟨ha2, hpw2, hle2, ?_, ?_⟩
      · intro x hxk hxlt
        by_cases hxeq : x = k
        · subst hxeq; exact hdiv1
        · rw [hmem1 x (by omega)]
          exact hdiv2 x (by omega) hxlt
      · intro x hx
        rw [hmem1 x (by omega), hmem2 x hx]

private lemma checkBlocks_sound :
    ∀ (b s k acc acc' : ℕ) (rem rem' : List ℕ),
      k + b * s ≤ 10000 →
      acc = precedingDigitTotal k →
      rem.Pairwise (· < ·) →
      (∀ y ∈ rem, k ≤ y) →
      checkBlocks b s k acc rem = some (acc', rem') →
      ∀ x, k ≤ x → x < k + b * s → (dividesDigitTotal x ↔ x ∈ rem)
  | 0, s, k, acc, acc', rem, rem', _, _, _, _, _ => by
    intro x hx1 hx2; simp at hx2; omega
  | b + 1, s, k, acc, acc', rem, rem', hkb, hacc, hpw, hle, hres => by
    unfold checkBlocks at hres
    cases h1 : checkRange s k acc rem with
    | none => rw [h1] at hres; simp at hres
    | some p =>
      rcases p with ⟨acc1, rem1⟩
      rw [h1] at hres
      have hmul : (b + 1) * s = s + b * s := by rw [Nat.add_mul, Nat.one_mul]; omega
      have ⟨ha1, hpw1, hle1, hdiv1, hmem1⟩ :=
        checkRange_sound s k acc acc1 rem rem1 (by omega) hacc hpw hle h1
      have hdiv2 :=
        checkBlocks_sound b s (k + s) acc1 acc' rem1 rem' (by omega) ha1 hpw1 hle1 hres
      intro x hxk hxlt
      by_cases hx1 : x < k + s
      · exact hdiv1 x hxk hx1
      · rw [hmem1 x (by omega)]
        exact hdiv2 x (by omega) (by omega)

private lemma initialDivisors_pairwise : initialDivisors.Pairwise (· < ·) := by
  decide

private lemma check_all_ok :
    (checkBlocks 101 81 0 0 initialDivisors).isSome = true := by
  decide

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  have hsome := check_all_ok
  cases hres : checkBlocks 101 81 0 0 initialDivisors with
  | none => rw [hres] at hsome; simp at hsome
  | some p =>
    rcases p with ⟨acc', rem'⟩
    exact checkBlocks_sound 101 81 0 0 acc' initialDivisors rem'
      (by omega) precedingDigitTotal_zero
      initialDivisors_pairwise (fun _ _ => Nat.zero_le _) hres
      k (Nat.zero_le _) (by omega)
