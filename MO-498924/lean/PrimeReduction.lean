import Mathlib

namespace MO498924PrimePairs

def Target (m n : ℕ) : Prop :=
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤
              |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

theorem of_dvd {p q m n : ℕ} (hp : p ∣ m) (hq : q ∣ n)
    (hn : 0 < n) (h : Target p q) : Target m n := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have hb : 0 < b := by
    by_contra! hb
    have : b = 0 := by omega
    simp [this] at hn
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨η, hη, h⟩ := h
  refine ⟨(b : ℝ) * η, ?_, ?_⟩
  · push_cast
    calc
      (b : ℝ) * η < (b : ℝ) * (2 * (q : ℝ)) := mul_lt_mul_of_pos_left hη hbR
      _ = _ := by ring
  · intro α hα hdeg ε hε
    obtain ⟨c, hc, hbound⟩ := h α hα hdeg (ε / (b : ℝ)) (div_pos hε hbR)
    refine ⟨c, hc, ?_⟩
    intro x y hy
    have hyR : (0 : ℝ) < y := by exact_mod_cast hy
    have H := hbound (x ^ a) (y ^ b) (pow_pos hy b)
    push_cast at H
    have hpow : Real.rpow ((y : ℝ) ^ b) (η + ε / (b : ℝ)) =
        Real.rpow (y : ℝ) ((b : ℝ) * (η + ε / (b : ℝ))) :=
      (Real.rpow_natCast_mul hyR.le b (η + ε / (b : ℝ))).symm
    rw [hpow] at H
    have he : (b : ℝ) * (η + ε / (b : ℝ)) = (b : ℝ) * η + ε := by
      field_simp
    simp only [he, ← pow_mul, Nat.mul_comm a p, Nat.mul_comm b q] at H
    exact H

theorem sufficient_distinct_primes
    (h : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Target p q)
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : Nat.Coprime m n) :
    Target m n := by
  let p := m.minFac
  let q := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hpq : p ≠ q := by
    intro he
    have h1 : p ∣ 1 := hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm (he ▸ hqn)
    exact hp.not_dvd_one h1
  exact of_dvd hpm hqn (by omega) (h p q hp hq hpq)

end MO498924PrimePairs
#print axioms MO498924PrimePairs.sufficient_distinct_primes


namespace MO498924PrimePairs

theorem reciprocal_normalization {α : ℝ} (hp : 0 < α) (hi : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, 0 < d ∧ 0 < (d : ℝ)^n / α ∧
      IsIntegral ℤ ((d : ℝ)^n / α) ∧
      2 ≤ (minpoly ℚ ((d : ℝ)^n / α)).natDegree := by
  let d := Algebra.natDenominator α⁻¹
  have hdn : 0 < d := Nat.pos_of_ne_zero hi.isAlgebraic.inv.natDenominator_ne_zero
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdn
  have h₁ : IsIntegral ℤ ((d : ℝ) / α) := by
    simpa [nsmul_eq_mul, div_eq_mul_inv, d] using Algebra.isIntegral_natDenominator_smul α⁻¹
  have h₂ : IsIntegral ℤ ((d : ℝ) ^ (n-1)) := by
    apply IsIntegral.pow
    have := isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (d : ℤ))
    simpa using this
  have he : (d : ℝ)^n / α = (d : ℝ)^(n-1) * ((d : ℝ) / α) := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
    ring
  have hI : IsIntegral ℤ ((d : ℝ)^n / α) := he ▸ h₂.mul h₁
  refine ⟨d, hdn, by positivity, hI, ?_⟩
  have hαq : IsIntegral ℚ α := hi.tower_top
  have hβq : IsIntegral ℚ ((d : ℝ)^n / α) := hI.tower_top
  rw [minpoly.two_le_natDegree_iff hβq]
  rintro ⟨q, hq⟩
  change (q : ℝ) = (d : ℝ)^n / α at hq
  have hqpos : 0 < (q : ℝ) := hq ▸ div_pos (pow_pos hdR n) hp
  have ha : (↑(((d : ℚ)^n) / q) : ℝ) = α := by
    push_cast
    rw [hq]
    field_simp
  exact (minpoly.two_le_natDegree_iff hαq).mp hd ⟨_, ha⟩

end MO498924PrimePairs
#print axioms MO498924PrimePairs.reciprocal_normalization


namespace MO498924PrimePairs

theorem swapped {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Target n m) : Target m n := by
  obtain ⟨η, hη, hh⟩ := h
  let eta0 := max η 0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heta0 : eta0 < 2 * (m : ℝ) := max_lt hη (by positivity)
  have hnonneg : (0 : ℝ) ≤ eta0 := le_max_right _ _
  refine ⟨(n : ℝ) / m * eta0, ?_, ?_⟩
  · calc
      (n : ℝ) / m * eta0 < (n : ℝ) / m * (2 * (m : ℝ)) :=
        mul_lt_mul_of_pos_left heta0 (by positivity)
      _ = _ := by field_simp
  intro a hai had ε hε
  have haq : IsIntegral ℚ a := hai.tower_top
  have hna := (minpoly.two_le_natDegree_iff haq).mp had
  have ha0 : a ≠ 0 := by
    intro ha0
    exact hna ⟨0, by simp [ha0]⟩
  let α := |a|
  have ha : 0 < α := abs_pos.mpr ha0
  have hai' : IsIntegral ℤ α := by
    rcases le_total 0 a with h | h
    · simpa [α, abs_of_nonneg h] using hai
    · simpa [α, abs_of_nonpos h] using hai.neg
  have had' : 2 ≤ (minpoly ℚ α).natDegree := by
    apply (minpoly.two_le_natDegree_iff hai'.tower_top).mpr
    rintro ⟨u, hu⟩
    change (u : ℝ) = |a| at hu
    rcases le_total 0 a with h | h
    · exact hna ⟨u, by simpa [abs_of_nonneg h] using hu⟩
    · refine hna ⟨-u, ?_⟩
      change ((-u : ℚ) : ℝ) = a
      rw [Rat.cast_neg, hu, abs_of_nonpos h, neg_neg]
  obtain ⟨d, hd, _, hbi, hbd⟩ := reciprocal_normalization ha hai' had' n hn
  let e := ε * (m : ℝ) / n
  let t := eta0 + e
  have he : 0 < e := by dsimp [e]; positivity
  have ht : 0 < t := add_pos_of_nonneg_of_pos hnonneg he
  obtain ⟨C, hC, hbound⟩ := hh _ hbi hbd e he
  let K := Real.rpow (2 * α) (t / (m : ℝ))
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let D := (d : ℝ)^n
  have hD : 0 < D := by dsimp [D]; positivity
  let E := (n : ℝ) / m * eta0 + ε
  have hE : E = (n : ℝ) * (t / (m : ℝ)) := by
    dsimp [E, t, e]
    field_simp
  let L := C * (α * (α / 2)) / (D * K)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min (α / 2) L, lt_min (by positivity) hL, ?_⟩
  intro x y hy
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  let r := ((|x| : ℤ) : ℝ)^m / (y : ℝ)^n
  have hr : r = |(x : ℝ)^m / (y : ℝ)^n| := by
    dsimp [r]
    rw [Int.cast_abs, abs_div, abs_pow, abs_of_pos (pow_pos hyR n)]
  refine le_trans ?_ (by simpa [α, hr] using abs_abs_sub_abs_le_abs_sub a ((x : ℝ)^m / (y : ℝ)^n))
  rw [← hr]
  change min (α / 2) L / Real.rpow (y : ℝ) E ≤ |α - r|
  have hY : 0 < Real.rpow (y : ℝ) E := Real.rpow_pos_of_pos hyR _
  by_cases hfar : α / 2 ≤ |α-r|
  · have h1 : 1 ≤ Real.rpow (y : ℝ) E := by
      apply Real.one_le_rpow hy1
      rw [hE]
      positivity
    exact le_trans ((div_le_iff₀ hY).mpr ((min_le_left _ _).trans (by nlinarith))) hfar
  · have hab := abs_lt.mp (lt_of_not_ge hfar)
    have hrP : 0 < r := by linarith [hab.2]
    have hrlo : α / 2 ≤ r := by linarith [hab.2]
    have hrhi : r ≤ 2 * α := by linarith [hab.1]
    have hx : 0 < |x| := by
      by_contra! h
      have hx0 : |x| = 0 := le_antisymm h (abs_nonneg _)
      have : r = 0 := by simp [r, hx0, Nat.ne_of_gt hm]
      linarith
    have hxR : (0 : ℝ) < ((|x| : ℤ) : ℝ) := by exact_mod_cast hx
    have hx1 : (1 : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ |x| by omega)
    have H := hbound ((d : ℤ) * y) |x| hx
    push_cast at H
    rw [← Int.cast_abs] at H
    have hden : Real.rpow ((|x| : ℤ) : ℝ) (η + e) ≤
        Real.rpow ((|x| : ℤ) : ℝ) t :=
      Real.rpow_le_rpow_of_exponent_le hx1 (add_le_add_left (le_max_left η 0) _)
    have hCden : C / Real.rpow ((|x| : ℤ) : ℝ) t ≤ C / Real.rpow ((|x| : ℤ) : ℝ) (η + e) :=
      div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hxR _) hden
    have H' := hCden.trans H
    have hq : ((d : ℝ) * (y : ℝ))^n / ((|x| : ℤ) : ℝ)^m = D/r := by
      simp only [D, r, mul_pow]
      field_simp
    rw [hq] at H'
    have hdiff : ((d : ℝ)^n / α - D/r) = (D/(α*r)) * (r - α) := by
      change D/α-D/r = _
      field_simp
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < D/(α*r)), abs_sub_comm r α] at H'
    have hRden : Real.rpow ((|x| : ℤ) : ℝ) t ≤ K * Real.rpow (y : ℝ) E := by
      have hpow : ((|x| : ℤ) : ℝ)^m = r * (y : ℝ)^n := by
        dsimp [r]
        field_simp
      have hmexp : (m : ℝ) * (t / (m : ℝ)) = t := by field_simp
      have hri : Real.rpow r (t / (m : ℝ)) ≤ K :=
        Real.rpow_le_rpow hrP.le hrhi (by positivity)
      have hxn : Real.rpow (((|x| : ℤ) : ℝ)^m) (t / (m : ℝ)) =
          Real.rpow ((|x| : ℤ) : ℝ) t := by
        have h₀ : Real.rpow (((|x| : ℤ) : ℝ)^m) (t / (m : ℝ)) =
            Real.rpow ((|x| : ℤ) : ℝ) ((m : ℝ)*(t / (m : ℝ))) :=
          (Real.rpow_natCast_mul hxR.le m (t / (m : ℝ))).symm
        rwa [hmexp] at h₀
      have hyn : Real.rpow ((y : ℝ)^n) (t / (m : ℝ)) = Real.rpow (y : ℝ) E := by
        rw [hE]
        exact (Real.rpow_natCast_mul hyR.le n (t / (m : ℝ))).symm
      have hmul : Real.rpow (r * (y : ℝ)^n) (t / (m : ℝ)) =
          Real.rpow r (t / (m : ℝ)) * Real.rpow ((y : ℝ)^n) (t / (m : ℝ)) :=
        Real.mul_rpow hrP.le (pow_nonneg hyR.le n)
      rw [← hxn, hpow, hmul, hyn]
      exact mul_le_mul_of_nonneg_right hri hY.le
    have H'' := (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hxR _) hRden).trans H'
    have hAr : 0 < α*r := by positivity
    have hKY : 0 < K * Real.rpow (y : ℝ) E := mul_pos hK hY
    have H''' : (C / (K * Real.rpow (y : ℝ) E)) * (α*r) ≤ D * |α-r| := by
      apply (le_div_iff₀ hAr).mp
      simpa only [div_mul_eq_mul_div] using H''
    have hprod : C*(α*(α/2)) ≤ D * |α-r| *(K*Real.rpow (y : ℝ) E) := by
      have ht₁ := (div_mul_eq_mul_div C (K * Real.rpow (y : ℝ) E) (α*r))
      rw [ht₁] at H'''
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrlo ha.le) hC.le).trans
        ((div_le_iff₀ hKY).mp H''')
    apply (div_le_iff₀ hY).mpr
    refine (min_le_right _ _).trans ?_
    dsimp [L]
    apply (div_le_iff₀ (mul_pos hD hK)).mpr
    change C * (α * (α / 2)) ≤ |α-r| * Real.rpow (y : ℝ) E * (D*K)
    exact hprod.trans_eq (by ring)

theorem sufficient_ordered_primes
    (h : ∀ p q : ℕ, p.Prime → q.Prime → p < q → Target p q)
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : Nat.Coprime m n) :
    Target m n := by
  apply sufficient_distinct_primes _ m n hm hn hmn
  intro p q hp hq hpq
  rcases lt_or_gt_of_ne hpq with hl | hl
  · exact h p q hp hq hl
  · exact swapped hp.pos hq.pos (h q p hq hp hl)

end MO498924PrimePairs
#print axioms MO498924PrimePairs.sufficient_ordered_primes

