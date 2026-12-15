import OMAStatements.S_mo_498924
import MO498924_Denominator

open Polynomial UniqueFactorizationMonoid
namespace MO498924FixedLoss

/-- The exponent d-1 is fixed, and the lower bound is required only near the root. -/
def RadicalLossOne : Prop :=
  ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∃ C : ℝ, 0 < C ∧
    ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
      |α - (A : ℝ) / (B : ℝ)| < 1 →
      C * (B : ℝ) ^ ((minpoly ℤ α).natDegree - 1 : ℕ) ≤
        ((radical (A * B * (((minpoly ℤ α).scaleRoots B).eval A)).natAbs : ℕ) : ℝ)

private def AffineLossOne : Prop :=
  ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∃ C : ℝ, 0 < C ∧
    ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
      |α - (A : ℝ) / (B : ℝ)| < 1 →
      C ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
        ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ)


private theorem radical_bound (x : ℤ) (hx : x ≠ 0) :
    ((radical x.natAbs : ℕ) : ℝ) ≤ |(x : ℝ)| := by
  have hd : radical x.natAbs ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hx) radical_dvd_self
  have he : (x.natAbs : ℝ) = |(x : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← he]
  exact_mod_cast hd

private theorem numerator_bound (α x y : ℝ) (m n : ℕ)
    (hm : 2 ≤ m) (hy : 0 < y) (ht : |α - x ^ m / y ^ n| < 1) :
    |x| ≤ (|α| + 1) * y ^ ((n : ℝ) / m) := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have h : |x ^ m / y ^ n| ≤ |α| + 1 := by
    calc
      _ = |α - (α - x ^ m / y ^ n)| := by rw [sub_sub_cancel]
      _ ≤ |α| + |α - x ^ m / y ^ n| := abs_sub _ _
      _ ≤ _ := by gcongr
  rw [abs_div, abs_pow, abs_of_pos (pow_pos hy n)] at h
  have hc : |α| + 1 ≤ (|α| + 1) ^ m := by
    simpa using pow_le_pow_right₀ (show 1 ≤ |α| + 1 by simp) (show 1 ≤ m by omega)
  apply le_of_pow_le_pow_left₀ hm0 (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (y ^ ((n : ℝ) / m)),
    ← Real.rpow_mul hy.le, div_mul_cancel₀ _ hmR, Real.rpow_natCast]
  exact ((div_le_iff₀ (pow_pos hy n)).mp h).trans
    (mul_le_mul_of_nonneg_right hc (pow_pos hy n).le)

private lemma reduce_pair (A B : ℤ) (ha : A ≠ 0) (hb : 0 < B) :
    ∃ a b : ℤ, a ≠ 0 ∧ 0 < b ∧ Nat.Coprime a.natAbs b.natAbs ∧
      (a : ℝ) / b = (A : ℝ) / B ∧ a.natAbs ∣ A.natAbs ∧
      b.natAbs ∣ B.natAbs ∧ b ≤ B := by
  let q := Rat.divInt A B
  have hn : q.num ∣ A := Rat.num_dvd A hb.ne'
  have hd : (q.den : ℤ) ∣ B := Rat.den_dvd A B
  have hp : 0 < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  refine ⟨q.num, q.den, ?_, hp, ?_, ?_, Int.natAbs_dvd_natAbs.mpr hn,
    Int.natAbs_dvd_natAbs.mpr hd, ?_⟩
  · intro e
    rw [e, zero_dvd_iff] at hn
    exact ha hn
  · rw [Int.natAbs_natCast]
    exact q.reduced
  · rw [Int.cast_natCast, ← Rat.cast_def]
    exact Rat.cast_divInt_of_ne_zero A (Int.cast_ne_zero.mpr hb.ne')
  · have h := Nat.le_of_dvd (show 0 < B.natAbs by omega) (Int.natAbs_dvd_natAbs.mpr hd)
    omega

private lemma natRadCast_mono {x y : ℕ} (hd : x ∣ y) (hy : y ≠ 0) :
    ((radical x : ℕ) : ℝ) ≤ ((radical y : ℕ) : ℝ) := by
  have h : radical x ≤ radical y :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero) (radical_dvd_radical hd hy)
  exact_mod_cast h


lemma lift_bound (h : AffineLossOne) :
    ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
      ∃ c : ℝ, 0 < c ∧
        ∀ A B : ℤ, A ≠ 0 → 0 < B → |α - (A : ℝ) / (B : ℝ)| < 1 →
          c ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
            ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) := by
  intro α hi hd
  obtain ⟨c, hc, hmin⟩ := h α hi hd
  refine ⟨c, hc, ?_⟩
  intro A B ha hb hnear
  obtain ⟨a, b, ha', hb', cop, heq, da, db, hle⟩ := reduce_pair A B ha hb
  have low := hmin a b ha' hb' cop (by rw [heq]; exact hnear)
  rw [heq] at low
  have hA := natRadCast_mono da (Int.natAbs_pos.mpr ha).ne'
  have hB := natRadCast_mono db (Int.natAbs_pos.mpr hb.ne').ne'
  have hpow : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
  apply low.trans
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hB
      (by positivity) (by positivity)) hpow (by positivity) (by positivity)


private theorem main : AffineLossOne → OMA.R_mo_498924_R1.H2 → MO498924RegisteredTarget := by
  intro hform hroot m n hm hn hcop
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have heta : 1 + (n : ℝ) / m + n < 2 * (n : ℝ) := by
    by_cases h3 : 3 ≤ m
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
      have he : (n : ℝ) / m ≤ (n : ℝ) / 3 :=
        div_le_div_of_nonneg_left hn0.le (by norm_num) hm3
      linarith
    · have hm2 : m = 2 := by omega
      have hn3 : 3 ≤ n := by
        by_contra! h
        have hn2 : n = 2 := by omega
        simp [hm2, hn2, Nat.Coprime] at hcop
      have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      rw [hm2]
      push_cast
      linarith
  refine ⟨1 + (n : ℝ) / m + n, heta, ?_⟩
  intro α hi hd ε hε
  have ha : α ≠ 0 := by
    intro h
    rw [h, minpoly.zero, Polynomial.natDegree_X] at hd
    omega
  let P := (minpoly ℚ α).map (algebraMap ℚ ℝ)
  have hz : P.eval α = 0 := by
    unfold P
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ α
  obtain ⟨C, hC, hL⟩ := hroot P α hz
  obtain ⟨c, hc, hD⟩ := lift_bound hform α hi hd
  let K := C * (|α| + 1)
  have hK : 0 < K := by unfold K; positivity
  let u := min (min 1 |α|) (c / K)
  have hu : 0 < u := lt_min (lt_min zero_lt_one (abs_pos.mpr ha)) (by positivity)
  refine ⟨u, hu, ?_⟩
  intro x y hy
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hy0 : (0 : ℝ) < y := by linarith
  have hu1 : u ≤ min 1 |α| := min_le_left _ _
  have hu2 : u ≤ c / K := min_le_right _ _
  have hu3 : u / Real.rpow (y : ℝ) (1 + (n : ℝ) / m + n + ε) ≤ u :=
    div_le_self hu.le (Real.one_le_rpow hyR (by positivity))
  by_cases hx : x = 0
  · rw [hx, Int.cast_zero, zero_pow (by omega : m ≠ 0), zero_div, sub_zero]
    exact hu3.trans (hu1.trans (min_le_right _ _))
  let t : ℝ := (x : ℝ) ^ m / (y : ℝ) ^ n
  by_cases ht : |α - t| < 1
  · have h₀ := hD (x ^ m) (y ^ n) (pow_ne_zero _ hx) (pow_pos hy n)
        (by simpa only [Int.cast_pow] using ht)
    rw [Int.natAbs_pow, Int.natAbs_pow, radical_pow _ (by omega : m ≠ 0),
      radical_pow _ (by omega : n ≠ 0), Int.cast_pow, Int.cast_pow] at h₀
    have hb := (radical_bound x hx).trans (numerator_bound α x y m n hm hy0 ht)
    have hb' := radical_bound y hy.ne'
    rw [abs_of_pos hy0] at hb'
    have hLc := hL t ht
    have hfinal : c ≤ |α - t| * ((y : ℝ) ^ (1 + (n : ℝ) / m + n)) * K := by
      calc
        c ≤ |P.eval t| * ((radical x.natAbs : ℕ) : ℝ) * ((radical y.natAbs : ℕ) : ℝ) *
              (y : ℝ) ^ n := h₀
        _ ≤ C * |α - t| * ((|α| + 1) * (y : ℝ) ^ ((n : ℝ) / m)) * y *
              (y : ℝ) ^ n := by gcongr
        _ = _ := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_one, Real.rpow_natCast]
          unfold K
          ring
    have hmono := Real.rpow_le_rpow_of_exponent_le hyR
      (show 1 + (n : ℝ) / m + n ≤ 1 + (n : ℝ) / m + n + ε by linarith)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hy0 (1 + (n : ℝ) / m + n + ε))).mpr
      (hu2.trans (((div_le_iff₀ hK).mpr hfinal).trans
        (mul_le_mul_of_nonneg_left hmono (abs_nonneg _))))
  · exact hu3.trans ((hu1.trans (min_le_left _ _)).trans (le_of_not_gt ht))

private theorem affine (h : RadicalLossOne) : AffineLossOne := by
  intro α hα hd
  let P := minpoly ℤ α
  have hmap : P.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hα).symm
  have hP : P.Monic := minpoly.monic hα
  have hirr : Irreducible (minpoly ℚ α) :=
    minpoly.irreducible (hα.tower_top : IsIntegral ℚ α)
  have hdeg : (minpoly ℚ α).natDegree = P.natDegree := by
    rw [← hmap, hP.natDegree_map]
  obtain ⟨c, hc, hh⟩ := h α hα hd
  refine ⟨c, hc, ?_⟩
  intro A B hA hB hcop hnear
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let t : ℝ := (A : ℝ) / (B : ℝ)
  let v : ℤ := (P.scaleRoots B).eval A
  let w : ℝ := ((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval t
  have heval : (v : ℝ) = (B : ℝ) ^ P.natDegree * w := by
    have hmul : (B : ℝ) * t = (A : ℝ) := by
      dsimp [t]
      field_simp
    have hcast : (algebraMap ℤ ℝ) v =
        (P.scaleRoots B).eval₂ (algebraMap ℤ ℝ) (algebraMap ℤ ℝ A) := by
      simp [v]
    have hwEval : P.eval₂ (algebraMap ℤ ℝ) t = w := by
      dsimp [w]
      rw [← hmap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
      exact Polynomial.eval₂_eq_eval_map (algebraMap ℤ ℝ)
    calc
      (v : ℝ) = (P.scaleRoots B).eval₂ (algebraMap ℤ ℝ) (A : ℝ) := hcast
      _ = (P.scaleRoots B).eval₂ (algebraMap ℤ ℝ) ((B : ℝ) * t) := by rw [hmul]
      _ = (B : ℝ) ^ P.natDegree * w := by
        rw [← hwEval]
        exact Polynomial.scaleRoots_eval₂_mul (algebraMap ℤ ℝ) t B
  have hw : w ≠ 0 := by
    intro hz
    let q : ℚ := (A : ℚ) / (B : ℚ)
    have hq : (q : ℝ) = t := by simp [q, t]
    have hzq : (minpoly ℚ α).IsRoot q := by
      change (minpoly ℚ α).eval q = 0
      apply (Rat.cast_injective (α := ℝ))
      have hh : (((minpoly ℚ α).eval q : ℚ) : ℝ) = w := by
        simpa [hq, w, Polynomial.eval₂_eq_eval_map] using
          (Polynomial.hom_eval₂ (p := minpoly ℚ α)
            (RingHom.id ℚ) (algebraMap ℚ ℝ) q)
      simpa only [Rat.cast_zero] using hh.trans hz
    exact (hirr.not_isRoot_of_natDegree_ne_one (by omega)) hzq
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at heval
    exact (mul_ne_zero (pow_ne_zero _ hB'.ne') hw) heval.symm
  have hl := hh A B hA hB hcop hnear
  change c * (B : ℝ) ^ (P.natDegree - 1 : ℕ) ≤
    ((radical (A * B * v).natAbs : ℕ) : ℝ) at hl
  have hr : ((radical (A * B * v).natAbs : ℕ) : ℝ) ≤
      ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * |(v : ℝ)| := by
    have hr' : ((radical (A * B * v).natAbs : ℕ) : ℝ) ≤
      ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (radical v.natAbs : ℕ) := by
      simp only [Int.natAbs_mul, ← Nat.cast_mul]
      exact_mod_cast MO498924FixedForm.radicalProductLE A.natAbs B.natAbs v.natAbs
    exact hr'.trans (mul_le_mul_of_nonneg_left (radical_bound v hv) (by positivity))
  have hp : 0 < (B : ℝ) ^ (P.natDegree - 1 : ℕ) := pow_pos hB' _
  change c ≤ |w| * ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ)
  apply (mul_le_mul_iff_left₀ hp).mp
  apply (hl.trans hr).trans_eq
  have hpw : (B : ℝ)^P.natDegree = (B : ℝ)^(P.natDegree - 1 : ℕ) * (B : ℝ) := by
    calc
      _ = (B : ℝ)^(P.natDegree - 1 + 1 : ℕ) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_one]
  rw [heval, abs_mul, abs_of_pos (pow_pos hB' _), hpw]
  ring

theorem registered_from_fixed_loss (h : RadicalLossOne) : type_of% @OMA.S_mo_498924.main :=
  main (affine h) mo498924_h2

#print axioms registered_from_fixed_loss
end MO498924FixedLoss
