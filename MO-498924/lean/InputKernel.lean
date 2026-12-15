import Mathlib

open Polynomial
namespace MO498924InputKernel

private theorem pow_diff_major {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a^k * (a-b) ≤ a^(k+1) - b^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a (k+1), pow_succ b (k+1), pow_succ a k]
    have hi := mul_le_mul_of_nonneg_right ih (hb.trans hab)
    rw [pow_succ a k] at hi
    have hj := mul_nonneg (pow_nonneg hb (k+1)) (sub_nonneg.mpr hab)
    nlinarith only [hi, hj]

theorem pow_distance {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (k : ℕ) :
    β^k * |β-z| ≤ |β^(k+1)-z^(k+1)| := by
  rcases le_total z β with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hz h _))]
    exact pow_diff_major hz h k
  · rw [abs_sub_comm β z, abs_sub_comm (β^(k+1)) (z^(k+1)),
      abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hβ h _))]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ h k) (sub_nonneg.mpr h)).trans
      (pow_diff_major hβ h k)

theorem rational_distance {β : ℝ} (hi : Irrational β)
    {P : ℤ[X]} (hP : P ≠ 0) (hr : (P.map (algebraMap ℤ ℝ)).eval β = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < v →
      c ≤ |β - (u : ℝ)/(v : ℝ)| * (v : ℝ)^P.natDegree := by
  obtain ⟨M,hM,hL⟩ := Liouville.exists_pos_real_of_irrational_root hi hP hr
  refine ⟨1 / M, by positivity, ?_⟩
  intro u v hv
  have h := hL (u : ℤ) (v-1)
  have hva : ((v-1 : ℕ) : ℝ)+1 = (v : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hv
  rw [hva, Int.cast_natCast] at h
  rw [div_le_iff₀ hM]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- For a fixed n-power-free numerator factor s, a root of small algebraic
degree gives a genuine power gain, independent of the reduced denominator
of the original fraction. This covers the nonnegative magnitude branch. -/
theorem numerator_kernel {β : ℝ} (hβ : 0 < β) (hi : Irrational β)
    {P : ℤ[X]} (hP : P ≠ 0) (hr : (P.map (algebraMap ℤ ℝ)).eval β = 0)
    (m n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ t y : ℕ, 0 < y →
      c ≤ |(s : ℝ)^m * β^n - ((s*t^n : ℕ) : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^P.natDegree := by
  obtain ⟨c,hc,hL⟩ := rational_distance hi hP hr
  let K := (s : ℝ)^m * β^(n-1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*c, by positivity, ?_⟩
  intro t y hy
  let z : ℝ := (t : ℝ)^m / y
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hd := hL (t^m) y hy
  simp only [Nat.cast_pow] at hd
  change c ≤ |β-z| * (y : ℝ)^P.natDegree at hd
  have hp := pow_distance hβ.le hz (n-1)
  rw [Nat.sub_add_cancel hn] at hp
  have hratio : ((s*t^n : ℕ) : ℝ)^m / (y : ℝ)^n = (s : ℝ)^m * z^n := by
    dsimp [z]
    push_cast
    rw [mul_pow, ← pow_mul, div_pow, ← pow_mul, mul_comm n m, mul_div_assoc]
  rw [hratio, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ)^m)]
  calc
    K*c ≤ K * (|β-z| *(y : ℝ)^P.natDegree) := mul_le_mul_of_nonneg_left hd hK.le
    _ = (s : ℝ)^m * (β^(n-1) * |β-z|) * (y : ℝ)^P.natDegree := by dsimp [K]; ring
    _ ≤ _ := by gcongr

/-- Fixed radix remainder r in y = r*w^m. The exact natural exponent
on w is n*D, where D is the degree of an integral polynomial for β. -/
theorem denominator_kernel {β : ℝ} (hβ : 0 < β) (hi : Irrational β)
    {P : ℤ[X]} (hP : P ≠ 0) (hr : (P.map (algebraMap ℤ ℝ)).eval β = 0)
    (m n r : ℕ) (hm : 0 < m) (hrp : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x w : ℕ, 0 < w →
      c ≤ |β^m / (r : ℝ)^n - (x : ℝ)^m / ((r*w^m : ℕ) : ℝ)^n| *
        (w : ℝ)^(n*P.natDegree) := by
  obtain ⟨c,hc,hL⟩ := rational_distance hi hP hr
  let K := β^(m-1) / (r : ℝ)^n
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*c, by positivity, ?_⟩
  intro x w hw
  let z : ℝ := (x : ℝ)/(w : ℝ)^n
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hd := hL x (w^n) (pow_pos hw _)
  simp only [Nat.cast_pow, ← pow_mul] at hd
  change c ≤ |β-z| * (w : ℝ)^(n*P.natDegree) at hd
  have hp := pow_distance hβ.le hz (m-1)
  rw [Nat.sub_add_cancel hm] at hp
  have hpw : (r : ℝ)^n ≠ 0 := by positivity
  have heq : (x : ℝ)^m / ((r*w^m : ℕ) : ℝ)^n = z^m / (r : ℝ)^n := by
    dsimp [z]
    push_cast
    rw [mul_pow, ← pow_mul, div_pow, ← pow_mul, mul_comm m n, div_div, mul_comm ((w : ℝ)^(n*m))]
  rw [heq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ)^n)]
  calc
    K*c ≤ K * (|β-z| * (w : ℝ)^(n*P.natDegree)) := mul_le_mul_of_nonneg_left hd hK.le
    _ = (β^(m-1)*|β-z| / (r : ℝ)^n) * (w : ℝ)^(n*P.natDegree) := by dsimp [K]; ring
    _ ≤ _ := by gcongr

private noncomputable def PellPoly : ℤ[X] := X^2 - C 2 * X - 1

/-- A regression in the coprime (m,n)=(2,3) case, allowing y³ as the reduced
denominator but with the genuine gain from exponent 6 to exponent 2. -/
theorem cubic_numerator_regression :
    ∃ c : ℝ, 0 < c ∧ ∀ t y : ℕ, 0 < y →
      c ≤ |(7 + 5 * Real.sqrt 2) - (t : ℝ)^6 / (y : ℝ)^3| * (y : ℝ)^2 := by
  let β := 1 + Real.sqrt 2
  have hβ : 0 < β := by dsimp [β]; positivity
  have h2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hi : Irrational β := by simpa [β] using h2.ratCast_add (1 : ℚ)
  have hp : PellPoly.natDegree = 2 := by
    unfold PellPoly
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_mul_le) (by simp)
    · rw [natDegree_one]
      have he : (X^2 - C (2 : ℤ) * X).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · rw [natDegree_X_pow]
          exact lt_of_le_of_lt natDegree_mul_le (by simp)
      rw [he]; norm_num
  have hnz : PellPoly ≠ 0 := ne_zero_of_natDegree_gt (show 0 < PellPoly.natDegree by omega)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : (PellPoly.map (algebraMap ℤ ℝ)).eval β = 0 := by
    simp [PellPoly, β]
    nlinarith
  have hpow : β^3 = 7 + 5 * Real.sqrt 2 := by
    dsimp [β]
    linear_combination (Real.sqrt 2 + 3) * hs
  obtain ⟨c,hc,h⟩ := numerator_kernel hβ hi hnz hr 2 3 1 (by decide) (by decide)
  refine ⟨c,hc,?_⟩
  intro t y hy
  simpa [Nat.cast_pow, ← pow_mul, hp, hpow] using h t y hy

theorem cubic_regression_denominator {t y : ℕ} (hy : 0 < y) (hcop : t.Coprime y) :
    (((t : ℚ)^6)/((y : ℚ)^3)).den = y^3 := by
  have hc : (y^3).Coprime (t^6) := hcop.symm.pow_left 3 |>.pow_right 6
  have hy' : ((y^3 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 3 hy.ne'
  have hh := Rat.den_divInt ((t^6 : ℕ) : ℤ) ((y^3 : ℕ) : ℤ)
  rw [if_neg hy', Int.natAbs_natCast] at hh
  change _ = y^3 / (y^3).gcd (t^6) at hh
  rw [hc.gcd_eq_one, Nat.div_one] at hh
  simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_pow, Nat.cast_pow] using hh

#print axioms numerator_kernel
#print axioms denominator_kernel
#print axioms cubic_numerator_regression
#print axioms cubic_regression_denominator
end MO498924InputKernel
