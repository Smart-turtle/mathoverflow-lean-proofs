import DirectAux
namespace MO498924Sparse

theorem gain_den_dvd {m n : ℕ} {x : ℤ} {y C : ℕ}
    (hC : C ≠ 0) (hnum : (C : ℤ) ∣ x^m) (hden : C ∣ y^n) :
    C * (ratPair m n x y).den ∣ y^n := by
  obtain ⟨a,ha⟩ := hnum
  obtain ⟨b,hb⟩ := hden
  have hcq : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC
  have hRat : ratPair m n x y = Rat.divInt a (b : ℤ) := by
    have ha' := congrArg (fun z : ℤ => (z : ℚ)) ha
    have hb' := congrArg (fun z : ℕ => (z : ℚ)) hb
    push_cast at ha' hb'
    rw [ratPair, ha', hb', Rat.divInt_eq_div, Int.cast_natCast, mul_div_mul_left _ _ hcq]
  have hr := Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))
  rw [hRat,hb]
  exact Nat.mul_dvd_mul_left C hr

/-- Gain on every pair with sufficiently large power cancellation, in arbitrary
    algebraic degree. -/
theorem concentrated_gcd {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (m n e : ℕ)
    (he : e ≤ n*(minpoly ℚ α).natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℤ) (y C : ℕ), 0 < y → C ≠ 0 →
      (C : ℤ) ∣ x^m → C ∣ y^n →
      y^(n*(minpoly ℚ α).natDegree-e) ≤ C^(minpoly ℚ α).natDegree →
      c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e := by
  obtain ⟨c,hc,h⟩ := small_denominator ha hd m n e
  refine ⟨c,hc,?_⟩
  intro x y C hy hC hn hY hg
  apply h x y
  let d := (minpoly ℚ α).natDegree
  let B := (ratPair m n x y).den
  change B^d ≤ y^e
  have hb : C * B ≤ y^n := Nat.le_of_dvd (pow_pos hy _) (gain_den_dvd hC hn hY)
  have hb' := Nat.pow_le_pow_left hb d
  rw [mul_pow, ← pow_mul] at hb'
  refine Nat.le_of_mul_le_mul_left (c := y^(n*d-e)) ?_ (pow_pos hy _)
  calc
    y^(n*d-e) * B^d ≤ C^d * B^d := Nat.mul_le_mul_right _ hg
    _ ≤ y^(n*d) := hb'
    _ = y^(n*d-e) * y^e := by rw [← pow_add, Nat.sub_add_cancel he]

theorem quad_square_cube_gcd {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℤ) (y : ℕ), 0 < y →
      y ≤ (Nat.gcd (x.natAbs^2) (y^3))^2 →
      c ≤ |α - (x : ℝ)^2 / (y : ℝ)^3| * (y : ℝ)^5 := by
  obtain ⟨c,hc,h⟩ := concentrated_gcd ha (by omega) 2 3 5 (by simp [hd])
  refine ⟨c,hc,?_⟩
  intro x y hy hyG
  let C := Nat.gcd (x.natAbs^2) (y^3)
  refine h x y C hy (Nat.gcd_ne_zero_right (pow_ne_zero _ hy.ne')) ?_ (Nat.gcd_dvd_right ..) ?_
  · apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using Nat.gcd_dvd_left (x.natAbs^2) (y^3)
  · simpa [hd,C] using hyG

theorem quad_square_cube_raw_gcd {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℤ) (y : ℕ), 0 < y →
      y ≤ (Nat.gcd x.natAbs y)^4 →
      c ≤ |α - (x : ℝ)^2 / (y : ℝ)^3| * (y : ℝ)^5 := by
  obtain ⟨c,hc,h⟩ := quad_square_cube_gcd ha hd
  refine ⟨c,hc,?_⟩
  intro x y hy hraw
  apply h x y hy
  have hL : (Nat.gcd x.natAbs y)^2 ∣ Nat.gcd (x.natAbs^2) (y^3) :=
    Nat.dvd_gcd (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) _)
      ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right ..) 2).trans (pow_dvd_pow _ (by decide)))
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (pow_ne_zero _ hy.ne'))) hL
  exact hraw.trans (by simpa only [←pow_mul] using Nat.pow_le_pow_left hle 2)

end MO498924Sparse
#print axioms MO498924Sparse.concentrated_gcd
#print axioms MO498924Sparse.quad_square_cube_gcd
#print axioms MO498924Sparse.quad_square_cube_raw_gcd
