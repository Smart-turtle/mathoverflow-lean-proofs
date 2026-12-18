import Mathlib

/-!
Quadratic norm spacing up to conjugation, including primes dividing the
discriminant and the prime 2. This is an auxiliary theorem, not the
MO-498924 approximation bound.
-/

namespace MO498924Ramified

def norm (s t A B : ℤ) : ℤ := A^2+s*A*B+t*B^2

private theorem cut_product {p k r : ℕ} {x y : ℤ} (hp : p.Prime)
    (h : (p : ℤ)^k ∣ x*y) (hy : ¬ (p : ℤ)^(r+1) ∣ y) :
    (p : ℤ)^(k-r) ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  have hy0 : y ≠ 0 := by intro hy0; simp [hy0] at hy
  have hn := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hd := Int.natAbs_dvd_natAbs.not.mpr hy
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at hd
  have hx' : x.natAbs ≠ 0 := (Int.natAbs_pos.mpr hx).ne'
  have hy' : y.natAbs ≠ 0 := (Int.natAbs_pos.mpr hy0).ne'
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hx' hy'), Nat.factorization_mul hx' hy',
    Finsupp.add_apply] at hn
  rw [hp.pow_dvd_iff_le_factorization hy'] at hd
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_pow, Int.natAbs_natCast, hp.pow_dvd_iff_le_factorization hx']
  omega

theorem quad_precision_split {s t A B C D : ℤ} {p k r : ℕ}
    (hp : p.Prime) (hk : 2*(r+1) ≤ k)
    (hB : ¬ (p : ℤ) ∣ B) (hD : ¬ (p : ℤ) ∣ D)
    (hdisc : ¬ (p : ℤ)^(2*(r+1)) ∣ s^2-4*t)
    (hAB : (p : ℤ)^k ∣ norm s t A B) (hCD : (p : ℤ)^k ∣ norm s t C D) :
    ((p : ℤ)^(k-r) ∣ A*D-C*B) ∨ ((p : ℤ)^(k-r) ∣ A*D+C*B+s*B*D) := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let x := A*D-C*B
  let y := A*D+C*B+s*B*D
  have hx : x*y = D^2*norm s t A B - B^2*norm s t C D := by
    dsimp [x,y,norm]; ring
  have hxy : (p : ℤ)^k ∣ x*y := by
    rw [hx]
    exact dvd_sub (dvd_mul_of_dvd_right hAB _) (dvd_mul_of_dvd_right hCD _)
  have hNot : ¬ ((p : ℤ)^(r+1) ∣ x ∧ (p : ℤ)^(r+1) ∣ y) := by
    rintro ⟨hX,hY⟩
    have hxy' : y-x = B*(2*C+s*D) := by dsimp [x,y]; ring
    have hh : (p : ℤ)^(r+1) ∣ B*(2*C+s*D) := hxy' ▸ dvd_sub hY hX
    have hc := (hp'.coprime_iff_not_dvd.mpr hB).pow_left.dvd_of_dvd_mul_left hh
    have hc' : (p : ℤ)^(2*(r+1)) ∣ (2*C+s*D)^2 := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd hc 2
    have hCD' := (pow_dvd_pow (p : ℤ) hk).trans hCD
    have hident : (2*C+s*D)^2 - 4*norm s t C D = (s^2-4*t)*D^2 := by unfold norm; ring
    have ht : (p : ℤ)^(2*(r+1)) ∣ (s^2-4*t)*D^2 :=
      hident ▸ dvd_sub hc' (dvd_mul_of_dvd_right hCD' _)
    exact hdisc ((hp'.coprime_iff_not_dvd.mpr hD).pow.dvd_of_dvd_mul_right ht)
  by_cases hy : (p : ℤ)^(r+1) ∣ y
  · right
    rw [mul_comm] at hxy
    exact cut_product hp hxy (fun hh => hNot ⟨hh,hy⟩)
  · left
    exact cut_product hp hxy hy

/-- All depths: one of the ordinary and conjugate determinants has at least
the stated precision. Taking `r = v_p(s² - 4t) / 2` gives the exact loss
expressed in the paper note. -/
theorem quad_precision_all_depths {s t A B C D : ℤ} {p k r : ℕ}
    (hp : p.Prime) (hB : ¬ (p : ℤ) ∣ B) (hD : ¬ (p : ℤ) ∣ D)
    (hdisc : ¬ (p : ℤ)^(2*(r+1)) ∣ s^2-4*t)
    (hAB : (p : ℤ)^k ∣ norm s t A B) (hCD : (p : ℤ)^k ∣ norm s t C D) :
    ((p : ℤ)^(max ((k+1)/2) (k-r)) ∣ A*D-C*B) ∨
      ((p : ℤ)^(max ((k+1)/2) (k-r)) ∣ A*D+C*B+s*B*D) := by
  by_cases hk : 2*(r+1) ≤ k
  · rw [max_eq_right (show (k+1)/2 ≤ k-r by omega)]
    exact quad_precision_split hp hk hB hD hdisc hAB hCD
  · rw [max_eq_left (show k-r ≤ (k+1)/2 by omega)]
    let x := A*D-C*B
    let y := A*D+C*B+s*B*D
    have hx : x*y = D^2*norm s t A B - B^2*norm s t C D := by
      dsimp [x,y,norm]; ring
    have hxy : (p : ℤ)^k ∣ x*y := by
      rw [hx]
      exact dvd_sub (dvd_mul_of_dvd_right hAB _) (dvd_mul_of_dvd_right hCD _)
    by_cases hy : (p : ℤ)^((k+1)/2) ∣ y
    · exact Or.inr hy
    · left
      have hsplit : k/2+1 ≥ (k+1)/2 := by omega
      have hy' : ¬ (p : ℤ)^(k/2+1) ∣ y :=
        fun hh => hy ((pow_dvd_pow (p : ℤ) hsplit).trans hh)
      have h := cut_product hp hxy hy'
      rwa [show k-k/2 = (k+1)/2 by omega] at h

end MO498924Ramified
#print axioms MO498924Ramified.quad_precision_split
#print axioms MO498924Ramified.quad_precision_all_depths
