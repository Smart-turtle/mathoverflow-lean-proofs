import Mathlib
namespace MO498924Local

def quad (s t A B : ℤ) : ℤ := A^2 + s*A*B + t*B^2

theorem quad_prime_power_collision {s t A B C D p : ℤ} {k : ℕ}
    (hp : Prime p) (hAB : p^k ∣ quad s t A B) (hCD : p^k ∣ quad s t C D)
    (hB' : ¬p ∣ B) (hD : ¬p ∣ D) (hdiscr : ¬ p ∣ s^2 - 4*t) (hsame : p ∣ A*D-C*B) :
    p^k ∣ A*D-C*B := by
  have hprod : p^k ∣ (A*D-C*B)*(A*D+C*B+s*B*D) := by
    have h₁ : p^k ∣ D^2 * quad s t A B := dvd_mul_of_dvd_right hAB _
    have h₂ : p^k ∣ B^2 * quad s t C D := dvd_mul_of_dvd_right hCD _
    have he : D^2 * quad s t A B - B^2 * quad s t C D = (A*D-C*B)*(A*D+C*B+s*B*D) := by unfold quad; ring
    rw [←he]
    exact dvd_sub h₁ h₂
  by_cases hk : k = 0
  · simp [hk]
  have hm : p ∣ quad s t C D := (dvd_pow_self p hk).trans hCD
  have hplus : ¬p ∣ A*D+C*B+s*B*D := by
    intro hs
    have hb : p ∣ B*(2*C+s*D) := by
      have he : (A*D+C*B+s*B*D) - (A*D-C*B) = B*(2*C+s*D) := by ring
      rw [←he]
      exact dvd_sub hs hsame
    have hh := (hp.dvd_mul.mp hb).resolve_left hB'
    have hm' : p ∣ (2*C+s*D)^2 := hh.trans (dvd_pow_self _ (by decide))
    have hx : p ∣ (s^2-4*t)*D^2 := by
      have he : (2*C+s*D)^2 - 4*quad s t C D = (s^2-4*t)*D^2 := by unfold quad; ring
      rw [←he]
      exact dvd_sub hm' (dvd_mul_of_dvd_right hm (4 : ℤ))
    exact hD (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hx).resolve_left hdiscr))
  exact (hp.coprime_iff_not_dvd.mpr hplus).pow_left.dvd_of_dvd_mul_right hprod

theorem quad_prime_power_gap {s t A B C D p : ℤ} {k : ℕ}
    (hp : Prime p) (hpp : 0 < p) (hBp : 0 < B) (hDp : 0 < D)
    (hAB : p^k ∣ quad s t A B) (hCD : p^k ∣ quad s t C D)
    (hB : ¬p ∣ B) (hD : ¬p ∣ D) (hdiscr : ¬p ∣ s^2 - 4*t)
    (hsame : p ∣ A*D-C*B) (hne : A*D ≠ C*B) :
    (p : ℝ)^k / ((B : ℝ)*(D : ℝ)) ≤
      |(A : ℝ)/(B : ℝ)-(C : ℝ)/(D : ℝ)| := by
  have hf := quad_prime_power_collision hp hAB hCD hB hD hdiscr hsame
  have hi := Int.natAbs_dvd_natAbs.mpr hf
  rw [Int.natAbs_pow] at hi
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hi
  have hr : (p : ℝ)^k ≤ |(A : ℝ)*(D : ℝ)-(C : ℝ)*(B : ℝ)| := by
    have hh : ((p.natAbs : ℕ) : ℝ) ^ k ≤ ((A*D-C*B).natAbs : ℝ) := by exact_mod_cast hl
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
      ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hh
    push_cast at hh
    rw [abs_of_pos (by exact_mod_cast hpp : (0 : ℝ) < p)] at hh
    exact hh
  have hB' : (0 : ℝ) < B := by exact_mod_cast hBp
  have hD' : (0 : ℝ) < D := by exact_mod_cast hDp
  rw [div_sub_div _ _ hB'.ne' hD'.ne', abs_div, abs_of_pos (mul_pos hB' hD')]
  exact div_le_div_of_nonneg_right (by simpa only [mul_comm (B : ℝ) (C : ℝ)] using hr)
    (mul_pos hB' hD').le

end MO498924Local
#print axioms MO498924Local.quad_prime_power_collision
#print axioms MO498924Local.quad_prime_power_gap
