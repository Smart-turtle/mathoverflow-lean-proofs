import OAI.NumberTheory.Transcendence.Exponential.FourExponentials

/-!
# Irrationality of the ratio of products of logarithms

MathOverflow 361461. Problem formalization by Sudharsan Rajendiran.
Proof adapted for the OpenAI Math Release by @Smart-turtle.

The only transcendence input is the proved four exponentials theorem in
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

namespace OMA.S_mo_361461

/-- `n` is a perfect power: `n = m^k` for some `m` and some `k ≥ 2`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ m k : ℕ, 2 ≤ k ∧ m ^ k = n

private lemma above_one {x : ℕ} (hx : 0 < x) (hn : ¬ IsPerfectPower x) : 1 < x := by
  have h : x ≠ 1 := fun e => hn ⟨1, 2, le_rfl, by simp [e]⟩
  omega

/-- Clear the rational denominator while keeping both exponents natural. -/
private lemma nat_ratio {z : ℝ} (hz : 0 < z) (h : ¬ Irrational z) :
    ∃ m n : ℕ, n ≠ 0 ∧ z = (m : ℝ) / n := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  refine ⟨q.num.natAbs, q.den, q.den_ne_zero, ?_⟩
  rw [← abs_of_pos hz, hq, Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ q.den by positivity)]

/-- Distinct positive integers that are not proper powers have incommensurable logarithms. -/
private lemma primitive (x y : ℕ) (hx : 1 < x) (hy : 1 < y)
    (nx : ¬ IsPerfectPower x) (ny : ¬ IsPerfectPower y)
    (ne : x ≠ y) : Irrational (Real.log x / Real.log y) := by
  have px : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have py : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  by_contra hr
  obtain ⟨m, n, hn, he⟩ := nat_ratio (div_pos px py) hr
  have cross := (div_eq_div_iff py.ne' (Nat.cast_ne_zero.mpr hn)).mp he
  rw [mul_comm (Real.log x)] at cross
  have powers : x ^ n = y ^ m := by
    have h := congrArg Real.exp cross
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
    exact_mod_cast h
  obtain ⟨b, ex, ey⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hn) powers
  have base : ∀ u k : ℕ, 1 < u → ¬ IsPerfectPower u → u = b ^ k → u = b := by
    intro u k hu nu e
    have hsmall : ¬ 2 ≤ k := fun hk => nu ⟨b, k, hk, e.symm⟩
    have hzero : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at e
      omega
    rw [show k = 1 by omega, pow_one] at e
    exact e
  exact ne ((base x _ hx nx ex).trans (base y _ hy ny ey).symm)

private lemma independent_pair (a b : ℝ) (hb : b ≠ 0) (h : Irrational (a / b)) :
    LinearIndependent ℚ ![(a : ℂ), (b : ℂ)] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · change (b : ℂ) ≠ 0
    exact_mod_cast hb
  · intro q e
    change q • (b : ℂ) = (a : ℂ) at e
    rw [Rat.smul_def] at e
    have f : (q : ℝ) * b = a := by exact_mod_cast e
    exact h ⟨q, (eq_div_iff hb).mpr f⟩

/-- Integer-output case of four exponentials with rows log x, log y and columns 1, t. -/
private lemma four :
  ∀ (x y : ℕ) (t : ℝ), 1 < x → 1 < y →
    Irrational (Real.log x / Real.log y) → Irrational t →
    (∃ u : ℕ, Real.exp (Real.log x * t) = u) →
    (∃ v : ℕ, Real.exp (Real.log y * t) = v) → False := by
  rintro x y t hx hy hxy ht ⟨u, hu⟩ ⟨v, hv⟩
  have hlog : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  obtain ⟨i, j, tr⟩ :=
    OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture _ _
      (independent_pair _ _ hlog.ne' hxy)
      (independent_pair t 1 one_ne_zero (by simpa only [div_one] using ht))
  have ex : Real.exp (Real.log x) = x := Real.exp_log (by positivity)
  have ey : Real.exp (Real.log y) = y := Real.exp_log (by positivity)
  have integral : ∀ (r : ℝ) (n : ℕ), Real.exp r = n → IsAlgebraic ℚ (Complex.exp r) := by
    intro r n e
    rw [← Complex.ofReal_exp, e, Complex.ofReal_natCast]
    exact isAlgebraic_natCast n
  apply tr
  fin_cases i <;> fin_cases j
  · change IsAlgebraic ℚ (Complex.exp ((Real.log x : ℂ) * (t : ℂ)))
    rw [← Complex.ofReal_mul]
    exact integral _ u hu
  · change IsAlgebraic ℚ (Complex.exp ((Real.log x : ℂ) * ((1 : ℝ) : ℂ)))
    rw [Complex.ofReal_one, mul_one]
    exact integral _ x ex
  · change IsAlgebraic ℚ (Complex.exp ((Real.log y : ℂ) * (t : ℂ)))
    rw [← Complex.ofReal_mul]
    exact integral _ v hv
  · change IsAlgebraic ℚ (Complex.exp ((Real.log y : ℂ) * ((1 : ℝ) : ℂ)))
    rw [Complex.ofReal_one, mul_one]
    exact integral _ y ey

theorem main :
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ¬ IsPerfectPower a → ¬ IsPerfectPower b → ¬ IsPerfectPower c → ¬ IsPerfectPower d →
      ({a, b} : Finset ℕ) ≠ {c, d} →
      Irrational (Real.log a * Real.log b / (Real.log c * Real.log d)) := by
  intro a b c d ha hb hc hd na nb nc nd hsets
  have a1 := above_one ha na
  have b1 := above_one hb nb
  have c1 := above_one hc nc
  have d1 := above_one hd nd
  have pa : 0 < Real.log a := Real.log_pos (by exact_mod_cast a1)
  have pb : 0 < Real.log b := Real.log_pos (by exact_mod_cast b1)
  have pc : 0 < Real.log c := Real.log_pos (by exact_mod_cast c1)
  have pd : 0 < Real.log d := Real.log_pos (by exact_mod_cast d1)
  by_cases ac : a = c
  · subst a
    rw [mul_div_mul_left _ _ pc.ne']
    exact primitive b d b1 d1 nb nd (fun e => hsets (by rw [e]))
  by_cases bc : b = c
  · subst b
    rw [mul_comm (Real.log a), mul_div_mul_left _ _ pc.ne']
    exact primitive a d a1 d1 na nd (fun e => hsets (by rw [e, Finset.pair_comm]))
  by_contra hr
  obtain ⟨m, n, hn, he⟩ := nat_ratio (div_pos (mul_pos pa pb) (mul_pos pc pd)) hr
  have hcross := (div_eq_div_iff (mul_pos pc pd).ne' (Nat.cast_ne_zero.mpr hn)).mp he
  -- With t = n log a / log c, the two new exponentials are d^m and a^n.
  refine four b c (n * (Real.log a / Real.log c)) b1 c1
    (primitive b c b1 c1 nb nc bc) ((primitive a c a1 c1 na nc ac).natCast_mul hn) ?_ ?_
  · refine ⟨d ^ m, ?_⟩
    have hmul : Real.log b * (n * (Real.log a / Real.log c)) = m * Real.log d := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff pc.ne']
      linear_combination hcross
    rw [hmul, Real.exp_nat_mul, Real.exp_log (by positivity), Nat.cast_pow]
  · refine ⟨a ^ n, ?_⟩
    rw [mul_left_comm, mul_div_cancel₀ _ pc.ne', Real.exp_nat_mul,
      Real.exp_log (by positivity), Nat.cast_pow]

end OMA.S_mo_361461

theorem OMA.solution : type_of% @OMA.S_mo_361461.main :=
  OMA.S_mo_361461.main

#print axioms OMA.S_mo_361461.main
#print axioms OMA.solution

namespace OMA.S_mo_361461
theorem checkOriginal :
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ¬ IsPerfectPower a → ¬ IsPerfectPower b → ¬ IsPerfectPower c → ¬ IsPerfectPower d →
      ({a, b} : Finset ℕ) ≠ {c, d} →
      Irrational (Real.log a * Real.log b / (Real.log c * Real.log d)) := OMA.solution
#print axioms checkOriginal
end OMA.S_mo_361461
