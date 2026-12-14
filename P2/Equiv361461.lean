import Mathlib
/-!
# Irrationality of ratios of products of logarithms of integers

Source: https://mathoverflow.net/questions/361461
Credit: Sudharsan Rajendiran

The question asks: let `a, b, c, d` be positive integers, none of which is a perfect power, with
`{a, b} ≠ {c, d}`. Is it true that `(log a · log b) / (log c · log d)` is irrational?
We state the affirmative answer.

Conventions: `n` is a perfect power if `n = m^k` for some natural numbers `m` and `k ≥ 2`; in
particular `1 = 1^2` is a perfect power, so all four numbers are at least `2` and all logarithms are
positive. The condition `{a, b} ≠ {c, d}` is the inequality of the finite sets `{a, b}` and `{c, d}`.
-/

namespace OMA.S_mo_361461

/-- `n` is a perfect power: `n = m^k` for some `m` and some `k ≥ 2`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ m k : ℕ, 2 ≤ k ∧ m ^ k = n

end OMA.S_mo_361461


-- Conditional proof mo-361461 of What is known about the irrationality of ratios and products of logarithms of integers?
-- Credit: @Smart-turtle
-- Local conditional theorem. The four exponentials input remains explicit.

namespace OMA.R_mo_361461_R1

open OMA.S_mo_361461

private lemma above_one {x : ℕ} (hx : 0 < x) (hn : ¬ IsPerfectPower x) : 1 < x := by
  have h : x ≠ 1 := fun e => hn ⟨1, 2, le_rfl, by simp [e]⟩
  omega

/-- Clear the rational denominator while keeping both exponents natural. -/
lemma nat_ratio {z : ℝ} (hz : 0 < z) (h : ¬ Irrational z) :
    ∃ m n : ℕ, n ≠ 0 ∧ z = (m : ℝ) / n := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  refine ⟨q.num.natAbs, q.den, q.den_ne_zero, ?_⟩
  rw [← abs_of_pos hz, hq, Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ q.den by positivity)]

/-- Integer-output case of four exponentials with rows log x, log y and columns 1, t. -/
def H1 : Prop :=
  ∀ (x y : ℕ) (t : ℝ), 1 < x → 1 < y →
    Irrational (Real.log x / Real.log y) → Irrational t →
    (∃ u : ℕ, Real.exp (Real.log x * t) = u) →
    (∃ v : ℕ, Real.exp (Real.log y * t) = v) → False

/-- Distinct positive integers that are not proper powers have incommensurable logarithms. -/
lemma primitive (x y : ℕ) (hx : 1 < x) (hy : 1 < y)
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

theorem main : H1 →
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ¬ IsPerfectPower a → ¬ IsPerfectPower b → ¬ IsPerfectPower c → ¬ IsPerfectPower d →
      ({a, b} : Finset ℕ) ≠ {c, d} →
      Irrational (Real.log a * Real.log b / (Real.log c * Real.log d)) := by
  intro four a b c d ha hb hc hd na nb nc nd hsets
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

def Original : Prop := 
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ¬ IsPerfectPower a → ¬ IsPerfectPower b → ¬ IsPerfectPower c → ¬ IsPerfectPower d →
      ({a, b} : Finset ℕ) ≠ {c, d} →
      Irrational (Real.log a * Real.log b / (Real.log c * Real.log d)) 
private lemma root (x : ℕ) (hx : 1 < x) :
    ∃ a m : ℕ, 1 < a ∧ ¬ IsPerfectPower a ∧ 0 < m ∧ Real.log x = m * Real.log a := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : IsPerfectPower x
    · obtain ⟨b,k,hk,rfl⟩ := e
      have hb : 1 < b := by
        by_contra! h
        exact hx.not_ge (pow_le_one₀ (Nat.zero_le _) h)
      have lt : b < b ^ k := by
        simpa using (pow_lt_pow_right₀ hb (show 1 < k by omega))
      obtain ⟨a,m,ha,na,hm,he⟩ := ih b lt hb
      refine ⟨a,k*m,ha,na,by positivity,?_⟩
      rw [Nat.cast_pow, Real.log_pow, he, Nat.cast_mul, mul_assoc]
    · exact ⟨x,1,hx,e,by decide,by simp⟩

private lemma output (x u : ℕ) (t : ℝ) (hx : 1 < x) (ht : Irrational t)
    (hu : Real.exp (Real.log x * t) = u) :
    1 < u ∧ Real.log u = Real.log x * t := by
  have he : Real.log u = Real.log x * t := by rw [← hu, Real.log_exp]
  refine ⟨?_, he⟩
  have hu0 : 0 < (u : ℝ) := hu ▸ Real.exp_pos _
  have h0 : 0 < u := by exact_mod_cast hu0
  have hn : u ≠ 1 := by
    intro e
    have hpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
    rw [e, Nat.cast_one, Real.log_one] at he
    exact (mul_ne_zero hpos.ne' ht.ne_zero) he.symm
  omega

theorem original_iff : Original ↔ H1 := by
  refine ⟨?_, main⟩
  rintro h x y t hx hy hxy ht ⟨u,hu⟩ ⟨v,hv⟩
  obtain ⟨hu1,eu⟩ := output x u t hx ht hu
  obtain ⟨hv1,ev⟩ := output y v t hy ht hv
  obtain ⟨a,m,ha,na,hm,ex⟩ := root x hx
  obtain ⟨b,n,hb,nb,hn,ey⟩ := root y hy
  obtain ⟨c,p,hc,nc,hp,ec⟩ := root u hu1
  obtain ⟨d,r,hd,nd,hr,ed⟩ := root v hv1
  have pa : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have pb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have pd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  rw [ec,ex] at eu
  rw [ed,ey] at ev
  have ne : ({c,b} : Finset ℕ) ≠ {a,d} := by
    intro e
    have mem : b ∈ ({a,d} : Finset ℕ) := by rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with e|e
    · subst b
      apply hxy
      refine ⟨(m : ℚ)/n, ?_⟩
      push_cast
      rw [ex,ey]
      field_simp
    · subst d
      apply ht
      refine ⟨(r : ℚ)/n, ?_⟩
      push_cast
      apply (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).2
      apply mul_right_cancel₀ pb.ne'
      linear_combination ev
  apply h c b a d (by omega) (by omega) (by omega) (by omega) nc nb na nd ne
  refine ⟨(m : ℚ)*r/(p*n), ?_⟩
  push_cast
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linear_combination -(n : ℝ) * Real.log b * eu + (m : ℝ) * Real.log a * ev

end OMA.R_mo_361461_R1
#print axioms OMA.R_mo_361461_R1.original_iff
