import Mathlib

/- Checked auxiliary results only, not the complete MO-498924 proof. -/


open Polynomial

namespace MO498924Sparse

theorem liouville_constant {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ,
      c ≤ |α - (q : ℝ)| * (q.den : ℝ) ^ (minpoly ℚ α).natDegree := by
  have hi : Irrational α := by
    rintro ⟨q, rfl⟩
    change 2 ≤ (minpoly ℚ (algebraMap ℚ ℝ q)).natDegree at hd
    rw [minpoly.eq_X_sub_C ℝ q, natDegree_X_sub_C] at hd
    omega
  let P := minpoly ℤ α
  have hdeg : (minpoly ℚ α).natDegree = P.natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) ha,
      (minpoly.monic ha).natDegree_map]
  have hroot : (P.map (algebraMap ℤ ℝ)).eval α = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval ℤ α
  obtain ⟨M, hM, h⟩ :=
    Liouville.exists_pos_real_of_irrational_root hi (minpoly.ne_zero ha) hroot
  refine ⟨1 / M, by positivity, ?_⟩
  intro q
  have ht := h q.num (q.den - 1)
  have hden : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel q.den_pos
  rw [hden, ← Rat.cast_def q] at ht
  rw [hdeg, div_le_iff₀ hM]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

def ratPair (m n : ℕ) (x : ℤ) (y : ℕ) : ℚ := (x : ℚ)^m / (y : ℚ)^n

def Primitive (m n : ℕ) (x : ℤ) (y : ℕ) : Prop :=
  ∀ t : ℕ, 1 < t → (t : ℤ)^n ∣ x → ¬ t^m ∣ y

theorem downscale {m n : ℕ} (hm : 0 < m) (x : ℤ) (y : ℕ) (hy : 0 < y) :
    ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ y ∧ Primitive m n a b ∧
      ratPair m n a b = ratPair m n x y := by
  classical
  let S : ℕ → Prop := fun b => 0 < b ∧ ∃ a : ℤ, ratPair m n a b = ratPair m n x y
  have hex : ∃ b, S b := ⟨y,hy,x,rfl⟩
  let b := Nat.find hex
  have hb : S b := Nat.find_spec hex
  obtain ⟨hpos,a,he⟩ := hb
  refine ⟨a,b,hpos,Nat.find_min' hex ⟨hy,x,rfl⟩,?_,he⟩
  intro t ht htx hty
  obtain ⟨u,hu⟩ := htx
  obtain ⟨v,hv⟩ := hty
  have hvpos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [hv,h,mul_zero] at hpos; omega)
  have hsmall : v < b := by
    rw [hv]
    exact lt_mul_of_one_lt_left hvpos (one_lt_pow₀ ht hm.ne')
  apply Nat.find_min hex hsmall
  refine ⟨hvpos,u,?_⟩
  rw [← he,hu,hv]
  simp only [ratPair, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, mul_pow, ← pow_mul, Nat.mul_comm n m]
  have ht' : (t : ℚ) ^ (m*n) ≠ 0 := by positivity
  exact (mul_div_mul_left _ _ ht').symm

theorem small_denominator {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (m n e : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℤ, ∀ y : ℕ,
      (ratPair m n x y).den ^ (minpoly ℚ α).natDegree ≤ y ^ e →
      c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e := by
  obtain ⟨c,hc,h⟩ := liouville_constant ha hd
  refine ⟨c,hc,?_⟩
  intro x y hsmall
  have hp := h (ratPair m n x y)
  refine hp.trans ?_
  have hcast : ((ratPair m n x y : ℚ) : ℝ) = (x : ℝ)^m / (y : ℝ)^n := by
    simp [ratPair]
  rw [hcast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsmall) (abs_nonneg _)

theorem reduce_to_hard_pairs {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (m n e : ℕ) (hm : 0 < m)
    (hard : ∃ c : ℝ, 0 < c ∧ ∀ x : ℤ, ∀ y : ℕ, 0 < y → Primitive m n x y →
      y ^ e < (ratPair m n x y).den ^ (minpoly ℚ α).natDegree →
      c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℤ, ∀ y : ℕ, 0 < y →
      c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e := by
  obtain ⟨c,hc,h⟩ := small_denominator ha hd m n e
  obtain ⟨d,hd',h'⟩ := hard
  refine ⟨min c d, lt_min hc hd', ?_⟩
  intro x y hy
  obtain ⟨a,b,hb,hle,hprim,hq⟩ := downscale (n := n) hm x y hy
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) hq
  simp only [ratPair, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast] at hcast
  rw [← hcast]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr hle) e) (abs_nonneg _))
  rcases le_or_gt ((ratPair m n a b).den ^ (minpoly ℚ α).natDegree) (b ^ e) with hs | hs
  · exact (min_le_left c d).trans (h a b hs)
  · exact (min_le_right c d).trans (h' a b hb hprim hs)


/-- Only this sparse family remains in this route; not asserted as proved. -/
def Remaining : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
    ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℤ, ∀ y : ℕ, 0 < y → Primitive m n x y →
        y ^ (2*n-1) < (ratPair m n x y).den ^ (minpoly ℚ α).natDegree →
        c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^(2*n-1)

theorem target_of_remaining (h : Remaining) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
      ∃ η : ℝ, η < 2 * (n : ℝ) ∧
        ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
          ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
            ∀ x y : ℤ, 0 < y →
              c / Real.rpow (y : ℝ) (η + ε) ≤
                |α - (x : ℝ)^m / (y : ℝ)^n| := by
  intro m n hm hn hmn
  refine ⟨((2*n-1 : ℕ) : ℝ), ?_, ?_⟩
  · exact_mod_cast (show (2*n-1 : ℕ) < 2*n by omega)
  intro α ha hd ε hε
  obtain ⟨c,hc,hu⟩ := reduce_to_hard_pairs ha hd m n (2*n-1) (by omega)
    (h m n hm hn hmn α ha hd)
  refine ⟨c,hc,?_⟩
  intro x y hy
  have hp := hu x y.natAbs (Int.natAbs_pos.mpr hy.ne')
  have he : (y.natAbs : ℝ) = (y : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hy]
  rw [he] at hp
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < (y : ℝ)) _)).mpr
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hy1 (le_add_of_nonneg_right hε.le)

end MO498924Sparse
#print axioms MO498924Sparse.small_denominator
#print axioms MO498924Sparse.reduce_to_hard_pairs
#print axioms MO498924Sparse.target_of_remaining



namespace MO498924Sparse

abbrev Pick := ℤ × ℕ

def atPair (m n : ℕ) (p : Pick) : ℚ := ratPair m n p.1 p.2

noncomputable def cost (α : ℝ) (m n e : ℕ) (p : Pick) : ℝ :=
  |α - (p.1 : ℝ)^m / (p.2 : ℝ)^n| * (p.2 : ℝ)^e

def Hard (α : ℝ) (m n e : ℕ) (p : Pick) : Prop :=
  0 < p.2 ∧ Primitive m n p.1 p.2 ∧
  p.2 ^ e < (atPair m n p).den ^ (minpoly ℚ α).natDegree

def NoUniform (α : ℝ) (m n e : ℕ) : Prop :=
  ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : ℤ, ∀ y : ℕ, 0 < y →
    c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e

theorem pair_den_le (m n : ℕ) (x : ℤ) (y : ℕ) (hy : 0 < y) :
    (ratPair m n x y).den ≤ y^n := by
  apply Nat.le_of_dvd (pow_pos hy n)
  have hh := Rat.den_dvd (x^m) ((y^n : ℕ) : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hh
  exact Int.natCast_dvd_natCast.mp hh

/-- No finite exclusion and no height cutoff can remove all bad approximants. -/
theorem beyond_any_cutoff {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) {m n e : ℕ} (hm : 0 < m)
    (hbad : NoUniform α m n e) (N : ℕ) (F : Finset ℚ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Pick, Hard α m n e p ∧ cost α m n e p < δ ∧ N < p.2 ∧
      N < (atPair m n p).den ∧ atPair m n p ∉ F := by
  let T := N + N^n + F.sup Rat.den + 1
  let d := (minpoly ℚ α).natDegree
  obtain ⟨c,hc,hL⟩ := liouville_constant ha hd
  have ht : 0 < T := by dsimp [T]; omega
  have htp : 0 < (T : ℝ)^d := by positivity
  let r := min δ (c / (T : ℝ)^d)
  have hr : 0 < r := lt_min hδ (div_pos hc htp)
  have hex : ∃ x : ℤ, ∃ y : ℕ, 0 < y ∧ Primitive m n x y ∧
      y^e < (ratPair m n x y).den ^ d ∧
      |α - (x : ℝ)^m / (y : ℝ)^n| * (y : ℝ)^e < r := by
    by_contra! h
    exact hbad (reduce_to_hard_pairs ha hd m n e hm ⟨r,hr,h⟩)
  obtain ⟨x,y,hy,hprim,hlarge,hnear⟩ := hex
  let q := ratPair m n x y
  have hq : T < q.den := by
    by_contra! hle
    have hu := hL q
    change c ≤ |α - (q : ℝ)| * (q.den : ℝ)^d at hu
    have hqt : (q : ℝ) = (x : ℝ)^m / (y : ℝ)^n := by simp [q,ratPair]
    rw [hqt] at hu
    have htq := (lt_div_iff₀ htp).mp (hnear.trans_le (min_le_right _ _))
    apply (not_lt_of_ge hu)
    refine lt_of_le_of_lt ?_ htq
    exact mul_le_mul
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast hy : (1 : ℝ) ≤ y)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) d)
      (by positivity) (by positivity)
  have hpow : N^n < y^n :=
    (show N^n ≤ T by dsimp [T]; omega).trans_lt (hq.trans_le (pair_den_le m n x y hy))
  have hY : N < y := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h n)) hpow
  refine ⟨(x,y),⟨hy,hprim,hlarge⟩,hnear.trans_le (min_le_left _ _),hY,
    (show N ≤ T by dsimp [T]; omega).trans_lt hq,?_⟩
  intro he
  have hmem : q.den ≤ F.sup Rat.den := Finset.le_sup (f := Rat.den) he
  exact (not_lt_of_ge (hmem.trans (show F.sup Rat.den ≤ T by dsimp [T]; omega))) hq

/-- Deterministic recursion on the full finite history, not merely the last choice. -/
noncomputable def build (step : ∀ i : ℕ, (Fin i → Pick) → Pick) : ℕ → Pick
  | i => step i (fun j : Fin i => build step j.val)

def past (f : ℕ → Pick) (i : ℕ) : Fin i → Pick := fun j => f j.val

theorem adaptive_bad_sequence {α : ℝ} (ha : IsIntegral ℤ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) {m n e : ℕ} (hm : 0 < m)
    (hbad : NoUniform α m n e)
    (growth : ∀ i : ℕ, (Fin i → Pick) → ℕ)
    (avoid : ∀ i : ℕ, (Fin i → Pick) → Finset ℚ)
    (tol : ∀ i : ℕ, (Fin i → Pick) → ℝ)
    (hpos : ∀ i s, 0 < tol i s) :
    ∃ f : ℕ → Pick, ∀ i : ℕ,
      Hard α m n e (f i) ∧ cost α m n e (f i) < tol i (past f i) ∧
      growth i (past f i) < (f i).2 ∧ growth i (past f i) < (atPair m n (f i)).den ∧
      atPair m n (f i) ∉ avoid i (past f i) := by
  have h := fun (i : ℕ) (s : Fin i → Pick) =>
    beyond_any_cutoff ha hd hm hbad (growth i s) (avoid i s) (hpos i s)
  choose step hs using h
  refine ⟨build step,?_⟩
  intro i
  have he : build step i = step i (past (build step) i) := by
    rw [build]
    rfl
  rw [he]
  exact hs i (past (build step) i)

end MO498924Sparse
#print axioms MO498924Sparse.beyond_any_cutoff
#print axioms MO498924Sparse.adaptive_bad_sequence



open UniqueFactorizationMonoid
namespace MO498924Sparse

/-- Raw and reduced products satisfy this equality in ℕ. -/
theorem pair_cross_natAbs (m n : ℕ) (x : ℤ) {y : ℕ} (hy : 0 < y) :
    (ratPair m n x y).num.natAbs * y^n = (ratPair m n x y).den * x.natAbs^m := by
  let q := ratPair m n x y
  have hh : (q.num : ℚ) / q.den = (x : ℚ)^m / (y : ℚ)^n := Rat.num_div_den q
  have hyq : (y : ℚ) ^ n ≠ 0 := by positivity
  have hdq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hz := (div_eq_div_iff hdq hyq).mp hh
  rw [mul_comm ((x : ℚ)^m)] at hz
  have hz' : q.num * (y : ℤ)^n = (q.den : ℤ) * x^m := by exact_mod_cast hz
  have h := congrArg Int.natAbs hz'
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h

/-- In a weighted-primitive representation, no prime disappears completely on
reducing the fraction. A prime can still change which side it appears on. -/
theorem raw_prime_iff_reduced_prime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) {x : ℤ} {y : ℕ}
    (hx : x ≠ 0) (hy : 0 < y) (hp : Primitive m n x y) {p : ℕ} (hpp : p.Prime) :
    (p ∣ x.natAbs * y) ↔
    (p ∣ (ratPair m n x y).num.natAbs * (ratPair m n x y).den) := by
  let q := ratPair m n x y
  let a := x.natAbs.factorization p
  let b := y.factorization p
  let u := q.num.natAbs.factorization p
  let v := q.den.factorization p
  have hxN : x.natAbs ≠ 0 := (Int.natAbs_pos.mpr hx).ne'
  have hyN : y ≠ 0 := hy.ne'
  have hq0 : q.num.natAbs ≠ 0 := by
    intro hq
    have h := pair_cross_natAbs m n x hy
    change q.num.natAbs * y^n = q.den * x.natAbs^m at h
    rw [hq, zero_mul] at h
    exact (mul_ne_zero q.den_ne_zero (pow_ne_zero _ hxN)) h.symm
  have hv0 : q.den ≠ 0 := q.den_ne_zero
  have hbal : u + n*b = v + m*a := by
    have he := congrArg (fun z : ℕ => z.factorization p) (pair_cross_natAbs m n x hy)
    change (q.num.natAbs * y^n).factorization p = (q.den * x.natAbs^m).factorization p at he
    simpa only [Nat.factorization_mul hq0 (pow_ne_zero _ hyN),
      Nat.factorization_mul hv0 (pow_ne_zero _ hxN), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, u, v, a, b] using he
  have hprimitive : ¬ (n ≤ a ∧ m ≤ b) := by
    intro ⟨hxa,hyb⟩
    have hz : p^n ∣ x.natAbs := (hpp.pow_dvd_iff_le_factorization hxN).mpr hxa
    have hz' : (p : ℤ)^n ∣ x := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_pow, Int.natAbs_natCast])
    exact hp p hpp.one_lt hz' ((hpp.pow_dvd_iff_le_factorization hyN).mpr hyb)
  rw [hpp.dvd_mul, hpp.dvd_mul, hpp.dvd_iff_one_le_factorization hxN,
    hpp.dvd_iff_one_le_factorization hyN, hpp.dvd_iff_one_le_factorization hq0,
    hpp.dvd_iff_one_le_factorization hv0]
  change (1 ≤ a ∨ 1 ≤ b) ↔ (1 ≤ u ∨ 1 ≤ v)
  constructor
  · intro hpos
    by_contra! h
    have uv : u = 0 ∧ v = 0 := by omega
    have hz : n * b = m * a := by simpa [uv.1,uv.2] using hbal
    have hma : m ∣ b := hmn.dvd_of_dvd_mul_left (by rw [hz]; exact dvd_mul_right _ _)
    have hnb : n ∣ a := hmn.symm.dvd_of_dvd_mul_left (by rw [← hz]; exact dvd_mul_right _ _)
    have hab : 0 < a ∧ 0 < b := by
      rcases hpos with ha | hb
      · exact ⟨by omega, by
          by_contra! hzero
          have h0 : b = 0 := by omega
          rw [h0, mul_zero] at hz
          exact (Nat.ne_of_gt (mul_pos hm (by omega))) hz.symm⟩
      · exact ⟨by
          by_contra! hzero
          have h0 : a = 0 := by omega
          rw [h0, mul_zero] at hz
          exact (Nat.ne_of_gt (mul_pos hn (by omega))) hz, by omega⟩
    exact hprimitive ⟨Nat.le_of_dvd hab.1 hnb, Nat.le_of_dvd hab.2 hma⟩
  · intro hs
    by_contra! h
    have ab : a = 0 ∧ b = 0 := by omega
    have hvu : u = v := by simpa [ab.1,ab.2] using hbal
    have hu : 1 ≤ u := by omega
    have hv : 1 ≤ v := by omega
    have hpu := (hpp.dvd_iff_one_le_factorization hq0).mpr hu
    have hpv := (hpp.dvd_iff_one_le_factorization hv0).mpr hv
    have hpd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpu hpv
    rw [q.reduced.gcd_eq_one] at hpd
    exact hpp.not_dvd_one hpd

theorem radical_pair_preserved {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) {x : ℤ} {y : ℕ} (hx : x ≠ 0) (hy : 0 < y)
    (hp : Primitive m n x y) :
    radical (x.natAbs * y) = radical ((ratPair m n x y).num.natAbs * (ratPair m n x y).den) := by
  let q := ratPair m n x y
  have hq0 : q.num.natAbs ≠ 0 := by
    intro hq
    have h := pair_cross_natAbs m n x hy
    change q.num.natAbs * y^n = q.den * x.natAbs^m at h
    rw [hq, zero_mul] at h
    exact (mul_ne_zero q.den_ne_zero (pow_ne_zero _ (Int.natAbs_pos.mpr hx).ne')) h.symm
  simp only [Nat.radical_eq_prod_primeFactors]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  have hxy : x.natAbs * y ≠ 0 := mul_ne_zero (Int.natAbs_pos.mpr hx).ne' hy.ne'
  have hq : q.num.natAbs * q.den ≠ 0 := mul_ne_zero hq0 q.den_ne_zero
  constructor
  · intro ⟨hprime, hdvd, _⟩
    exact ⟨hprime, (raw_prime_iff_reduced_prime hm hn hmn hx hy hp hprime).mp hdvd, hq⟩
  · intro ⟨hprime, hdvd, _⟩
    exact ⟨hprime, (raw_prime_iff_reduced_prime hm hn hmn hx hy hp hprime).mpr hdvd, hxy⟩

#print axioms radical_pair_preserved
end MO498924Sparse
