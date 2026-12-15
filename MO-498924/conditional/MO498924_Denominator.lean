import Mathlib

/- Research draft, not submit-ready. BinaryRadicalBound is an explicit
   premise, not an axiom and not a theorem proved in this file.
   The reduction and H2 below adapt Smart-turtle's GitHub PR 290617. -/

def MO498924RegisteredTarget : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤
              |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

-- Reduction mo-498924.R1 of Diophantine approximation with powers
-- Credit: @Smart-turtle

namespace OMA.R_mo_498924_R1

open UniqueFactorizationMonoid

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

/-- A fixed-form radical estimate restricted to fractions in lowest terms.
The degree factor is absorbed by evaluating the minimal polynomial in the affine chart. -/
def H1 : Prop :=
  ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
        |α - (A : ℝ) / (B : ℝ)| < 1 →
        c ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
          ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ

/-- A root gives a uniform linear upper bound on a unit neighbourhood. -/
def H2 : Prop :=
  ∀ (P : Polynomial ℝ) (α : ℝ), P.eval α = 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |α - t| < 1 → |P.eval t| ≤ C * |α - t|

/-- Passing to lowest terms leaves the evaluation unchanged and can only
    decrease the radical factors and the positive denominator penalty. -/
lemma lift_bound (h : H1) :
    ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
        ∀ A B : ℤ, A ≠ 0 → 0 < B → |α - (A : ℝ) / (B : ℝ)| < 1 →
          c ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
            ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ := by
  intro α hi hd δ hδ
  obtain ⟨c, hc, hmin⟩ := h α hi hd δ hδ
  refine ⟨c, hc, ?_⟩
  intro A B ha hb hnear
  obtain ⟨a, b, ha', hb', cop, heq, da, db, hle⟩ := reduce_pair A B ha hb
  have low := hmin a b ha' hb' cop (by rw [heq]; exact hnear)
  rw [heq] at low
  have hA := natRadCast_mono da (Int.natAbs_pos.mpr ha).ne'
  have hB := natRadCast_mono db (Int.natAbs_pos.mpr hb.ne').ne'
  have hpow : (b : ℝ) ^ δ ≤ (B : ℝ) ^ δ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hδ.le
  apply low.trans
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hB
      (by positivity) (by positivity)) hpow (by positivity) (by positivity)

theorem main : H1 → H2 → MO498924RegisteredTarget := by
  intro hform hroot m n hm hn _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have heta : 1 + (n : ℝ) / m < 2 * (n : ℝ) := by
    have h : (n : ℝ) / m ≤ n := (div_le_self hn0.le (by linarith))
    linarith
  refine ⟨1 + (n : ℝ) / m, heta, ?_⟩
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
  obtain ⟨c, hc, hD⟩ := lift_bound hform α hi hd (ε / n) (by positivity)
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
  have hu3 : u / Real.rpow (y : ℝ) (1 + (n : ℝ) / m + ε) ≤ u :=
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
    have he : ((y : ℝ) ^ n) ^ (ε / (n : ℝ)) = (y : ℝ) ^ ε := by
      rw [← Real.rpow_natCast (y : ℝ) n, ← Real.rpow_mul hy0.le,
        mul_div_cancel₀ _ hn0.ne']
    rw [he] at h₀
    have hb := (radical_bound x hx).trans (numerator_bound α x y m n hm hy0 ht)
    have hb' := radical_bound y hy.ne'
    rw [abs_of_pos hy0] at hb'
    have hLc := hL t ht
    have hfinal : c ≤ |α - t| * ((y : ℝ) ^ (1 + (n : ℝ) / m + ε)) * K := by
      calc
        c ≤ |P.eval t| * ((radical x.natAbs : ℕ) : ℝ) * ((radical y.natAbs : ℕ) : ℝ) *
              (y : ℝ) ^ ε := h₀
        _ ≤ C * |α - t| * ((|α| + 1) * (y : ℝ) ^ ((n : ℝ) / m)) * y *
              (y : ℝ) ^ ε := by gcongr
        _ = _ := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_one]
          unfold K
          ring
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hy0 (1 + (n : ℝ) / m + ε))).mpr
      (hu2.trans ((div_le_iff₀ hK).mpr hfinal))
  · exact hu3.trans ((hu1.trans (min_le_left _ _)).trans (le_of_not_gt ht))

end OMA.R_mo_498924_R1


-- Step mo-498924.R1.H2
-- Credit: @Smart-turtle

open Polynomial

theorem mo498924_h2 : OMA.R_mo_498924_R1.H2 := by
  intro P α h
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot α from h)
  obtain ⟨x, _, hx⟩ :=
    (isCompact_Icc (a := α - 1) (b := α + 1)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith)) Q.continuous.abs.continuousOn
  refine ⟨|Q.eval x| + 1, by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ Set.Icc (α - 1) (α + 1) := by
    rcases abs_lt.mp ht with ⟨h₁, h₂⟩
    constructor <;> linarith
  have hb : |Q.eval t| ≤ |Q.eval x| := hx ht'
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, abs_mul, abs_sub_comm t α, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-! Conditional integration file, not an LTS submission.
    The premise is the fixed square-free binary-form radical estimate
    for the homogenization of P multiplied by the two coordinates. -/

namespace MO498924Conditional

open Polynomial UniqueFactorizationMonoid

def BinaryRadicalBound : Prop :=
  ∀ P : ℤ[X], P.Monic → Irreducible (P.map (algebraMap ℤ ℚ)) →
    2 ≤ P.natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
        (P.scaleRoots B).eval A ≠ 0 →
        c * (B : ℝ) ^ P.natDegree ≤
          ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) *
          ((radical ((P.scaleRoots B).eval A).natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ

theorem h1_of_binaryRadical (h : BinaryRadicalBound) : OMA.R_mo_498924_R1.H1 := by
  intro α hα hd δ hδ
  let P := minpoly ℤ α
  have hmap : P.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hα).symm
  have hP : P.Monic := minpoly.monic hα
  have hirr : Irreducible (minpoly ℚ α) :=
    minpoly.irreducible (hα.tower_top : IsIntegral ℚ α)
  have hdeg : (minpoly ℚ α).natDegree = P.natDegree := by
    rw [← hmap, hP.natDegree_map]
  obtain ⟨c, hc, hh⟩ := h P hP (by rw [hmap]; exact hirr) (by omega) δ hδ
  refine ⟨c, hc, ?_⟩
  intro A B hA hB hcop _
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
      simpa [v] using (Polynomial.hom_eval₂ (p := P.scaleRoots B)
        (RingHom.id ℤ) (algebraMap ℤ ℝ) A)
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
  have hl := hh A B hA hB hcop hv
  have hr : ((radical v.natAbs : ℕ) : ℝ) ≤ |(v : ℝ)| := by
    have hdv : radical v.natAbs ≤ v.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hv) radical_dvd_self
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hdv
  have hp : 0 < (B : ℝ) ^ P.natDegree := pow_pos hB' _
  apply (le_of_mul_le_mul_right ?_ hp)
  calc
    c * (B : ℝ) ^ P.natDegree ≤
        ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) *
        ((radical v.natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ := hl
    _ ≤ ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) *
        |(v : ℝ)| * (B : ℝ) ^ δ := by gcongr
    _ = (|w| * ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) *
        (B : ℝ) ^ δ) * (B : ℝ) ^ P.natDegree := by
      rw [heval, abs_mul, abs_of_pos hp]
      ring

theorem registeredTarget_of_binaryRadical (h : BinaryRadicalBound) :
    MO498924RegisteredTarget :=
  OMA.R_mo_498924_R1.main (h1_of_binaryRadical h) mo498924_h2

end MO498924Conditional


/- The standard fixed binary form radical inequality written for
   G(A,B) = A * B * (P.scaleRoots B).eval A.
   This is an input proposition, not a new axiom. -/

namespace MO498924FixedForm
open Polynomial UniqueFactorizationMonoid

def FixedFormRadical : Prop :=
  ∀ P : ℤ[X], P.Monic → Irreducible (P.map (algebraMap ℤ ℚ)) →
    2 ≤ P.natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
      (P.scaleRoots B).eval A ≠ 0 →
      c * (B : ℝ) ^ ((P.natDegree : ℝ) - δ) ≤
        ((radical (A * B * (P.scaleRoots B).eval A).natAbs : ℕ) : ℝ)

theorem radicalProductLE (a b c : ℕ) :
    radical (a * b * c) ≤ radical a * radical b * radical c := by
  have h₁ : radical (a * b * c) ∣ radical (a * b) * radical c := radical_mul_dvd
  have h₂ : radical (a * b) ∣ radical a * radical b := radical_mul_dvd
  have h₃ : radical (a * b * c) ∣ radical a * radical b * radical c :=
    h₁.trans (mul_dvd_mul_right h₂ (radical c))
  exact Nat.le_of_dvd (by
    have hp (n : ℕ) : 0 < radical n := Nat.pos_of_ne_zero radical_ne_zero
    exact Nat.mul_pos (Nat.mul_pos (hp a) (hp b)) (hp c)) h₃

theorem binaryRadical_of_fixedForm (h : FixedFormRadical) :
    MO498924Conditional.BinaryRadicalBound := by
  intro P hm hi hd δ hδ
  obtain ⟨c, hc, hC⟩ := h P hm hi hd δ hδ
  refine ⟨c, hc, ?_⟩
  intro A B hA hB hcop hne
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpow : (B : ℝ) ^ ((P.natDegree : ℝ) - δ) * (B : ℝ) ^ δ =
      (B : ℝ) ^ P.natDegree := by
    rw [← Real.rpow_add hB', sub_add_cancel, Real.rpow_natCast]
  have hr : ((radical (A * B * (P.scaleRoots B).eval A).natAbs : ℕ) : ℝ) ≤
      ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) *
      ((radical ((P.scaleRoots B).eval A).natAbs : ℕ) : ℝ) := by
    simp only [Int.natAbs_mul, ← Nat.cast_mul]
    exact_mod_cast radicalProductLE A.natAbs B.natAbs ((P.scaleRoots B).eval A).natAbs
  rw [← hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC A B hA hB hcop hne).trans hr) (by positivity)

theorem h1_of_fixedForm (h : FixedFormRadical) : OMA.R_mo_498924_R1.H1 :=
  MO498924Conditional.h1_of_binaryRadical (binaryRadical_of_fixedForm h)

end MO498924FixedForm

namespace OMA.R_mo_498924_R1
open UniqueFactorizationMonoid

/-- A one-sided denominator estimate sufficient for the exact registered goal.
It is an input proposition here, not asserted as a theorem. -/
def DenominatorEstimate : Prop :=
  ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
        c ≤ |α - (A : ℝ) / (B : ℝ)| *
          ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ (1 + δ)

theorem original_of_denominatorEstimate (h : DenominatorEstimate) : MO498924RegisteredTarget := by
  intro m n hm hn hmn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨1 + (n : ℝ), by linarith, ?_⟩
  intro α hα hd ε hε
  have ha : α ≠ 0 := by
    intro h0
    rw [h0, minpoly.zero, Polynomial.natDegree_X] at hd
    omega
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨c, hc, hC⟩ := h α hα hd (ε / n) (by positivity)
  refine ⟨min |α| c, lt_min (abs_pos.mpr ha) hc, ?_⟩
  intro x y hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hy0 : (0 : ℝ) < y := by linarith
  by_cases hx : x = 0
  · subst x
    rw [Int.cast_zero, zero_pow (by omega : m ≠ 0), zero_div, sub_zero]
    apply (div_le_self (by positivity) (Real.one_le_rpow hy1 (by positivity))).trans
    exact min_le_left _ _
  obtain ⟨A, B, hA, hB, hcop, hfrac, _, hdvd, hle⟩ :=
    reduce_pair (x ^ m) (y ^ n) (pow_ne_zero _ hx) (pow_pos hy n)
  have hpa := hC A B hA hB hcop
  rw [hfrac, Int.cast_pow, Int.cast_pow] at hpa
  have hrad : ((radical B.natAbs : ℕ) : ℝ) ≤ (y : ℝ) := by
    have hr := natRadCast_mono hdvd (Int.natAbs_pos.mpr (pow_pos hy n).ne').ne'
    rw [Int.natAbs_pow, radical_pow _ (by omega : n ≠ 0)] at hr
    exact hr.trans ((radical_bound y hy.ne').trans_eq (abs_of_pos hy0))
  have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast hB.le
  have hBle : (B : ℝ) ≤ (y : ℝ) ^ n := by exact_mod_cast hle
  have hp := Real.rpow_le_rpow hB0 hBle (by positivity : 0 ≤ 1 + ε / (n : ℝ))
  rw [← Real.rpow_natCast (y : ℝ) n, ← Real.rpow_mul hy0.le] at hp
  have he : (n : ℝ) * (1 + ε / n) = n + ε := by field_simp
  rw [he] at hp
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)).mpr
  apply (min_le_right |α| c).trans
  calc
    c ≤ |α - (x : ℝ)^m / (y : ℝ)^n| *
        ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ (1 + ε / (n : ℝ)) := hpa
    _ ≤ |α - (x : ℝ)^m / (y : ℝ)^n| *
        (y : ℝ) * (y : ℝ) ^ ((n : ℝ) + ε) := by gcongr
    _ = |α - (x : ℝ)^m / (y : ℝ)^n| *
        (y : ℝ) ^ (1 + (n : ℝ) + ε) := by
      rw [add_assoc, Real.rpow_add hy0 (1 : ℝ) ((n : ℝ) + ε), Real.rpow_one]
      ring

end OMA.R_mo_498924_R1
