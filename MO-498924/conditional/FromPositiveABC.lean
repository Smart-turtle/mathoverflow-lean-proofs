import OMAStatements.S_mo_498924
import Mathlib

/-!
# MO-498924 from the positive-integer ABC theorem

This is a checker-tested conditional transfer, not an LTS solution.
The only input to `registered_from_abc` is the usual integer abc theorem.
The Belyi block adapts OpenAI's Apache-2.0 source at commit
0a7d702ba75db81ba09de7600adeefcd637588c1. See Belyi-OpenAI-LICENSE.txt.
The final endpoint adapts Smart-turtle's work on PR #290617.
-/


/- Adapted from OpenAI, openai/math, lean/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean.
   Changes: Mathlib-only single-file format, stop after exists_belyi; add marked factorization. -/


open Polynomial

namespace OAI.NumberTheory.Vojta.Unbounded

namespace Belyi

variable {K : Type*} [Field K] [CharZero K]

/-- Existence of a polynomial taking the prescribed marks, and all roots of
its derivative, into the two-point set. -/
private def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1

private lemma compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)

/-! ## Rational marks -/

private lemma exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩

variable (K) in
/-- Identify two marks and introduce no other critical points besides the
three indicated marks. The normalization ensures we can keep 0 and 1 in
the list. -/
private lemma merge {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc,
    fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hd))
      (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (by positivity))
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))

private lemma rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩

private lemma Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩

private lemma rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-! ## From algebraic to rational -/

variable (K) in
/-- The images of the roots of `p` under `f` can be covered by a polynomial
of degree no higher than `p`: take the minimal polynomial of `f mod p`. -/
private lemma cover_images {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)

private lemma algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)

/-! ## Reduced fiber polynomial -/

/-
The root-count rewrites in `dvd_of_dvd_derivative` and `dvd_support_pow`
are adapted from the proof of `Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul`
in Mathlib.FieldTheory.IsAlgClosed.Basic.
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/
/-- Multiplicity argument: `d` divides `P'`, so at every root of `P`, its
multiplicity is at most the multiplicity of `P` minus one. If in addition
every root of `d` is a root of `P`, then `d` divides `P`. -/
private lemma dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  classical
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _

/-- If `P` divides `P' E`, all roots of `P` are roots of `E`.
Thus `P` divides `E ^ deg P`. -/
private lemma dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

/-- With both hypotheses, the quotient `E = P/d` thus still
vanishes at every root of `P`. Here we descend that statement to ℚ. -/
private lemma quotient [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE

end Belyi

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]

/-- Belyi polynomial and polynomial for its marked fibers.
Every prescribed mark goes to 0 or 1 under `R`, since `E` divides `R(R-1)`.
Critical points also go to 0 or 1, since `R'` divides `R(R-1)`.
The power divisibility ensures that `E` vanishes at every point over 0
or 1. -/
theorem exists_belyi (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := Belyi.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ aeval x (derivative R) = 0) :
      aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [natDegree_mul (ne_zero_of_natDegree_gt hR)
      (ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : derivative R ∣ derivative P := by
    unfold P
    rw [derivative_mul, derivative_sub, derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := Belyi.quotient hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hP)
    rw [hE, natDegree_mul hnz.1 hnz.2, natDegree_derivative] at hPdeg
    omega
  · have := map_dvd (aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hx => pow_ne_zero _ hx this


end OAI.NumberTheory.Vojta.Unbounded

open Polynomial
namespace MO498924Geometry

/-- A rational polynomial covering for the marked divisor 0 + V(P) + ∞.
    The degree left over after removing X*P is exactly deg R - deg P. -/
private theorem factor_aux (K : Type*) [Field K] [CharZero K] [IsAlgClosure ℚ K] {P : ℚ[X]} (hirr : Irreducible P) (hd : 2 ≤ P.natDegree) :
    ∃ R Q : ℚ[X], 0 < R.natDegree ∧ Q ≠ 0 ∧
      P.natDegree + Q.natDegree = R.natDegree ∧
      R * (R - 1) = derivative R * (X * P * Q) ∧
      R * (R - 1) ∣ (X * P * Q) ^ (R * (R - 1)).natDegree := by
  classical
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
  obtain ⟨R,E,hR,hE,heq,hdiv,hS⟩ :=
    OAI.NumberTheory.Vojta.Unbounded.exists_belyi ({0,x} : Finset K)
  have hp : P ∣ E := (hirr.dvd_iff_aeval_eq_zero hx).mp (hS x (by simp))
  have hz : (X : ℚ[X]) ∣ E := by
    exact (irreducible_X.dvd_iff_aeval_eq_zero (p := (X : ℚ[X]))
      (b := (0 : K)) (by simp)).mp (hS 0 (by simp))
  have hcop : IsCoprime (X : ℚ[X]) P := by
    refine (irreducible_X : Irreducible (X : ℚ[X])).coprime_iff_not_dvd.mpr ?_
    intro h
    apply (show ¬P.IsRoot 0 from hirr.not_isRoot_of_natDegree_ne_one (by omega))
    obtain ⟨T,hT⟩ := h
    simp [IsRoot, hT]
  obtain ⟨Q,rfl⟩ := hcop.mul_dvd hz hp
  have hne : X * P * Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (X * P * Q).natDegree by omega)
  have hn := mul_ne_zero_iff.mp hne
  refine ⟨R,Q,hR,hn.2,?_,heq,hdiv⟩
  rw [natDegree_mul hn.1 hn.2, natDegree_mul X_ne_zero hirr.ne_zero, natDegree_X] at hE
  omega
theorem belyi_factor {P : ℚ[X]} (hirr : Irreducible P) (hd : 2 ≤ P.natDegree) :
    ∃ R Q : ℚ[X], 0 < R.natDegree ∧ Q ≠ 0 ∧
      P.natDegree + Q.natDegree = R.natDegree ∧
      R * (R - 1) = derivative R * (X * P * Q) ∧
      R * (R - 1) ∣ (X * P * Q) ^ (R * (R - 1)).natDegree := by
  have hh : ∃ K : Type, ∃ _ : Field K, ∃ _ : CharZero K, IsAlgClosure ℚ K := by
    refine ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, ?_⟩
    have conv : ∀ A : Algebra ℚ (AlgebraicClosure ℚ), ∀ t, @IsAlgClosure ℚ (AlgebraicClosure ℚ) _ _ A t := by
      intro A
      rw [Subsingleton.elim A (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ (AlgebraicClosure ℚ))]
      intro t
      exact AlgebraicClosure.instIsAlgClosure ℚ
    apply conv
  obtain ⟨K,hk,hc,ha⟩ := hh
  exact factor_aux K hirr hd
end MO498924Geometry



open Polynomial
namespace MO498924Transfer

theorem clearPositive (P : ℚ[X]) :
    ∃ (D : ℤ) (G : ℤ[X]), 0 < D ∧ G.natDegree = P.natDegree ∧
      G.map (algebraMap ℤ ℚ) = C (D : ℚ) * P := by
  let G := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  change G.map (algebraMap ℤ ℚ) = d • P at he
  have hdne : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hcast : (d : ℚ) ≠ 0 := by exact_mod_cast hdne
  have he' : G.map (algebraMap ℤ ℚ) = C (d : ℚ) * P := by
    rw [he, C_mul']
    exact (algebraMap_smul ℚ d P).symm
  have hG : G.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (p := G) (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)), he',
      natDegree_C_mul hcast]
  rcases lt_or_gt_of_ne hdne with h | h
  · refine ⟨-d, -G, by omega, by simpa using hG, ?_⟩
    simpa using congrArg Neg.neg he'
  · exact ⟨d, G, h, hG, he'⟩

theorem intHomEval {P : ℚ[X]} {G : ℤ[X]} {D : ℤ}
    (hdeg : G.natDegree = P.natDegree)
    (hmap : G.map (algebraMap ℤ ℚ) = C (D : ℚ) * P)
    {K : Type*} [Field K] [CharZero K]
    {A B : ℤ} (hb : B ≠ 0) :
    (((G.scaleRoots B).eval A : ℤ) : K) =
      (D : K) * (B : K) ^ P.natDegree * P.eval₂ (algebraMap ℚ K) ((A : K) / (B : K)) := by
  let t := (A : K) / (B : K)
  have hbK : (B : K) ≠ 0 := by exact_mod_cast hb
  have ht : (B : K) * t = A := by dsimp [t]; field_simp
  have hg : (((G.scaleRoots B).eval A : ℤ) : K) =
      (G.scaleRoots B).eval₂ (algebraMap ℤ K) (A : K) := by
    exact (Polynomial.eval₂_at_apply (p := G.scaleRoots B) (algebraMap ℤ K) A).symm
  have h₁ : G.eval₂ (algebraMap ℤ K) t =
      (D : K) * P.eval₂ (algebraMap ℚ K) t := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← eval₂_map, hmap, eval₂_mul, eval₂_C]
    simp
  conv_lhs => rw [hg, ← ht]
  have hh := Polynomial.scaleRoots_eval₂_mul (algebraMap ℤ K) t B (p := G)
  change (G.scaleRoots B).eval₂ (algebraMap ℤ K) ((B : K) * t) =
    (B : K) ^ G.natDegree * G.eval₂ (algebraMap ℤ K) t at hh
  rw [hh, h₁, hdeg]
  change (B : K) ^ P.natDegree * ((D : K) * P.eval₂ _ t) =
    (D : K) * (B : K) ^ P.natDegree * P.eval₂ _ t
  ring

end MO498924Transfer

open Polynomial
namespace MO498924Transfer

theorem clearBelyi {P S T : ℚ[X]} {L : ℕ}
    (ht : L * S.natDegree = 2 * P.natDegree + T.natDegree)
    (hprod : S ^ L = P * (P - 1) * T) :
    ∃ (D E F : ℤ) (G H J : ℤ[X]),
      0 < D ∧ 0 < E ∧ 0 < F ∧
      G.natDegree = P.natDegree ∧ H.natDegree = S.natDegree ∧
      J.natDegree = T.natDegree ∧
      G.map (algebraMap ℤ ℚ) = C (D : ℚ) * P ∧
      H.map (algebraMap ℤ ℚ) = C (E : ℚ) * S ∧
      J.map (algebraMap ℤ ℚ) = C (F : ℚ) * T ∧
      ∀ (A B : ℤ), B ≠ 0 →
        let g := (G.scaleRoots B).eval A
        let h := (H.scaleRoots B).eval A
        let j := (J.scaleRoots B).eval A
        let v := D * B ^ P.natDegree
        D ^ 2 * F * h ^ L = E ^ L * g * (g - v) * j := by
  obtain ⟨D, G, hD, hdG, hmG⟩ := clearPositive P
  obtain ⟨E, H, hE, hdH, hmH⟩ := clearPositive S
  obtain ⟨F, J, hF, hdJ, hmJ⟩ := clearPositive T
  refine ⟨D,E,F,G,H,J,hD,hE,hF,hdG,hdH,hdJ,hmG,hmH,hmJ,?_⟩
  intro A B hB
  dsimp only
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub]
  rw [intHomEval hdG hmG hB, intHomEval hdH hmH hB, intHomEval hdJ hmJ hB]
  let t := (A : ℚ) / (B : ℚ)
  have hev := congrArg (eval t) hprod
  simp only [eval_mul, eval_pow, eval_sub, eval_one] at hev
  change (D : ℚ) ^ 2 * (F : ℚ) * ((E : ℚ) * (B : ℚ) ^ S.natDegree * S.eval t) ^ L =
    (E : ℚ) ^ L * ((D : ℚ) * (B : ℚ) ^ P.natDegree * P.eval t) *
      ((D : ℚ) * (B : ℚ) ^ P.natDegree * P.eval t - (D : ℚ) * (B : ℚ) ^ P.natDegree) *
      ((F : ℚ) * (B : ℚ) ^ T.natDegree * T.eval t)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm S.natDegree L, ht, pow_add, pow_mul, hev]
  ring

end MO498924Transfer

open Polynomial
namespace MO498924Transfer

theorem scaledEval_congruence (G : ℤ[X]) (A : ℤ) (B : ℕ) :
    (B : ℤ) ∣ (G.scaleRoots (B : ℤ)).eval A - G.leadingCoeff * A ^ G.natDegree := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc : ((B : ℤ) : ZMod B) = 0 := by simp
  have hpoly : (G.scaleRoots (B : ℤ)).map (Int.castRingHom (ZMod B)) =
      C (G.leadingCoeff : ZMod B) * X ^ G.natDegree := by
    ext n
    simp only [coeff_map, Int.coe_castRingHom, coeff_scaleRoots, Int.cast_mul, Int.cast_pow,
      hc, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy n G.natDegree with hn | hn | hn
    · have ht : G.natDegree - n ≠ 0 := by omega
      simp [ht, show n ≠ G.natDegree by omega]
    · subst n
      simp
    · rw [coeff_eq_zero_of_natDegree_lt hn]
      simp [show n ≠ G.natDegree by omega]
  have he := congrArg (eval (A : ZMod B)) hpoly
  simpa [← eval₂_eq_eval_map, eval₂_at_apply, eval_mul] using sub_eq_zero.mpr he

end MO498924Transfer


namespace MO498924Arithmetic
open UniqueFactorizationMonoid

theorem cross_of_rat {q : ℚ} {G H : ℤ} (hH : H ≠ 0) (hq : q = (G : ℚ) / H) :
    q.num * H = (q.den : ℤ) * G := by
  have he := Rat.num_div_den q
  rw [hq] at he
  have hq' : (q.num : ℚ) / q.den = (G : ℚ) / H := (Rat.num_div_den q).trans hq
  have ht := (div_eq_div_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)
    (by exact_mod_cast hH : (H : ℚ) ≠ 0)).mp hq'
  rw [mul_comm (G : ℚ)] at ht
  exact_mod_cast ht

theorem den_dvd_kept {A B g a D : ℤ} {k : ℕ} {q : ℚ}
    (hc : Nat.Coprime A.natAbs B.natAbs)
    (hmod : B ∣ g - a * A ^ k)
    (he : q.num * (D * B ^ k) = (q.den : ℤ) * g) :
    B ^ k ∣ (q.den : ℤ) * a ^ k := by
  have hcg : IsCoprime B A := Int.isCoprime_iff_gcd_eq_one.mpr hc.symm.gcd_eq_one
  have hdg : B ^ k ∣ (q.den : ℤ) * g := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hs : B ^ k ∣ (q.den : ℤ) * (g - a * A ^ k) ^ k :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hmod k) _
  have hdiff : g ∣ (g - a * A ^ k) ^ k - (-(a * A ^ k)) ^ k :=
    Int.modEq_iff_dvd.mp (Int.ModEq.pow k (show -(a * A ^ k) ≡ g - a * A ^ k [ZMOD g] from
      Int.modEq_iff_dvd.mpr (by ring_nf; exact dvd_refl _)))
  have h1 := hdg.trans (mul_dvd_mul_left (q.den : ℤ) hdiff)
  rw [mul_sub] at h1
  have ht := (dvd_sub_right hs).mp h1
  rw [← neg_one_mul, mul_pow, mul_pow, ← mul_assoc, mul_comm (q.den : ℤ), mul_assoc,
    ← mul_assoc (q.den : ℤ)] at ht
  have ht' : B ^ k ∣ (q.den : ℤ) * a ^ k * (A ^ k) ^ k :=
    (isUnit_one.neg.pow k).dvd_mul_left.mp ht
  exact (hcg.pow_left.pow_right.pow_right).dvd_of_dvd_mul_right ht'

theorem den_lower {A B g a D : ℤ} {k : ℕ} {q : ℚ}
    (hc : Nat.Coprime A.natAbs B.natAbs) (ha : a ≠ 0)
    (hmod : B ∣ g - a * A ^ k)
    (he : q.num * (D * B ^ k) = (q.den : ℤ) * g) :
    B.natAbs ^ k ≤ q.den * a.natAbs ^ k := by
  have hs := Int.natAbs_dvd_natAbs.mpr (den_dvd_kept hc hmod he)
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hs
  exact Nat.le_of_dvd (Nat.mul_pos q.den_pos (pow_pos (Int.natAbs_pos.mpr ha) _)) hs

theorem reduced_dvd {q : ℚ} {G H : ℤ}
    (he : q.num * H = (q.den : ℤ) * G) :
    (q.den : ℤ) ∣ H ∧ q.num * ((q.den : ℤ) - q.num) ∣ G * (G - H) := by
  have hh : (q.den : ℤ) ∣ H :=
    q.isCoprime_num_den.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right _ _)
  refine ⟨hh, ?_⟩
  obtain ⟨r,hr⟩ := hh
  have ht : q.num * r = G := by
    apply mul_left_cancel₀ (show (q.den : ℤ) ≠ 0 by exact_mod_cast q.den_ne_zero)
    rw [← he, hr]
    ring
  refine ⟨-(r^2), ?_⟩
  rw [← ht, hr]
  ring

theorem reduced_input {q : ℚ} {G H : ℤ}
    (he : q.num * H = (q.den : ℤ) * G) (hG : G * (G - H) ≠ 0) :
    q.num ≠ 0 ∧ (q.den : ℤ) - q.num ≠ 0 ∧
      Nat.Coprime q.num.natAbs ((q.den : ℤ) - q.num).natAbs := by
  have hn := ne_zero_of_dvd_ne_zero hG (reduced_dvd he).2
  have hp : IsCoprime q.num ((q.den : ℤ) - q.num) := by
    simpa using (IsCoprime.sub_mul_left_right_iff (x := q.num) (y := (q.den : ℤ))
      (z := 1)).mpr q.isCoprime_num_den
  exact ⟨(mul_ne_zero_iff.mp hn).1, (mul_ne_zero_iff.mp hn).2, Int.isCoprime_iff_gcd_eq_one.mp hp⟩

theorem radical_cost {u C h : ℤ} {L : ℕ} (hd : u ∣ C * h ^ L)
    (hC : C ≠ 0) (hh : h ≠ 0) :
    radical u.natAbs ≤ C.natAbs * radical h.natAbs := by
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_pow] at hd'
  have hh' : C.natAbs * h.natAbs ^ L ≠ 0 := by simp [hC,hh]
  exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hC) (Nat.pos_of_ne_zero radical_ne_zero))
    ((radical_dvd_radical hd' hh').trans
      (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_pow_dvd)))

theorem reduced_radicals {q : ℚ} {G D B C h : ℤ} {k L : ℕ}
    (he : q.num * (D * B ^ k) = (q.den : ℤ) * G)
    (hd : G * (G - D * B ^ k) ∣ C * h ^ L)
    (hD : D ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hh : h ≠ 0) :
    radical (q.num * ((q.den : ℤ) - q.num)).natAbs ≤ C.natAbs * h.natAbs ∧
    radical q.den ≤ D.natAbs * radical B.natAbs := by
  refine ⟨(radical_cost ((reduced_dvd he).2.trans hd) hC hh).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) radical_dvd_self)), ?_⟩
  simpa using radical_cost (reduced_dvd he).1 hD hB

end MO498924Arithmetic


namespace MO498924Arithmetic
open UniqueFactorizationMonoid

theorem reduced_radical_bound {q : ℚ} {G D B C h : ℤ} {k L : ℕ}
    (he : q.num * (D * B ^ k) = (q.den : ℤ) * G)
    (hd : G * (G - D * B ^ k) ∣ C * h ^ L)
    (hD : D ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hh : h ≠ 0) :
    radical (q.num.natAbs * ((q.den : ℤ) - q.num).natAbs * q.den) ≤
      (C.natAbs * h.natAbs) * (D.natAbs * radical B.natAbs) := by
  obtain ⟨h₁,h₂⟩ := reduced_radicals he hd hD hB hC hh
  rw [Int.natAbs_mul] at h₁
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero radical_ne_zero)
    (Nat.pos_of_ne_zero radical_ne_zero)) radical_mul_dvd).trans (Nat.mul_le_mul h₁ h₂)

/-- Exact positive-integer ABC input, using the product-of-prime-factors normalization.
    This is a proposition, not an assertion or a new axiom. -/
def PositiveABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a + b = c → (c : ℝ) < K * (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

theorem positive_to_defect (habc : PositiveABC) {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ^ (1 - σ) ≤ M * ((radical (a*b*c) : ℕ) : ℝ) := by
  let ε := σ / (1 - σ)
  have hr : 0 < 1 - σ := by linarith
  have he : 0 < ε := div_pos h₀ hr
  have hmul : (1 + ε) * (1 - σ) = 1 := by
    dsimp [ε]
    field_simp
    ring
  obtain ⟨K,hK⟩ := habc ε he
  refine ⟨(max 1 K) ^ (1 - σ), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro a b c ha hb hc hp hs
  have hac : a.Coprime c := by rw [← hs, Nat.coprime_self_add_right]; exact hp
  have hbc : b.Coprime c := by rw [← hs, add_comm, Nat.coprime_self_add_right]; exact hp.symm
  have hpair : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact hp | exact hp.symm | exact hac | exact hac.symm |
        exact hbc | exact hbc.symm
  have hu := hK a b c ha hb hc hpair hs
  have hbnd : (c : ℝ) ≤ max 1 K * ((radical (a*b*c) : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact hu.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hf := Real.rpow_le_rpow (by positivity) hbnd hr.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    hmul, Real.rpow_one] at hf
  exact hf

theorem signed_defect (habc : PositiveABC) {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℚ, q.num ≠ 0 → (q.den : ℤ) - q.num ≠ 0 →
      (q.den : ℝ) ^ (1 - σ) ≤ M * ((radical (q.num.natAbs *
        ((q.den : ℤ) - q.num).natAbs * q.den) : ℕ) : ℝ) := by
  obtain ⟨M,hM,h⟩ := positive_to_defect habc h₀ h₁
  refine ⟨M,hM,?_⟩
  intro q hU hW
  have hu := Int.natAbs_pos.mpr hU
  have hw := Int.natAbs_pos.mpr hW
  have hv := q.den_pos
  have huv := q.reduced
  have huw : Nat.Coprime q.num.natAbs ((q.den : ℤ) - q.num).natAbs := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    simpa using (IsCoprime.sub_mul_left_right_iff (x := q.num) (y := (q.den : ℤ))
      (z := 1)).mpr q.isCoprime_num_den
  have hwv : Nat.Coprime ((q.den : ℤ) - q.num).natAbs q.den := by
    have hh : IsCoprime ((q.den : ℤ) - q.num) (q.den : ℤ) := by
      simpa using (IsCoprime.mul_sub_left_left_iff (x := q.num) (y := (q.den : ℤ))
        (z := 1)).mpr q.isCoprime_num_den
    have : Nat.Coprime ((q.den : ℤ) - q.num).natAbs (q.den : ℤ).natAbs :=
      Int.isCoprime_iff_gcd_eq_one.mp hh
    simpa using this
  have split : q.num.natAbs + ((q.den : ℤ) - q.num).natAbs = q.den ∨
      q.num.natAbs + q.den = ((q.den : ℤ) - q.num).natAbs ∨
      ((q.den : ℤ) - q.num).natAbs + q.den = q.num.natAbs := by omega
  rcases split with hh | hh | hh
  · exact h _ _ _ hu hw hv huw hh
  · have hf := h _ _ _ hu hv hw huv hh
    rw [mul_right_comm] at hf
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by linarith)).trans hf
  · have hf := h _ _ _ hw hv hu hwv hh
    rw [mul_comm _ q.num.natAbs, ← mul_assoc] at hf
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by linarith)).trans hf
end MO498924Arithmetic



namespace MO498924Transfer

noncomputable def slack (k : ℕ) (ε : ℝ) : ℝ := min (1 / 2 : ℝ) (ε / k)

theorem slack_pos {k : ℕ} {ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    0 < slack k ε := by
  exact lt_min (by norm_num) (div_pos he (by exact_mod_cast hk))

theorem lower_from_powers {k : ℕ} {ε B V K C r err : ℝ}
    (hk : 0 < k) (_he : 0 < ε) (hB : 1 ≤ B) (hV : 0 < V)
    (hK : 0 < K) (hC : 0 < C) (hr : 0 < r) (hh : 0 ≤ err)
    (hd : B ^ k ≤ V * K)
    (habc : V ^ (1 - slack k ε) ≤ C * r * (B ^ (k + 1) * err)) :
    (K ^ (1 - slack k ε) * C)⁻¹ ≤ err * r * B ^ (1 + ε) := by
  let s := slack k ε
  have h0 : 0 < B := by linarith
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ ε / (k : ℝ) := min_le_right _ _
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hkr).mp hs2
  have h1s : 0 ≤ 1 - s := by linarith
  have hlow :=
    Real.rpow_le_rpow (show 0 ≤ B ^ k by positivity) hd h1s
  rw [← Real.rpow_natCast B k, ← Real.rpow_mul h0.le, Real.mul_rpow hV.le hK.le] at hlow
  change B ^ ((k : ℝ) * (1 - s)) ≤ V ^ (1 - s) * K ^ (1 - s) at hlow
  have hL : 0 < K ^ (1 - s) * C := mul_pos (Real.rpow_pos_of_pos hK _) hC
  have hbb := mul_le_mul_of_nonneg_right habc (Real.rpow_nonneg hK.le (1 - s))
  change V ^ (1 - s) * K ^ (1 - s) ≤ _ at hbb
  have hbase := hlow.trans hbb
  rw [← Real.rpow_natCast B (k + 1), Nat.cast_add, Nat.cast_one] at hbase
  have hx : (k : ℝ) + 1 = (k : ℝ) * (1 - s) + (1 + (k : ℝ) * s) := by ring
  rw [hx, Real.rpow_add h0] at hbase
  have hcancel : 1 ≤ (K ^ (1-s) * C) * (err * r * B ^ (1 + (k : ℝ) * s)) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos h0 ((k : ℝ) * (1-s)))).mp
    calc
      1 * B ^ ((k : ℝ) * (1-s)) = B ^ ((k : ℝ) * (1-s)) := one_mul _
      _ ≤ _ := hbase
      _ = _ := by ring
  rw [← one_div]
  apply (div_le_iff₀ hL).mpr
  rw [mul_comm]
  exact hcancel.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith))
      (mul_nonneg hh hr.le)) hL.le)

end MO498924Transfer


open Polynomial

namespace MO498924Transfer

theorem irr_of_minpoly_degree {α : ℝ} (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    Irrational α := by
  rintro ⟨q, rfl⟩
  change 2 ≤ (minpoly ℚ (algebraMap ℚ ℝ q)).natDegree at hd
  rw [minpoly.eq_X_sub_C ℝ q, natDegree_X_sub_C] at hd
  omega

theorem avoid_rational_roots {α : ℝ} (ha : Irrational α) (P : ℚ[X]) (hP : P ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ t : ℚ, |α - (t : ℝ)| < ρ → P.eval t ≠ 0 := by
  let Z : Set ℝ := ((↑) : ℚ → ℝ) '' (P.roots.toFinset : Set ℚ)
  have hfin : Z.Finite := P.roots.toFinset.finite_toSet.image _
  have haZ : α ∈ Zᶜ := by
    rintro ⟨t, _, ht⟩
    exact ha ⟨t, ht⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl α haZ
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro t ht he
  have hball : (t : ℝ) ∈ Metric.ball α r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact (lt_min_iff.mp ht).1
  exact hb hball ⟨t, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr he), rfl⟩

-- Adapted from Smart-turtle's mo-498924.R1.H2.
theorem root_lipschitz (P : ℝ[X]) (α : ℝ) (h : P.IsRoot α) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |α - t| < 1 → |P.eval t| ≤ M * |α - t| := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h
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

end MO498924Transfer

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

end OMA.R_mo_498924_R1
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


open Polynomial UniqueFactorizationMonoid MO498924Arithmetic
namespace MO498924Transfer

theorem getCover {α : ℝ} (ha : IsIntegral ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    ∃ P S T : ℚ[X], 0 < P.natDegree ∧ S.natDegree = P.natDegree + 1 ∧
      S.eval₂ (algebraMap ℚ ℝ) α = 0 ∧
      0 < (P * (P - 1)).natDegree ∧
      S ^ (P * (P - 1)).natDegree = P * (P - 1) * T ∧
      (P * (P - 1)).natDegree * S.natDegree = 2 * P.natDegree + T.natDegree := by
  let f := minpoly ℚ α
  have hf := minpoly.irreducible ha
  obtain ⟨P, Q, hp, hq, hdeg, _, hdvd⟩ := MO498924Geometry.belyi_factor hf hd
  let S : ℚ[X] := X * f * Q
  have hf0 : f ≠ 0 := hf.ne_zero
  have hS0 : S ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hf0) hq
  have hSdeg : S.natDegree = P.natDegree + 1 := by
    dsimp [S]
    rw [natDegree_mul (mul_ne_zero X_ne_zero hf0) hq, natDegree_mul X_ne_zero hf0, natDegree_X]
    change f.natDegree + Q.natDegree = P.natDegree at hdeg
    omega
  have hp0 := ne_zero_of_natDegree_gt hp
  have hp1 : (P - 1).natDegree = P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hp10 : P - 1 ≠ 0 := ne_zero_of_natDegree_gt (hp1.symm ▸ hp)
  have hw : (P * (P - 1)).natDegree = 2 * P.natDegree := by
    rw [natDegree_mul hp0 hp10, hp1]
    omega
  obtain ⟨T, hT⟩ := hdvd
  change S ^ (P * (P - 1)).natDegree = P * (P - 1) * T at hT
  have hT0 : T ≠ 0 := by
    intro ht
    rw [ht, mul_zero] at hT
    exact pow_ne_zero _ hS0 hT
  have heq := congrArg natDegree hT
  rw [natDegree_pow, natDegree_mul (mul_ne_zero hp0 hp10) hT0, hw] at heq
  refine ⟨P,S,T,hp,hSdeg,?_,by omega,hT,by rw [hw]; exact heq⟩
  have hα : f.eval₂ (algebraMap ℚ ℝ) α = 0 := minpoly.aeval ℚ α
  simp [S, hα]

private theorem natAbsReal (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem near_bound (habc : PositiveABC) {k : ℕ} (hk : 0 < k)
    {ε N : ℝ} (he : 0 < ε) (hN : 0 < N) {D C a : ℤ}
    (hD : D ≠ 0) (hC : C ≠ 0) (ha : a ≠ 0) :
    ∃ z : ℝ, 0 < z ∧
    ∀ (A B g h : ℤ) (err : ℝ) (L : ℕ),
    0 < B → Nat.Coprime A.natAbs B.natAbs → 0 ≤ err →
    B ∣ g - a * A ^ k → g * (g - D * B ^ k) ≠ 0 →
    (g * (g - D * B ^ k)) ∣ C * h ^ L → h ≠ 0 →
    |(h : ℝ)| ≤ N * (B : ℝ) ^ (k + 1) * err →
    z ≤ err * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨M, hM, hABC⟩ := signed_defect habc (slack_pos hk he)
    (show slack k ε < 1 from (min_le_left _ _).trans_lt (by norm_num))
  let K : ℝ := (a.natAbs : ℝ) ^ k
  let C' : ℝ := M * (C.natAbs : ℝ) * (D.natAbs : ℝ) * N
  have hK : 0 < K := pow_pos (by exact_mod_cast Int.natAbs_pos.mpr ha) _
  have hC' : 0 < C' := by
    have hc' : (0 : ℝ) < C.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hC
    have hd' : (0 : ℝ) < D.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hD
    exact mul_pos (mul_pos (mul_pos hM hc') hd') hN
  refine ⟨(K ^ (1 - slack k ε) * C')⁻¹, by positivity, ?_⟩
  intro A B g h err L hB hc herr hmod hgg hd hh hsmall
  let v : ℤ := D * B ^ k
  have hv : v ≠ 0 := mul_ne_zero hD (pow_ne_zero _ hB.ne')
  let q : ℚ := (g : ℚ) / (v : ℚ)
  have hq := cross_of_rat hv (show q = (g : ℚ) / (v : ℚ) by rfl)
  have hcross : q.num * (D * B ^ k) = (q.den : ℤ) * g := hq
  obtain ⟨hu, hw, _⟩ := reduced_input hq hgg
  have hx := reduced_radical_bound hcross hd hD hB.ne' hC hh
  have hV : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hrad : 0 < ((radical B.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := B.natAbs))
  have hAr := den_lower hc ha hmod hcross
  have hb' : (B.natAbs : ℝ) = (B : ℝ) := by rw [natAbsReal, abs_of_pos (by exact_mod_cast hB)]
  have hAr' : (B : ℝ) ^ k ≤ (q.den : ℝ) * K := by
    rw [← hb']
    dsimp [K]
    exact_mod_cast hAr
  have hABC' := hABC q hu hw
  have hreal :
      ((radical (q.num.natAbs * ((q.den : ℤ) - q.num).natAbs * q.den) : ℕ) : ℝ) ≤
        (C.natAbs : ℝ) * (h.natAbs : ℝ) * ((D.natAbs : ℝ) * (radical B.natAbs : ℕ)) := by
    exact_mod_cast hx
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  apply lower_from_powers hk he hB' hV hK hC' hrad herr hAr'
  refine hABC'.trans ((mul_le_mul_of_nonneg_left hreal hM.le).trans ?_)
  rw [natAbsReal h]
  have hcalc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by positivity : (0 : ℝ) ≤ C.natAbs))
        (by positivity : (0 : ℝ) ≤ (D.natAbs : ℝ) * (radical B.natAbs : ℕ))) hM.le
  calc
    _ ≤ M * ((C.natAbs : ℝ) * (N * (B : ℝ) ^ (k + 1) * err) *
      ((D.natAbs : ℝ) * (radical B.natAbs : ℕ))) := hcalc
    _ = _ := by dsimp [C']; ring

end MO498924Transfer


open Polynomial UniqueFactorizationMonoid MO498924Arithmetic
namespace MO498924Transfer

theorem denominator_from_abc (habc : PositiveABC) :
    OMA.R_mo_498924_R1.DenominatorEstimate := by
  intro α hα hd ε he
  obtain ⟨P,S,T,hp,hs,hsα,hL,hST,hdeg⟩ := getCover (hα.tower_top : IsIntegral ℚ α) hd
  let k := P.natDegree
  let L := (P * (P - 1)).natDegree
  obtain ⟨D,E,F,G,H,J,hD,hE,hF,hG,hH,hJ,hmg,hmh,hmj,hclear⟩ := clearBelyi hdeg hST
  let C := D^2 * F
  have hCp : 0 < C := by dsimp [C]; positivity
  have hG0 : G ≠ 0 := ne_zero_of_natDegree_gt (hG.symm ▸ hp)
  have hnz : S * (P * (P - 1)) ≠ 0 := mul_ne_zero
      (ne_zero_of_natDegree_gt (show 0 < S.natDegree by omega)) (ne_zero_of_natDegree_gt hL)
  obtain ⟨ρ,hρ,hρ1,hnear⟩ := avoid_rational_roots (irr_of_minpoly_degree hd)
    (S * (P * (P-1))) hnz
  have hSr : (S.map (algebraMap ℚ ℝ)).IsRoot α := by
    change (S.map (algebraMap ℚ ℝ)).eval α = 0
    rwa [← eval₂_eq_eval_map]
  obtain ⟨M,hM,hMest⟩ := root_lipschitz _ α hSr
  let N : ℝ := (E : ℝ) * M
  have hEr : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hN : 0 < N := mul_pos hEr hM
  obtain ⟨z,hz,hzest⟩ := near_bound habc hp he hN hD.ne' hCp.ne' (leadingCoeff_ne_zero.mpr hG0)
  refine ⟨min ρ z, lt_min hρ hz, ?_⟩
  intro A B hA hB hcop
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  let t : ℚ := (A : ℚ) / (B : ℚ)
  let e : ℝ := |α - (t : ℝ)|
  have ht : (t : ℝ) = (A : ℝ) / (B : ℝ) := by simp [t]
  rw [← ht]
  change min ρ z ≤ e * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ (1 + ε)
  by_cases hl : e < ρ
  · let g := (G.scaleRoots B).eval A
    let h := (H.scaleRoots B).eval A
    let j := (J.scaleRoots B).eval A
    let v := D * B ^ k
    have hroot := hnear t hl
    simp only [eval_mul, eval_sub, eval_one, mul_ne_zero_iff] at hroot
    have hgq : (g : ℚ) = (D : ℚ) * (B : ℚ) ^ k * P.eval t := intHomEval hG hmg hB.ne'
    have hhq : (h : ℚ) = (E : ℚ) * (B : ℚ) ^ S.natDegree * S.eval t :=
      intHomEval hH hmh hB.ne'
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    have hEq : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hg0 : g ≠ 0 := by
      intro hg
      exact (mul_ne_zero (mul_ne_zero hDq (pow_ne_zero _ hBq)) hroot.2.1)
        (by simpa [hg] using hgq.symm)
    have hgvq : ((g - v : ℤ) : ℚ) = (D : ℚ) * (B : ℚ) ^ k * (P.eval t - 1) := by
      simp only [Int.cast_sub, hgq, v, Int.cast_mul, Int.cast_pow]
      ring
    have hgv0 : g - v ≠ 0 := by
      intro hg
      exact (mul_ne_zero (mul_ne_zero hDq (pow_ne_zero _ hBq)) hroot.2.2)
        (by simpa [hg] using hgvq.symm)
    have hh0 : h ≠ 0 := by
      intro hg
      exact (mul_ne_zero (mul_ne_zero hEq (pow_ne_zero _ hBq)) hroot.1)
        (by simpa [hg] using hhq.symm)
    have hhbound : |(h : ℝ)| ≤ N * (B : ℝ) ^ (k + 1) * e := by
      have hhR := intHomEval (K := ℝ) hH hmh hB.ne' (A := A)
      change (h : ℝ) = _ at hhR
      rw [← ht, eval₂_eq_eval_map, hs] at hhR
      have hhL := hMest (t : ℝ) (hl.trans_le hρ1)
      rw [hhR, abs_mul, abs_of_pos (mul_pos hEr (pow_pos hBr _))]
      apply (mul_le_mul_of_nonneg_left hhL (by positivity : (0 : ℝ) ≤ E * (B : ℝ) ^ (k + 1))).trans
      dsimp [N, e]
      ring_nf
      exact le_rfl
    have hmod : B ∣ g - G.leadingCoeff * A ^ k := by
      have ht' := scaledEval_congruence G A B.natAbs
      rw [Int.natAbs_of_nonneg hB.le, hG] at ht'
      exact ht'
    have hraw : g * (g - v) ∣ C * h ^ L := by
      refine ⟨E ^ L * j, ?_⟩
      calc
        _ = E ^ L * g * (g - v) * j := hclear A B hB.ne'
        _ = _ := by ring
    exact (min_le_right ρ z).trans <| hzest A B g h e L hB hcop (abs_nonneg _) hmod
      (mul_ne_zero hg0 hgv0) hraw hh0 hhbound
  · have hr : 1 ≤ ((radical B.natAbs : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := B.natAbs))
    calc
      min ρ z ≤ ρ := min_le_left _ _
      _ ≤ e := le_of_not_gt hl
      _ = e * 1 * 1 := by ring
      _ ≤ _ := by
        gcongr
        exact Real.one_le_rpow hB1 (by positivity)

theorem registered_from_abc (habc : PositiveABC) : type_of% @OMA.S_mo_498924.main :=
  OMA.R_mo_498924_R1.original_of_denominatorEstimate (denominator_from_abc habc)

end MO498924Transfer

#print axioms MO498924Transfer.registered_from_abc
