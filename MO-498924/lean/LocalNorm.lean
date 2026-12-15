import Mathlib
open Polynomial
namespace MO498924Local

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

#print axioms scaledEval_congruence

theorem norm_coprime {P : ℤ[X]} (hP : P.Monic) {A : ℤ} {B : ℕ}
    (hc : IsCoprime A (B : ℤ)) :
    IsCoprime ((P.scaleRoots (B : ℤ)).eval A) (B : ℤ) := by
  have h := scaledEval_congruence P A B
  rw [hP.leadingCoeff, one_mul] at h
  obtain ⟨r,hr⟩ := h
  rw [sub_eq_iff_eq_add.mp hr]
  simpa using (IsCoprime.mul_add_left_left_iff (x := A ^ P.natDegree) (y := (B : ℤ))
    (z := r)).mpr hc.pow_left

theorem local_root {P : ℤ[X]} (hP : P.Monic) {A : ℤ} {B N : ℕ}
    (hc : IsCoprime A (B : ℤ)) (hn : (N : ℤ) ∣ (P.scaleRoots (B : ℤ)).eval A) :
    Nat.Coprime B N ∧ ∃ z : ZMod N, (B : ZMod N) * z = A ∧
      (P.map (Int.castRingHom (ZMod N))).eval z = 0 := by
  have hb := (norm_coprime hP hc).of_isCoprime_of_dvd_left hn
  have hbu : IsUnit (B : ZMod N) := by
    simpa using (ZMod.coe_int_isUnit_iff_isCoprime (B : ℤ) N).mpr hb
  let z := (B : ZMod N)⁻¹ * (A : ZMod N)
  have hz : (B : ZMod N) * z = A := by
    dsimp [z]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hbu, one_mul]
  refine ⟨(ZMod.isUnit_iff_coprime B N).mp hbu,z,hz,?_⟩
  have he := scaleRoots_eval₂_mul (p := P) (Int.castRingHom (ZMod N)) z (B : ℤ)
  simp only [Int.coe_castRingHom, Int.cast_natCast, hz] at he
  have he' : (P.scaleRoots (B : ℤ)).eval₂ (Int.castRingHom (ZMod N)) (A : ZMod N) = 0 := by
    simpa [eval₂_at_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  rw [he', eval₂_eq_eval_map] at he
  exact (hbu.pow P.natDegree).mul_left_cancel (by rw [← he, mul_zero])

theorem collision {N B D : ℕ} {A C : ℤ} {z : ZMod N}
    (ha : (B : ZMod N) * z = A) (hc : (D : ZMod N) * z = C) :
    (N : ℤ) ∣ A * D - C * B := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← ha, ← hc]
  ring

/-- A moving prime cannot divide the norms of more than d rational
    approximants in one determinant window. -/
theorem window_bound {ι : Type*} [Fintype ι] {P : ℤ[X]} (hP : P.Monic)
    (A : ι → ℤ) (B : ι → ℕ) (p : ℕ) [Fact p.Prime]
    (hc : ∀ i, IsCoprime (A i) (B i : ℤ))
    (hp : ∀ i, (p : ℤ) ∣ (P.scaleRoots (B i : ℤ)).eval (A i))
    (hd : ∀ i j, i ≠ j → A i * B j - A j * B i ≠ 0)
    (hw : ∀ i j, (A i * B j - A j * B i).natAbs < p) :
    Fintype.card ι ≤ P.natDegree := by
  classical
  let R := P.map (Int.castRingHom (ZMod p))
  have hR : R ≠ 0 := (hP.map (Int.castRingHom (ZMod p))).ne_zero
  choose z hz hr using fun i => (local_root hP (hc i) (hp i)).2
  have inj : Function.Injective z := by
    intro i j he
    by_contra hne
    have ha := hz i
    rw [he] at ha
    have hdiv := collision ha (hz j)
    have hh := Int.natAbs_dvd_natAbs.mpr hdiv
    rw [Int.natAbs_natCast] at hh
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (hd i j hne)) hh)) (hw i j)
  have incl : Finset.univ.image z ⊆ R.roots.toFinset := by
    intro w hw'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw'
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr (hr i))
  have hcard := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at hcard
  have hdeg : R.natDegree = P.natDegree := hP.natDegree_map (Int.castRingHom (ZMod p))
  exact hcard.trans (Multiset.toFinset_card_le _ |>.trans ((card_roots' R).trans hdeg.le))

end MO498924Local
#print axioms MO498924Local.local_root
#print axioms MO498924Local.collision
#print axioms MO498924Local.window_bound
