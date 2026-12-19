import Mathlib

namespace MO498924ArchWindow

def latticeDet (a b c x y z : ℤ) : ℤ := (b-a)*(z-y) - (c-b)*(y-x)

/-- Three integer points in a thin strip about a differentiable graph are
collinear when the displayed curvature-plus-error budget is below one. -/
theorem collinear_of_deriv (f : ℝ → ℝ) {a b c x y z : ℤ} {E M : ℝ}
    (hab : a < b) (hbc : b < c) (hf : Differentiable ℝ f)
    (hm : 0 ≤ M)
    (hf' : ∀ u ∈ Set.Icc (a : ℝ) c, ∀ v ∈ Set.Icc (a : ℝ) c,
      |deriv f v - deriv f u| ≤ M * |v-u|)
    (ha : |(x : ℝ)-f a| ≤ E) (hb : |(y : ℝ)-f b| ≤ E) (hc : |(z : ℝ)-f c| ≤ E)
    (hsmall : M*((b : ℝ)-a)*((c : ℝ)-b)*((c : ℝ)-a) + 2*E*((c : ℝ)-a) < 1) :
    latticeDet a b c x y z = 0 := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  obtain ⟨u,hu,hU⟩ := exists_deriv_eq_slope f hab' hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨v,hv,hV⟩ := exists_deriv_eq_slope f hbc' hf.continuous.continuousOn hf.differentiableOn
  have hdelta := hf' u ⟨hu.1.le,(hu.2.trans hbc').le⟩ v ⟨(hab'.trans hv.1).le,hv.2.le⟩
  rw [abs_of_nonneg (by linarith [hu.2,hv.1] : 0 ≤ v-u)] at hdelta
  have hder : |deriv f v - deriv f u| ≤ M * ((c : ℝ)-a) :=
    hdelta.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2,hu.1]) hm)
  have hx := abs_le.mp ha
  have hy := abs_le.mp hb
  have hz := abs_le.mp hc
  let A := (b : ℝ)-a
  let B := (c : ℝ)-b
  have hA : 0 ≤ A := sub_nonneg.mpr hab'.le
  have hB : 0 ≤ B := sub_nonneg.mpr hbc'.le
  have heq : ((latticeDet a b c x y z : ℤ) : ℝ) =
      A*B*(deriv f v-deriv f u) +
        A*((z : ℝ)-f c) + B*((x : ℝ)-f a) -
        (A+B)*((y : ℝ)-f b) := by
    rw [hU,hV]
    dsimp [latticeDet,A,B]
    push_cast
    field_simp [sub_ne_zero.mpr hab'.ne.symm, sub_ne_zero.mpr hbc'.ne.symm]
    ring
  have hmain : |A*B*(deriv f v-deriv f u)| ≤ A*B*(M*((c : ℝ)-a)) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hA hB)]
    exact mul_le_mul_of_nonneg_left hder (mul_nonneg hA hB)
  have hz' := mul_le_mul_of_nonneg_left hc hA
  have hx' := mul_le_mul_of_nonneg_left ha hB
  have hy' := mul_le_mul_of_nonneg_left hb (add_nonneg hA hB)
  have hdet : |((latticeDet a b c x y z : ℤ) : ℝ)| < 1 := by
    rw [heq]
    calc
      _ ≤ |A*B*(deriv f v-deriv f u)| + A*|(z : ℝ)-f c| +
            B*|(x : ℝ)-f a| + (A+B)*|(y : ℝ)-f b| := by
        have H := abs_sub
          (A*B*(deriv f v-deriv f u) + A*((z : ℝ)-f c) + B*((x : ℝ)-f a))
          ((A+B)*((y : ℝ)-f b))
        have H₁ := abs_add_le (A*B*(deriv f v-deriv f u) + A*((z : ℝ)-f c)) (B*((x : ℝ)-f a))
        have H₂ := abs_add_le (A*B*(deriv f v-deriv f u)) (A*((z : ℝ)-f c))
        rw [abs_mul (A+B), abs_of_nonneg (add_nonneg hA hB)] at H
        rw [abs_mul B, abs_of_nonneg hB] at H₁
        rw [abs_mul A, abs_of_nonneg hA] at H₂
        linarith
      _ ≤ A*B*(M*((c : ℝ)-a))+ A*E+B*E+(A+B)*E := by linarith
      _ < 1 := by
        dsimp [A,B]
        convert hsmall using 1
        ring
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast hdet)

private theorem sqrt_lip_lower {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.sqrt v-Real.sqrt u| ≤ |v-u| / (2*Real.sqrt a) := by
  have ha' := Real.sqrt_pos.mpr ha
  have h1 := Real.sqrt_le_sqrt hu
  have h2 := Real.sqrt_le_sqrt hv
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ |Real.sqrt v-Real.sqrt u| * (Real.sqrt v+Real.sqrt u) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |(Real.sqrt v-Real.sqrt u)*(Real.sqrt v+Real.sqrt u)| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt v+Real.sqrt u)]
    _ = _ := by
      congr 1
      nlinarith [Real.sq_sqrt (ha.le.trans hv),Real.sq_sqrt (ha.le.trans hu)]

theorem square_cube_window {a b c x y z : ℤ} {E β : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hβ : 0 ≤ β)
    (ha : |(x : ℝ)-β*(a : ℝ)^(3/2:ℝ)| ≤ E)
    (hb : |(y : ℝ)-β*(b : ℝ)^(3/2:ℝ)| ≤ E)
    (hc : |(z : ℝ)-β*(c : ℝ)^(3/2:ℝ)| ≤ E)
    (hsmall : (3*β/(4*Real.sqrt (a : ℝ)))*((b : ℝ)-a)*((c : ℝ)-b)*((c : ℝ)-a) +
        2*E*((c : ℝ)-a) < 1) :
    latticeDet a b c x y z = 0 := by
  have h : Differentiable ℝ (fun w : ℝ => w^(3/2:ℝ)) :=
    Real.differentiable_rpow_const (by norm_num)
  have hf : Differentiable ℝ (fun w : ℝ => β*w^(3/2:ℝ)) := h.const_mul β
  refine collinear_of_deriv _ hab hbc hf (by positivity) ?_ ha hb hc hsmall
  intro u hu v hv
  have h' (w : ℝ) : deriv (fun w : ℝ => β*w^(3/2:ℝ)) w = β*(3/2)*Real.sqrt w := by
    rw [deriv_const_mul_field, Real.deriv_rpow_const, show (3/2:ℝ)-1=1/2 by norm_num, Real.sqrt_eq_rpow]
    ring
  rw [h',h',← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β*(3/2))]
  have haR : (0:ℝ) < a := by exact_mod_cast ha0
  apply (mul_le_mul_of_nonneg_left (sqrt_lip_lower haR hu.1 hv.1)
    (by positivity : 0 ≤ β*(3/2))).trans
  have hp : 0 < Real.sqrt (a:ℝ) := Real.sqrt_pos.mpr haR
  apply le_of_eq
  field_simp
  ring

#print axioms square_cube_window
#print axioms collinear_of_deriv
end MO498924ArchWindow
