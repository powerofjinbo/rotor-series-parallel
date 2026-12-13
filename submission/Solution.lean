import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
PC-621. Partial formal supplement to Jinbo Zhang's paper on rotor networks.
This file checks the integral bound and local series coefficient inequality,
the matrix theorem, and the infinite-label transfer rule. The unrestricted
rotor conjecture and the analytic identification of the labels with Gibbs
integrals are outside the statements proved here.
-/

/-!
An integral inequality used for the series operation. The argument only
requires continuity on the closed interval and differentiability inside.
The two log-density conditions remove one endpoint factor at a time.
-/

open Set MeasureTheory

namespace Rotor.Variance

abbrev U := Icc (0 : ℝ) 1
abbrev V := Ioo (0 : ℝ) 1

noncomputable def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, f t

theorem prim_cont {f : ℝ → ℝ} (hf : ContinuousOn f U) : ContinuousOn (prim f) U := by
  have h : ContinuousOn f (uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hh := intervalIntegral.continuousOn_primitive_interval'
    (μ := volume) (a := (0 : ℝ)) h.intervalIntegrable (by simp)
  rw [uIcc_of_le zero_le_one] at hh
  exact hh

theorem prim_deriv {f : ℝ → ℝ} (hf : ContinuousOn f U) {x : ℝ} (hx : x ∈ V) :
    HasDerivAt (prim f) (f x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact hf.mono (Icc_subset_Icc le_rfl hx.2.le)
  · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  · exact hf.continuousAt (mem_interior_iff_mem_nhds.mp (by rw [U, interior_Icc]; exact hx))

theorem signs {a b : ℝ} {F D : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (D x) x)
    (hp : ∀ x ∈ Ioo a b, 0 ≤ D x) : F a ≤ F b := by
  have h : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      exact hp x hx
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- If the derivative divided by a positive function decreases, the
minimum is at an endpoint. -/
theorem one_crossing {F h g : ℝ → ℝ} (hc : ContinuousOn F U)
    (hz : 0 ≤ F 0) (ho : 0 ≤ F 1)
    (hd : ∀ x ∈ V, HasDerivAt F (h x * g x) x)
    (hh : ∀ x ∈ V, 0 ≤ h x) (hg : AntitoneOn g V)
    {x : ℝ} (hx : x ∈ V) : 0 ≤ F x := by
  rcases le_total 0 (g x) with he | he
  · have sub : Ioo (0 : ℝ) x ⊆ V := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
    refine hz.trans (signs (D := fun t => h t * g t) hx.1.le
      (hc.mono (Icc_subset_Icc le_rfl hx.2.le)) (fun y hy => hd y (sub hy)) ?_)
    intro y hy
    exact mul_nonneg (hh y (sub hy)) (he.trans (hg (sub hy) hx hy.2.le))
  · have sub : Ioo x (1 : ℝ) ⊆ V := fun y hy => ⟨hx.1.trans hy.1, hy.2⟩
    have hs : -F x ≤ -F 1 := by
      refine signs (F := fun t => -F t) (D := fun t => -(h t * g t)) hx.2.le
        (hc.neg.mono (Icc_subset_Icc hx.1.le le_rfl)) (fun y hy => (hd y (sub hy)).neg) ?_
      intro y hy
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hh y (sub hy))
        ((hg hx (sub hy) hy.1.le).trans he))
    exact ho.trans (neg_le_neg_iff.mp hs)

theorem ratio_left {W dW : ℝ → ℝ}
    (hw : ∀ x ∈ V, HasDerivAt W (dW x) x)
    (hs : ∀ x ∈ V, x * dW x ≤ W x) :
    AntitoneOn (fun x => W x / x) V := by
  have hd (x : ℝ) (hx : x ∈ V) :=
    (hw x hx).div (hasDerivAt_id' x) (ne_of_gt hx.1)
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (W / fun x => x) x ≤ 0
    rw [(hd x (interior_subset hx)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs x (interior_subset hx)]) (sq_nonneg _)

theorem ratio_right {W dW : ℝ → ℝ}
    (hw : ∀ x ∈ V, HasDerivAt W (dW x) x)
    (hs : ∀ x ∈ V, -(1-x) * dW x ≤ W x) :
    MonotoneOn (fun x => W x / (1-x)) V := by
  have hd (x : ℝ) (hx : x ∈ V) :=
    (hw x hx).div ((hasDerivAt_id' x).const_sub 1) (ne_of_gt (sub_pos.mpr hx.2))
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (W / fun x => 1-x) x
    rw [(hd x (interior_subset hx)).deriv]
    exact div_nonneg (by linarith only [hs x (interior_subset hx)]) (sq_nonneg _)


/-- A second-moment bound on the unit interval. The measure has total
mass one. No bounds on derivatives at 0 or 1 are required. -/
theorem moment_bound {p dp W dW : ℝ → ℝ} {r μ : ℝ}
    (hr : 0 < r) (hm : 0 ≤ μ)
    (pc : ContinuousOn p U) (wc : ContinuousOn W U)
    (pp : ∀ x ∈ U, 0 ≤ p x) (pi : ∀ x ∈ V, 0 < p x)
    (pd : ∀ x ∈ V, HasDerivAt p (dp x) x)
    (wd : ∀ x ∈ V, HasDerivAt W (dW x) x)
    (lp : AntitoneOn (fun x => dp x / p x - (r-1) / x) V)
    (rp : AntitoneOn (fun x => dp x / p x + (r-1) / (1-x)) V)
    (s1 : ∀ x ∈ V, x * dW x ≤ W x)
    (s2 : ∀ x ∈ V, -(1-x) * dW x ≤ W x)
    (tot : (∫ x in (0 : ℝ)..1, p x) = 1)
    (ave : (∫ x in (0 : ℝ)..1, W x * p x) = μ) :
    r * (∫ x in (0 : ℝ)..1, W x ^ 2 * p x) ≤ (r+1) * μ^2 := by
  let q := fun x => W x * p x
  let q2 := fun x => W x ^ 2 * p x
  have qc : ContinuousOn q U := wc.mul pc
  have qc2 : ContinuousOn q2 U := (wc.pow 2).mul pc
  let S := fun x => μ * prim p x - prim q x
  have sc : ContinuousOn S U :=
    (continuousOn_const.mul (prim_cont pc)).sub (prim_cont qc)
  have sd (x : ℝ) (hx : x ∈ V) : HasDerivAt S (μ * p x - W x * p x) x :=
    ((prim_deriv pc hx).const_mul μ).sub (prim_deriv qc hx)
  have s0 : S 0 = 0 := by simp [S, prim]
  have tq : prim q 1 = μ := ave
  have tp : prim p 1 = 1 := tot
  have se : S 1 = 0 := by simp [S, tq, tp]
  have p0 := pp 0 (show (0 : ℝ) ∈ U from ⟨le_rfl, zero_le_one⟩)
  have p1 := pp 1 (show (1 : ℝ) ∈ U from ⟨zero_le_one, le_rfl⟩)
  have bl (x : ℝ) (hx : x ∈ V) : r * S x ≤ μ * (x * p x) := by
    let A := fun t => μ * (t * p t) - r * S t
    let G := fun t => μ * (dp t / p t - (r-1) / t) + r * (W t / t)
    have ac : ContinuousOn A U :=
      (continuousOn_const.mul (continuousOn_id.mul pc)).sub (continuousOn_const.mul sc)
    have ad (t : ℝ) (ht : t ∈ V) : HasDerivAt A ((t * p t) * G t) t := by
      have dt := ((((hasDerivAt_id' t).mul (pd t ht)).const_mul μ).sub
        ((sd t ht).const_mul r))
      convert dt using 1
      dsimp [G]
      have ht0 := ht.1
      have hpt := pi t ht
      field_simp
      ring
    have ga : AntitoneOn G V := by
      intro t ht u hu htu
      exact add_le_add (mul_le_mul_of_nonneg_left (lp ht hu htu) hm)
        (mul_le_mul_of_nonneg_left (ratio_left wd s1 ht hu htu) hr.le)
    apply sub_nonneg.mp
    exact one_crossing (h := fun t => t * p t) ac (by simp [A,s0])
      (by simp only [A, se, mul_zero, one_mul, sub_zero]; exact mul_nonneg hm p1)
      ad (fun t ht => mul_nonneg ht.1.le (pi t ht).le) ga hx
  have br (x : ℝ) (hx : x ∈ V) : - (μ * ((1-x) * p x)) ≤ r * S x := by
    let A := fun t => μ * ((1-t) * p t) + r * S t
    let G := fun t => μ * (dp t / p t + (r-1) / (1-t)) - r * (W t / (1-t))
    have ac : ContinuousOn A U :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul pc)).add
        (continuousOn_const.mul sc)
    have ad (t : ℝ) (ht : t ∈ V) : HasDerivAt A (((1-t) * p t) * G t) t := by
      have dt := (((((hasDerivAt_id' t).const_sub 1).mul (pd t ht)).const_mul μ).add
        ((sd t ht).const_mul r))
      convert dt using 1
      dsimp [G]
      have ht0 := sub_pos.mpr ht.2
      have hpt := pi t ht
      field_simp
      ring
    have ga : AntitoneOn G V := by
      intro t ht u hu htu
      exact sub_le_sub (mul_le_mul_of_nonneg_left (rp ht hu htu) hm)
        (mul_le_mul_of_nonneg_left (ratio_right wd s2 ht hu htu) hr.le)
    exact neg_le_iff_add_nonneg'.mpr (one_crossing (h := fun t => (1-t) * p t) ac
      (by simp only [A, s0, sub_zero, one_mul, mul_zero, add_zero]; exact mul_nonneg hm p0)
      (by simp [A,se]) ad (fun t ht => mul_nonneg (sub_nonneg.mpr ht.2.le) (pi t ht).le) ga hx)
  have prod (x : ℝ) (hx : x ∈ V) : dW x * (r * S x) ≤ W x * (μ * p x) := by
    rcases le_total 0 (dW x) with h | h
    · apply (mul_le_mul_of_nonneg_left (bl x hx) h).trans
      convert mul_le_mul_of_nonneg_right (s1 x hx) (mul_nonneg hm (pi x hx).le) using 1
      ring
    · apply (mul_le_mul_of_nonpos_left (br x hx) h).trans
      convert mul_le_mul_of_nonneg_right (s2 x hx) (mul_nonneg hm (pi x hx).le) using 1
      ring
  let H := fun t => (r+1)*μ * prim q t - r * prim q2 t - W t * (r * S t)
  have hc : ContinuousOn H U :=
    ((continuousOn_const.mul (prim_cont qc)).sub
      (continuousOn_const.mul (prim_cont qc2))).sub (wc.mul (continuousOn_const.mul sc))
  have hd (x : ℝ) (hx : x ∈ V) : HasDerivAt H (W x * (μ * p x) - dW x * (r * S x)) x := by
    have dt := (((prim_deriv qc hx).const_mul ((r+1)*μ)).sub
      ((prim_deriv qc2 hx).const_mul r)).sub ((wd x hx).mul ((sd x hx).const_mul r))
    convert dt using 1
    dsimp [q, q2]
    ring
  have hi : H 0 ≤ H 1 := signs (D := fun x => W x * (μ * p x) - dW x * (r * S x))
    zero_le_one hc hd (fun x hx => sub_nonneg.mpr (prod x hx))
  have h0 : H 0 = 0 := by simp [H, s0, prim]
  rw [h0] at hi
  simp only [H, se, tq, mul_zero, sub_zero] at hi
  change r * prim q2 1 ≤ (r+1) * μ^2
  linarith only [hi]


/-- Local series step. A and B are the logarithmic slopes, multiplied
by x and 1-x respectively, and T is the product of the corresponding
scaled second-derivative ratios. The three coefficients are the
factorial-scaled coefficients at consecutive degrees. -/
theorem series_coefficients {p dp A dA B dB T : ℝ → ℝ} {r c₀ c₁ c₂ : ℝ}
    (hr : 1 ≤ r)
    (pc : ContinuousOn p U) (ac : ContinuousOn A U)
    (bc : ContinuousOn B U) (tc : ContinuousOn T U)
    (pp : ∀ x ∈ U, 0 ≤ p x) (pi : ∀ x ∈ V, 0 < p x)
    (ap : ∀ x ∈ U, 0 ≤ A x) (bp : ∀ x ∈ U, 0 ≤ B x)
    (pd : ∀ x ∈ V, HasDerivAt p (dp x) x)
    (ad : ∀ x ∈ V, HasDerivAt A (dA x) x)
    (bd : ∀ x ∈ V, HasDerivAt B (dB x) x)
    (dens : ∀ x ∈ V, dp x / p x =
      (r-1)/x - (r-1)/(1-x) + A x/x - B x/(1-x))
    (sA : ∀ x ∈ V, 0 ≤ dA x ∧ x * dA x ≤ A x)
    (sB : ∀ x ∈ V, dB x ≤ 0 ∧ -(1-x) * dB x ≤ B x)
    (st : ∀ x ∈ V, T x ≤ (A x * B x)^2)
    (tot : (∫ x in (0 : ℝ)..1, p x) = 1)
    (m1 : c₀ * (∫ x in (0 : ℝ)..1, (A x * B x) * p x) = r*c₁)
    (m2 : c₀ * (∫ x in (0 : ℝ)..1, T x * p x) = r*(r+1)*c₂) :
    c₀*c₂ ≤ c₁^2 := by
  let W := fun x => A x * B x
  let dW := fun x => dA x * B x + A x * dB x
  let μ := ∫ x in (0 : ℝ)..1, W x * p x
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hm : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one
    (fun x hx => mul_nonneg (mul_nonneg (ap x hx) (bp x hx)) (pp x hx))
  have wc : ContinuousOn W U := ac.mul bc
  have wd (x : ℝ) (hx : x ∈ V) : HasDerivAt W (dW x) x := (ad x hx).fun_mul (bd x hx)
  have sx (x : ℝ) (hx : x ∈ V) : x * dW x ≤ W x := by
    have hx' := Ioo_subset_Icc_self hx
    have u := mul_le_mul_of_nonneg_right (sA x hx).2 (bp x hx')
    have v := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1.le (ap x hx')) (sB x hx).1
    dsimp [W, dW]
    linarith only [u,v]
  have sy (x : ℝ) (hx : x ∈ V) : -(1-x) * dW x ≤ W x := by
    have hx' := Ioo_subset_Icc_self hx
    have u := mul_le_mul_of_nonneg_left (sB x hx).2 (ap x hx')
    have v := mul_nonneg (sub_nonneg.mpr hx.2.le) (mul_nonneg (sA x hx).1 (bp x hx'))
    dsimp [W, dW]
    linarith only [u,v]
  have ra := ratio_left ad (fun x hx => (sA x hx).2)
  have rb := ratio_right bd (fun x hx => (sB x hx).2)
  have lp : AntitoneOn (fun x => dp x / p x - (r-1) / x) V := by
    intro x hx y hy hxy
    dsimp
    rw [dens x hx, dens y hy]
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hr)
      (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1)
    linarith only [h, ra hx hy hxy, rb hx hy hxy]
  have rp : AntitoneOn (fun x => dp x / p x + (r-1) / (1-x)) V := by
    intro x hx y hy hxy
    dsimp
    rw [dens x hx, dens y hy]
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hr) hx.1 hxy
    linarith only [h, ra hx hy hxy, rb hx hy hxy]
  have hb := moment_bound hp hm pc wc pp pi pd wd lp rp sx sy tot rfl
  have t1 : IntervalIntegrable (fun x => T x * p x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact tc.mul pc
  have t2 : IntervalIntegrable (fun x => W x^2 * p x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (wc.pow 2).mul pc
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one t1 t2
    (fun x hx => mul_le_mul_of_nonneg_right (st x hx) (pi x hx).le)
  have hs := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hle hp.le).trans hb) (sq_nonneg c₀)
  have h1 : c₀ * μ = r*c₁ := m1
  apply le_of_mul_le_mul_left _ (show 0 < r^2*(r+1) by positivity)
  calc
    r^2*(r+1) * (c₀*c₂) = c₀*r*(r*(r+1)*c₂) := by ring
    _ = c₀^2 * (r * (∫ x in (0 : ℝ)..1, T x * p x)) := by rw [← m2]; ring
    _ ≤ c₀^2 * ((r+1)*μ^2) := hs
    _ = (r+1) * (c₀ * μ)^2 := by ring
    _ = r^2*(r+1) * c₁^2 := by rw [h1]; ring

#print axioms moment_bound
#print axioms series_coefficients

end Rotor.Variance

/-!
A log-concave power series of a nonnegative tridiagonal matrix
with nonnegative minors of order two has nonnegative minors of order two.
The proof works at every finite dimension. See the paper for the
entrywise limit to the infinite Jacobi matrix.
-/

open Finset Matrix

namespace Rotor

variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def OrderTwo (A : Mat d) : Prop :=
  ∀ a b c e, a < b → c < e → A a e * A b c ≤ A a c * A b e

def Band (A : Mat d) : Prop :=
  ∀ a b, A a b ≠ 0 → a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1

def NN (A : Mat d) : Prop := ∀ i j, 0 ≤ A i j

def pair (A : Mat d) (a b c e : Fin d) (r s : ℕ) : ℝ :=
  (A^r) a c * (A^s) b e - (A^r) a e * (A^s) b c

def diagSum (A : Mat d) (a b c e : Fin d) (n k : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, pair A a b c e (k + p.1) (k + p.2)

theorem diagSum_flip (A : Mat d) (a b c e : Fin d) (n k : ℕ) :
    diagSum A a b c e n k = -diagSum A b a c e n k := by
  unfold diagSum
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p =>
    pair A a b c e (k + p.1) (k + p.2)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, pair]
  ring

theorem pow_nn {A : Mat d} (ha : NN A) (n : ℕ) : NN (A^n) := by
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (ha k j)

theorem step_left (A : Mat d) (a b c e : Fin d) (r s : ℕ) :
    pair A a b c e (r+1) s = ∑ v, A a v * pair A v b c e r s := by
  simp only [pair, pow_succ' A r, Matrix.mul_apply,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem step_right (A : Mat d) (a b c e : Fin d) (r s : ℕ) :
    pair A a b c e r (s+1) = ∑ v, A b v * pair A a v c e r s := by
  simp only [pair, pow_succ' A s, Matrix.mul_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem strip_left (A : Mat d) (a b c e : Fin d) (n : ℕ) :
    diagSum A a b c e (n+1) 0 =
      pair A a b c e 0 (n+1) + ∑ v, A a v * diagSum A v b c e n 0 := by
  unfold diagSum
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [zero_add, step_left A a b c e _ _, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem strip_right (A : Mat d) (a b c e : Fin d) (n : ℕ) :
    diagSum A a b c e (n+1) 0 =
      pair A a b c e (n+1) 0 + ∑ v, A b v * diagSum A a v c e n 0 := by
  unfold diagSum
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [zero_add, step_right A a b c e _ _, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem diagSum_base {A : Mat d} (ha : NN A) (hb : Band A)
    (a b c e : Fin d) (hab : a ≤ b) (hce : c < e) (n : ℕ) :
    0 ≤ diagSum A a b c e n 0 := by
  induction n generalizing a b with
  | zero =>
    simp only [diagSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
      pair, pow_zero, Matrix.one_apply]
    split_ifs <;> first | exact (by omega) | norm_num
  | succ n ih =>
    rcases hab.eq_or_lt with heq | hlt
    · subst b
      linarith only [diagSum_flip A a a c e (n+1) 0]
    by_cases hx : a = e
    · rw [strip_right]
      refine add_nonneg ?_ (Finset.sum_nonneg fun v _ => ?_)
      · have hbc : b ≠ c := by omega
        simp only [pair, pow_zero, Matrix.one_apply, if_neg hbc, mul_zero, sub_zero]
        exact mul_nonneg (pow_nn ha _ _ _) (by split <;> simp)
      · by_cases hv : A b v = 0
        · simp [hv]
        have hg := hb b v hv
        exact mul_nonneg (ha b v) (ih a v (by omega))
    · rw [strip_left]
      refine add_nonneg ?_ (Finset.sum_nonneg fun v _ => ?_)
      · simp only [pair, pow_zero, Matrix.one_apply, if_neg hx, zero_mul, sub_zero]
        exact mul_nonneg (by split <;> simp) (pow_nn ha _ _ _)
      · by_cases hv : A a v = 0
        · simp [hv]
        have hg := hb a v hv
        exact mul_nonneg (ha a v) (ih v b (by omega))


theorem double_step (A : Mat d) (a b c e : Fin d) (n k : ℕ) :
    diagSum A a b c e n (k+1) =
      ∑ v, ∑ w, A a v * A b w * diagSum A v w c e n k := by
  unfold diagSum
  simp only [Nat.succ_add, step_left A a b c e, step_right A _ b c e,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => by ring

theorem ordered_contraction {A : Mat d} (ht : OrderTwo A)
    (a b : Fin d) (hab : a < b) (u : Fin d → Fin d → ℝ)
    (flip : ∀ i j, u i j = -u j i) (pos : ∀ i j, i < j → 0 ≤ u i j) :
    0 ≤ ∑ i, ∑ j, A a i * A b j * u i j := by
  let v := fun i j => A a i * A b j * u i j
  have aux (i j : Fin d) (h : i < j) : 0 ≤ v i j + v j i := by
    have hs := mul_nonneg (sub_nonneg.mpr (ht _ _ _ _ hab h)) (pos i j h)
    dsimp [v]
    rw [flip j i]
    linarith only [hs]
  have ht' : 0 ≤ ∑ i, ∑ j, (v i j + v j i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · exact aux i j h
    · subst j
      have h0 : u i i = 0 := by linarith only [flip i i]
      simp [v, h0]
    · rw [add_comm]
      exact aux j i h
  simp only [Finset.sum_add_distrib] at ht'
  rw [Finset.sum_comm (f := fun i j => v j i)] at ht'
  change 0 ≤ ∑ i, ∑ j, v i j
  linarith only [ht']

theorem diagSum_nn {A : Mat d} (ha : NN A) (hb : Band A) (ht : OrderTwo A)
    (a b c e : Fin d) (hab : a < b) (hce : c < e) (n k : ℕ) :
    0 ≤ diagSum A a b c e n k := by
  induction k generalizing a b with
  | zero => exact diagSum_base ha hb _ _ _ _ hab.le hce n
  | succ k ih =>
    rw [double_step]
    exact ordered_contraction ht a b hab (fun v w => diagSum A v w c e n k)
      (fun v w => diagSum_flip A v w c e n k) ih

def weighted (A : Mat d) (a b c e : Fin d) (f : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n,
    (f (k + p.1) * f (k + p.2)) * pair A a b c e (k + p.1) (k + p.2)

theorem central_eq (A : Mat d) (a b c e : Fin d) (f : ℕ → ℝ) (n k : ℕ) :
    weighted A a b c e f (n+2) k - f k * f (k+n+2) * diagSum A a b c e (n+2) k =
    weighted A a b c e f n (k+1) - f k * f (k+n+2) * diagSum A a b c e n (k+1) := by
  unfold weighted diagSum
  simp only [Finset.Nat.sum_antidiagonal_succ (n := n+1),
    Finset.Nat.sum_antidiagonal_succ' (n := n), add_zero, Nat.succ_add, Nat.add_succ]
  ring

def LC (f : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

theorem weighted_lb {A : Mat d} (ha : NN A) (hb : Band A) (ht : OrderTwo A)
    (a b c e : Fin d) (hab : a < b) (hce : c < e)
    {f : ℕ → ℝ} (hl : LC f) (n k : ℕ) :
    f k * f (k+n) * diagSum A a b c e n k ≤ weighted A a b c e f n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [weighted, diagSum]
  | one =>
    simp only [weighted, diagSum, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, add_zero]
    exact le_of_eq (by ring)
  | more n ih _ =>
    rw [← sub_nonneg, show k + (n+2) = k+n+2 by omega, central_eq]
    apply sub_nonneg.mpr
    apply le_trans _ (ih (k+1))
    apply mul_le_mul_of_nonneg_right _ (diagSum_nn ha hb ht _ _ _ _ hab hce _ _)
    rw [show k+1+n = k+n+1 by omega]
    exact hl _ _ (by omega)

/-- The order-two determinant inequality already holds at fixed total degree. -/
theorem weighted_nonnegative {A : Mat d} (ha : NN A) (hb : Band A) (ht : OrderTwo A)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hl : LC f)
    (a b c e : Fin d) (hab : a < b) (hce : c < e) (n : ℕ) :
    0 ≤ weighted A a b c e f n 0 :=
  le_trans (mul_nonneg (mul_nonneg (hf _) (hf _))
    (diagSum_nn ha hb ht a b c e hab hce n 0))
    (weighted_lb ha hb ht a b c e hab hce hl n 0)

/-- No real-rootedness or symmetry assumption is used. -/
theorem jacobi_order_two {A B : Mat d} (ha : NN A) (hb : Band A) (ht : OrderTwo A)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hl : LC f)
    (series : ∀ i j, HasSum (fun n => f n * (A ^ n) i j) (B i j)) :
    NN B ∧ OrderTwo B := by
  let v (i j : Fin d) (n : ℕ) := f n * (A ^ n) i j
  have vp (i j : Fin d) (n : ℕ) : 0 ≤ v i j n := mul_nonneg (hf _) (pow_nn ha _ _ _)
  have vs (i j : Fin d) : Summable (fun n => ‖v i j n‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (vp i j _)]
    exact (series i j).summable
  have cv (i j p q : Fin d) :
      HasSum (fun n : ℕ => ∑ t ∈ antidiagonal n, v i j t.1 * v p q t.2)
        (B i j * B p q) := by
    rw [← (series i j).tsum_eq, ← (series p q).tsum_eq]
    change HasSum _ ((∑' r, v i j r) * ∑' s, v p q s)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (vs i j) (vs p q)]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (vs i j) (vs p q)).of_norm.hasSum
  refine ⟨fun i j => HasSum.nonneg (vp i j) (series i j), ?_⟩
  intro a b c e hab hce
  refine hasSum_le (fun n => ?_) (cv a e b c) (cv a c b e)
  have h := weighted_nonnegative ha hb ht hf hl a b c e hab hce n
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  convert h using 1
  unfold weighted
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [v, pair, zero_add]
  ring

#print axioms weighted_nonnegative
#print axioms jacobi_order_two

end Rotor

/-!
A countable-label transfer theorem for a marked terminal path.
z,f,g,h are the four harmonic coefficients with insertions 1,F,G,FG.
Here the path contracts in series, or joins an unmarked sibling in parallel.
The scalings in series may be any strictly positive numbers.
-/

open Finset

namespace Rotor.Network

abbrev Vec := ℕ → ℝ
abbrev Kernel := ℕ → ℕ → ℝ

structure TP (M : Kernel) : Prop where
  nn : ∀ i j, 0 ≤ M i j
  minors : ∀ i j k l, i < j → k < l → M i l * M j k ≤ M i k * M j l

def Rising (z f : Vec) : Prop := ∀ i j, i < j → f i * z j ≤ z i * f j

def Action (M : Kernel) (f g : Vec) : Prop :=
  ∀ i, HasSum (fun j => M i j * f j) (g i)

structure State where
  z : Vec
  f : Vec
  g : Vec
  h : Vec

structure Good (a : State) : Prop where
  zpos : ∀ i, 0 < a.z i
  fpos : ∀ i, 0 ≤ a.f i
  gpos : ∀ i, 0 ≤ a.g i
  hpos : ∀ i, 0 ≤ a.h i
  fup : Rising a.z a.f
  gup : Rising a.z a.g
  localCov : ∀ i, a.f i * a.g i ≤ a.z i * a.h i

theorem pairwise_sums {a b c d : Vec} {A B C D : ℝ}
    (ha : HasSum a A) (hb : HasSum b B) (hc : HasSum c C) (hd : HasSum d D)
    (hp : ∀ i j, a i * b j + a j * b i ≤ c i * d j + c j * d i) :
    A * B ≤ C * D := by
  apply le_of_tendsto_of_tendsto' (ha.tendsto_sum_nat.mul hb.tendsto_sum_nat)
    (hc.tendsto_sum_nat.mul hd.tendsto_sum_nat)
  intro n
  have h : ∑ i ∈ range n, ∑ j ∈ range n, (a i * b j + a j * b i) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, (c i * d j + c j * d i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith only [h]

theorem mix_rising {M : Kernel} (ht : TP M) {z f Z F : Vec}
    (hz : Action M z Z) (hf : Action M f F) (hr : Rising z f) : Rising Z F := by
  intro i j hij
  apply pairwise_sums (hf i) (hz j) (hz i) (hf j)
  intro k l
  rcases lt_trichotomy k l with h | h | h
  · have hm := mul_nonneg (sub_nonneg.mpr (ht.minors i j k l hij h))
      (sub_nonneg.mpr (hr k l h))
    linarith only [hm]
  · subst l
    exact le_of_eq (by ring)
  · have hm := mul_nonneg (sub_nonneg.mpr (ht.minors i j l k hij h))
      (sub_nonneg.mpr (hr l k h))
    linarith only [hm]

theorem cross {a : State} (ha : Good a) (i j : ℕ) :
    a.f i * a.g j + a.f j * a.g i ≤ a.z i * a.h j + a.z j * a.h i := by
  apply le_of_mul_le_mul_left _ (mul_pos (ha.zpos i) (ha.zpos j))
  have hu : 0 ≤ (a.z i * a.f j - a.f i * a.z j) *
      (a.z i * a.g j - a.g i * a.z j) := by
    rcases lt_trichotomy i j with h | h | h
    · exact mul_nonneg (sub_nonneg.mpr (ha.fup i j h)) (sub_nonneg.mpr (ha.gup i j h))
    · subst j
      simp [mul_comm]
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [ha.fup j i h])
        (by linarith only [ha.gup j i h])
  have hi := mul_le_mul_of_nonneg_left (ha.localCov i) (sq_nonneg (a.z j))
  have hj := mul_le_mul_of_nonneg_left (ha.localCov j) (sq_nonneg (a.z i))
  linarith only [hu, hi, hj]

theorem parallel_good {a b : State} {M : Kernel} (ha : Good a)
    (ht : TP M) (hp : ∀ i, 0 < b.z i)
    (hz : Action M a.z b.z) (hf : Action M a.f b.f)
    (hg : Action M a.g b.g) (hh : Action M a.h b.h) : Good b where
  zpos := hp
  fpos := fun i => HasSum.nonneg (fun j => mul_nonneg (ht.nn i j) (ha.fpos j)) (hf i)
  gpos := fun i => HasSum.nonneg (fun j => mul_nonneg (ht.nn i j) (ha.gpos j)) (hg i)
  hpos := fun i => HasSum.nonneg (fun j => mul_nonneg (ht.nn i j) (ha.hpos j)) (hh i)
  fup := mix_rising ht hz hf ha.fup
  gup := mix_rising ht hz hg ha.gup
  localCov := by
    intro i
    apply pairwise_sums (hf i) (hg i) (hz i) (hh i)
    intro j k
    have hu := mul_le_mul_of_nonneg_left (cross ha j k)
      (mul_nonneg (ht.nn i j) (ht.nn i k))
    linarith only [hu]

def link (s : Vec) (a b : State) : State where
  z i := s i * a.z i * b.z i
  f i := s i * a.f i * b.f i
  g i := s i * a.g i * b.g i
  h i := s i * a.h i * b.h i

theorem series_good {a b : State} (ha : Good a) (hb : Good b)
    {s : Vec} (hs : ∀ i, 0 < s i) : Good (link s a b) where
  zpos i := mul_pos (mul_pos (hs i) (ha.zpos i)) (hb.zpos i)
  fpos i := mul_nonneg (mul_nonneg (hs i).le (ha.fpos i)) (hb.fpos i)
  gpos i := mul_nonneg (mul_nonneg (hs i).le (ha.gpos i)) (hb.gpos i)
  hpos i := mul_nonneg (mul_nonneg (hs i).le (ha.hpos i)) (hb.hpos i)
  fup := by
    intro i j hij
    have hh := mul_le_mul (ha.fup i j hij) (hb.fup i j hij)
      (mul_nonneg (hb.fpos i) (hb.zpos j).le) (mul_nonneg (ha.zpos i).le (ha.fpos j))
    dsimp [link]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos (hs i) (hs j)).le]
  gup := by
    intro i j hij
    have hh := mul_le_mul (ha.gup i j hij) (hb.gup i j hij)
      (mul_nonneg (hb.gpos i) (hb.zpos j).le) (mul_nonneg (ha.zpos i).le (ha.gpos j))
    dsimp [link]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos (hs i) (hs j)).le]
  localCov := by
    intro i
    have hh := mul_le_mul (ha.localCov i) (hb.localCov i)
      (mul_nonneg (hb.fpos i) (hb.gpos i)) (mul_nonneg (ha.zpos i).le (ha.hpos i))
    dsimp [link]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (s i))]

theorem input_rising {M : Kernel} (ht : TP M) {w v : Vec} (hw : ∀ j, 0 ≤ w j)
    (hv : Action M w v) : Rising (fun i => M i 0) v := by
  intro i j hij
  refine hasSum_le (fun k => ?_) ((hv i).mul_right (M j 0)) ((hv j).mul_left (M i 0))
  change (M i k * w k) * M j 0 ≤ M i 0 * (M j k * w k)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    exact le_of_eq (by ring)
  · linarith only [mul_le_mul_of_nonneg_right (ht.minors i j 0 k hij hk) (hw k)]

inductive Path : State → Prop where
  | left {M : Kernel} {w v : Vec} (ht : TP M) (hz : ∀ i, 0 < M i 0)
      (hw : ∀ j, 0 ≤ w j) (hv : Action M w v) :
      Path ⟨fun i => M i 0, v, fun i => M i 0, v⟩
  | right {M : Kernel} {w v : Vec} (ht : TP M) (hz : ∀ i, 0 < M i 0)
      (hw : ∀ j, 0 ≤ w j) (hv : Action M w v) :
      Path ⟨fun i => M i 0, fun i => M i 0, v, v⟩
  | series {a b : State} {s : Vec} (hs : ∀ i, 0 < s i) (pa : Path a) (pb : Path b) :
      Path (link s a b)
  | parallel {a b : State} {M : Kernel} (pa : Path a) (ht : TP M)
      (hp : ∀ i, 0 < b.z i) (hz : Action M a.z b.z) (hf : Action M a.f b.f)
      (hg : Action M a.g b.g) (hh : Action M a.h b.h) : Path b

theorem path_good {a : State} (h : Path a) : Good a := by
  induction h with
  | @left M w v ht hz hw hv =>
    have hn (i : ℕ) := HasSum.nonneg (fun j => mul_nonneg (ht.nn i j) (hw j)) (hv i)
    exact ⟨hz, hn, fun i => (hz i).le, hn, input_rising ht hw hv,
      fun _ _ _ => le_rfl, fun i => le_of_eq (mul_comm _ _)⟩
  | @right M w v ht hz hw hv =>
    have hn (i : ℕ) := HasSum.nonneg (fun j => mul_nonneg (ht.nn i j) (hw j)) (hv i)
    exact ⟨hz, fun i => (hz i).le, hn, hn, fun _ _ _ => le_rfl,
      input_rising ht hw hv, fun _ => le_rfl⟩
  | series hs _ _ ha hb => exact series_good ha hb hs
  | parallel _ ht hp hz hf hg hh ha => exact parallel_good ha ht hp hz hf hg hh

theorem path_covariance {a : State} (h : Path a) :
    a.f 0 * a.g 0 ≤ a.z 0 * a.h 0 := (path_good h).localCov 0

#print axioms cross
#print axioms path_good
#print axioms path_covariance

end Rotor.Network
