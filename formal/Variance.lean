import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
