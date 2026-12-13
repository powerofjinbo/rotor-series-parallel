import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
