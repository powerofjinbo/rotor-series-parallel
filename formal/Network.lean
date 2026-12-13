import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
