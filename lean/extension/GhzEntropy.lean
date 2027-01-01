import AffineGHZ
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.FieldTheory.Finiteness

/-! Finite entropy in nats. All zero coordinates contribute zero. -/
set_option autoImplicit false
noncomputable section
open Finset Real Module
namespace AffineGHZ

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

structure Prob (p : A → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1

def cross (p q : A → ℝ) := ∑ x, p x * (-log (q x))
def ent (p : A → ℝ) := cross p p

theorem cont_ent : Continuous (ent (A := A)) := by
  unfold ent cross
  simp only [mul_neg]
  exact continuous_finsetSum _ fun x _ => (Real.continuous_mul_log.comp (continuous_apply x)).neg

theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h] using hb
  rw [← log_div (hs h).ne' h.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hs h) h)) ha).trans_eq ?_
  field_simp

theorem gibbs {p q : A → ℝ} (hp : Prob p) (hq : Prob q)
    (hs : ∀ x, 0 < p x → 0 < q x) : ent p ≤ cross p q := by
  have h := sum_le_sum (s := univ) fun x _ => tangent (hp.pos x) (hq.pos x) (hs x)
  simp only [mul_sub, sum_sub_distrib, hp.mass, hq.mass] at h
  simp only [ent, cross, mul_neg, sum_neg_distrib]
  linarith

theorem ent_mix (p : B → ℝ) (hp : Prob p) (X : B → A → ℝ) (hx : ∀ i, Prob (X i))
    (Y : A → ℝ) (hy : Prob Y) (hm : ∀ x, Y x = ∑ i, p i * X i x) :
    ∑ i, p i * ent (X i) ≤ ent Y := by
  calc
    _ ≤ ∑ i, p i * cross (X i) Y := by
      refine sum_le_sum fun i _ => ?_
      rcases (hp.pos i).eq_or_lt with h|h
      · simp [← h]
      refine mul_le_mul_of_nonneg_left (gibbs (hx i) hy ?_) h.le
      intro x hx'
      rw [hm]
      exact (mul_pos h hx').trans_le (single_le_sum
        (fun j _ => mul_nonneg (hp.pos j) ((hx j).pos x)) (mem_univ i))
    _ = _ := by
      unfold ent cross
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, ← hm]

theorem twice (x : Pair n) : x + x = 0 := Prod.ext (self_add x.1) (self_add x.2)
theorem cancelPair (x y : Pair n) : x + y + y = x := by rw [add_assoc, twice, add_zero]

def conv (X Y : Pair n → ℝ) (z : Pair n) := ∑ y, Y y * X (z+y)
def growth (X : Pair n → ℝ) := ent (conv X X) - ent X

theorem sumShift (f : Pair n → ℝ) (y : Pair n) : ∑ z, f (z+y) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

theorem prob_conv {X Y : Pair n → ℝ} (hx : Prob X) (hy : Prob Y) : Prob (conv X Y) := by
  constructor
  · intro z
    exact sum_nonneg fun i _ => mul_nonneg (hy.pos i) (hx.pos _)
  · unfold conv
    rw [sum_comm]
    simp only [← mul_sum, sumShift, hx.mass, mul_one, hy.mass]

theorem ent_shift (X : Pair n → ℝ) (y : Pair n) :
    ent (fun z => X (z+y)) = ent X := sumShift (fun z => X z * (-log (X z))) y

theorem growth_nonneg {X : Pair n → ℝ} (hx : Prob X) : 0 ≤ growth X := by
  have h := ent_mix X hx (fun i z => X (z+i))
    (fun i => ⟨fun _ => hx.pos _, (sumShift X i).trans hx.mass⟩)
    (conv X X) (prob_conv hx hx) (fun _ => rfl)
  simp only [ent_shift, ← sum_mul, hx.mass, one_mul] at h
  exact sub_nonneg.mpr h

/-- The log-sum inequality with a common set of mixing weights. -/
theorem logSum (p a b : A → ℝ) (hp : Prob p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (u v : ℝ) (hu : ∑ i, p i * a i = u) (hv : ∑ i, p i * b i = v) (hv' : 0 < v) :
    u * (log u - log v) ≤ ∑ i, p i * (a i * (log (a i) - log (b i))) := by
  have h0 : 0 ≤ u := hu ▸ sum_nonneg fun i _ => mul_nonneg (hp.pos i) (ha i)
  have step (i : A) : p i * a i * (log u - log v) ≤
      p i * (a i * (log (a i) - log (b i))) + (p i * b i * (u/v) - p i * a i) := by
    rcases h0.eq_or_lt with h|h
    · have hle : p i * a i ≤ u := hu ▸ single_le_sum
        (fun j _ => mul_nonneg (hp.pos j) (ha j)) (mem_univ i)
      have hz : p i * a i = 0 := le_antisymm (hle.trans h.ge) (mul_nonneg (hp.pos _) (ha _))
      simp [← mul_assoc, hz, ← h]
    have hpos := mul_pos (hb i) (div_pos h hv')
    have ht := tangent (ha i) hpos.le (fun _ => hpos)
    rw [log_mul (hb i).ne' (div_pos h hv').ne', log_div h.ne' hv'.ne'] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (hp.pos i)]
  have h := sum_le_sum (s := univ) fun i _ => step i
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, hu, hv,
    mul_div_cancel₀ _ hv'.ne', sub_self, add_zero] at h
  exact h

theorem cross_conv {X Y q : Pair n → ℝ} (hx : Prob X) (hy : Prob Y)
    (hq : ∀ z, 0 < q z) (hv : ∀ z, 0 < conv q Y z) :
    cross (conv X Y) (conv q Y) - ent (conv X Y) ≤ cross X q - ent X := by
  have h := sum_le_sum (s := univ) fun z _ =>
    logSum Y (fun y => X (z+y)) (fun y => q (z+y)) hy
      (fun _ => hx.pos _) (fun _ => hq _) _ _ rfl rfl (hv z)
  rw [sum_comm (f := fun z y => Y y * (X (z+y) * (log (X (z+y)) - log (q (z+y)))))] at h
  have hs (y : Pair n) := sumShift (fun z => X z * (log (X z) - log (q z))) y
  simp only [← mul_sum, hs, ← sum_mul, hy.mass, one_mul] at h
  change ∑ z, conv X Y z * (log (conv X Y z) - log (conv q Y z)) ≤ _ at h
  simp only [mul_sub, sum_sub_distrib] at h
  simp only [ent, cross, mul_neg, sum_neg_distrib]
  linarith only [h]

end AffineGHZ
