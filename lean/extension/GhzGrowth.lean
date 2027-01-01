import GhzPenalty

set_option autoImplicit false
noncomputable section
open Finset Real Module
namespace AffineGHZ
variable {n : ℕ} {t d : ℝ}
local instance (H : Source n) : Fintype H := Fintype.ofFinite H

theorem sumOver {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) :
    (∑ i, f i / c) = (∑ i, f i) / c := by simp only [div_eq_mul_inv, sum_mul]

theorem cost_shift (hd : 0 < d) (hne : (covers n t d).Nonempty) (X : Pair n → ℝ) (y : Pair n) :
    cost t d (fun z => X (z+y)) = cost t d X := by
  have le (P : Pair n → ℝ) : cost t d (fun z => P (z+y)) ≤ cost t d P := by
    obtain ⟨q,hq,h⟩ := cost_min hd hne P
    rw [h]
    exact (cost_le hd (cover_shift hq y) _).trans_eq (sumShift (fun z => P z * (-log (q z))) y)
  exact le_antisymm (le X) (by simpa only [cancelPair] using le (fun z => X (z+y)))

theorem cost_mix {B : Type} [Fintype B] (hd : 0 < d) (hne : (covers n t d).Nonempty)
    (p : B → ℝ) (hp : Prob p) (X : B → Pair n → ℝ) (Y : Pair n → ℝ)
    (hm : ∀ x, Y x = ∑ i, p i * X i x) :
    ∑ i, p i * cost t d (X i) ≤ cost t d Y := by
  obtain ⟨q,hq,h⟩ := cost_min hd hne Y
  rw [h]
  calc
    _ ≤ ∑ i, p i * cross (X i) q :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost_le hd hq _) (hp.pos i)
    _ = _ := by
      unfold cross
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, ← hm]

theorem cost_flat (ht : Rate n t) (hd : 0 < d) (hne : (covers n t d).Nonempty) (H : Source n) :
    t * (ent (uniformPair H) - level n) ≤ cost t d (uniformPair H) := by
  obtain ⟨q,hq,h⟩ := cost_min hd hne (uniformPair H)
  rw [h, uniform_ent, cross, uniform_sum]
  have avg : average (fun x : H => q x.val) ≤ cap t H := by
    simpa only [add_zero] using hq.2 H 0
  have hc : 0 < cap t H := exp_pos _
  have step (x : H) : -log (cap t H) - (q x.val / cap t H - 1) ≤ -log (q x.val) := by
    have hx := hd.trans_le (hq.1.1 x.val)
    have hh := log_le_sub_one_of_pos (div_pos hx hc)
    rw [log_div hx.ne' hc.ne'] at hh
    linarith
  have low := avg_mono step
  have av : (∑ x : H, unitMass H * (q x.val / cap t H)) ≤ 1 := by
    simp only [← mul_div_assoc, sumOver]
    exact (div_le_one hc).mpr avg
  unfold average at low
  simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, unitMass_sum, one_mul] at low
  have hr : (2:ℝ) * finrank F H ≤ 3 * n + (finrank F (common H) : ℝ) := by
    have hb := common_bound H
    have hu := H.finrank_le
    rw [finrank_prod, finrank_fin_fun] at hu
    exact_mod_cast (show 2 * finrank F H ≤ 3 * n + finrank F (common H) by omega)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  unfold level average
  have hcap : log (cap t H) = -(t/2) * finrank F (common H) * log 2 := log_exp _
  linarith only [low, av, hcap, mul_le_mul_of_nonneg_right hr (mul_pos ht.pos hlog).le]

end AffineGHZ
