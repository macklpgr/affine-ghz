import GhzWeights

/-! Distance from uniform subspace laws. Only ordinary repetition is used. -/
set_option autoImplicit false
noncomputable section
open Finset Real Module
namespace AffineGHZ
variable {n : ℕ} {t : ℝ} {X : Pair n → ℝ}
local instance (H : Source n) : Fintype H := Fintype.ofFinite H

theorem uniform_prob (H : Source n) : Prob (uniformPair H) := by
  constructor
  · intro z
    unfold uniformPair
    split
    · exact (unitMass_pos H).le
    · exact le_rfl
  · simpa only [mul_one, avg_const] using uniform_sum H (fun _ => 1)

theorem uniform_inv (H : Source n) (v : H) (z : Pair n) :
    uniformPair H (v.val + z) = uniformPair H z := by
  classical
  have h : v.val + z ∈ H ↔ z ∈ H := by
    constructor
    · intro hz
      simpa only [add_sub_cancel_left] using H.sub_mem hz v.property
    · exact H.add_mem v.property
  simp only [uniformPair, h]

theorem uniform_growth (H : Source n) : growth (uniformPair H) = 0 := by
  have he : conv (uniformPair H) (uniformPair H) = uniformPair H := by
    funext z
    unfold conv
    rw [uniform_sum]
    have h (v : H) : uniformPair H (z+v.val) = uniformPair H z := by
      rw [add_comm, uniform_inv]
    simp only [h, avg_const]
  rw [growth, he, sub_self]

theorem smooth_average (H : Source n) (X f : Pair n → ℝ) :
    ∑ z, conv (uniformPair H) X z * f z =
      ∑ x, X x * average (fun v : H => f (v.val+x)) := by
  unfold conv
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← uniform_sum H (fun z => f (z+x)), mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun z => ?_
  change X x * uniformPair H (z+x) * f z = X x * (uniformPair H (z+x) * f (z+x+x))
  rw [cancelPair, mul_assoc]

theorem smoothed_cross (H : Source n) (X : Pair n → ℝ) :
    ent (conv (uniformPair H) X) = cross X (conv (uniformPair H) X) := by
  have inv (v : H) (z : Pair n) :
      conv (uniformPair H) X (v.val+z) = conv (uniformPair H) X z := by
    unfold conv
    simp only [add_assoc, uniform_inv]
  unfold ent cross
  rw [smooth_average]
  simp only [inv, avg_const]

theorem smooth_support (H : Source n) (hx : Prob X) (z : Pair n) (hz : 0 < X z) :
    0 < conv (uniformPair H) X z := by
  have h : 0 < uniformPair H (z+z) := by
    rw [twice]
    simpa [uniformPair] using unitMass_pos H
  exact (mul_pos hz h).trans_le
    (single_le_sum (fun i _ => mul_nonneg (hx.pos i) ((uniform_prob H).pos _)) (mem_univ z))

theorem smooth_gain (H : Source n) (ht : Rate n t) (hx : Prob X)
    (s : Strat n) (hs : ∀ x, 0 < X x → actual s x.1 x.2 = 0) :
    t * (ent (uniformPair H) - level n) ≤ ent (conv (uniformPair H) X) - ent X := by
  let Y := conv (uniformPair H) X
  let w := fun z => Y z * ordinary s z
  have hy := prob_conv (uniform_prob H) hx
  have win (z : Pair n) (hz : 0 < X z) : w z = Y z := by
    simp [w, ordinary, hit, hs z hz]
  have hw (z : Pair n) : 0 ≤ w z := by
    refine mul_nonneg (hy.pos z) ?_
    unfold ordinary hit
    split <;> norm_num
  have hpos (z : Pair n) (hz : 0 < X z) : 0 < w z := by
    rw [win z hz]
    exact smooth_support H hx z hz
  have htotal : 0 < ∑ z, w z := by
    by_contra! hh
    have hn (z : Pair n) : X z ≤ 0 := le_of_not_gt fun hz =>
      (hpos z hz).not_ge ((single_le_sum (fun i _ => hw i) (mem_univ z)).trans hh)
    have h := sum_nonpos (s := univ) fun i _ => hn i
    rw [hx.mass] at h
    norm_num at h
  have hb : ∑ z, w z ≤ cap t H := by
    unfold w Y
    rw [smooth_average]
    calc
      _ ≤ ∑ x, X x * cap t H := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hx.pos x)
        have h := success_flats ht (point_prob s) H x
        simp only [success, point_sum] at h
        exact h
      _ = _ := by rw [← sum_mul, hx.mass, one_mul]
  have he : ∑ z, X z * log (w z) = -ent Y := by
    unfold Y
    rw [smoothed_cross, cross, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (hx.pos z).eq_or_lt with h|h
    · simp [← h]
    rw [win z h, mul_neg, neg_neg]
  have hg := (partition_bound hx hw hpos).trans (log_le_log htotal hb)
  rw [he, cap, log_exp] at hg
  have hr : (2:ℝ) * finrank F H ≤ 3 * n + (finrank F (common H) : ℝ) := by
    have hc := common_bound H
    have hu := H.finrank_le
    rw [finrank_prod, finrank_fin_fun] at hu
    exact_mod_cast (show 2 * finrank F H ≤ 3 * n + finrank F (common H) by omega)
  change _ ≤ ent Y - ent X
  rw [uniform_ent, level]
  linarith only [hg, mul_le_mul_of_nonneg_right hr (mul_pos ht.pos
    (log_pos (by norm_num : (1:ℝ) < 2))).le]

/-- Section 3. Twice the entropic Ruzsa distance from any uniform subspace. -/
theorem distance_from_flat (H : Source n) (ht : Rate n t) (hx : Prob X)
    (s : Strat n) (hs : ∀ x, 0 < X x → actual s x.1 x.2 = 0) :
    t / (1-t) * max (ent X - level n) 0 ≤
      2 * ent (conv (uniformPair H) X) - ent X - ent (uniformPair H) := by
  have hu := uniform_prob H
  have hy := prob_conv hu hx
  have he := ent_mix X hx (fun i z => uniformPair H (z+i))
    (fun i => ⟨fun _ => hu.pos _, (sumShift _ i).trans hu.mass⟩)
    _ hy (fun _ => rfl)
  simp only [ent_shift, ← sum_mul, hx.mass, one_mul] at he
  have he' := gibbs hx hy (smooth_support H hx)
  rw [← smoothed_cross] at he'
  rcases le_total 0 (ent X - level n) with h|h
  · rw [max_eq_left h, div_mul_eq_mul_div, div_le_iff₀ (by linarith [ht.small] : 0 < 1-t)]
    linarith only [smooth_gain H ht hx s hs, mul_nonneg
      (show 0 ≤ 1-2*t by linarith [ht.small]) (sub_nonneg.mpr he)]
  · rw [max_eq_right h, mul_zero]
    linarith only [he, he']

end AffineGHZ

#print axioms AffineGHZ.distance_from_flat
#print axioms AffineGHZ.uniform_growth
