import GhzEnergy

set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n : ℕ} {t p : ℝ}

abbrev Four (n : ℕ) := Pair n × Pair n × Pair n × Pair n

def quadruples (P : Finset (Pair n)) : Finset (Four n) :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun v => v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = 0

theorem sum_zero_iff (a b : Pair n) : a + b = 0 ↔ b = a := by
  constructor
  · intro h
    exact add_left_cancel (h.trans (twice a).symm)
  · rintro rfl
    exact twice _

theorem quadruple_count (P : Finset (Pair n)) :
    ((quadruples P).card : ℝ) = energy (indicator P) := by
  have h : ((quadruples P).card : ℝ) = ∑ _ ∈ quadruples P, (1:ℝ) := by simp
  rw [h, quadruples, sum_filter, energy_triples]
  have ind (g : Pair n → ℝ) : ∑ x, indicator P x * g x = ∑ x ∈ P, g x := by
    simp only [indicator, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [sum_product, sum_zero_iff, sum_ite_eq']
  simp only [mul_assoc, ← mul_sum, ind]
  rfl

/-- Theorem 5. The exponent is in bits. All four positions are ordered. -/
theorem additive_energy (ht : Rate n t) (hl : Liao n)
    (P : Finset (Pair n)) (hne : P.Nonempty)
    {w : Strat n → ℝ} (hw : Prob w) (hp : 0 < p)
    (hs : ∀ x ∈ P, p ≤ success w x) :
    ((quadruples P).card : ℝ) ≤ (P.card : ℝ)^3 *
      (2:ℝ) ^ (-saving t * max (log P.card / log 2 - threshold n t p / log 2) 0) := by
  rw [quadruple_count]
  have hm : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h := weighted_energy ht hl (indicator_nonneg P) hw hp (fun x h => hs x (by
    by_contra he
    simp [indicator, he] at h))
  rw [indicator_power P ht] at h
  rw [← sub_div]
  rcases le_total (log P.card) (threshold n t p) with he|he
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) h₂.le),
      mul_zero, Real.rpow_zero, mul_one]
    exact cubic P
  rw [max_eq_left (div_nonneg (sub_nonneg.mpr he) h₂.le)]
  refine h.trans_eq ?_
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    ← exp_add, ← exp_log (pow_pos hm 3), log_pow, ← exp_add, Nat.cast_ofNat]
  congr 1
  field_simp
  ring

end AffineGHZ

#print axioms AffineGHZ.quadruple_count
#print axioms AffineGHZ.additive_energy
#print axioms AffineGHZ.weighted_energy
