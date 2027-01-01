import GhzFibres

/-! The entropy comparison with a product of two power-weighted measures. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n : ℕ} {f : Pair n → ℝ} {r : ℝ}

theorem partition_bound {A : Type} [Fintype A] {p w : A → ℝ} (hp : Prob p) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 < p i → 0 < w i) :
    ent p + ∑ i, p i * log (w i) ≤ log (∑ i, w i) := by
  have h : 0 < ∑ i, w i := by
    by_contra! he
    have hz : ∀ i, p i ≤ 0 := fun i => le_of_not_gt fun hi =>
      (hs i hi).not_ge ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans he)
    have h' := sum_nonpos (s := univ) fun i _ => hz i
    rw [hp.mass] at h'
    norm_num at h'
  let q := fun i => w i / ∑ j, w j
  have hq : Prob q := by
    refine ⟨fun i => div_nonneg (hw i) h.le, ?_⟩
    unfold q
    rw [sumOver, div_self h.ne']
  have he := gibbs hp hq (fun i hi => div_pos (hs i hi) h)
  have he' : cross p q = log (∑ i, w i) - ∑ i, p i * log (w i) := by
    calc
      _ = ∑ i, (p i * log (∑ j, w j) - p i * log (w i)) := by
        refine sum_congr rfl fun i _ => ?_
        rcases (hp.pos i).eq_or_lt with hi|hi
        · simp [← hi]
        unfold q
        rw [log_div (hs i hi).ne' h.ne']
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hp.mass, one_mul]
  linarith

def powered (f : Pair n → ℝ) (r : ℝ) := fun x => f x ^ r

theorem powered_pair (hf : ∀ x, 0 ≤ f x) (r : ℝ) (u s x : Pair n) :
    pairMass (powered f r) s x = (reps f s * fibre f u s x) ^ r := by
  rw [fibre_mul hf]
  exact (Real.mul_rpow (hf x) (hf (x+s))).symm

theorem fibre_partition (hf : ∀ x, 0 ≤ f x) (r : ℝ) (u s : Pair n) (h : 0 < reps f s) :
    0 < reps (powered f r) s ∧
    r * log (reps f s) - (r-1) * ent (fibre f u s) ≤ log (reps (powered f r) s) := by
  have hw (x : Pair n) : 0 ≤ pairMass (powered f r) s x :=
    mul_nonneg (Real.rpow_nonneg (hf x) r) (Real.rpow_nonneg (hf (x+s)) r)
  have hs (x : Pair n) (hx : 0 < fibre f u s x) : 0 < pairMass (powered f r) s x := by
    rw [powered_pair hf r u]
    exact Real.rpow_pos_of_pos (mul_pos h hx) _
  have hp := fibre_prob hf u s
  constructor
  · have hex : ∃ x, 0 < fibre f u s x := by
      by_contra! he
      have h' := sum_nonpos (s := univ) fun i _ => he i
      rw [hp.mass] at h'
      norm_num at h'
    obtain ⟨x,hx⟩ := hex
    exact (hs x hx).trans_le (single_le_sum (fun i _ => hw i) (mem_univ x))
  have hb := partition_bound hp hw hs
  have he : ∑ x, fibre f u s x * log (pairMass (powered f r) s x) =
      r * log (reps f s) - r * ent (fibre f u s) := by
    calc
      _ = ∑ x, (fibre f u s x * (r * log (reps f s)) -
          r * (fibre f u s x * (-log (fibre f u s x)))) := by
        refine sum_congr rfl fun x _ => ?_
        rcases (hp.pos x).eq_or_lt with hx|hx
        · simp [← hx]
        rw [powered_pair hf r u, Real.log_rpow (mul_pos h hx), log_mul h.ne' hx.ne']
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hp.mass, one_mul, ← mul_sum, ent, cross]
  rw [he] at hb
  refine le_trans ?_ hb
  exact le_of_eq (by ring)

theorem joint_partition (hf : ∀ x, 0 ≤ f x) {u : Pair n} (hu : 0 < f u) (r : ℝ) :
    ent (sumLaw f) + (r * meanLog f - (r-1) * meanEnt f u) ≤
      2 * log (∑ x, f x ^ r) := by
  have hq := sumLaw_prob (energy_pos hf hu)
  have hg : ∀ x, 0 ≤ powered f r x := fun x => Real.rpow_nonneg (hf x) _
  have hh (s : Pair n) (hs : 0 < sumLaw f s) : 0 < reps f s := by
    rcases (reps_nonneg hf s).eq_or_lt with h|h
    · simp [sumLaw, ← h] at hs
    exact h
  have hp := partition_bound hq (reps_nonneg hg)
    (fun s hs => (fibre_partition hf r u s (hh s hs)).1)
  rw [reps_sum, log_pow, Nat.cast_ofNat] at hp
  refine le_trans ?_ hp
  apply add_le_add_right
  unfold meanLog meanEnt
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rcases (hq.pos s).eq_or_lt with h|h
  · simp [← h]
  linarith only [mul_le_mul_of_nonneg_left (fibre_partition hf r u s (hh s h)).2 h.le]

end AffineGHZ
