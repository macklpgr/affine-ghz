import GhzGrowth

/-! From Liao's general inequality to a bound for any probability of winning. -/
set_option autoImplicit false
noncomputable section
open Finset Real Module
namespace AffineGHZ
variable {n : ℕ} {t d : ℝ} {X q : Pair n → ℝ}
local instance (H : Source n) : Fintype H := Fintype.ofFinite H

def coefficient (t : ℝ) := 8 * (1-t)

theorem positive_cover (ht : Rate n t) (hl : Liao n) (hx : Prob X)
    (hd : 0 < d) (hq : q ∈ covers n t d) :
    t * (ent X - level n) ≤ cross X q + coefficient t * growth X := by
  let φ := fun P : Pair n → ℝ => (cost t d P - t * ent P) / (1-t)
  have hne : (covers n t d).Nonempty := ⟨q,hq⟩
  have ht' : 0 < 1-t := by linarith [ht.small]
  have hc : Continuous φ :=
    ((cont_cost hd).sub (continuous_const.mul cont_ent)).div_const _
  have hs (P : Pair n → ℝ) (_ : Prob P) (y : Pair n) : φ (fun x => P (x+y)) = φ P := by
    unfold φ
    rw [cost_shift hd hne, ent_shift]
  have ha (P Y : Pair n → ℝ) (hp : Prob P) (hy : Prob Y) :
      φ (conv P Y) ≤ φ P + ent (conv P Y) - ent P := by
    obtain ⟨r,hr,he⟩ := cost_min hd hne P
    have hv := cover_conv hr hy
    have hw := cross_conv hp hy (fun z => hd.trans_le (hr.1.1 z)) (fun z => hd.trans_le (hv.1.1 z))
    unfold φ
    rw [he]
    field_simp
    linarith only [cost_le hd hv (conv P Y), hw]
  have hm (B : Type) [Fintype B] (p : B → ℝ) (hp : Prob p)
      (P : B → Pair n → ℝ) (hp' : ∀ i, Prob (P i)) (Y : Pair n → ℝ) (hy : Prob Y)
      (he : ∀ x, Y x = ∑ i, p i * P i x) :
      ∑ i, p i * φ (P i) ≤ φ Y + ent Y - ∑ i, p i * ent (P i) := by
    have hb := ent_mix p hp P hp' Y hy he
    have hb' := mul_nonneg (show 0 ≤ 1-2*t by linarith [ht.small]) (sub_nonneg.mpr hb)
    unfold φ
    simp only [← mul_div_assoc, sumOver, mul_sub, sum_sub_distrib,
      mul_left_comm (p _) t, ← mul_sum]
    field_simp
    linarith only [cost_mix hd hne p hp P Y he, hb']
  obtain ⟨H,hH⟩ := hl φ hc hs ha hm X hx
  unfold φ at hH
  field_simp at hH
  unfold coefficient
  linarith only [cost_flat ht hd hne H, cost_le hd hq X, hH]

def success (w : Strat n → ℝ) (x : Pair n) := ∑ s, w s * ordinary s x

theorem success_nonneg {w : Strat n → ℝ} (hw : Prob w) (x : Pair n) : 0 ≤ success w x := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (hw.pos s)
  unfold ordinary hit
  split <;> norm_num

theorem success_le {w : Strat n → ℝ} (hw : Prob w) (x : Pair n) : success w x ≤ 1 :=
  (sum_le_sum (s := univ) fun s _ => mul_le_of_le_one_right (hw.pos s)
    (hit_le (actual s x.1 x.2))).trans_eq hw.mass

theorem success_flats (ht : Rate n t) {w : Strat n → ℝ} (hw : Prob w) :
    BoundedOnFlats t (success w) := by
  intro H u
  have hh := mixture_bound u (LinearMap.id : V n →ₗ[F] V n) (flat_law H) w hw.pos hw.mass
  rw [rank_id] at hh
  have hr := (common H).finrank_le
  rw [finrank_fin_fun] at hr
  have h := hh.trans (ht.decay _ hr)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm (log 2)] at h
  refine le_trans (le_of_eq ?_) h
  unfold average success score flat
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The logarithmic cost of a fixed strategy distribution suffices. It may
give zero probability of winning at points outside the support. -/
theorem cover_growth (ht : Rate n t) (hl : Liao n) (hx : Prob X)
    {w : Strat n → ℝ} (hw : Prob w) (hs : ∀ x, 0 < X x → 0 < success w x) :
    t * (ent X - level n) ≤ cross X (success w) + coefficient t * growth X := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := exp (-(t/2) * n * log 2)
  have hb : 0 < b := exp_pos _
  have hb' : b ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos ht.pos).le) (Nat.cast_nonneg _))
      (log_nonneg (by norm_num)))
  have hbH (H : Source n) : b ≤ cap t H := by
    have h := (common H).finrank_le
    rw [finrank_fin_fun] at h
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (neg_nonpos.mpr (half_pos ht.pos).le))
      (log_nonneg (by norm_num)))
  let r := fun x => (success w x + ε * b) / (1+ε)
  have he : 0 < 1+ε := by linarith
  have hr : r ∈ covers n t (ε*b/(1+ε)) := by
    constructor
    · exact ⟨fun x => div_le_div_of_nonneg_right (le_add_of_nonneg_left (success_nonneg hw x)) he.le,
        fun x => (div_le_one he).mpr (add_le_add (success_le hw x)
          (mul_le_of_le_one_right hε.le hb'))⟩
    intro H u
    have ha := success_flats ht hw H u
    unfold average r
    simp only [← mul_div_assoc, sumOver, mul_add, sum_add_distrib, ← sum_mul, unitMass_sum, one_mul]
    apply (div_le_iff₀ he).mpr
    unfold average at ha
    linarith only [ha, mul_le_mul_of_nonneg_left (hbH H) hε.le]
  have hr' : cross X r ≤ cross X (success w) + ε := by
    have step (x : Pair n) : X x * (-log (r x)) ≤ X x * (-log (success w x)) + X x * ε := by
      rcases (hx.pos x).eq_or_lt with h|h
      · simp [← h]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ h.le
      have hpos := hs x h
      unfold r
      rw [log_div (add_pos hpos (mul_pos hε hb)).ne' he.ne']
      linarith only [log_le_sub_one_of_pos he,
        log_le_log hpos (le_add_of_nonneg_right (mul_pos hε hb).le)]
    have hs' := sum_le_sum (s := univ) fun i _ => step i
    rw [sum_add_distrib, ← sum_mul, hx.mass, one_mul] at hs'
    exact hs'
  linarith only [positive_cover ht hl hx (div_pos (mul_pos hε hb) he) hr, hr']

def slope (t : ℝ) := t / coefficient t
def threshold (n : ℕ) (t p : ℝ) := level n - log p / t

theorem coefficient_pos (ht : Rate n t) : 0 < coefficient t := by
  unfold coefficient
  linarith [ht.small]

theorem expansion (ht : Rate n t) (hl : Liao n) (hx : Prob X)
    {w : Strat n → ℝ} (hw : Prob w) {p : ℝ} (hp : 0 < p)
    (hs : ∀ x, 0 < X x → p ≤ success w x) :
    slope t * max (ent X - threshold n t p) 0 ≤ growth X := by
  have h := cover_growth ht hl hx hw fun x h => hp.trans_le (hs x h)
  have hu : cross X (success w) ≤ -log p := by
    calc
      _ ≤ ∑ x, X x * (-log p) := by
        refine sum_le_sum fun x _ => ?_
        rcases (hx.pos x).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hp (hs x h))) h.le
      _ = _ := by rw [← sum_mul, hx.mass, one_mul]
  rcases le_total 0 (ent X - threshold n t p) with he|he
  · rw [max_eq_left he, slope, div_mul_eq_mul_div, div_le_iff₀ (coefficient_pos ht)]
    unfold threshold
    rw [sub_sub_eq_add_sub, mul_sub, mul_add, mul_div_cancel₀ _ ht.pos.ne']
    linarith
  · rw [max_eq_right he, mul_zero]
    exact growth_nonneg hx

def point {A : Type} (x y : A) : ℝ := by
  classical
  exact if y = x then 1 else 0

theorem point_sum {A : Type} [Fintype A] (x : A) (f : A → ℝ) :
    ∑ y, point x y * f y = f x := by
  rw [sum_eq_single x]
  · simp [point]
  · intro y _ hy
    simp [point, hy]
  · simp

theorem point_prob {A : Type} [Fintype A] (x : A) : Prob (point x) := by
  constructor
  · intro a
    unfold point
    split <;> norm_num
  · simpa only [mul_one] using point_sum x (fun _ => 1)

theorem winning_growth (ht : Rate n t) (hl : Liao n) (hx : Prob X)
    (s : Strat n) (hs : ∀ x, 0 < X x → actual s x.1 x.2 = 0) :
    slope t * max (ent X - level n) 0 ≤ growth X := by
  have h := expansion ht hl hx (point_prob s) zero_lt_one
    (fun x h => by rw [success, point_sum]; simp [ordinary, hit, hs x h])
  simpa [threshold] using h

end AffineGHZ

#print axioms AffineGHZ.winning_growth
#print axioms AffineGHZ.expansion
