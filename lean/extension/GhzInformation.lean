import GhzBound

/-! Hypergraph entropy as a minimum over channels to actual GHZ strategies. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n : ℕ} {t : ℝ} {X : Pair n → ℝ}

abbrev Channel (n : ℕ) := Pair n → Strat n → ℝ

def channels (n : ℕ) : Set (Channel n) :=
  {K | (∀ x, Prob (K x)) ∧ ∀ x s, actual s x.1 x.2 ≠ 0 → K x s = 0}

def marginal (X : Pair n → ℝ) (K : Channel n) (s : Strat n) :=
  ∑ x, X x * K x s

/-- I(X;S) = H(S) - H(S|X). -/
def mutualInfo (X : Pair n → ℝ) (K : Channel n) :=
  ent (marginal X K) - ∑ x, X x * ent (K x)

def information (X : Pair n → ℝ) := sInf (mutualInfo X '' channels n)

theorem channels_nonempty (n : ℕ) : (channels n).Nonempty := by
  let f := fun x : Pair n => (⟨fun _ => -bitOr x.1 x.2, 0, 0⟩ : Strat n)
  refine ⟨fun x => point (f x), fun x => point_prob _, ?_⟩
  intro x s h
  have hne : s ≠ f x := by
    rintro rfl
    exact h (by simp [actual, reply, f])
  simp [point, hne]

theorem channels_compact (n : ℕ) : IsCompact (channels n) := by
  apply (isCompact_Icc (a := (fun _ _ => 0 : Channel n)) (b := fun _ _ => 1)).of_isClosed_subset
  · have hc (x : Pair n) (s : Strat n) : Continuous (fun K : Channel n => K x s) :=
      (continuous_apply s).comp (continuous_apply x)
    have he : channels n = {K : Channel n | ∀ x, ∀ s, 0 ≤ K x s} ∩
        {K | ∀ x, ∑ s, K x s = 1} ∩
        {K | ∀ x s, actual s x.1 x.2 ≠ 0 → K x s = 0} :=
      Set.ext fun _ => ⟨fun h => ⟨⟨fun x => (h.1 x).pos, fun x => (h.1 x).mass⟩,h.2⟩,
        fun h => ⟨fun x => ⟨h.1.1 x, h.1.2 x⟩,h.2⟩⟩
    rw [he]
    simp only [Set.ofPred_forall]
    exact ((isClosed_iInter fun x => isClosed_iInter fun s =>
      isClosed_le continuous_const (hc x s)).inter
      (isClosed_iInter fun x => isClosed_eq (continuous_finsetSum _ fun s _ => hc x s)
        continuous_const)).inter (isClosed_iInter fun x => isClosed_iInter fun s =>
          isClosed_iInter fun _ => isClosed_eq (hc x s) continuous_const)
  · intro K h
    exact ⟨fun x => (h.1 x).pos, fun x s =>
      (single_le_sum (fun a _ => (h.1 x).pos a) (mem_univ s)).trans_eq (h.1 x).mass⟩

theorem information_min (X : Pair n → ℝ) :
    IsLeast (mutualInfo X '' channels n) (information X) := by
  have hc : Continuous (mutualInfo X) := by
    apply Continuous.sub
    · apply cont_ent.comp
      apply continuous_pi
      intro s
      exact continuous_finsetSum _ fun x _ =>
        continuous_const.mul ((continuous_apply s).comp (continuous_apply x))
    · exact continuous_finsetSum _ fun x _ => continuous_const.mul
        (cont_ent.comp (continuous_apply x))
  have hk := (channels_compact n).image hc
  exact ⟨hk.sInf_mem ((channels_nonempty n).image _), fun _ h => csInf_le hk.bddBelow h⟩

variable {K : Channel n}

theorem marginal_prob (hx : Prob X) (hk : K ∈ channels n) : Prob (marginal X K) := by
  constructor
  · intro s
    exact sum_nonneg fun x _ => mul_nonneg (hx.pos x) ((hk.1 x).pos s)
  · unfold marginal
    rw [sum_comm]
    simp only [← mul_sum, (hk.1 _).mass, mul_one, hx.mass]

theorem row_bound (hx : Prob X) (hk : K ∈ channels n) (x : Pair n) (h : 0 < X x) :
    0 < success (marginal X K) x ∧
    -log (success (marginal X K) x) ≤ cross (K x) (marginal X K) - ent (K x) := by
  let w := marginal X K
  let q := success w x
  have hw := marginal_prob hx hk
  have win (s : Strat n) (hs : 0 < K x s) : ordinary s x = 1 := by
    have e : actual s x.1 x.2 = 0 := by
      by_contra he
      exact hs.ne' (hk.2 x s he)
    simp [ordinary, hit, e]
  have pos (s : Strat n) (hs : 0 < K x s) : 0 < w s :=
    (mul_pos h hs).trans_le (single_le_sum
      (fun z _ => mul_nonneg (hx.pos z) ((hk.1 z).pos s)) (mem_univ x))
  have hn (s : Strat n) : 0 ≤ w s * ordinary s x := by
    apply mul_nonneg (hw.pos s)
    unfold ordinary hit
    split <;> norm_num
  have hq : 0 < q := by
    have hex : ∃ s, 0 < K x s := by
      by_contra! he
      have hn' := sum_nonpos (s := univ) fun s _ => he s
      rw [(hk.1 x).mass] at hn'
      norm_num at hn'
    obtain ⟨s,hs⟩ := hex
    have hle : w s * ordinary s x ≤ q := single_le_sum (fun a _ => hn a) (mem_univ s)
    rw [win s hs, mul_one] at hle
    exact (pos s hs).trans_le hle
  refine ⟨hq, ?_⟩
  let r := fun s => w s * ordinary s x / q
  have hr : Prob r := by
    refine ⟨fun s => div_nonneg (hn s) hq.le, ?_⟩
    unfold r
    rw [sumOver]
    exact div_self hq.ne'
  have hg := gibbs (hk.1 x) hr (fun s hs => by
    unfold r
    rw [win s hs, mul_one]
    exact div_pos (pos s hs) hq)
  have he : cross (K x) r = cross (K x) w + log q := by
    calc
      _ = ∑ s, (K x s * (-log (w s)) + K x s * log q) := by
        refine sum_congr rfl fun s _ => ?_
        rcases ((hk.1 x).pos s).eq_or_lt with hs|hs
        · simp [← hs]
        unfold r
        rw [win s hs, mul_one, log_div (pos s hs).ne' hq.ne']
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, (hk.1 x).mass, one_mul, cross]
  rw [he] at hg
  change -log q ≤ cross (K x) w - ent (K x)
  linarith

/-- Theorem 4, first assertion, in nats. -/
theorem information_growth (ht : Rate n t) (hl : Liao n) (hx : Prob X) :
    t * (ent X - level n) ≤ information X + coefficient t * growth X := by
  obtain ⟨K,hk,h⟩ := (information_min X).1
  rw [← h]
  refine (cover_growth ht hl hx (marginal_prob hx hk)
    (fun x hx' => (row_bound hx hk x hx').1)).trans (add_le_add_left ?_ _)
  have he : ∑ x, X x * cross (K x) (marginal X K) = ent (marginal X K) := by
    unfold ent cross
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
  unfold mutualInfo
  rw [← he, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (hx.pos x).eq_or_lt with h'|h'
  · simp [← h']
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (row_bound hx hk x h').2 h'.le

end AffineGHZ

#print axioms AffineGHZ.information_min
#print axioms AffineGHZ.information_growth
