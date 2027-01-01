import GhzQuadruples

/-! Exact rigidity at the cubic bound, without any external estimates. -/
set_option autoImplicit false
noncomputable section
open Finset Module
namespace AffineGHZ
variable {n : ℕ} {P : Finset (Pair n)}
local instance (H : Source n) : Fintype H := Fintype.ofFinite H

theorem full_iff_closed (P : Finset (Pair n)) :
    (quadruples P).card = P.card ^ 3 ↔ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+y+z ∈ P := by
  let T := P ×ˢ P ×ˢ P
  let U := T.filter (fun v => v.1 + v.2.1 + v.2.2 ∈ P)
  have hc : U.card = (quadruples P).card := by
    apply card_bij (fun v _ => (v.1, v.2.1, v.2.2, v.1 + v.2.1 + v.2.2))
    · rintro ⟨x,y,z⟩ h
      simp only [U,T,mem_filter,mem_product] at h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,mem_product.mpr
        ⟨h.1.2.1,mem_product.mpr ⟨h.1.2.2,h.2⟩⟩⟩,twice _⟩
    · rintro ⟨x,y,z⟩ _ ⟨a,b,c⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
    · rintro ⟨x,y,z,w⟩ h
      simp only [quadruples,mem_filter,mem_product,sum_zero_iff] at h
      have he := h.2
      subst w
      exact ⟨(x,y,z),by simp [U,T,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2],rfl⟩
  have ht : T.card = P.card ^ 3 := by simp only [T,card_product]; ring
  rw [← hc, ← ht]
  constructor
  · intro h x hx y hy z hz
    have he : U = T := eq_of_subset_of_card_le (filter_subset _ _) h.ge
    have hm : (x,y,z) ∈ U := he.symm ▸ (show (x,y,z) ∈ T by simp [T,hx,hy,hz])
    exact (mem_filter.mp hm).2
  · intro h
    apply congrArg Finset.card
    exact filter_true_of_mem fun v hv => by
      simp only [T, mem_product] at hv
      exact h _ hv.1 _ hv.2.1 _ hv.2.2

def translateSet (u : Pair n) (H : Source n) : Finset (Pair n) := by
  classical
  exact univ.filter fun x => x + u ∈ H

theorem translate_mem (u x : Pair n) (H : Source n) : x ∈ translateSet u H ↔ x+u ∈ H := by
  classical
  simp [translateSet]

theorem translate_card (u : Pair n) (H : Source n) :
    (translateSet u H).card = 2 ^ finrank F H := by
  let e : translateSet u H ≃ H :=
    { toFun := fun x => ⟨x.val+u,(translate_mem _ _ _).mp x.property⟩
      invFun := fun x => ⟨x.val+u,(translate_mem _ _ _).mpr (by rw [cancelPair]; exact x.property)⟩
      left_inv := fun x => Subtype.ext (cancelPair x.val u)
      right_inv := fun x => Subtype.ext (cancelPair x.val u) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := F),
    show Fintype.card F = 2 from ZMod.card 2]

theorem cubic_iff_affine (hne : P.Nonempty) :
    (quadruples P).card = P.card ^ 3 ↔ ∃ u H, P = translateSet u H := by
  rw [full_iff_closed]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := hne
    let H : Source n :=
      { carrier := {x | x+u ∈ P}
        zero_mem' := by simpa using hu
        add_mem' := by
          intro x y hx hy
          have he : x+u+(y+u)+u = x+y+u := by
            rw [show x+u+(y+u) = x+y+(u+u) by abel, twice, add_zero]
          change x+y+u ∈ P
          rw [← he]
          exact h (x+u) hx (y+u) hy u hu
        smul_mem' := by
          intro a x hx
          have hb : ∀ b : F, b = 0 ∨ b = 1 := by decide
          change a • x + u ∈ P
          rcases hb a with rfl|rfl
          · simpa using hu
          · rw [one_smul]; exact hx }
    refine ⟨u,H,?_⟩
    ext x
    rw [translate_mem]
    change x ∈ P ↔ x+u+u ∈ P
    rw [cancelPair]
  · rintro ⟨u,H,rfl⟩ x hx y hy z hz
    rw [translate_mem] at hx hy hz ⊢
    have he : x+u+(y+u)+(z+u) = x+y+z+u := by
      rw [show x+u+(y+u) = x+y+(u+u) by abel, twice, add_zero, ← add_assoc]
    exact he ▸ H.add_mem (H.add_mem hx hy) hz

def Won (P : Finset (Pair n)) := ∃ s : Strat n, ∀ x ∈ P, actual s x.1 x.2 = 0

theorem won_translate (u : Pair n) (H : Source n) : Won (translateSet u H) ↔ Perfect u H := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,fun x => hs (x.val+u) ((translate_mem _ _ _).mpr (by rw [cancelPair]; exact x.property))⟩
  · rintro ⟨s,hs⟩
    refine ⟨s,fun x hx => ?_⟩
    let v : H := ⟨x+u,(translate_mem _ _ _).mp hx⟩
    have h : actual s (x+u+u).1 (x+u+u).2 = 0 := hs v
    rwa [cancelPair] at h

theorem cubic_wins_iff (hne : P.Nonempty) :
    Won P ∧ (quadruples P).card = P.card ^ 3 ↔
    ∃ u H, P = translateSet u H ∧ finrank F (common H) = 0 := by
  rw [cubic_iff_affine hne]
  constructor
  · rintro ⟨hw,u,H,rfl⟩
    exact ⟨u,H,rfl,(perfect_iff u H).mp ((won_translate u H).mp hw)⟩
  · rintro ⟨u,H,rfl,h⟩
    exact ⟨(won_translate u H).mpr ((perfect_iff u H).mpr h), u,H,rfl⟩

theorem max_cubic_wins (n : ℕ) :
    IsGreatest {m : ℕ | ∃ P : Finset (Pair n), P.Nonempty ∧ Won P ∧
      (quadruples P).card = P.card^3 ∧ P.card = m} (2^(3*n/2)) := by
  constructor
  · obtain ⟨H,hd,hp⟩ := (perfect_threshold (0 : Pair n)).1
    have hn : (translateSet 0 H).Nonempty :=
      ⟨0,(translate_mem _ _ _).mpr (by simp)⟩
    exact ⟨_,hn,(won_translate _ _).mpr hp,(cubic_iff_affine hn).mpr ⟨0,H,rfl⟩,
      (translate_card _ H).trans (by rw [hd])⟩
  · rintro m ⟨P,hn,hw,hq,rfl⟩
    obtain ⟨u,H,rfl⟩ := (cubic_iff_affine hn).mp hq
    rw [translate_card]
    exact Nat.pow_le_pow_right (by decide) ((perfect_threshold u).2
      ⟨H,rfl,(won_translate _ _).mp hw⟩)

end AffineGHZ

#print axioms AffineGHZ.cubic_iff_affine
#print axioms AffineGHZ.cubic_wins_iff
#print axioms AffineGHZ.max_cubic_wins
