/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lotz
public import TauCeti.Analysis.Normed.Order.UniformBidualApproximation

/-!
# The disjoint sequence hypothesis of Kühn's criterion from Lotz domination
-/

public section

namespace TauCeti

open Set

section OrderedDualInf

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
  [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- On the positive cone the lattice infimum is the infimum of evaluations on
complementary parts. -/
theorem OrderedDual.inf_apply_eq_infValue {f g : OrderedDual E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {u : E} (hu : 0 ≤ u) :
    (f ⊓ g) u = positiveFunctionalInfValue (f.toPositiveMap hf) (g.toPositiveMap hg) u := by
  let S := (fun x : E => f x + g (u - x)) '' Icc 0 u
  have hn : S.Nonempty := ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩
  have hb : BddBelow S := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact add_nonneg (OrderedDual.apply_nonneg hf hx.1)
      (OrderedDual.apply_nonneg hg (sub_nonneg.2 hx.2))⟩
  rw [positiveFunctionalInfValue_apply]
  simp only [OrderedDual.toPositiveMap_apply]
  change (f ⊓ g) u = sInf S
  rw [OrderedDual.inf_def, OrderedDual.sub_apply]
  apply le_antisymm
  · refine le_csInf hn ?_
    rintro _ ⟨x, hx, rfl⟩
    have hh := OrderedDual.le_pos_apply (f - g) (sub_nonneg.2 hx.2) (sub_le_self _ hx.1)
    rw [OrderedDual.sub_apply, map_sub f] at hh
    linarith
  · have hh : OrderedDual.pos (f - g) u ≤ f u - sInf S := by
      refine OrderedDual.pos_apply_le _ hu fun y hy hyu => ?_
      have hs := csInf_le hb (show f (u - y) + g (u - (u - y)) ∈ S from
        ⟨u - y, ⟨sub_nonneg.2 hyu, sub_le_self _ hy⟩, rfl⟩)
      simp only [map_sub f, sub_sub_cancel, OrderedDual.sub_apply] at hs ⊢
      linarith
    linarith

/-- The complementary-part criterion is equivalent to disjointness in the ordered dual. -/
theorem OrderedDual.inf_eq_zero_iff_positiveFunctionalDisjoint {f g : OrderedDual E}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ⊓ g = 0 ↔ PositiveFunctionalDisjoint (f.toPositiveMap hf) (g.toPositiveMap hg) := by
  rw [PositiveFunctionalDisjoint.iff_infValue_eq_zero]
  constructor
  · intro h x hx
    rw [← OrderedDual.inf_apply_eq_infValue hf hg hx, h, OrderedDual.zero_apply]
  · intro h
    apply OrderedDual.ext_of_nonneg
    intro x hx
    rw [OrderedDual.inf_apply_eq_infValue hf hg hx, h x hx, OrderedDual.zero_apply]

end OrderedDualInf

/-- Lotz domination implies the disjoint sequence hypothesis of Kühn's criterion. -/
theorem disjointPosGrothendieck_of_lotz_domination
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E] [CompleteSpace E]
    (G : Set (E →P[ℝ] E))
    (hG : ∀ T ∈ G, ∀ {f g : E →P[ℝ] ℝ},
      PositiveFunctionalDisjoint f g → PositiveFunctionalDisjoint (f.comp T) (g.comp T))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → E) (T : ℕ → E →P[ℝ] E),
      (∀ n, u n ∈ Icc (0 : E) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v) :
    DisjointPosGrothendieck E := by
  intro d hd hdis hweak Ψ
  let g (n : ℕ) := (d n).toPositiveMap (hd n)
  have hg : Pairwise fun i j ↦ PositiveFunctionalDisjoint (g i) (g j) :=
    fun i j hij ↦ (OrderedDual.inf_eq_zero_iff_positiveFunctionalDisjoint (hd i) (hd j)).1
      (hdis hij)
  exact tendsto_bidual_apply_of_lotz_domination G hG u₀ hu₀ h₁ h₂ g hg hweak Ψ.toStrongDual

end TauCeti
