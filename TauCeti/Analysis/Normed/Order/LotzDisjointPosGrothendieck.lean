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
    fun i j hij ↦ OrderedDual.exists_small_split (hd i) (hd j) (hdis hij)
  exact tendsto_bidual_apply_of_lotz_domination G hG u₀ hu₀ h₁ h₂ g hg hweak Ψ.toStrongDual

end TauCeti
