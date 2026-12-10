/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.KuehnCriterion
public import TauCeti.Analysis.Normed.Order.LotzDisjointPosGrothendieck
public import TauCeti.MeasureTheory.Function.FunctionNorm.CountableInterpolation
import TauCeti.Analysis.Normed.Order.DisjointSumDualOrderContinuity

/-!
# The Grothendieck property for function norms under the Lotz hypotheses

Countable interpolation holds for these function spaces. The strict disjoint-sum
bound gives sequential dual order continuity, and Lotz domination verifies the
remaining hypothesis in Kühn's criterion.
-/

public section

namespace TauCeti.FunctionNorm

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A function norm with the Fatou property and a uniform disjoint-sum bound below two
is Grothendieck if its space also satisfies the Lotz domination hypotheses. -/
theorem isGrothendieck_of_disjoint_sum_bound_of_lotz_domination
    (ρ : FunctionNorm μ) (hFatou : ρ.HasFatouProperty)
    {β : ℝ} (hβ : β < 2)
    (hgap : ∀ x y : ρ.space, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ β * max ‖x‖ ‖y‖)
    (G : Set (ρ.space →P[ℝ] ρ.space))
    (hG : ∀ T ∈ G, ∀ {f g : ρ.space →P[ℝ] ℝ},
      PositiveFunctionalDisjoint f g → PositiveFunctionalDisjoint (f.comp T) (g.comp T))
    (u₀ : ρ.space) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : ρ.space, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → ρ.space) (T : ℕ → ρ.space →P[ℝ] ρ.space),
      (∀ n, u n ∈ Icc (0 : ρ.space) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v) :
    IsGrothendieck ℝ ρ.space := by
  let : CompleteSpace ρ.space := ρ.completeSpace_space hFatou
  exact (isGrothendieck_iff_disjointPosGrothendieck ρ.hasCountableInterpolation
    (hasSequentiallyOrderContinuousDualNorm_of_disjoint_sum_bound hβ hgap)).2
    (disjointPosGrothendieck_of_lotz_domination G hG u₀ hu₀ h₁ h₂)

end TauCeti.FunctionNorm
