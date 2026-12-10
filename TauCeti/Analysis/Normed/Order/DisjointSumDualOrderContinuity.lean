/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
import TauCeti.Analysis.Normed.Order.DisjointSumWeakNull

/-!
# Dual order continuity from a disjoint-sum bound

The two-term estimate in the uniform-gap argument gives sequential order continuity of the
dual norm by Theorem 2.7 and Lemma 2.8 of van den Bosch's thesis.
-/

public section

namespace TauCeti

/-- A two-term disjoint-sum bound with factor below two implies sequential order continuity of the
dual norm. The bound is needed only for pairs of disjoint vectors. -/
theorem hasSequentiallyOrderContinuousDualNorm_of_disjoint_sum_bound
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [NormedSpace ℝ E]
    [HasSolidNorm E] [PosSMulMono ℝ E] [CompleteSpace E] {β : ℝ} (hβ : β < 2)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ β * max ‖x‖ ‖y‖) :
    HasSequentiallyOrderContinuousDualNorm E := by
  refine hasSequentiallyOrderContinuousDualNorm_of_disjointWeaklyNull
    (fun u hu hnorm hdis f ↦ tendsto_dual_apply_of_disjoint_sum_bound hβ h u hnorm ?_ f)
  intro i j hij
  simpa only [abs_of_nonneg (hu i), abs_of_nonneg (hu j)] using hdis hij

end TauCeti
