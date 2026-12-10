/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck
public import TauCeti.Analysis.Normed.Order.UniformBidualApproximation
import TauCeti.Analysis.Normed.Order.ContinuousMapDualDisjointCriterion
import TauCeti.Analysis.Normed.Order.DoddsReduction
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Reduction to evaluation-dominated bidual elements in Kühn's criterion
-/

public section

open Filter Topology

namespace TauCeti

/-- Under dual order continuity and the disjoint sequence hypothesis, to prove that a
weak-star null sequence is weakly null it suffices to test it against bidual elements
bounded by evaluation of the modulus at a fixed positive vector. -/
theorem tendsto_bidual_apply_of_tendsto_dominated
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] [CompleteSpace E] [PosSMulMono ℝ E]
    (hCI : HasCountableInterpolation E) (hOC : HasSequentiallyOrderContinuousDualNorm E)
    (hH : DisjointPosGrothendieck E) {f : ℕ → StrongDual ℝ E}
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hdom : ∀ x : E, 0 ≤ x → ∀ Ψ : OrderedDual (OrderedDual E),
      (∀ g : OrderedDual E, |Ψ g| ≤ |g| x) →
      Tendsto (fun n => Ψ (OrderedDual.ofStrongDual (f n))) atTop (𝓝 0))
    (Ψ : OrderedDual (OrderedDual E)) :
    Tendsto (fun n => Ψ (OrderedDual.ofStrongDual (f n))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖f n‖ ≤ M := by
    refine banach_steinhaus fun x => ?_
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hf x)))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have key : ∀ Ψ : OrderedDual (OrderedDual E), 0 ≤ Ψ →
      Tendsto (fun n => Ψ (OrderedDual.ofStrongDual (f n))) atTop (𝓝 0) := by
    intro Ψ hΨ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨x, hx, htail⟩ := exists_uniform_tail hCI hOC hH hM hf hΨ (half_pos hε)
    have hxEval : 0 ≤ orderedBidualEval x :=
      OrderedDual.nonneg_iff.2 fun g hg => OrderedDual.apply_nonneg hg hx
    set Ψ1 := Ψ ⊓ orderedBidualEval x
    have hΨ1 : ∀ g : OrderedDual E, |Ψ1 g| ≤ |g| x := fun g => by
      have h1 := OrderedDual.abs_apply_le Ψ1 g
      rw [abs_of_nonneg (le_inf hΨ (hxEval))] at h1
      have h2 := (OrderedDual.le_def.1 (inf_le_right : Ψ1 ≤ orderedBidualEval x)) _ (abs_nonneg g)
      rw [orderedBidualEval_apply] at h2
      exact h1.trans h2
    have hd := hdom x hx Ψ1 hΨ1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hd (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hsplit : Ψ (OrderedDual.ofStrongDual (f n)) =
        Ψ1 (OrderedDual.ofStrongDual (f n)) +
          (Ψ - orderedBidualEval x)⁺ (OrderedDual.ofStrongDual (f n)) := by
      rw [show Ψ1 = Ψ - (Ψ - orderedBidualEval x)⁺ from inf_eq_sub_posPart_sub _ _,
        OrderedDual.sub_apply, sub_add_cancel]
    have htail' : |(Ψ - orderedBidualEval x)⁺ (OrderedDual.ofStrongDual (f n))| ≤ ε / 2 := by
      have := OrderedDual.abs_apply_le (Ψ - orderedBidualEval x)⁺ (OrderedDual.ofStrongDual (f n))
      rw [abs_of_nonneg (posPart_nonneg _)] at this
      exact this.trans (htail n)
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    rw [hsplit]
    let g := OrderedDual.ofStrongDual (f n)
    calc |Ψ1 g + (Ψ - orderedBidualEval x)⁺ g|
        ≤ |Ψ1 (OrderedDual.ofStrongDual (f n))| +
            |(Ψ - orderedBidualEval x)⁺ (OrderedDual.ofStrongDual (f n))| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 htail'
      _ = ε := add_halves ε
  have := (key Ψ⁺ (posPart_nonneg _)).sub (key Ψ⁻ (negPart_nonneg _))
  simp only [← OrderedDual.sub_apply, posPart_sub_negPart, sub_zero] at this
  exact this

/-- **Kühn's criterion** (Theorem 2.21 in Pascal van den Bosch's thesis). For a real Banach
lattice with countable interpolation and sequentially order-continuous dual norm, the
Grothendieck property is equivalent to its restriction to positive disjoint sequences. -/
theorem isGrothendieck_iff_disjointPosGrothendieck
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] [CompleteSpace E] [PosSMulMono ℝ E]
    (hCI : HasCountableInterpolation E) (hOC : HasSequentiallyOrderContinuousDualNorm E) :
    IsGrothendieck ℝ E ↔ DisjointPosGrothendieck E := by
  rw [isGrothendieck_iff_forall_eval_tendsto_zero]
  constructor
  · intro h d _ _ hd Ψ
    exact h (fun n => (d n).toStrongDual) hd Ψ.toStrongDual
  · intro hH f hf Φ
    apply tendsto_bidual_apply_of_tendsto_dominated hCI hOC hH hf _
      (OrderedDual.ofStrongDual Φ)
    intro x hx Ψ hΨ
    obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖f n‖ ≤ M := by
      refine banach_steinhaus fun y => ?_
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto _ (hf y))
      exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
    exact tendsto_bidual_apply_of_continuousMap_disjoint_tests hCI
      (fun _ _ _ _ => tendsto_weak_of_continuousMap_disjoint_tests) hM hf hx Ψ hΨ

end TauCeti
