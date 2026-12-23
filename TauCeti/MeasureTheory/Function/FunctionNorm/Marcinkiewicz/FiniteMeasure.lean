/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DilationGap
public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.Basic
import TauCeti.Analysis.Convex.Monotone

/-!
# Approximation of Marcinkiewicz norms on finite measure spaces

The gauge comparison up to the total mass transfers a lower dilation gap at zero to a
uniform gap with an arbitrarily small relative change of the norm. This is the finite-measure
argument of Lemma 5.4 of P. van den Bosch, *The Grothendieck property of Weak Lp spaces
and Marcinkiewicz spaces* (2019).
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- On a finite measure space a lower dilation gap at zero suffices to approximate
the Marcinkiewicz norm by one with a uniform lower dilation gap. -/
theorem HasLowerDilationGap.exists_uniform_marcinkiewicz_of_isFiniteMeasure
    {ψ : ℝ → ℝ} (h : HasLowerDilationGap ψ (𝓝[>] 0))
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) φ ∧ HasLowerDilationGap φ (𝓟 (Ioi 0)) ∧
      (∀ t, 0 < t → ψ t ≤ φ t) ∧ ∀ f : α →ₘ[μ] ℝ≥0∞,
        FunctionNorm.marcinkiewicz μ φ f ≤ FunctionNorm.marcinkiewicz μ ψ f ∧
        FunctionNorm.marcinkiewicz μ ψ f ≤
          ENNReal.ofReal (1 + ε) * FunctionNorm.marcinkiewicz μ φ f := by
  let b := max (μ.real univ) 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  have hμ : μ univ ≤ ENNReal.ofReal b :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ univ) hb.le).2 (le_max_left _ _)
  obtain ⟨φ, hc, hg, hlo, hhi⟩ :=
    h.exists_hasLowerDilationGap_principal_Ioi_le_one_add_mul hψ hψ₀ b hε
  refine ⟨φ, hc, hg, hlo, fun f ↦ ⟨FunctionNorm.marcinkiewicz_le_of_le hlo f, ?_⟩⟩
  exact FunctionNorm.marcinkiewicz_le_mul_of_le_on_Ioc hb hμ (add_pos one_pos hε)
    (fun t ht ↦ hψ.monotoneOn_Ioi_of_nonneg hψ₀ hb (hb.trans_le ht) ht) hhi f

end TauCeti
