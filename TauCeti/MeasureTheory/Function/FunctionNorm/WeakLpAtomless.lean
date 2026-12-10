/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.WeakLpInterval
public import TauCeti.MeasureTheory.Function.FunctionNorm.MarcinkiewiczTransport
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Gluing

/-!
# Weak Lebesgue spaces over atomless standard Borel measures

A positive function with finite superlevel sets exists on every sigma-finite
measure space. Its dyadic rearrangement transport gives a measure isomorphism
modulo null sets to a positive interval when the space is atomless and standard Borel.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.FunctionNorm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Mod-zero measure isomorphisms transport the Grothendieck property of Marcinkiewicz spaces. -/
theorem isGrothendieck_marcinkiewicz_of_mod0MeasureIso {ψ : ℝ → ℝ}
    (e : Mod0MeasureIso α β μ ν)
    (h : IsGrothendieck ℝ (marcinkiewicz ν ψ).space) :
    IsGrothendieck ℝ (marcinkiewicz μ ψ).space := by
  let P := marcinkiewiczPositivePullback (ψ := ψ) e.measurePreserving
  let J := marcinkiewiczPositivePullback (ψ := ψ) e.measurePreserving_invFun
  have hPJ : Function.LeftInverse P J := by
    intro x
    apply Subtype.ext
    change (x.val.compMeasurePreserving e.invFun e.measurePreserving_invFun).compMeasurePreserving
      e.toFun e.measurePreserving = x.val
    rw [← AEEqFun.compMeasurePreserving_comp]
    apply AEEqFun.ext
    filter_upwards [x.val.coeFn_compMeasurePreserving
      (e.measurePreserving_invFun.comp e.measurePreserving), e.left_inv_ae] with y hy hcomp
    rw [hy]
    exact congrArg (fun z => x.val z) hcomp
  exact h.of_retract P.toContinuousLinearMap J.toContinuousLinearMap hPJ

private theorem exists_mod0MeasureIso_positiveInterval [Nonempty α] [StandardBorelSpace α]
    [SigmaFinite μ] [NullSingletonClass μ] :
    Nonempty (Mod0MeasureIso α ℝ μ (positiveIntervalMeasure (μ univ))) := by
  let a (n : ℕ) := ENNReal.ofReal (1 / (n + 1 : ℝ))
  have ha : Tendsto a atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [a, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  let f := a ∘ spanningSetsIndex μ
  have hf : Measurable f := (measurable_from_nat (f := a)).comp (measurableSet_spanningSetsIndex μ)
  have hlevel (c : ℝ≥0∞) (hc : 0 < c) : μ {x | c < f x} < ∞ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hc))
    refine (measure_mono (t := spanningSets μ N) fun x hx => ?_).trans_lt
      (measure_spanningSets_lt_top μ N)
    apply mem_spanningSets_of_index_le μ x
    by_contra hn
    exact (hN _ (le_of_lt (not_le.1 hn))).not_gt hx
  obtain ⟨e, _⟩ := μ.exists_mod0MeasureIso_le_two_mul_decreasingRearrangement hf
    (Eventually.of_forall fun x => ENNReal.ofReal_pos.2 (by positivity))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) hlevel
  exact ⟨e⟩

/-- The power Marcinkiewicz space over an atomless sigma-finite standard Borel measure
is Grothendieck. -/
theorem isGrothendieck_marcinkiewicz_power_of_atomless [Nonempty α] [StandardBorelSpace α]
    [SigmaFinite μ] [NullSingletonClass μ] {p : ℝ} (hp : 1 < p) :
    IsGrothendieck ℝ (marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space := by
  obtain ⟨e⟩ := exists_mod0MeasureIso_positiveInterval (μ := μ)
  exact isGrothendieck_marcinkiewicz_of_mod0MeasureIso e
    (isGrothendieck_marcinkiewicz_power_interval (μ univ) hp)

end TauCeti.FunctionNorm
