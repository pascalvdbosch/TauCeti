/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Disjoint.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith

/-!
# Disjoint-sum bounds for Marcinkiewicz spaces

The integrated rearrangement estimate for disjoint functions gives a bound in the
Marcinkiewicz norm. For power weights with exponent strictly between zero and one,
the two-term bound has a factor strictly below two.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.FunctionNorm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A uniform upper bound for the ratio `2 ψ(t / 2) / ψ(t)` bounds the norm of
a sum of two disjoint vectors in the Marcinkiewicz space. -/
theorem norm_add_le_of_abs_inf_eq_zero
    {ψ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) ψ) (hp : ∀ t > 0, 0 < ψ t)
    {β : ℝ} (hβ : 0 ≤ β) (hscale : ∀ t > 0, 2 * ψ (t / 2) ≤ β * ψ t)
    (x y : (marcinkiewicz μ ψ).space) (hxy : |x| ⊓ |y| = 0) :
    ‖x + y‖ ≤ β * max ‖x‖ ‖y‖ := by
  let ρ := marcinkiewicz μ ψ
  let C := max ‖x‖ ‖y‖
  have hC : 0 ≤ C := (norm_nonneg x).trans (le_max_left _ _)
  let a (z : ρ.space) : α →ₘ[μ] ℝ≥0∞ := z.val.comp (‖·‖ₑ) continuous_eNorm
  have ha (z : ρ.space) : ⇑(a z) =ᵐ[μ] fun t => ‖z.val t‖ₑ :=
    AEEqFun.coeFn_comp _ continuous_eNorm _
  have hay (z : ρ.space) : ρ (a z) = ENNReal.ofReal ‖z‖ := by
    rw [ofReal_norm_eq_eNormOf, eNormOf_def]
  have hdis : ∀ᵐ s ∂μ, x.val s = 0 ∨ y.val s = 0 := by
    have hz := coeFn_inf |x| |y|
    rw [hxy] at hz
    filter_upwards [hz, coeFn_abs x, coeFn_abs y, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)]
      with s hs hx hy hs0
    change (0 : ρ.space).val s = min ((|x| : ρ.space).val s) ((|y| : ρ.space).val s) at hs
    rw [show (0 : ρ.space).val s = 0 from hs0, hx, hy] at hs
    rcases min_choice (|x.val s|) (|y.val s|) with h | h
    · exact Or.inl (abs_eq_zero.1 (h.symm.trans hs.symm))
    · exact Or.inr (abs_eq_zero.1 (h.symm.trans hs.symm))
  have hdis' : ∀ᵐ s ∂μ, a x s = 0 ∨ a y s = 0 := by
    filter_upwards [hdis, ha x, ha y] with s hd hx hy
    simpa only [hx, hy, eNorm_eq_zero] using hd
  have hadd : ⇑(a (x + y)) =ᵐ[μ] (a x : α → ℝ≥0∞) + a y := by
    filter_upwards [hdis, ha (x + y), ha x, ha y, AEEqFun.coeFn_add x.val y.val]
      with s hd hs hx hy hsum
    change (x + y).val s = _ at hsum
    rw [hs, Pi.add_apply, hx, hy, hsum]
    rcases hd with hd | hd <;> simp [hd]
  have hbound (z : ρ.space) (hz : ‖z‖ ≤ C) (t : ℝ) (ht : 0 < t) :
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (a z) s ≤ ENNReal.ofReal (C * ψ t) := by
    have := setLIntegral_Ioc_decreasingRearrangement_le_marcinkiewicz_mul (a z) (hp t ht)
    change _ ≤ ρ (a z) * ENNReal.ofReal _ at this
    rw [hay] at this
    exact this.trans (by rw [ENNReal.ofReal_mul hC]; gcongr)
  have hc' : ConcaveOn ℝ (Ioi 0) (fun t => C * ψ t) := by
    -- Multiplication by the common norm bound preserves concavity.
    simpa only [Pi.smul_apply, smul_eq_mul] using hc.smul hC
  have hsum : ρ (a (x + y)) ≤ ENNReal.ofReal (β * C) := by
    refine (marcinkiewicz_le_iff ENNReal.ofReal_ne_top).2 fun t ht => ?_
    rw [μ.decreasingRearrangement_congr_ae hadd]
    calc
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement ((a x : α → ℝ≥0∞) + a y) s
          ≤ ENNReal.ofReal (2 * (C * ψ (t / 2))) :=
        μ.lintegral_decreasingRearrangement_add_le_of_disjoint
          (a x).aemeasurable (a y).aemeasurable hdis' hc'
          (fun s hs => mul_nonneg hC (hp s hs).le)
          (hbound x (le_max_left _ _)) (hbound y (le_max_right _ _)) ht
      _ ≤ ENNReal.ofReal (β * C) * ENNReal.ofReal (ψ t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hβ hC)]
        apply ENNReal.ofReal_le_ofReal
        calc 2 * (C * ψ (t / 2)) = C * (2 * ψ (t / 2)) := by ring
          _ ≤ C * (β * ψ t) := mul_le_mul_of_nonneg_left (hscale t ht) hC
          _ = β * C * ψ t := by ring
  rw [hay] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hβ hC)).1 hsum

/-- A power gauge of exponent `q ∈ (0, 1)` gives a strict disjoint-sum bound. -/
theorem norm_add_le_power_of_abs_inf_eq_zero
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (x y : (marcinkiewicz μ fun t => t ^ q).space) (hxy : |x| ⊓ |y| = 0) :
    ‖x + y‖ ≤ 2 ^ (1 - q) * max ‖x‖ ‖y‖ := by
  refine norm_add_le_of_abs_inf_eq_zero
    ((Real.concaveOn_rpow hq.le hq'.le).subset Ioi_subset_Ici_self (convex_Ioi _))
    (fun t ht => Real.rpow_pos_of_pos ht _) (by positivity) (fun t ht => ?_) x y hxy
  rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring_nf
  exact le_rfl

end TauCeti.FunctionNorm
