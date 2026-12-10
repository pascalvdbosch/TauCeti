/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp
public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck
import TauCeti.MeasureTheory.Function.Lp.AverageProduct

/-!
# Averaging over a probability factor in weak Lebesgue spaces

Averaging and pullback along the first coordinate commute with the real
interpolation construction. Thus the original weak Lebesgue space is a
continuous linear retract of the weak Lebesgue space on the product.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.WeakLp

open CompatibleCouple

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]

/-- The Grothendieck property descends along a probability factor. -/
theorem isGrothendieck_of_prod_probability {p : ℝ} (h : IsGrothendieck ℝ (WeakLp ℝ p (μ.prod ν))) :
    IsGrothendieck ℝ (WeakLp ℝ p μ) := by
  let C := lebesgue ℝ ℝ μ 1 ∞
  let D := lebesgue ℝ ℝ (μ.prod ν) 1 ∞
  let P₀ : Lp ℝ 1 (μ.prod ν) →L[ℝ] Lp ℝ 1 μ := Lp.averageProduct ℝ
  let P₁ : Lp ℝ ∞ (μ.prod ν) →L[ℝ] Lp ℝ ∞ μ := Lp.averageProduct ℝ
  let I₀ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 (μ.prod ν) :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (ν := ν))).toContinuousLinearMap
  let I₁ : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ (μ.prod ν) :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (ν := ν))).toContinuousLinearMap
  have hP (x : D.inter) : C.fstToSum (P₀ (D.interFst x)) = C.sndToSum (P₁ (D.interSnd x)) :=
    lebesgue_fstToSum_eq_sndToSum P₀ P₁ (fun f g hfg => Lp.coeFn_averageProduct_ae_eq ℝ f g hfg) x
  have hI (x : C.inter) : D.fstToSum (I₀ (C.interFst x)) = D.sndToSum (I₁ (C.interSnd x)) := by
    refine lebesgue_fstToSum_eq_sndToSum I₀ I₁ (fun f g hfg => ?_) x
    let hfst := measurePreserving_fst (μ := μ) (ν := ν)
    have hfg' : (⇑f ∘ Prod.fst) =ᵐ[μ.prod ν] (⇑g ∘ Prod.fst) :=
      hfst.quasiMeasurePreserving.ae hfg
    exact (Lp.coeFn_compMeasurePreserving f hfst).trans
      (hfg'.trans (Lp.coeFn_compMeasurePreserving g hfst).symm)
  let P := (D.sumLift (C.fstToSum.comp P₀) (C.sndToSum.comp P₁) hP).toLinearMap
  let I := (C.sumLift (D.fstToSum.comp I₀) (D.sndToSum.comp I₁) hI).toLinearMap
  have hp₀ (x : Lp ℝ 1 (μ.prod ν)) : P (D.fstToSum x) = C.fstToSum (P₀ x) :=
    D.sumLift_fstToSum _ _ hP x
  have hp₁ (x : Lp ℝ ∞ (μ.prod ν)) : P (D.sndToSum x) = C.sndToSum (P₁ x) :=
    D.sumLift_sndToSum _ _ hP x
  have hi₀ (x : Lp ℝ 1 μ) : I (C.fstToSum x) = D.fstToSum (I₀ x) :=
    C.sumLift_fstToSum _ _ hI x
  have hi₁ (x : Lp ℝ ∞ μ) : I (C.sndToSum x) = D.sndToSum (I₁ x) :=
    C.sumLift_sndToSum _ _ hI x
  have hPI : Function.LeftInverse P I :=
    leftInverse_sumLift I₀ I₁ hI P₀ P₁ hP
      (Lp.averageProduct_compMeasurePreserving_fst ℝ)
      (Lp.averageProduct_compMeasurePreserving_fst ℝ)
  let PW : WeakLp ℝ p (μ.prod ν) →L[ℝ] WeakLp ℝ p μ := KMethodSpace.map P hp₀ hp₁
  let IW : WeakLp ℝ p μ →L[ℝ] WeakLp ℝ p (μ.prod ν) := KMethodSpace.map I hi₀ hi₁
  exact h.of_retract PW IW (KMethodSpace.leftInverse_map I hi₀ hi₁ P hp₀ hp₁ hPI)

end TauCeti.WeakLp
