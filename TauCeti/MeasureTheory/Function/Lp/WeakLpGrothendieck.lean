/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp
public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck
import TauCeti.Analysis.Normed.Module.Dual.GrothendieckLocality
import TauCeti.MeasureTheory.Function.FunctionNorm.WeakLpAtomless
import TauCeti.MeasureTheory.Function.Lp.WeakLpAverage
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Real weak Lebesgue spaces over sigma-finite measures are Grothendieck

Over a standard Borel space, a nonatomic probability factor reduces the proof to
the atomless case. On a general sigma-finite space, countably many coordinates
factor through a common standard Borel space. The Grothendieck property then
follows from sequential locality. This is Corollary 6.9 of Pascal van den Bosch's
thesis, adapted from the Apache-2.0 Lean formalization.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

namespace WeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {p : ℝ}

omit [SigmaFinite μ] in
private theorem isGrothendieck_of_marcinkiewicz_power (hp : 1 < p)
    (h : IsGrothendieck ℝ (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) :
    IsGrothendieck ℝ (WeakLp ℝ p μ) :=
  h.of_retract (linearIsometryEquivMarcinkiewicz hp).symm.toLinearIsometry.toContinuousLinearMap
    (linearIsometryEquivMarcinkiewicz hp).toLinearIsometry.toContinuousLinearMap
    (linearIsometryEquivMarcinkiewicz hp).symm_apply_apply

private theorem isGrothendieck_marcinkiewicz_of_standardBorel [StandardBorelSpace α] (hp : 1 < p) :
    IsGrothendieck ℝ (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [isGrothendieck_iff_forall_eval_tendsto_zero]
    intro f _ Φ
    have hz (x : (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) : x = 0 :=
      Subtype.ext (AEEqFun.ext (Eventually.of_forall fun y => isEmptyElim y))
    have hf (n : ℕ) : f n = 0 := ContinuousLinearMap.ext fun x => by rw [hz x, map_zero, map_zero]
    simpa only [hf, map_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · let ν := FunctionNorm.positiveIntervalMeasure 1
    let : IsProbabilityMeasure ν := ⟨FunctionNorm.positiveIntervalMeasure_univ 1⟩
    let : NullSingletonClass ν := by unfold ν FunctionNorm.positiveIntervalMeasure; infer_instance
    have H := FunctionNorm.isGrothendieck_marcinkiewicz_power_of_atomless (μ := μ.prod ν) hp
    have hw := isGrothendieck_of_prod_probability (isGrothendieck_of_marcinkiewicz_power hp H)
    let e := linearIsometryEquivMarcinkiewicz (μ := μ) hp
    exact hw.of_retract e.toLinearIsometry.toContinuousLinearMap
      e.symm.toLinearIsometry.toContinuousLinearMap e.apply_symm_apply

/-- **Weak Lebesgue spaces are Grothendieck** (Corollary 6.9 in van den Bosch's thesis).
For a sigma-finite measure and `1 < p < ∞`, real weak `Lᵖ` is a Grothendieck space. -/
theorem isGrothendieck (hp : 1 < p) : IsGrothendieck ℝ (WeakLp ℝ p μ) := by
  apply isGrothendieck_of_marcinkiewicz_power hp
  apply isGrothendieck_of_forall_seq_exists_submodule
  intro u
  let ψ : ℝ → ℝ := fun t => t ^ (1 - p⁻¹)
  let ρ := FunctionNorm.marcinkiewicz μ ψ
  let r (n : ℕ) := (u n : ρ.space).val
  obtain ⟨T, hT, hfin, hrec⟩ := μ.exists_sigmaFinite_map_coordinate_factorization
    (fun n => (r n : α → ℝ)) (fun n => (r n).aemeasurable)
  let ν := μ.map T
  let : SigmaFinite ν := hfin
  let hmp : MeasurePreserving T μ ν := ⟨hT, rfl⟩
  let J := FunctionNorm.marcinkiewiczPullback (ψ := ψ) hmp
  let S := J.toLinearMap.range
  have hclosed : IsClosed (S : Set ρ.space) := by
    let : CompleteSpace (FunctionNorm.marcinkiewicz ν ψ).space :=
      FunctionNorm.completeSpace_space (FunctionNorm.hasFatouProperty_marcinkiewicz ν ψ)
    exact J.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace S := hclosed.completeSpace_coe
  let : CompleteSpace (FunctionNorm.marcinkiewicz ν ψ).space :=
    FunctionNorm.completeSpace_space (FunctionNorm.hasFatouProperty_marcinkiewicz ν ψ)
  have hg := isGrothendieck_marcinkiewicz_of_standardBorel (μ := ν) hp
  let J' := J.toContinuousLinearMap.codRestrict S (LinearMap.mem_range_self J.toLinearMap)
  refine ⟨S, hg.of_surjective J' ?_, fun n => ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  · let w : (ℕ × (ℕ → ℝ)) →ₘ[ν] ℝ := AEEqFun.mk (fun z : ℕ × (ℕ → ℝ) => z.2 n)
      (measurable_pi_apply n |>.comp measurable_snd).aestronglyMeasurable
    have hw : w.compMeasurePreserving T hmp = r n := by
      apply AEEqFun.ext
      have hw' : ∀ᵐ x ∂μ, w (T x) = (T x).2 n :=
        hmp.quasiMeasurePreserving.ae
          (show ∀ᵐ z ∂ν, w z = z.2 n from AEEqFun.coeFn_mk _ _)
      filter_upwards [w.coeFn_compMeasurePreserving hmp, hw', hrec n] with x hx hx' hcoord
      exact hx.trans (hx'.trans hcoord)
    have hwmem : w ∈ (FunctionNorm.marcinkiewicz ν ψ).space := by
      rw [FunctionNorm.mem_space_iff, ← FunctionNorm.eNormOf_marcinkiewicz_comp hmp, hw]
      exact FunctionNorm.mem_space_iff.1 (u n).property
    exact ⟨⟨w, hwmem⟩, Subtype.ext hw⟩

end WeakLp

end TauCeti
