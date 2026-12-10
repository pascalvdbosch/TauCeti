/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz
import TauCeti.MeasureTheory.Function.FunctionNorm.DisjointTransport
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.Normed.Order.Lotz

/-!
# Transport of Marcinkiewicz spaces

Composition with a measure-preserving map preserves decreasing rearrangements,
hence the Marcinkiewicz norm. Composition by a mod-zero isomorphism gives a
positive isometric equivalence whose adjoint preserves functional disjointness.
-/

public noncomputable section

open MeasureTheory Set

namespace TauCeti.FunctionNorm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {ψ : ℝ → ℝ} {T : α → β}

/-- Composition by a measure-preserving map preserves the Marcinkiewicz extended norm. -/
theorem eNormOf_marcinkiewicz_comp (hT : MeasurePreserving T μ ν) (f : β →ₘ[ν] ℝ) :
    (marcinkiewicz μ ψ).eNormOf (f.compMeasurePreserving T hT) =
      (marcinkiewicz ν ψ).eNormOf f := by
  let g := f.compMeasurePreserving T hT
  have hg : ⇑(g.comp (‖·‖ₑ) continuous_eNorm) =ᵐ[μ] (fun y => ‖f y‖ₑ) ∘ T := by
    filter_upwards [AEEqFun.coeFn_comp _ continuous_eNorm g,
      f.coeFn_compMeasurePreserving hT] with x hx hTx
    rw [hx]
    change ‖f.compMeasurePreserving T hT x‖ₑ = ‖f (T x)‖ₑ
    rw [hTx]
    rfl
  have hf : ⇑(f.comp (‖·‖ₑ) continuous_eNorm) =ᵐ[ν] fun y => ‖f y‖ₑ :=
    AEEqFun.coeFn_comp _ continuous_eNorm f
  simp only [eNormOf_def, marcinkiewicz_apply]
  rw [μ.decreasingRearrangement_congr_ae hg,
    μ.decreasingRearrangement_comp_measurePreserving hT f.aestronglyMeasurable.eNorm,
    ν.decreasingRearrangement_congr_ae hf]

/-- Pull back a vector in a Marcinkiewicz space along a measure-preserving map. -/
@[expose] def marcinkiewiczPullback (hT : MeasurePreserving T μ ν) :
    (marcinkiewicz ν ψ).space →ₗᵢ[ℝ] (marcinkiewicz μ ψ).space where
  toFun f := ⟨f.val.compMeasurePreserving T hT, by
    rw [mem_space_iff, eNormOf_marcinkiewicz_comp hT]
    exact mem_space_iff.1 f.property⟩
  map_add' f g := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [(f.val + g.val).coeFn_compMeasurePreserving hT,
      f.val.coeFn_compMeasurePreserving hT, g.val.coeFn_compMeasurePreserving hT,
      hT.quasiMeasurePreserving.ae (AEEqFun.coeFn_add f.val g.val),
      AEEqFun.coeFn_add (f.val.compMeasurePreserving T hT) (g.val.compMeasurePreserving T hT)]
      with x h₁ h₂ h₃ h₄ h₅
    change ((f.val + g.val).compMeasurePreserving T hT) x =
      (f.val.compMeasurePreserving T hT + g.val.compMeasurePreserving T hT) x
    rw [h₁, h₅, Function.comp_apply, Pi.add_apply, h₂, h₃, Function.comp_apply,
      Function.comp_apply]
    exact h₄
  map_smul' c f := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [(c • f.val).coeFn_compMeasurePreserving hT,
      f.val.coeFn_compMeasurePreserving hT,
      hT.quasiMeasurePreserving.ae (AEEqFun.coeFn_smul c f.val),
      AEEqFun.coeFn_smul c (f.val.compMeasurePreserving T hT)] with x h₁ h₂ h₃ h₄
    change ((c • f.val).compMeasurePreserving T hT) x =
      (c • f.val.compMeasurePreserving T hT) x
    rw [h₁, h₄, Function.comp_apply, Pi.smul_apply, h₂, Function.comp_apply]
    exact h₃
  norm_map' f := by
    change ((marcinkiewicz μ ψ).eNormOf (f.val.compMeasurePreserving T hT)).toReal =
      ((marcinkiewicz ν ψ).eNormOf f.val).toReal
    rw [eNormOf_marcinkiewicz_comp hT]

/-- Almost everywhere, pullback evaluates at the image point. -/
theorem coeFn_marcinkiewiczPullback (hT : MeasurePreserving T μ ν)
    (f : (marcinkiewicz ν ψ).space) :
    (marcinkiewiczPullback hT f : α → ℝ) =ᵐ[μ] f.val ∘ T :=
  f.val.coeFn_compMeasurePreserving hT

/-- Pullback along a measure-preserving map is a positive continuous linear map. -/
@[expose] def marcinkiewiczPositivePullback (hT : MeasurePreserving T μ ν) :
    (marcinkiewicz ν ψ).space →P[ℝ] (marcinkiewicz μ ψ).space where
  toContinuousLinearMap := (marcinkiewiczPullback hT).toContinuousLinearMap
  monotone' := by
    intro f g h
    rw [← coeFn_le] at h ⊢
    filter_upwards [hT.quasiMeasurePreserving.ae h, coeFn_marcinkiewiczPullback hT f,
      coeFn_marcinkiewiczPullback hT g] with x hx hf hg
    change (marcinkiewiczPullback hT f : α → ℝ) x ≤
      (marcinkiewiczPullback hT g : α → ℝ) x
    rw [hf, hg]
    exact hx

/-- The pullbacks of mutually inverse maps modulo null sets are inverse operators. -/
theorem marcinkiewiczPositivePullback_leftInverse (e : Mod0MeasureIso α β μ ν) :
    Function.LeftInverse (marcinkiewiczPositivePullback (ψ := ψ) e.measurePreserving_invFun)
      (marcinkiewiczPositivePullback e.measurePreserving) := by
  intro f
  apply Subtype.ext
  change (f.val.compMeasurePreserving e.toFun e.measurePreserving).compMeasurePreserving
    e.invFun e.measurePreserving_invFun = f.val
  rw [← AEEqFun.compMeasurePreserving_comp]
  apply AEEqFun.ext
  filter_upwards [f.val.coeFn_compMeasurePreserving
    (e.measurePreserving.comp e.measurePreserving_invFun), e.right_inv_ae] with y hy hcomp
  rw [hy]
  exact congrArg (fun z => f.val z) hcomp

/-- The adjoint of the pullback by a mod-zero automorphism preserves functional disjointness. -/
theorem positiveFunctionalDisjoint_comp_marcinkiewiczPullback (e : Mod0MeasureIso α α μ μ)
    {f g : (marcinkiewicz μ ψ).space →P[ℝ] ℝ} (h : PositiveFunctionalDisjoint f g) :
    PositiveFunctionalDisjoint (f.comp (marcinkiewiczPositivePullback e.measurePreserving))
      (g.comp (marcinkiewiczPositivePullback e.measurePreserving)) := by
  apply h.comp_of_inverse (marcinkiewiczPositivePullback_leftInverse e)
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

/-- The order bounds of disjoint vectors give a common majorant after pulling each vector
back along a different measure-preserving map. -/
theorem exists_marcinkiewiczPullback_majorant
    (u₀ : (marcinkiewicz μ ψ).space) (u : ℕ → (marcinkiewicz μ ψ).space)
    (hu : ∀ n, u n ∈ Icc 0 u₀) (hdis : Pairwise fun i j => u i ⊓ u j = 0)
    {T : ℕ → β → α} (hT : ∀ n, MeasurePreserving (T n) ν μ) :
    ∃ v : (marcinkiewicz ν ψ).space, ∀ n, marcinkiewiczPullback (hT n) (u n) ≤ v := by
  have hud i : ∀ᵐ x ∂μ, 0 ≤ (u i).val x := coeFn_nonneg.2 (hu i).1
  have hdis' : Pairwise fun i j => ∀ᵐ x ∂μ, (u i).val x = 0 ∨ (u j).val x = 0 := by
    intro i j hij
    have he := coeFn_inf (u i) (u j)
    rw [hdis hij] at he
    filter_upwards [he, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx hzero
    change (0 : (marcinkiewicz μ ψ).space).val x = min ((u i).val x) ((u j).val x) at hx
    rw [show (0 : (marcinkiewicz μ ψ).space).val x = 0 from hzero] at hx
    rcases min_choice ((u i).val x) ((u j).val x) with h | h
    · exact Or.inl (h.symm.trans hx.symm)
    · exact Or.inr (h.symm.trans hx.symm)
  have hub i : ∀ᵐ x ∂μ, ‖(u i).val x‖ₑ ≤ ‖u₀.val x‖ₑ := by
    filter_upwards [hud i, coeFn_le.2 (hu i).2] with x hx hle
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx,
      abs_of_nonneg (hx.trans hle)]
    exact ENNReal.ofReal_le_ofReal hle
  obtain ⟨v, _, _, hv⟩ := exists_transported_majorant
    (marcinkiewicz μ ψ) (marcinkiewicz ν ψ) (fun f g h => by
      simp only [marcinkiewicz_apply]
      exact iSup₂_mono fun t _ => ENNReal.div_le_div_right (lintegral_mono h) _) u₀
    (fun i => (u i).val) hT hdis' hub
  refine ⟨v, fun n => coeFn_le.1 ?_⟩
  filter_upwards [coeFn_marcinkiewiczPullback (hT n) (u n), hv n] with x hx hn
  rw [hx, Function.comp_apply]
  exact (Real.le_norm_self _).trans hn

end TauCeti.FunctionNorm
