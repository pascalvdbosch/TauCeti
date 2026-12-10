/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.WeakLp
public import TauCeti.MeasureTheory.Function.FunctionNorm.Grothendieck
import TauCeti.MeasureTheory.Function.FunctionNorm.MarcinkiewiczDisjoint
import TauCeti.MeasureTheory.Function.FunctionNorm.MarcinkiewiczTransport
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Gluing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# The power Marcinkiewicz space on an interval

The function `t ↦ t ^ (-1 / p)` belongs to weak `Lᵖ` on an interval. Dyadic
rearrangement transports make its multiple a Lotz majorant for the unit ball.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.FunctionNorm

/-- Lebesgue measure on the positive interval of length `γ`. -/
@[expose] def positiveIntervalMeasure (γ : ℝ≥0∞) : Measure ℝ :=
  volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < γ})

private theorem intervalSet_measurable (γ : ℝ≥0∞) :
    MeasurableSet (Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < γ}) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

theorem positiveIntervalMeasure_univ (γ : ℝ≥0∞) : positiveIntervalMeasure γ univ = γ := by
  rw [positiveIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  by_cases hγ : γ = ∞
  · simp only [hγ, ENNReal.ofReal_lt_top, ofPred_true, inter_univ, Real.volume_Ioi]
  · have he : Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < γ} = Ioo 0 γ.toReal := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
      exact and_congr_right fun ht => ENNReal.ofReal_lt_iff_lt_toReal ht.le hγ
    rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hγ]

private def powerProfile (p t : ℝ) : ℝ :=
  if 0 < t then Real.exp (Real.log t * (-p⁻¹)) else 0

private theorem measurable_powerProfile (p : ℝ) : Measurable (powerProfile p) :=
  Measurable.ite measurableSet_Ioi
    (Real.measurable_exp.comp (Real.measurable_log.mul_const _)) measurable_const

private theorem powerProfile_eq {p x : ℝ} (hx : 0 < x) : powerProfile p x = x ^ (-p⁻¹) := by
  rw [powerProfile, ite_eq_left hx, Real.rpow_def_of_pos hx]

private theorem ae_powerProfile_eq (γ : ℝ≥0∞) (p : ℝ) :
    powerProfile p =ᵐ[positiveIntervalMeasure γ] fun t => t ^ (-p⁻¹) :=
  (ae_restrict_mem (intervalSet_measurable γ)).mono fun _ ht => powerProfile_eq ht.1

private theorem rearrangement_interval_power_le (γ : ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : 0 < t) :
    (positiveIntervalMeasure γ).decreasingRearrangement
      (fun x => ‖powerProfile p x‖ₑ) t ≤ ENNReal.ofReal (t ^ (-p⁻¹)) := by
  rw [Measure.decreasingRearrangement_le_iff]
  have hset : MeasurableSet {x : ℝ | ENNReal.ofReal (t ^ (-p⁻¹)) < ‖powerProfile p x‖ₑ} :=
    measurableSet_lt measurable_const ((measurable_powerProfile p).eNorm)
  rw [positiveIntervalMeasure, Measure.restrict_apply hset]
  calc
    volume ({x : ℝ | ENNReal.ofReal (t ^ (-p⁻¹)) < ‖powerProfile p x‖ₑ} ∩
        (Ioi 0 ∩ {x | ENNReal.ofReal x < γ})) ≤ volume (Ioo 0 t) := by
      apply measure_mono
      rintro x ⟨hx, hx0, _⟩
      change 0 < x at hx0
      have hxp : 0 < x ^ (-p⁻¹) := Real.rpow_pos_of_pos hx0 _
      have hxp' : t ^ (-p⁻¹) < x ^ (-p⁻¹) := by
        change ENNReal.ofReal (t ^ (-p⁻¹)) < ‖powerProfile p x‖ₑ at hx
        rw [powerProfile_eq hx0, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hxp.le,
          ENNReal.ofReal_lt_ofReal_iff hxp] at hx
        exact hx
      exact ⟨hx0, (Real.rpow_lt_rpow_iff_of_neg ht hx0 (neg_neg_of_pos (inv_pos.2 hp))).1 hxp'⟩
    _ = ENNReal.ofReal t := by rw [Real.volume_Ioo, sub_zero]

/-- The canonical power profile belongs to weak `Lᵖ` on each positive interval. -/
theorem memLorentz_interval_power (γ : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    MemLorentz (fun x : ℝ => x ^ (-p⁻¹)) (ENNReal.ofReal p) ∞ (positiveIntervalMeasure γ) := by
  rw [← memLorentz_congr_ae (ae_powerProfile_eq γ p)]
  rw [memLorentz_iff, eLorentzNorm_top_eq_iSup_Ioi (measurable_powerProfile p).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.2 hp), ← ENNReal.ofReal_inv_of_pos hp,
    ENNReal.toReal_ofReal (inv_nonneg.2 hp.le)]
  refine (iSup₂_le fun t ht => ?_).trans_lt ENNReal.one_lt_top
  calc ENNReal.ofReal (t ^ p⁻¹) *
      (positiveIntervalMeasure γ).decreasingRearrangement (fun x => ‖powerProfile p x‖ₑ) t
      ≤ ENNReal.ofReal (t ^ p⁻¹) * ENNReal.ofReal (t ^ (-p⁻¹)) :=
        mul_le_mul_right (rearrangement_interval_power_le γ hp ht) _
    _ = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]

/-- The canonical power profile, as a vector in the power Marcinkiewicz space. -/
theorem exists_powerProfile (γ : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    ∃ u₀ : (marcinkiewicz (positiveIntervalMeasure γ) (fun t => t ^ (1 - p⁻¹))).space,
      0 ≤ u₀ ∧ u₀.val =ᵐ[positiveIntervalMeasure γ] fun t => t ^ (-p⁻¹) := by
  obtain ⟨z, hz⟩ := (WeakLp.exists_ae_eq_iff_memLorentz hp).2
    (memLorentz_interval_power γ (zero_lt_one.trans hp))
  let u₀ := WeakLp.linearIsometryEquivMarcinkiewicz hp z
  have he : u₀.val =ᵐ[positiveIntervalMeasure γ] fun t => t ^ (-p⁻¹) := by
    rw [WeakLp.val_linearIsometryEquivMarcinkiewicz hp z]
    exact hz
  refine ⟨u₀, coeFn_nonneg.1 ?_, he⟩
  filter_upwards [he, ae_restrict_mem (intervalSet_measurable γ)] with x hx hI
  rw [hx]
  exact Real.rpow_nonneg hI.1.le _

private theorem rearrangement_unitBall_power_le {μ : Measure ℝ} {p : ℝ}
    (u : (marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) (hu : ‖u‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x => ‖u.val x‖ₑ) t ≤ ENNReal.ofReal (t ^ (-p⁻¹)) := by
  let a := u.val.comp (‖·‖ₑ) continuous_eNorm
  have ha : ⇑a =ᵐ[μ] fun x => ‖u.val x‖ₑ := AEEqFun.coeFn_comp _ continuous_eNorm u.val
  rw [← μ.decreasingRearrangement_congr_ae ha]
  have he : marcinkiewicz μ (fun s => s ^ (1 - p⁻¹)) a = ENNReal.ofReal ‖u‖ :=
    (eNormOf_def u.val).symm.trans (ofReal_norm_eq_eNormOf u).symm
  have hb := mul_decreasingRearrangement_le_marcinkiewicz_mul
    (ψ := fun s => s ^ (1 - p⁻¹)) (t := t) a (Real.rpow_pos_of_pos ht _)
  rw [he] at hb
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.2 ht) ENNReal.ofReal_ne_top).1
  calc ENNReal.ofReal t * μ.decreasingRearrangement a t
      ≤ ENNReal.ofReal ‖u‖ * ENNReal.ofReal (t ^ (1 - p⁻¹)) := hb
    _ ≤ 1 * ENNReal.ofReal (t ^ (1 - p⁻¹)) := mul_le_mul_left (ENNReal.ofReal_le_one.2 hu) _
    _ = ENNReal.ofReal t * ENNReal.ofReal (t ^ (-p⁻¹)) := by
      rw [one_mul, ← ENNReal.ofReal_mul ht.le, Real.rpow_neg ht.le, Real.rpow_sub ht,
        Real.rpow_one, div_eq_mul_inv]

private theorem exists_transport_majorizing_unitBall (γ : ℝ≥0∞) {p : ℝ} (hp : 1 < p)
    (u₀ : (marcinkiewicz (positiveIntervalMeasure γ) (fun t => t ^ (1 - p⁻¹))).space)
    (h₀ : u₀.val =ᵐ[positiveIntervalMeasure γ] fun t => t ^ (-p⁻¹))
    (u : (marcinkiewicz (positiveIntervalMeasure γ) (fun t => t ^ (1 - p⁻¹))).space)
    (hu : ‖u‖ ≤ 1) :
    ∃ e : Mod0MeasureIso ℝ ℝ (positiveIntervalMeasure γ) (positiveIntervalMeasure γ),
      |u| ≤ marcinkiewiczPullback e.measurePreserving ((8 : ℝ) • u₀) := by
  let μ := positiveIntervalMeasure γ
  let A (x : ℝ) := ‖u.val x‖ₑ
  let B (x : ℝ) := ‖powerProfile p x‖ₑ
  have hAB : AEMeasurable (A + B) μ :=
    u.val.aestronglyMeasurable.eNorm.add (measurable_powerProfile p).eNorm.aemeasurable
  let F := hAB.mk (A + B)
  have he : F =ᵐ[μ] A + B := hAB.ae_eq_mk.symm
  have hB : B =ᵐ[μ] fun x => ENNReal.ofReal (x ^ (-p⁻¹)) := by
    filter_upwards [ae_restrict_mem (intervalSet_measurable γ)] with x hx
    dsimp only [B]
    rw [powerProfile_eq hx.1, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  have hpos : ∀ᵐ x ∂μ, 0 < F x := by
    filter_upwards [he, hB, ae_restrict_mem (intervalSet_measurable γ)] with x hx hb ht
    rw [hx, Pi.add_apply, hb]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht.1 _)).trans_le le_add_self
  have hfin : ∀ᵐ x ∂μ, F x < ∞ := by
    filter_upwards [he, hB] with x hx hb
    rw [hx, Pi.add_apply, hb]
    exact ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.ofReal_lt_top⟩
  have hpow (t : ℝ) (ht : 0 < t) : (t / 2) ^ (-p⁻¹) ≤ 2 * t ^ (-p⁻¹) := by
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm 2]
    gcongr
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (inv_lt_one_of_one_lt₀ hp)).le
  have hbound (t : ℝ) (ht : 0 < t) :
      μ.decreasingRearrangement F t ≤ ENNReal.ofReal (4 * t ^ (-p⁻¹)) := by
    rw [μ.decreasingRearrangement_congr_ae he]
    calc μ.decreasingRearrangement (A + B) t
        ≤ μ.decreasingRearrangement A (t / 2) + μ.decreasingRearrangement B (t / 2) := by
          simpa only [add_halves] using
            μ.decreasingRearrangement_add_le A B (half_pos ht).le (half_pos ht).le
      _ ≤ ENNReal.ofReal ((t / 2) ^ (-p⁻¹)) + ENNReal.ofReal ((t / 2) ^ (-p⁻¹)) :=
        add_le_add (rearrangement_unitBall_power_le u hu (half_pos ht))
          (rearrangement_interval_power_le γ (zero_lt_one.trans hp) (half_pos ht))
      _ ≤ ENNReal.ofReal (4 * t ^ (-p⁻¹)) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (half_pos ht).le _)
          (Real.rpow_nonneg (half_pos ht).le _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hpow t ht])
  have hlevel (c : ℝ≥0∞) (hc : 0 < c) : μ {x | c < F x} < ∞ := by
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (4 * t ^ (-p⁻¹))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (inv_pos.2 (zero_lt_one.trans hp))).const_mul (4 : ℝ)
      simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto (4 * (0 : ℝ))).comp h
    obtain ⟨t, ht, htc⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hc))).exists
    exact (μ.decreasingRearrangement_le_iff.1 ((hbound t ht).trans htc.le)).trans_lt
      ENNReal.ofReal_lt_top
  let : NullSingletonClass μ := by unfold μ positiveIntervalMeasure; infer_instance
  have htransport := μ.exists_mod0MeasureIso_le_two_mul_decreasingRearrangement
    hAB.measurable_mk hpos hfin hlevel
  rw [show μ univ = γ from positiveIntervalMeasure_univ γ] at htransport
  obtain ⟨e, he⟩ := htransport
  change Mod0MeasureIso ℝ ℝ (positiveIntervalMeasure γ) (positiveIntervalMeasure γ) at e
  -- The transport goes from the interval to itself.
  refine ⟨e, coeFn_le.1 ?_⟩
  have hI : ∀ᵐ x ∂μ, 0 < e.toFun x :=
    e.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_mem (intervalSet_measurable γ)).mono fun _ ht => ht.1)
  have hm := coeFn_marcinkiewiczPullback e.measurePreserving ((8 : ℝ) • u₀)
  have hs := e.measurePreserving.quasiMeasurePreserving.ae (AEEqFun.coeFn_smul (8 : ℝ) u₀.val)
  have hpow₀ := e.measurePreserving.quasiMeasurePreserving.ae h₀
  filter_upwards [coeFn_abs u, hm, hs, hpow₀, he, hAB.ae_eq_mk, hI]
    with x hx hmm hsm hp₀ hfx hF htx
  rw [hx, hmm, Function.comp_apply]
  change |u.val x| ≤ ((8 : ℝ) • u₀.val) (e.toFun x)
  rw [hsm, Pi.smul_apply, hp₀, smul_eq_mul]
  have hnonneg : 0 ≤ (8 : ℝ) * e.toFun x ^ (-p⁻¹) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg htx.le _)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).1
  rw [← Real.eNorm_eq_ofReal_abs]
  calc
    A x ≤ (A + B) x := by
      simpa only [Pi.add_apply] using (le_self_add : A x ≤ A x + B x)
    _ = F x := hF
    _ ≤ 2 * μ.decreasingRearrangement F (e.toFun x) := hfx
    _ ≤ 2 * ENNReal.ofReal (4 * e.toFun x ^ (-p⁻¹)) := mul_le_mul_right (hbound _ htx) _
    _ = ENNReal.ofReal (8 * e.toFun x ^ (-p⁻¹)) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)), ENNReal.ofReal_mul
        (by norm_num : 0 ≤ (4 : ℝ)), ← mul_assoc]
      norm_num

/-- For `1 < p`, the power Marcinkiewicz space on a positive interval is Grothendieck. -/
theorem isGrothendieck_marcinkiewicz_power_interval (γ : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    IsGrothendieck ℝ
      (marcinkiewicz (positiveIntervalMeasure γ) (fun t => t ^ (1 - p⁻¹))).space := by
  let μ := positiveIntervalMeasure γ
  let ψ : ℝ → ℝ := fun t => t ^ (1 - p⁻¹)
  let ρ := marcinkiewicz μ ψ
  let L (e : Mod0MeasureIso ℝ ℝ μ μ) : ρ.space →P[ℝ] ρ.space :=
    marcinkiewiczPositivePullback e.measurePreserving
  obtain ⟨u₀, hu₀, h₀⟩ := exists_powerProfile γ hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < 1 - p⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hq1 : 1 - p⁻¹ < 1 := sub_lt_self _ (inv_pos.2 hp0)
  have hb : (2 : ℝ) ^ (1 - (1 - p⁻¹)) < 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_lt_self _ hq)
  refine isGrothendieck_of_disjoint_sum_bound_of_lotz_domination ρ
    (hasFatouProperty_marcinkiewicz μ ψ) hb
    (norm_add_le_power_of_abs_inf_eq_zero hq hq1) (range L) ?_
    ((8 : ℝ) • u₀) (smul_nonneg (by norm_num) hu₀) ?_ ?_
  · rintro _ ⟨e, rfl⟩ _ _ h
    exact positiveFunctionalDisjoint_comp_marcinkiewiczPullback e h
  · intro u hu
    obtain ⟨e, he⟩ := exists_transport_majorizing_unitBall γ hp u₀ h₀ u hu
    exact ⟨L e, mem_range_self e, he⟩
  · intro u T hu hdis hT
    choose e he using hT
    obtain ⟨v, hv⟩ := exists_marcinkiewiczPullback_majorant ((8 : ℝ) • u₀) u hu hdis
      (fun n => (e n).measurePreserving)
    exact ⟨v, fun n => he n ▸ hv n⟩

end TauCeti.FunctionNorm

namespace TauCeti.WeakLp

/-- Real weak `Lᵖ` on any positive interval is Grothendieck for `1 < p`. -/
theorem isGrothendieck_positiveInterval (γ : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    IsGrothendieck ℝ (WeakLp ℝ p (FunctionNorm.positiveIntervalMeasure γ)) := by
  let e := linearIsometryEquivMarcinkiewicz (μ := FunctionNorm.positiveIntervalMeasure γ) hp
  exact (FunctionNorm.isGrothendieck_marcinkiewicz_power_interval γ hp).of_retract
    e.symm.toLinearIsometry.toContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap
    e.symm_apply_apply

end TauCeti.WeakLp
