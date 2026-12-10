/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.OrderedDual
public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

/-!
# Bidual order approximation

Sequential order continuity of the dual norm gives the positive bidual
approximation used in Kühn's theorem. Adapted from the Apache-2.0
formalization of Theorem 2.21 in Pascal van den Bosch's thesis.
-/

public section

open Filter Topology Set
namespace TauCeti

section LatticeFacts

variable {L : Type*} [NormedAddCommGroup L] [Lattice L] [IsOrderedAddMonoid L] [HasSolidNorm L]
  [NormedSpace ℝ L]

omit [HasSolidNorm L] [NormedSpace ℝ L] in
/-- Truncating a sum of positive elements is subadditive. -/
theorem add_inf_le_of_nonneg {a b c : L} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ a + c := le_add_of_nonneg_left ha
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + b := le_add_of_nonneg_right hb
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + c := le_add_of_nonneg_left hc


omit [HasSolidNorm L] [NormedSpace ℝ L] in
theorem inf_nsmul_eq_zero {a b : L} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (n : ℕ) :
    a ⊓ (n • b) = 0 := by
  induction n with
  | zero => rw [zero_nsmul]; exact inf_eq_right.2 ha
  | succ n ih =>
    refine le_antisymm ?_ (le_inf ha (nsmul_nonneg hb _))
    rw [succ_nsmul, inf_comm]
    calc (n • b + b) ⊓ a ≤ (n • b) ⊓ a + b ⊓ a :=
          add_inf_le_of_nonneg (nsmul_nonneg hb _) hb ha
      _ = 0 := by rw [inf_comm, ih, inf_comm, h, add_zero]

omit [HasSolidNorm L] [NormedSpace ℝ L] in
/-- `n • ((A - n • B)⁺ ⊓ B) ≤ A` for `A, B ≥ 0`. -/
theorem nsmul_posPart_inf_le {A B : L} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    n • ((A - n • B)⁺ ⊓ B) ≤ A := by
  set t := A - n • B
  set D := t⁺ ⊓ B
  have hD0 : 0 ≤ D := le_inf (posPart_nonneg _) hB
  have hDt : D ⊓ t⁻ = 0 :=
    le_antisymm ((inf_le_inf_right _ inf_le_left).trans (posPart_inf_negPart_eq_zero t).le)
      (le_inf hD0 (negPart_nonneg _))
  have hnD : t⁻ ⊓ (n • D) = 0 :=
    inf_nsmul_eq_zero (negPart_nonneg _) hD0 (by rw [inf_comm]; exact hDt) n
  have hnB : n • D ≤ n • B := nsmul_le_nsmul_right inf_le_right n
  have htneg : t⁻ ≤ n • B := by
    rw [show t⁻ = (n • B - A)⁺ by rw [← posPart_neg, neg_sub]]
    exact sup_le (sub_le_self _ hA) (nsmul_nonneg hB _)
  have hsum : n • D + t⁻ ≤ n • B + t⁺ := by
    rw [add_comm]
    have h := inf_add_sup t⁻ (n • D)
    rw [hnD, zero_add] at h
    rw [← h]
    exact sup_le (htneg.trans (le_add_of_nonneg_right (posPart_nonneg t)))
      (hnB.trans (le_add_of_nonneg_right (posPart_nonneg t)))
  have : n • D ≤ n • B + (t⁺ - t⁻) := by
    rw [add_sub_assoc'] ; exact le_sub_iff_add_le.2 hsum
  rwa [posPart_sub_negPart, add_sub_cancel] at this

omit [HasSolidNorm L] [NormedSpace ℝ L] in
theorem posPart_sub_le_posPart_sub {z T : L} (hT : 0 ≤ T) : z⁺ - T ≤ (z - T)⁺ := by
  rw [sub_le_iff_le_add]
  refine sup_le ?_ ?_
  · calc z = z - T + T := (sub_add_cancel z T).symm
      _ ≤ (z - T)⁺ + T := add_le_add_left (le_posPart _) T
  · exact add_nonneg (posPart_nonneg _) hT

end LatticeFacts

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-! ### Positive parts of functionals -/

namespace OrderedDual

variable {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
  [NormedSpace ℝ F]

theorem posPart_eq_pos (φ : OrderedDual F) : φ⁺ = pos φ := by
  rw [posPart_def, sup_def, sub_zero, zero_add]

theorem posPart_apply_le (φ : OrderedDual F) {x : F} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : φ⁺ x ≤ B := by
  rw [posPart_eq_pos]; exact pos_apply_le φ hx h

theorem le_posPart_apply (φ : OrderedDual F) {x y : F} (hy : 0 ≤ y) (hyx : y ≤ x) : φ y ≤ φ⁺ x := by
  rw [posPart_eq_pos]; exact le_pos_apply φ hy hyx

theorem exists_lt_posPart_apply (φ : OrderedDual F) {x : F} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ φ⁺ x - δ < φ y := by
  by_contra h
  push Not at h
  have := posPart_apply_le φ hx (B := φ⁺ x - δ) h
  linarith

end OrderedDual

/-! ### The canonical embedding into the bidual lattice -/

/-- Evaluation at `x`, as an element of the bidual Banach lattice. -/
@[expose] noncomputable def orderedBidualEval (x : E) : OrderedDual (OrderedDual E) :=
  OrderedDual.ofStrongDual (LinearMap.mkContinuous
    { toFun := fun g : OrderedDual E => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖x‖ fun g => by
        change ‖g x‖ ≤ ‖x‖ * ‖g‖
        rw [mul_comm]; exact (OrderedDual.toStrongDual g).le_opNorm x)

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
@[simp] theorem orderedBidualEval_apply (x : E) (g : OrderedDual E) :
    orderedBidualEval x g = g x := rfl

private theorem jj_nonneg {x : E} (hx : 0 ≤ x) : 0 ≤ orderedBidualEval x :=
  OrderedDual.le_def.2 fun g hg => by
    rw [OrderedDual.zero_apply, orderedBidualEval_apply]; exact OrderedDual.apply_nonneg hg hx

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
private theorem jj_nsmul (n : ℕ) (x : E) : orderedBidualEval (n • x) = n • orderedBidualEval x :=
  OrderedDual.ext fun g => by
    rw [orderedBidualEval_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n (orderedBidualEval x),
      OrderedDual.smul_apply, orderedBidualEval_apply,
      nsmul_eq_mul]

private theorem posPart_sub_jj_anti {Ψ : OrderedDual (OrderedDual E)} {x x' : E} (h : x ≤ x')
    {p : OrderedDual E}
    (hp : 0 ≤ p) : (Ψ - orderedBidualEval x')⁺ p ≤ (Ψ - orderedBidualEval x)⁺ p :=
  OrderedDual.posPart_apply_le _ hp fun y hy hyp => by
    refine le_trans ?_ (OrderedDual.le_posPart_apply _ hy hyp)
    simp only [OrderedDual.sub_apply, orderedBidualEval_apply]
    linarith [OrderedDual.apply_mono hy h]

/-! ### Step 1: order density of `E` in `E''` -/

private def BigAt (Ψ : OrderedDual (OrderedDual E)) (p : OrderedDual E) (θ : ℝ) : Prop :=
  ∀ x : E, 0 ≤ x → θ ≤ (Ψ - orderedBidualEval x)⁺ p

private theorem bigAt_step {Ψ : OrderedDual (OrderedDual E)} (hΨ : 0 ≤ Ψ)
    {p : OrderedDual E} (hp : 0 ≤ p) {θ : ℝ}
    (hbig : BigAt Ψ p θ) {y : E} (hy : 0 ≤ y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, 0 ≤ q ∧ q ≤ p ∧ q y ≤ δ ∧ BigAt Ψ q (θ - δ) := by
  have hΨp : 0 ≤ Ψ p := OrderedDual.apply_nonneg hΨ hp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * Ψ p / δ < n := exists_nat_gt _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set s := (Ψ - orderedBidualEval (n • y))⁺
  set U := s ⊓ orderedBidualEval y
  have hU : (n : ℝ) * U p ≤ Ψ p := by
    have h1 := nsmul_posPart_inf_le hΨ (jj_nonneg hy) n
    rw [← jj_nsmul] at h1
    have := (OrderedDual.le_def.1 h1) p hp
    rwa [← Nat.cast_smul_eq_nsmul ℝ, OrderedDual.smul_apply] at this
  have hUp : U p < δ / 2 := by
    have h2 : 2 * Ψ p < n * δ := by rwa [div_lt_iff₀ hδ] at hn
    nlinarith
  have hUdef : U p = s p - (s - orderedBidualEval y)⁺ p := by
    rw [show U = s - (s - orderedBidualEval y)⁺ from
      inf_eq_sub_posPart_sub s (orderedBidualEval y), OrderedDual.sub_apply]
  obtain ⟨r, hr0, hrp, hr⟩ :=
    OrderedDual.exists_lt_posPart_apply (s - orderedBidualEval y) hp (half_pos hδ)
  simp only [OrderedDual.sub_apply, orderedBidualEval_apply] at hr
  have hsr : s r ≤ s p := OrderedDual.apply_mono (posPart_nonneg _) hrp
  have hsr' : 0 ≤ s (p - r) := OrderedDual.apply_nonneg (posPart_nonneg _) (sub_nonneg.2 hrp)
  have hry : 0 ≤ r y := OrderedDual.apply_nonneg hr0 hy
  rw [map_sub] at hsr'
  refine ⟨r, hr0, hrp, by linarith, fun x hx => ?_⟩
  have h1 := hbig (x + n • y) (add_nonneg hx (nsmul_nonneg hy n))
  have h2 : (Ψ - orderedBidualEval (x + n • y))⁺ (p - r) ≤ s (p - r) :=
    posPart_sub_jj_anti (le_add_of_nonneg_left hx) (sub_nonneg.2 hrp)
  have h4 : (Ψ - orderedBidualEval (x + n • y))⁺ r ≤ (Ψ - orderedBidualEval x)⁺ r :=
    posPart_sub_jj_anti (le_add_of_nonneg_right (nsmul_nonneg hy n)) hr0
  rw [map_sub, map_sub] at h2
  linarith

/-- **Order density.** If the dual has order continuous norm, then for `0 ≤ Ψ ∈ E''` and
`0 ≤ G ∈ E'`, `(Ψ - j x)⁺ (G)` is arbitrarily small for suitable `x ≥ 0`. -/
theorem exists_posPart_sub_jj_lt [CompleteSpace E] (hOC : HasSequentiallyOrderContinuousDualNorm E)
    {Ψ : OrderedDual (OrderedDual E)} (hΨ : 0 ≤ Ψ) {G : OrderedDual E} (hG : 0 ≤ G)
    {η : ℝ} (hη : 0 < η) :
    ∃ x : E, 0 ≤ x ∧ (Ψ - orderedBidualEval x)⁺ G < η := by
  by_contra hcon
  push Not at hcon
  -- norming vectors
  have hnorming : ∀ p : OrderedDual E, ∃ y : E, 0 ≤ y ∧ ‖y‖ ≤ 1 ∧ (0 ≤ p → ‖p‖ ≤ 2 * p y) := by
    intro p
    by_cases hp0 : p = 0
    · exact ⟨0, le_rfl, by simp, fun _ => by simp [hp0]⟩
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    obtain ⟨z, hz1, hz⟩ : ∃ z : E, ‖z‖ ≤ 1 ∧ ‖p‖ / 2 < |p z| := by
      by_contra h
      push Not at h
      have : ‖OrderedDual.toStrongDual p‖ ≤ ‖p‖ / 2 :=
        (OrderedDual.toStrongDual p).opNorm_le_of_unit_norm (by positivity) fun z hz => by
          rw [Real.norm_eq_abs]; exact h z hz.le
      rw [OrderedDual.norm_toStrongDual] at this
      linarith
    refine ⟨|z|, abs_nonneg _, by rwa [norm_abs_eq_norm], fun hp => ?_⟩
    have hpz : p z ≤ p |z| := OrderedDual.apply_mono hp (le_abs_self z)
    have hpnz : -p z ≤ p |z| := by
      simpa only [map_neg] using OrderedDual.apply_mono hp (neg_le_abs z)
    have := abs_le.2 ⟨neg_le.1 hpnz, hpz⟩
    linarith
  choose yv hyv0 hyv1 hyvn using hnorming
  set θ : ℕ → ℝ := fun k => η / 2 + η / 2 ^ (k + 1)
  set δ : ℕ → ℝ := fun k => η / 2 ^ (k + 2)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  have hθ : ∀ k, θ k - δ k = θ (k + 1) := fun k => by
    simp only [θ, δ, pow_succ]; field_simp; ring
  have hθ2 : ∀ k, η / 2 ≤ θ k := fun k => le_add_of_nonneg_right (by positivity)
  have hstep : ∀ (k : ℕ) (p : OrderedDual E), ∃ q : OrderedDual E, 0 ≤ p → BigAt Ψ p (θ k) →
      0 ≤ q ∧ q ≤ p ∧ q (yv p) ≤ δ k ∧ BigAt Ψ q (θ (k + 1)) := by
    intro k p
    by_cases h : 0 ≤ p ∧ BigAt Ψ p (θ k)
    · obtain ⟨q, hq0, hqp, hqy, hqb⟩ := bigAt_step hΨ h.1 h.2 (hyv0 p) (hδ k)
      exact ⟨q, fun _ _ => ⟨hq0, hqp, hqy, by rw [← hθ k]; exact hqb⟩⟩
    · exact ⟨p, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hstep
  set p : ℕ → OrderedDual E := fun k => Nat.rec G (fun k pk => Q k pk) k
  have hps : ∀ k, p (k + 1) = Q k (p k) := fun k => rfl
  have hinv : ∀ k, 0 ≤ p k ∧ BigAt Ψ (p k) (θ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hG, fun x hx => ?_⟩
      have : θ 0 = η := by simp only [θ]; ring
      rw [this]; exact hcon x hx
    | succ k ih =>
      obtain ⟨h0, -, -, hb⟩ := hQ k (p k) ih.1 ih.2
      rw [hps]; exact ⟨h0, hb⟩
  have hprop : ∀ k, p (k + 1) ≤ p k ∧ p (k + 1) (yv (p k)) ≤ δ k := fun k => by
    obtain ⟨-, h1, h2, -⟩ := hQ k (p k) (hinv k).1 (hinv k).2
    rw [hps]; exact ⟨h1, h2⟩
  -- the pointwise limit
  have hanti : ∀ x, 0 ≤ x → Antitone fun k => p k x := fun x hx =>
    antitone_nat_of_succ_le fun k => (OrderedDual.le_def.1 (hprop k).1) x hx
  have hconv : ∀ x, 0 ≤ x → Tendsto (fun k => p k x) atTop (𝓝 (⨅ k, p k x)) := fun x hx =>
    tendsto_atTop_ciInf (hanti x hx) ⟨0, by
      rintro _ ⟨k, rfl⟩; exact OrderedDual.apply_nonneg (hinv k).1 hx⟩
  set lim : E → ℝ := fun x => (⨅ k, p k x⁺) - ⨅ k, p k x⁻
  have hlim : ∀ x, Tendsto (fun k => p k x) atTop (𝓝 (lim x)) := fun x => by
    have := (hconv _ (posPart_nonneg x)).sub (hconv _ (negPart_nonneg x))
    simpa [← map_sub, posPart_sub_negPart] using this
  set P : StrongDual ℝ E := continuousLinearMapOfTendsto (fun k => OrderedDual.toStrongDual (p k))
    (tendsto_pi_nhds.2 hlim)
  have hP : ∀ x, P x = lim x := fun x => rfl
  have hPle : ∀ k x, 0 ≤ x → P x ≤ p k x := fun k x hx => by
    rw [hP]; exact (hanti x hx).le_of_tendsto (hlim x) k
  set D : ℕ → StrongDual ℝ E := fun k => OrderedDual.toStrongDual (p k) - P
  have hD : Tendsto (fun k => ‖D k‖) atTop (𝓝 0) := by
    rw [HasSequentiallyOrderContinuousDualNorm] at hOC
    refine hOC D (fun k ↦ (monotone_iff_map_nonneg (D k)).2 fun x hx ↦ ?_)
      (fun k x hx ↦ ?_) (fun x _ ↦ ?_)
    · simp only [D, sub_apply, OrderedDual.toStrongDual_apply, sub_nonneg]
      exact hPle k x hx
    · simp only [D, sub_apply, OrderedDual.toStrongDual_apply]
      linarith [(OrderedDual.le_def.1 (hprop k).1) x hx]
    · simp only [D, sub_apply, OrderedDual.toStrongDual_apply]
      have := (hlim x).sub_const (P x)
      rwa [hP, sub_self] at this
  -- `‖p k‖ → 0`
  have hpk : ∀ k, ‖p k‖ ≤ 2 * (δ k + ‖D k‖) := fun k => by
    have h1 := hyvn (p k) (hinv k).1
    have h2 : p k (yv (p k)) = P (yv (p k)) + D k (yv (p k)) := by
      simp only [D, sub_apply, OrderedDual.toStrongDual_apply]; ring
    have h3 : P (yv (p k)) ≤ δ k := (hPle (k + 1) _ (hyv0 _)).trans (hprop k).2
    have h4 : D k (yv (p k)) ≤ ‖D k‖ := by
      calc D k (yv (p k)) ≤ ‖D k (yv (p k))‖ := Real.le_norm_self _
        _ ≤ ‖D k‖ * ‖yv (p k)‖ := (D k).le_opNorm _
        _ ≤ ‖D k‖ * 1 := by gcongr; exact hyv1 _
        _ = ‖D k‖ := mul_one _
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => η / 4 * (1 / 2) ^ k) atTop (𝓝 (η / 4 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [δ, pow_add, one_div, inv_pow]; field_simp; norm_num
  have hpk0 : Tendsto (fun k => ‖p k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) hpk ?_
    simpa using (hδlim.add hD).const_mul 2
  -- contradiction: `η/2 ≤ θ k ≤ (Ψ - j 0)⁺ (p k) ≤ Ψ (p k) ≤ ‖Ψ‖ ‖p k‖`
  have hbound : ∀ k, η / 2 ≤ ‖Ψ‖ * ‖p k‖ := fun k => by
    have h1 := (hinv k).2 (0 : E) le_rfl
    have h2 : (Ψ - orderedBidualEval (0 : E))⁺ (p k) ≤ Ψ (p k) :=
      OrderedDual.posPart_apply_le _ (hinv k).1 fun y _ hyp => by
        simp only [OrderedDual.sub_apply, orderedBidualEval_apply, map_zero, sub_zero]
        exact OrderedDual.apply_mono hΨ hyp
    have h3 : Ψ (p k) ≤ ‖Ψ‖ * ‖p k‖ :=
      (Real.le_norm_self _).trans ((OrderedDual.toStrongDual Ψ).le_opNorm _)
    linarith [hθ2 k]
  have hlim0 : Tendsto (fun k => ‖Ψ‖ * ‖p k‖) atTop (𝓝 0) := by
    simpa using hpk0.const_mul ‖Ψ‖
  obtain ⟨k, hk⟩ := (hlim0.eventually (gt_mem_nhds (half_pos hη))).exists
  linarith [hbound k]

end TauCeti
