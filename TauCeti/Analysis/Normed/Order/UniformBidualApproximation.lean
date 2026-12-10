/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.DisjointMinorantsWeakStarNull
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic

/-!
# Uniform bidual approximation in Kühn's criterion

The positive bidual approximation becomes uniform on the moduli of a bounded
weak-star null sequence when positive disjoint weak-star null sequences are
weakly null. Adapted from the Apache-2.0 formalization by Pascal van den Bosch.
-/

public section

open Filter Topology Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

namespace OrderedDual

theorem posPart_smul {c : ℝ} (hc : 0 ≤ c) (φ : OrderedDual E) : (c • φ)⁺ = c • φ⁺ := by
  refine ext_of_nonneg fun x hx => le_antisymm ?_ ?_
  · refine posPart_apply_le _ hx fun y hy hyx => ?_
    rw [smul_apply, smul_apply]
    exact mul_le_mul_of_nonneg_left (le_posPart_apply φ hy hyx) hc
  · rw [smul_apply]
    rcases hc.lt_or_eq with hc | rfl
    · rw [← le_div_iff₀' hc]
      refine posPart_apply_le _ hx fun y hy hyx => ?_
      rw [le_div_iff₀' hc]
      have := le_posPart_apply (c • φ) hy hyx
      rwa [smul_apply] at this
    · rw [zero_mul]
      exact apply_nonneg (posPart_nonneg _) hx

theorem posPart_inf_smul_negPart {c : ℝ} (hc : 0 ≤ c) (X : OrderedDual E) : X⁺ ⊓ (c • X⁻) = 0 := by
  have hn : c • X⁻ ≤ (⌈c⌉₊ : ℕ) • X⁻ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_nonneg_right (Nat.le_ceil c) (negPart_nonneg X)
  refine le_antisymm ?_ (le_inf (posPart_nonneg _) (smul_nonneg hc (negPart_nonneg X)))
  calc X⁺ ⊓ (c • X⁻) ≤ X⁺ ⊓ ((⌈c⌉₊ : ℕ) • X⁻) := inf_le_inf_left _ hn
    _ = 0 := inf_nsmul_eq_zero (posPart_nonneg _) (negPart_nonneg _)
        (posPart_inf_negPart_eq_zero X) _

end OrderedDual

/-- Geometric truncations of a bounded positive sequence can be made pairwise disjoint by
subtracting positive tails whose norms decay geometrically. -/
theorem exists_disjoint_geometric_truncations (g : ℕ → OrderedDual E) {M : ℝ} (hM0 : 0 ≤ M)
    (hg0 : ∀ k, 0 ≤ g k) (hgnorm : ∀ k, ‖g k‖ ≤ M) :
    let H := fun k : ℕ => ((4 : ℝ) ^ k) • ∑ j ∈ Finset.range k, g j
    ∃ T : ℕ → OrderedDual E,
      (∀ k, 0 ≤ T k) ∧ (∀ k, ‖T k‖ ≤ 2 * M * (1 / 2) ^ k) ∧
      (∀ k, (g k - H k - T k)⁺ ≤ g k) ∧
      Pairwise (fun i j => (g i - H i - T i)⁺ ⊓ (g j - H j - T j)⁺ = 0) := by
  let H := fun k : ℕ => ((4 : ℝ) ^ k) • ∑ j ∈ Finset.range k, g j
  have hH0 (k : ℕ) : 0 ≤ H k :=
    smul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hg0 j)
  -- tails `T k = Σ_{j > k} 4⁻ʲ g j`
  set c : ℕ → ℕ → ℝ := fun k j => if k < j then ((4 : ℝ) ^ j)⁻¹ else 0
  have hc0 : ∀ k j, 0 ≤ c k j := fun k j => by
    simp only [c]; split_ifs <;> positivity
  have hcb : ∀ k j, ‖c k j • g j‖ ≤ (1 / 2) ^ k * M * (1 / 2) ^ j := fun k j => by
    rw [norm_smul, Real.norm_of_nonneg (hc0 k j)]
    simp only [c]
    split_ifs with hkj
    · have h4 : ((4 : ℝ) ^ j)⁻¹ ≤ (1 / 2) ^ k * (1 / 2) ^ j := by
        rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, mul_inv, one_div,
          inv_pow, inv_pow]
        have : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkj.le)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc ((4 : ℝ) ^ j)⁻¹ * ‖g j‖ ≤ (1 / 2) ^ k * (1 / 2) ^ j * M :=
            mul_le_mul h4 (hgnorm j) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [zero_mul]; positivity
  have hsummable : ∀ k, Summable fun j => c k j • g j := fun k =>
    Summable.of_norm_bounded ((summable_geometric_two).mul_left ((1 / 2) ^ k * M)) (hcb k)
  set T : ℕ → OrderedDual E := fun k => ∑' j, c k j • g j
  have hTapply : ∀ k x, HasSum (fun j => c k j * g j x) (T k x) := fun k x =>
    ContinuousLinearMap.hasSum (ContinuousLinearMap.apply ℝ ℝ x) (hsummable k).hasSum
  have hT0 : ∀ k, 0 ≤ T k := fun k => OrderedDual.le_def.2 fun x hx => by
    rw [OrderedDual.zero_apply]
    exact (hTapply k x).nonneg fun j => mul_nonneg (hc0 k j) (OrderedDual.apply_nonneg (hg0 j) hx)
  have hTge : ∀ k j, k < j → ((4 : ℝ) ^ j)⁻¹ • g j ≤ T k := fun k j hkj =>
    OrderedDual.le_def.2 fun x hx => by
      rw [OrderedDual.smul_apply]
      have := (hTapply k x).summable.le_tsum j fun i _ =>
        mul_nonneg (hc0 k i) (OrderedDual.apply_nonneg (hg0 i) hx)
      rw [(hTapply k x).tsum_eq] at this
      simpa [c, hkj] using this
  have hTnorm : ∀ k, ‖T k‖ ≤ 2 * M * (1 / 2) ^ k := fun k => by
    calc ‖T k‖ ≤ ∑' j, (1 / 2) ^ k * M * (1 / 2) ^ j :=
          tsum_of_norm_bounded ((summable_geometric_two).mul_left _).hasSum (hcb k)
      _ = (1 / 2) ^ k * M * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ = 2 * M * (1 / 2) ^ k := by ring
  -- the disjointification
  set d : ℕ → OrderedDual E := fun k => (g k - H k - T k)⁺
  have hd0 : ∀ k, 0 ≤ d k := fun k => posPart_nonneg _
  have hdle : ∀ k, d k ≤ g k := fun k => by
    refine sup_le ?_ (hg0 k)
    rw [sub_sub]
    exact sub_le_self _ (add_nonneg (hH0 k) (hT0 k))
  have hdis : ∀ i j, i ≠ j → d i ⊓ d j = 0 := by
    have key : ∀ i j, i < j → d i ⊓ d j = 0 := by
      intro i j hij
      set c' : ℝ := ((4 : ℝ) ^ j)⁻¹
      set X := g i - c' • g j
      have h1 : d i ≤ X⁺ := by
        refine posPart_mono ?_
        rw [sub_sub]
        refine sub_le_sub_left ?_ _
        exact (hTge i j hij).trans (le_add_of_nonneg_left (hH0 i))
      have h2 : d j ≤ ((4 : ℝ) ^ j) • X⁻ := by
        rw [← posPart_neg, ← OrderedDual.posPart_smul (by positivity)]
        refine posPart_mono ?_
        have hgi : g i ≤ (∑ l ∈ Finset.range j, g l) := by
          exact Finset.single_le_sum (fun l _ => hg0 l) (Finset.mem_range.2 hij)
        have hsc : ((4 : ℝ) ^ j) • g i ≤ H j := smul_le_smul_of_nonneg_left hgi (by positivity)
        have hrw : ((4 : ℝ) ^ j) • -X = g j - ((4 : ℝ) ^ j) • g i := by
          simp only [X, neg_sub, smul_sub, smul_smul, c']
          rw [mul_inv_cancel₀ (by positivity), one_smul]
        rw [hrw, sub_sub]
        refine sub_le_sub_left ?_ _
        exact hsc.trans (le_add_of_nonneg_right (hT0 j))
      refine le_antisymm ?_ (le_inf (hd0 i) (hd0 j))
      calc d i ⊓ d j ≤ X⁺ ⊓ (((4 : ℝ) ^ j) • X⁻) := inf_le_inf h1 h2
        _ = 0 := OrderedDual.posPart_inf_smul_negPart (by positivity) X
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [inf_comm]; exact key j i h
  exact ⟨T, hT0, hTnorm, hdle, hdis⟩

/-- Positive pairwise disjoint weak-star null sequences in the dual are weakly null. -/
@[expose] def DisjointPosGrothendieck (E : Type*) [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] : Prop :=
  ∀ d : ℕ → OrderedDual E, (∀ n, 0 ≤ d n) →
    Pairwise (fun i j => d i ⊓ d j = 0) →
    (∀ x, Tendsto (fun n => d n x) atTop (𝓝 0)) →
    ∀ Ψ : OrderedDual (OrderedDual E), Tendsto (fun n => Ψ (d n)) atTop (𝓝 0)

/-- Uniform positive bidual approximation on the moduli of a weak-star null sequence. -/
theorem exists_uniform_tail [CompleteSpace E] [PosSMulMono ℝ E] (hCI : HasCountableInterpolation E)
    (hOC : HasSequentiallyOrderContinuousDualNorm E) (hH : DisjointPosGrothendieck E)
    {f : ℕ → StrongDual ℝ E}
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {Ψ : OrderedDual (OrderedDual E)} (hΨ : 0 ≤ Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, 0 ≤ x ∧ ∀ n, (Ψ - orderedBidualEval x)⁺ |OrderedDual.ofStrongDual (f n)| ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpick : ∀ x : E, 0 ≤ x → ∃ (n : ℕ) (g : OrderedDual E),
      0 ≤ g ∧ g ≤ |OrderedDual.ofStrongDual (f n)| ∧
      ε < Ψ g - g x := by
    intro x hx
    obtain ⟨n, hn⟩ := hcon x hx
    obtain ⟨g, hg0, hgle, hg⟩ :=
      OrderedDual.exists_lt_posPart_apply (Ψ - orderedBidualEval x) (abs_nonneg _) (sub_pos.2 hn)
    simp only [OrderedDual.sub_apply, orderedBidualEval_apply] at hg
    exact ⟨n, g, hg0, hgle, by linarith⟩
  set τ : ℕ → ℝ := fun k => ε / (8 * 2 ^ k)
  have hτ : ∀ k, 0 < τ k := fun k => by positivity
  have hτle : ∀ k, τ k ≤ ε / 8 := fun k =>
    div_le_div_of_nonneg_left hε.le (by norm_num) (by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith)
  have hQ : ∀ (G : OrderedDual E) (k : ℕ), ∃ x : E, 0 ≤ x ∧
      (0 ≤ G → (Ψ - orderedBidualEval x)⁺ (((4 : ℝ) ^ k) • G) < τ k) := by
    intro G k
    by_cases hG : 0 ≤ G
    · have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := pow_nonneg (by norm_num) k
      obtain ⟨x, hx, h⟩ := exists_posPart_sub_jj_lt hOC hΨ (smul_nonneg h4 hG) (hτ k)
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨0, le_refl (0 : E), fun h => absurd h hG⟩
  choose xQ hxQ0 hxQ using hQ
  have hm : ∀ k, ∃ m : ℕ, ‖Ψ‖ * M < m * τ k := fun k => by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖Ψ‖ * M / τ k)
    exact ⟨m, by rwa [div_lt_iff₀ (hτ k)] at hm⟩
  choose m hm using hm
  have hstep : ∀ (G : OrderedDual E) (k : ℕ), ∃ (n : ℕ) (g : OrderedDual E), 0 ≤ g ∧
      g ≤ |OrderedDual.ofStrongDual (f n)| ∧ ε < Ψ g - g (m k • xQ G k) :=
    fun G k => hpick _ (nsmul_nonneg (hxQ0 G k) _)
  choose nS gS hgS0 hgSle hgS using hstep
  set Gs : ℕ → OrderedDual E := fun k => Nat.rec 0 (fun k Gk => Gk + gS Gk k) k
  set g : ℕ → OrderedDual E := fun k => gS (Gs k) k
  set nn : ℕ → ℕ := fun k => nS (Gs k) k
  have hGsucc : ∀ k, Gs (k + 1) = Gs k + g k := fun k => rfl
  have hGs : ∀ k, Gs k = ∑ j ∈ Finset.range k, g j := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hGsucc, ih, Finset.sum_range_succ]
  have hg0 : ∀ k, 0 ≤ g k := fun k => hgS0 _ _
  have hgle : ∀ k, g k ≤ |OrderedDual.ofStrongDual (f (nn k))| := fun k => hgSle _ _
  have hgnorm : ∀ k, ‖g k‖ ≤ M := fun k =>
    (norm_le_norm_of_le_of_nonneg (hgle k) (hg0 k)).trans (by rw [norm_abs_eq_norm]; exact hM _)
  have hGs0 : ∀ k, 0 ≤ Gs k := fun k => by
    rw [hGs]; exact Finset.sum_nonneg fun j _ => hg0 j
  set x' : ℕ → E := fun k => xQ (Gs k) k
  have hx'0 : ∀ k, 0 ≤ x' k := fun k => hxQ0 _ _
  have hΨle : ∀ h : OrderedDual E, Ψ h ≤ ‖Ψ‖ * ‖h‖ := fun h =>
    (Real.le_norm_self _).trans ((OrderedDual.toStrongDual Ψ).le_opNorm _)
  have hsmall : ∀ k, g k (x' k) < τ k := fun k => by
    have h1 := hgS (Gs k) k
    rw [map_nsmul, nsmul_eq_mul] at h1
    have h2 : Ψ (g k) ≤ ‖Ψ‖ * M :=
      (hΨle _).trans (mul_le_mul_of_nonneg_left (hgnorm k) (norm_nonneg _))
    have h3 := hm k
    have hmpos : (0 : ℝ) < m k := by
      by_contra h0
      push Not at h0
      have : (m k : ℝ) * τ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (hτ k).le
      nlinarith [norm_nonneg Ψ]
    have h4 : (m k : ℝ) * g k (x' k) < m k * τ k := by
      change (m k : ℝ) * g k (xQ (Gs k) k) < _
      linarith
    exact lt_of_mul_lt_mul_left h4 hmpos.le
  have hΨg : ∀ k, ε < Ψ (g k) := fun k => by
    have h1 := hgS (Gs k) k
    have h2 := OrderedDual.apply_nonneg (hg0 k) (nsmul_nonneg (hxQ0 (Gs k) k) (m k))
    linarith
  set H : ℕ → OrderedDual E := fun k => ((4 : ℝ) ^ k) • Gs k
  have hH0 : ∀ k, 0 ≤ H k := fun k => smul_nonneg (by positivity) (hGs0 k)
  have hoverlap : ∀ k, Ψ (g k ⊓ H k) ≤ 2 * τ k := fun k => by
    set a := g k
    set y := x' k
    have hsplit : Ψ = Ψ ⊓ orderedBidualEval y + (Ψ - orderedBidualEval y)⁺ := by
      rw [inf_eq_sub_posPart_sub, sub_add_cancel]
    have h1 : (Ψ ⊓ orderedBidualEval y) (a ⊓ H k) ≤ a y := by
      have hle : Ψ ⊓ orderedBidualEval y ≤ orderedBidualEval y := inf_le_right
      have := OrderedDual.le_def.1 hle _ (le_inf (hg0 k) (hH0 k))
      rw [orderedBidualEval_apply] at this
      exact this.trans ((OrderedDual.le_def.1 (inf_le_left : a ⊓ H k ≤ a)) y (hx'0 k))
    have h2 : (Ψ - orderedBidualEval y)⁺ (a ⊓ H k) ≤ (Ψ - orderedBidualEval y)⁺ (H k) :=
      OrderedDual.apply_mono (posPart_nonneg _) inf_le_right
    have h3 : (Ψ - orderedBidualEval y)⁺ (H k) < τ k := hxQ (Gs k) k (hGs0 k)
    have h4 := hsmall k
    calc Ψ (a ⊓ H k) =
          (Ψ ⊓ orderedBidualEval y) (a ⊓ H k) + (Ψ - orderedBidualEval y)⁺ (a ⊓ H k) := by
          conv_lhs => rw [hsplit]
          rfl
      _ ≤ 2 * τ k := by linarith
  obtain ⟨T, hT0, hTnorm, hdle, hdis⟩ := exists_disjoint_geometric_truncations g hM0 hg0 hgnorm
  simp only [← hGs] at hdle hdis
  set d : ℕ → OrderedDual E := fun k => (g k - H k - T k)⁺
  have hd0 : ∀ k, 0 ≤ d k := fun k => posPart_nonneg _
  have hdlow : ∀ k, Ψ (g k) - Ψ (g k ⊓ H k) - Ψ (T k) ≤ Ψ (d k) := fun k => by
    have h1 : (g k - H k)⁺ - T k ≤ d k := posPart_sub_le_posPart_sub (hT0 k)
    have h2 : (g k - H k)⁺ = g k - g k ⊓ H k := by
      rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
    have := OrderedDual.apply_mono hΨ h1
    rw [h2, map_sub, map_sub] at this
    exact this
  -- Lemma K and the hypothesis
  have hKw := tendsto_zero_of_disjoint_le_abs hCI hM hf (n := nn) hd0 hdis
    fun k => (hdle k).trans (hgle k)
  have hweak := hH d hd0 hdis hKw Ψ
  -- lower bound for `Ψ (d k)`
  have hTlim : Tendsto (fun k => ‖Ψ‖ * (2 * M * (1 / 2) ^ k)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * M)).const_mul ‖Ψ‖
    simpa using this
  obtain ⟨k, hk1, hk2⟩ := ((hTlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).and
    (hweak.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))).exists
  have hΨT : Ψ (T k) ≤ ‖Ψ‖ * (2 * M * (1 / 2) ^ k) :=
    (hΨle _).trans (mul_le_mul_of_nonneg_left (hTnorm k) (norm_nonneg _))
  have := hdlow k
  have := hoverlap k
  have := hΨg k
  have := hτle k
  have hk2' : Ψ (d k) < ε / 2 := hk2
  linarith [hk2']

end TauCeti
