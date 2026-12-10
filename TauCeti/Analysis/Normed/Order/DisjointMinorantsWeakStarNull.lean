/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.CountableInterpolation
public import TauCeti.Analysis.Normed.Order.BidualOrderApproximation
import TauCeti.Analysis.Normed.Order.DualDisjointification
import Mathlib.Tactic

/-!
# Disjoint minorants of weak-star null sequences

Kühn's Lemma K follows from Proposition 2.33 and the uniform weak-star nullity
consequence of countable interpolation. Adapted from the Apache-2.0 formalization
by Pascal van den Bosch.
-/

public section

open Filter Topology Set Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

omit [HasSolidNorm E] [NormedSpace ℝ E] in
/-- A finite sum of pairwise disjoint positive elements below `z` is below `z`. -/
private theorem sum_range_le_of_disjoint {g : ℕ → E} (hg : ∀ i, 0 ≤ g i)
    (hdis : ∀ i j, i ≠ j → g i ⊓ g j = 0) {z : E} (hz : ∀ i, g i ≤ z) (J : ℕ) :
    ∑ i ∈ range J, g i ≤ z := by
  have key : ∀ J, ∑ i ∈ range J, g i ≤ z ∧ ∀ k, J ≤ k → (∑ i ∈ range J, g i) ⊓ g k = 0 := by
    intro J
    induction J with
    | zero =>
      simp only [range_zero, sum_empty]
      exact ⟨(hg 0).trans (hz 0), fun k _ => inf_eq_left.2 (hg k)⟩
    | succ J ih =>
      obtain ⟨h1, h2⟩ := ih
      have hS0 : 0 ≤ ∑ i ∈ range J, g i := sum_nonneg fun i _ => hg i
      rw [sum_range_succ]
      have he := inf_add_sup (∑ i ∈ range J, g i) (g J)
      rw [h2 J le_rfl, zero_add] at he
      refine ⟨he ▸ sup_le h1 (hz J), fun k hk => ?_⟩
      refine le_antisymm ?_ (le_inf (add_nonneg hS0 (hg J)) (hg k))
      calc (∑ i ∈ range J, g i + g J) ⊓ g k ≤ (∑ i ∈ range J, g i) ⊓ g k + g J ⊓ g k :=
              add_inf_le_of_nonneg hS0 (hg J) (hg k)
        _ = 0 := by rw [h2 k (by omega), hdis J k (by omega), add_zero]
  exact (key J).1

/-- Riesz–Kantorovich for `|F|`: if `|F|(v) ≥ ε` with `v ≥ 0`, then `|F(w)| ≥ ε/4` for some
`w ∈ [0, v]`. -/
theorem OrderedDual.exists_le_abs_apply {F : OrderedDual E} {v : E} (hv : 0 ≤ v) {ε : ℝ}
    (h : ε ≤ |F| v) : ∃ w, 0 ≤ w ∧ w ≤ v ∧ ε / 4 ≤ |F w| := by
  have habs : |F| v = -F v + (F - -F)⁺ v := by
    change (F ⊔ -F) v = _
    rw [OrderedDual.sup_def, OrderedDual.posPart_eq_pos,
      OrderedDual.add_apply, OrderedDual.neg_apply]
  by_contra hno
  push Not at hno
  have h2 : (F - -F)⁺ v ≤ F v + ε / 2 := by
    refine OrderedDual.posPart_apply_le _ hv fun y hy hyv => ?_
    have hA := hno y hy hyv
    have hB := hno (v - y) (sub_nonneg.2 hyv) (sub_le_self _ hy)
    rw [map_sub] at hB
    simp only [OrderedDual.sub_apply, OrderedDual.neg_apply]
    have := le_abs_self (F y)
    have := neg_abs_le (F v - F y)
    linarith
  have hε : 0 < ε := by
    have := hno 0 le_rfl hv
    rw [map_zero, abs_zero] at this; linarith
  linarith

/-- A nonnegative ordered dual element regarded as a positive continuous linear map. -/
@[expose] def OrderedDual.toPositiveMap (f : OrderedDual E) (hf : 0 ≤ f) : E →P[ℝ] ℝ where
  toContinuousLinearMap := f.toStrongDual
  monotone' := fun _ _ h => OrderedDual.apply_mono hf h

omit [HasSolidNorm E] in
@[simp] theorem OrderedDual.toPositiveMap_apply (f : OrderedDual E) (hf : 0 ≤ f) (x : E) :
    f.toPositiveMap hf x = f x := rfl

/-- Disjoint nonnegative dual elements have arbitrarily small values on complementary parts. -/
theorem OrderedDual.exists_small_split {f g : OrderedDual E} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfg : f ⊓ g = 0) (u : E) (hu : 0 ≤ u) (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Icc 0 u, f.toPositiveMap hf x + g.toPositiveMap hg (u - x) < r := by
  have he := congrArg (fun q : OrderedDual E => q u) hfg
  simp only [OrderedDual.inf_def, OrderedDual.sub_apply, OrderedDual.zero_apply,
    ← OrderedDual.posPart_eq_pos] at he
  obtain ⟨y, hy, hyu, hlt⟩ := OrderedDual.exists_lt_posPart_apply (f - g) hu hr
  refine ⟨u - y, ⟨sub_nonneg.2 hyu, sub_le_self _ hy⟩, ?_⟩
  simp only [OrderedDual.toPositiveMap_apply, map_sub, sub_sub_cancel]
  rw [OrderedDual.sub_apply] at hlt
  linarith

/-- **Lemma K.** Pairwise disjoint positive functionals below `|f_{n_k}|` are weak* null, for a
bounded weak* null `(fₙ)` under countable interpolation. -/
theorem tendsto_zero_of_disjoint_le_abs [CompleteSpace E] [PosSMulMono ℝ E]
    (hCI : HasCountableInterpolation E)
    {f : ℕ → StrongDual ℝ E} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) {n : ℕ → ℕ} {d : ℕ → OrderedDual E}
    (hd0 : ∀ k, 0 ≤ d k) (hdis : ∀ i j, i ≠ j → d i ⊓ d j = 0)
    (hdle : ∀ k, d k ≤ |OrderedDual.ofStrongDual (f (n k))|) (z : E) :
    Tendsto (fun k => d k z) atTop (𝓝 0) := by
  suffices hpos : ∀ z : E, 0 ≤ z → Tendsto (fun k => d k z) atTop (𝓝 0) by
    have := (hpos _ (posPart_nonneg z)).sub (hpos _ (negPart_nonneg z))
    simpa [← map_sub, posPart_sub_negPart] using this
  intro z hz
  by_contra hcon
  have hnn : ∀ k, 0 ≤ d k z := fun k => OrderedDual.apply_nonneg (hd0 k) hz
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ k in atTop, δ ≤ d k z := by
    rw [Metric.tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨δ, hδ, h⟩ := hcon
    refine ⟨δ, hδ, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨k, hk, hk'⟩ := h N
    exact ⟨k, hk, by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)] at hk'; exact hk'⟩
  obtain ⟨φ, hφ, hφδ⟩ := Filter.extraction_of_frequently_atTop hfreq
  let g (i : ℕ) := (d (φ i)).toPositiveMap (hd0 (φ i))
  have hg (i : ℕ) (u : E) : g i u = d (φ i) u := rfl
  have hgdis (i j : ℕ) (hij : i ≠ j) :=
    OrderedDual.exists_small_split (hd0 (φ i)) (hd0 (φ j))
      (hdis _ _ (hφ.injective.ne hij))
  obtain ⟨ν, v, _, hv, hvdis, hεv⟩ :=
    exists_disjoint_norming_subsequence g hz hδ (fun i => (hg i z).symm ▸ hφδ i)
      (fun N => ⟨Finset.range N, Finset.card_range N, fun i _ j _ hij => hgdis i j hij⟩)
  set N : ℕ → ℕ := fun m => n (φ (ν m))
  have hbig : ∀ m, ∃ w : E, 0 ≤ w ∧ w ≤ v m ∧ δ / 8 / 4 ≤ |f (N m) w| := fun m =>
    OrderedDual.exists_le_abs_apply (F := OrderedDual.ofStrongDual (f (N m))) (hv m).1
      (((hg (ν m) (v m)) ▸ hεv m).trans ((OrderedDual.le_def.1 (hdle _)) _ (hv m).1))
  choose w hw0 hwv hwε using hbig
  have hwdis : ∀ i j, i ≠ j → w i ⊓ w j = 0 := fun i j hij => by
    exact le_antisymm (hvdis hij ▸ inf_le_inf (hwv i) (hwv j)) (le_inf (hw0 i) (hw0 j))
  have hsum : ∀ J, ∑ m ∈ Finset.range J, w m ≤ z :=
    sum_range_le_of_disjoint hw0 hwdis fun m => (hwv m).trans (hv m).2
  obtain ⟨m, hm⟩ :=
    (eventually_abs_lt_of_cip hCI hM hf hw0 hsum (δ / 8 / 4) (by positivity)).exists
  exact absurd (hwε m) (not_le.2 (hm (N m)))

end TauCeti
