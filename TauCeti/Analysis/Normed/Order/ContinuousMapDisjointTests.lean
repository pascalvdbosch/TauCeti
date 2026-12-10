/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.CountableInterpolation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Analysis.Normed.Order.DisjointMinorantsWeakStarNull
import Mathlib.Tactic.Linarith

/-!
# Disjoint tests for restrictions of weak-star null sequences

Countable interpolation gives uniform convergence on disjoint test functions
after restriction along a positive map from the continuous functions on a
compact space. This supplies the disjoint test condition used in Dodds' theorem.
-/

public section

open Filter Topology

namespace TauCeti

/-- After restriction along a positive map from continuous functions, a bounded weak-star null
sequence vanishes uniformly on the tails of disjoint sequences in the unit ball. -/
theorem eventually_abs_lt_on_disjoint_unitBall_of_cip
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (hCI : HasCountableInterpolation E) (T : C(K, ℝ) →L[ℝ] E) (hT : Monotone T)
    {f : ℕ → StrongDual ℝ E} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {u : ℕ → C(K, ℝ)} (hu : ∀ m, ‖u m‖ ≤ 1)
    (hdis : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m in atTop, ∀ n, |f n (T (u m))| < γ := by
  have hu' (m : ℕ) : |u m| ≤ 1 := fun k ↦
    (Real.norm_eq_abs (u m k)).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ _).trans (hu m))
  have hpart (v : ℕ → C(K, ℝ)) (hv : ∀ m, 0 ≤ v m) (hvu : ∀ m, v m ≤ |u m|) :
      ∀ᶠ m in atTop, ∀ n, |f n (T (v m))| < γ / 2 := by
    have hvdis : Pairwise fun i j ↦ v i ⊓ v j = 0 := fun i j hij =>
      le_antisymm ((inf_le_inf (hvu i) (hvu j)).trans (hdis hij).le) (le_inf (hv i) (hv j))
    refine eventually_abs_lt_of_cip hCI hM hf (fun m => ?_) (x := T 1) (fun J => ?_)
      (γ / 2) (half_pos hγ)
    · simpa only [map_zero] using hT (hv m)
    · rw [← map_sum]
      exact hT (sum_range_le_of_disjoint hv hvdis (fun m => (hvu m).trans (hu' m)) J)
  have hp (m : ℕ) : (u m)⁺ ≤ |u m| := by
    rw [posPart_def]
    exact sup_le (le_abs_self _) (abs_nonneg _)
  have hn (m : ℕ) : (u m)⁻ ≤ |u m| := by
    rw [← posPart_neg, posPart_def]
    exact sup_le (neg_le_abs _) (abs_nonneg _)
  filter_upwards [hpart (fun m => (u m)⁺) (fun m => posPart_nonneg _) hp,
    hpart (fun m => (u m)⁻) (fun m => negPart_nonneg _) hn] with m hpos hneg
  intro n
  have he : f n (T (u m)) = f n (T ((u m)⁺)) - f n (T ((u m)⁻)) := by
    rw [← map_sub, ← map_sub, posPart_sub_negPart]
  rw [he]
  exact (abs_sub _ _).trans_lt ((add_lt_add (hpos n) (hneg n)).trans_eq (add_halves γ))

end TauCeti
