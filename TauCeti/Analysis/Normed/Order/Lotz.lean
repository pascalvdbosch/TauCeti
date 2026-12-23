/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Dual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Order.DualDisjointification
import TauCeti.Topology.Instances.Real.NotTendstoZero

/-!
# Domination in Lotz's criterion

Let `G` be a set of positive operators on a real Banach lattice whose adjoints preserve infima in
the dual, and let `u₀` be a nonnegative vector. Suppose that every `u` in the unit ball satisfies
`|u| ≤ T u₀` for some `T ∈ G`, and that for every disjoint sequence `u n` in `[0, u₀]` and all
operators `T n ∈ G` the vectors `T n (u n)` have a common upper bound. Then every weak-star null
sequence of pairwise disjoint positive functionals converges weakly to zero.

This is the disjoint-sequence step towards the Grothendieck property in Lotz's theorem. The proof
dominates finite norming vectors for blocks of functionals by operators in `G`, and Proposition
2.33 of the thesis then selects disjoint test vectors in `[0, u₀]`.

## Main results

* `TauCeti.tendsto_bidual_apply_of_lotz_domination`: weak convergence to zero under the two
  domination conditions.

## References

* H. P. Lotz, *Weak convergence in the dual of weak `Lᵖ`*, Israel J. Math. 176 (2010), 209–220,
  Theorem 1.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.34.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.lotz_core` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Lotz.lean>
-/

public section

open Filter Topology Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] [PosSMulMono ℝ E] [CompleteSpace E]

/-- Under the hypotheses of `tendsto_bidual_apply_of_lotz_domination`, a weak-star null sequence
of pairwise disjoint positive functionals has no uniform lower bound at finite norming vectors. -/
private theorem false_of_lotz_domination (G : Set (E →P[ℝ] E))
    (hG : ∀ T ∈ G, ∀ φ ψ : LatticeDual E,
      LatticeDual.dualMap T.toContinuousLinearMap (φ ⊓ ψ) =
        LatticeDual.dualMap T.toContinuousLinearMap φ ⊓
          LatticeDual.dualMap T.toContinuousLinearMap ψ)
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → E) (T : ℕ → E →P[ℝ] E),
      (∀ n, u n ∈ Set.Icc (0 : E) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v)
    (g : ℕ → LatticeDual E) (hgdis : Pairwise fun i j ↦ g i ⊓ g j = 0)
    (hgw : ∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < g n x) : False := by
  have hgpos (n : ℕ) : 0 ≤ g n := (hgdis (Nat.succ_ne_self n).symm).ge.trans inf_le_left
  -- One operator dominates the norming vector of each block, and the block lengths grow.
  let B (N : ℕ) := Ico (N ^ 2) ((N + 1) ^ 2)
  choose x hxnorm hx using fun N ↦ hnorm (B N)
  choose S hSG hS using fun N ↦ h₁ (x N) (hxnorm N)
  have hmem (n : ℕ) : n ∈ B (Nat.sqrt n) := mem_Ico.2 ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  have hsqrt {N n : ℕ} (hn : n ∈ B N) : Nat.sqrt n = N :=
    (Nat.eq_sqrt'.2 (mem_Ico.1 hn)).symm
  let f (n : ℕ) := LatticeDual.dualMap (S (Nat.sqrt n)).toContinuousLinearMap (g n)
  have hf (n : ℕ) (y : E) : f n y = g n (S (Nat.sqrt n) y) := by
    simp only [f, LatticeDual.dualMap_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap]
  have hfpos (n : ℕ) : 0 ≤ f n := LatticeDual.nonneg_iff.2 fun y hy ↦ by
    rw [hf]
    exact LatticeDual.apply_nonneg (hgpos n) ((S _).map_nonneg hy)
  have hfu (n : ℕ) : δ ≤ f n u₀ := by
    rw [hf]
    exact (hx _ n (hmem n)).le.trans
      (LatticeDual.apply_mono (hgpos n) ((le_abs_self _).trans (hS _)))
  have hfin (N : ℕ) : ∃ s : Finset ℕ, s.card = N ∧
      Set.Pairwise (s : Set ℕ) (fun i j ↦ f i ⊓ f j = 0) := by
    have hc : N ≤ (B N).card := by
      simp only [B, Nat.card_Ico]
      have h := Nat.pow_le_pow_left (Nat.le_succ N) 2
      zify [h]
      nlinarith
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hc
    refine ⟨s, hcard, fun i hi j hj hij ↦ ?_⟩
    simp only [f, hsqrt (hs hi), hsqrt (hs hj)]
    rw [← hG (S N) (hSG N), hgdis hij, map_zero]
  obtain ⟨ν, v, hν, hv, hvdis, hlarge⟩ :=
    exists_disjoint_norming_subsequence f hfpos hu₀ hδ hfu hfin
  obtain ⟨w, hw⟩ := h₂ v (fun m ↦ S (Nat.sqrt (ν m))) hv hvdis (fun m ↦ hSG _)
  have hwlower (m : ℕ) : δ / 8 ≤ g (ν m) w := by
    have h := hlarge m
    rw [hf] at h
    exact h.trans (LatticeDual.apply_mono (hgpos _) (hw m))
  have hto := (hgw w).comp hν.tendsto_atTop
  obtain ⟨m, hm⟩ := (hto.eventually (gt_mem_nhds (by positivity : 0 < δ / 8))).exists
  exact hm.not_ge (hwlower m)

/-- **Domination in Lotz's theorem.** Let `G` be a set of positive operators on a real Banach
lattice whose adjoints preserve infima in the dual, and let `u₀ ≥ 0`. Assume that
* every `u` in the unit ball satisfies `|u| ≤ T u₀` for some `T ∈ G`;
* for every disjoint sequence `u n` in `[0, u₀]` and all `T n ∈ G`, the vectors `T n (u n)` have a
  common upper bound.

Then a weak-star null sequence `g n` with `g i ⊓ g j = 0` for `i ≠ j` converges weakly to zero.
The disjointness condition includes positivity of the functionals. -/
theorem tendsto_bidual_apply_of_lotz_domination (G : Set (E →P[ℝ] E))
    (hG : ∀ T ∈ G, ∀ φ ψ : LatticeDual E,
      LatticeDual.dualMap T.toContinuousLinearMap (φ ⊓ ψ) =
        LatticeDual.dualMap T.toContinuousLinearMap φ ⊓
          LatticeDual.dualMap T.toContinuousLinearMap ψ)
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → E) (T : ℕ → E →P[ℝ] E),
      (∀ n, u n ∈ Set.Icc (0 : E) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v)
    (g : ℕ → LatticeDual E) (hgdis : Pairwise fun i j ↦ g i ⊓ g j = 0)
    (hgw : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0))
    (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    Tendsto (fun n ↦ Φ (LatticeDual.toStrongDual (g n))) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨ε, hε, σ, hσ, hbounds⟩ := exists_strictMono_le_or_le_neg_of_not_tendsto_zero hn
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : StrongDual ℝ (StrongDual ℝ E),
      ∀ k, ε ≤ Ψ (LatticeDual.toStrongDual (g (σ k))) := by
    rcases hbounds with h | h
    · exact ⟨Φ, h⟩
    · exact ⟨-Φ, fun k ↦ by simpa only [neg_apply, le_neg] using h k⟩
  obtain ⟨δ, hδ, hnorm⟩ := Ψ.exists_pos_forall_finset_exists_norm_le_one_and_forall_lt
    (fun k ↦ LatticeDual.toStrongDual (g (σ k))) hε hΨ
  refine false_of_lotz_domination G hG u₀ hu₀ h₁ h₂ (fun k ↦ g (σ k))
    (fun _ _ hij ↦ hgdis (hσ.injective.ne hij)) (fun x ↦ (hgw x).comp hσ.tendsto_atTop) hδ
    fun A ↦ ?_
  simpa only [LatticeDual.toStrongDual_apply] using hnorm A

end TauCeti
