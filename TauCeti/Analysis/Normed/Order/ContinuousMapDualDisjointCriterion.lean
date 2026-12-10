/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.ContinuousMapDualOrderInterval
public import TauCeti.Analysis.Normed.Order.UniformBidualApproximation
import TauCeti.Analysis.Normed.Order.DualDisjointification
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# The disjoint test criterion for duals of continuous function spaces

Uniform convergence on disjoint tests gives approximation by order intervals.
Weak compactness of the intervals and Grothendieck's approximation lemma then
give weak compactness of the weak closure. Adapted from the Apache-2.0
formalization of Theorem 2.24 in Pascal van den Bosch's thesis.
-/

public section

open Filter Topology Set

namespace TauCeti

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Pointwise order makes the uniform norm solid. -/
instance : HasSolidNorm C(K, ℝ) where
  solid {f g} h := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
    have hx : |f x| ≤ |g x| := h x
    rw [Real.norm_eq_abs]
    exact hx.trans (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g x)

instance : PosSMulMono ℝ C(K, ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := mul_le_mul_of_nonneg_left (hfg x) hc


omit [T2Space K] in
private theorem norm_eq_apply_one (f : OrderedDual C(K, ℝ)) (hf : 0 ≤ f) :
    ‖f‖ = f 1 := by
  refine le_antisymm ?_ ?_
  · refine f.toStrongDual.opNorm_le_bound (OrderedDual.apply_nonneg hf (fun x => zero_le_one))
      fun h => ?_
    have hle : |h| ≤ ‖h‖ • (1 : C(K, ℝ)) := fun x => by
      change |h x| ≤ ‖h‖ * 1
      rw [mul_one, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm _ _
    rw [Real.norm_eq_abs, OrderedDual.toStrongDual_apply]
    calc |f h| ≤ f |h| := by simpa only [abs_of_nonneg hf] using f.abs_apply_le h
      _ ≤ f (‖h‖ • (1 : C(K, ℝ))) := OrderedDual.apply_mono hf hle
      _ = f 1 * ‖h‖ := by rw [map_smul, smul_eq_mul, mul_comm]
  · have h := f.toStrongDual.le_opNorm (1 : C(K, ℝ))
    change ‖f 1‖ ≤ ‖f‖ * ‖(1 : C(K, ℝ))‖ at h
    exact (Real.le_norm_self _).trans (h.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_le _ zero_le_one |>.2 fun x => by simp) (norm_nonneg f)))

omit [T2Space K] in
private theorem exists_disjoint_positive_parts
    (a : ℕ → OrderedDual C(K, ℝ)) {M ε : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) (hε : 0 < ε)
    (hbad : ∀ u : OrderedDual C(K, ℝ), 0 ≤ u → ∃ n, ε < ‖((a n)⁺ - u)⁺‖) :
    ∃ (n : ℕ → ℕ) (d : ℕ → OrderedDual C(K, ℝ)), (∀ k, 0 ≤ d k) ∧
      (∀ k, d k ≤ (a (n k))⁺) ∧ Pairwise (fun i j => d i ⊓ d j = 0) ∧
      ∀ k, ε / 2 ≤ ‖d k‖ := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hstep (k : ℕ) (s : OrderedDual C(K, ℝ)) :
      ∃ n, 0 ≤ s → ε < ‖((a n)⁺ - ((4 : ℝ) ^ k) • s)⁺‖ := by
    by_cases hs : 0 ≤ s
    · obtain ⟨n, hn⟩ := hbad (((4 : ℝ) ^ k) • s) (smul_nonneg (by positivity) hs)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose ix hix using hstep
  let S : ℕ → OrderedDual C(K, ℝ) :=
    fun k => Nat.rec 0 (fun k s => s + (a (ix k s))⁺) k
  let n (k : ℕ) := ix k (S k)
  let g (k : ℕ) := (a (n k))⁺
  have hS (k : ℕ) : S k = ∑ j ∈ Finset.range k, g j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change S k + g k = _
      rw [Finset.sum_range_succ, ih]
  have hg (k : ℕ) : 0 ≤ g k := posPart_nonneg _
  have hgn (k : ℕ) : ‖g k‖ ≤ M :=
    (norm_le_norm_of_le_of_nonneg (sup_le (le_abs_self _) (abs_nonneg _)) (hg k)).trans
      (by rw [norm_abs_eq_norm]; exact hM (n k))
  obtain ⟨T, hT, hTnorm, hle, hdis⟩ := exists_disjoint_geometric_truncations g hM0 hg hgn
  let H (k : ℕ) := ((4 : ℝ) ^ k) • ∑ j ∈ Finset.range k, g j
  let d (k : ℕ) := (g k - H k - T k)⁺
  have hlarge (k : ℕ) : ε < ‖(g k - H k)⁺‖ := by
    have := hix k (S k) (by rw [hS]; exact Finset.sum_nonneg fun j _ => hg j)
    have he : H k = ((4 : ℝ) ^ k) • S k := by rw [hS]
    rw [he]
    exact this
  have htail : Tendsto (fun k : ℕ => 2 * M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (2 * M)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨fun k => n (N + k), fun k => d (N + k), fun k => posPart_nonneg _, fun k => hle _,
    fun i j hij => hdis (fun h => hij (Nat.add_left_cancel h)), fun k => ?_⟩
  let l := N + k
  have h1 : (g l - H l)⁺ ≤ d l + T l :=
    sub_le_iff_le_add.1 (posPart_sub_le_posPart_sub (hT l))
  have h2 := (norm_le_norm_of_le_of_nonneg h1 (posPart_nonneg _)).trans (norm_add_le _ _)
  have h3 := (hTnorm l).trans_lt (hN l (Nat.le_add_right _ _))
  linarith [hlarge l]

omit [T2Space K] in
private theorem uniform_positive_truncation
    (a : ℕ → OrderedDual C(K, ℝ)) {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M)
    (htest : ∀ (v : ℕ → C(K, ℝ)), (∀ m, ‖v m‖ ≤ 1) →
      Pairwise (fun i j => |v i| ⊓ |v j| = 0) →
      ∀ γ > 0, ∀ᶠ m in atTop, ∀ n, |a n (v m)| < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : OrderedDual C(K, ℝ), 0 ≤ u ∧ ∀ n, ‖((a n)⁺ - u)⁺‖ ≤ ε := by
  by_contra hbad
  push Not at hbad
  obtain ⟨n, d, hd, hda, hdis, hnorm⟩ := exists_disjoint_positive_parts a hM hε hbad
  let ψ (k : ℕ) := (d k).toPositiveMap (hd k)
  have hlow (k : ℕ) : ε / 2 ≤ ψ k 1 := by
    rw [OrderedDual.toPositiveMap_apply, ← norm_eq_apply_one _ (hd k)]
    exact hnorm k
  obtain ⟨σ, v, _, hv, hvdis, hval⟩ := exists_disjoint_norming_subsequence ψ
    (fun x => zero_le_one) (half_pos hε) hlow
    (fun N => ⟨Finset.range N, Finset.card_range N, fun i _ j _ hij =>
      OrderedDual.exists_small_split (hd i) (hd j) (hdis hij)⟩)
  have hneg (k : ℕ) : d k ⊓ (a (n k))⁻ = 0 :=
    le_antisymm ((inf_le_inf_right _ (hda k)).trans (posPart_inf_negPart_eq_zero _).le)
      (le_inf (hd k) (negPart_nonneg _))
  choose w hw hcut using fun m => OrderedDual.exists_small_split (hd (σ m))
    (negPart_nonneg _) (hneg (σ m)) (v m) (hv m).1 (ε / 64) (by positivity)
  let p (m : ℕ) := v m - w m
  have hp0 (m : ℕ) : 0 ≤ p m := sub_nonneg.2 (hw m).2
  have hpv (m : ℕ) : p m ≤ v m := sub_le_self _ (hw m).1
  have hpnorm (m : ℕ) : ‖p m‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
    have hpx : 0 ≤ p m x := hp0 m x
    rw [Real.norm_eq_abs, abs_of_nonneg hpx]
    exact ((hpv m).trans (hv m).2) x
  have hpdis : Pairwise fun i j => |p i| ⊓ |p j| = 0 := fun i j hij => by
    change |p i| ⊓ |p j| = 0
    rw [abs_of_nonneg (hp0 i), abs_of_nonneg (hp0 j)]
    exact le_antisymm ((inf_le_inf (hpv i) (hpv j)).trans (hvdis hij).le) (le_inf (hp0 i) (hp0 j))
  obtain ⟨m, hm⟩ := (htest p hpnorm hpdis (ε / 32) (by positivity)).exists
  have h1 := (OrderedDual.le_def.1 (hda (σ m))) (p m) (hp0 m)
  have h2 : d (σ m) (p m) = d (σ m) (v m) - d (σ m) (w m) := map_sub _ _ _
  have h3 := hval m
  change ε / 2 / 8 ≤ d (σ m) (v m) at h3
  have h4 := hcut m
  simp only [OrderedDual.toPositiveMap_apply] at h4
  have h5 : a (n (σ m)) (p m) = (a (n (σ m)))⁺ (p m) - (a (n (σ m)))⁻ (p m) := by
    rw [← OrderedDual.sub_apply, posPart_sub_negPart]
  change d (σ m) (w m) + (a (n (σ m)))⁻ (p m) < ε / 64 at h4
  linarith [(le_abs_self _).trans_lt (hm (n (σ m)))]

/-- Uniform vanishing on disjoint tests in the unit ball gives relative weak compactness. -/
theorem isCompact_closure_weak_of_continuousMap_disjoint_tests
    (b : ℕ → StrongDual ℝ C(K, ℝ)) (B : ℝ) (hB : ∀ n, ‖b n‖ ≤ B)
    (htest : ∀ (v : ℕ → C(K, ℝ)), (∀ m, ‖v m‖ ≤ 1) →
      Pairwise (fun i j => |v i| ⊓ |v j| = 0) →
      ∀ γ > 0, ∀ᶠ m in atTop, ∀ n, |b n (v m)| < γ) :
    IsCompact (closure (toWeakSpace ℝ (StrongDual ℝ C(K, ℝ)) '' range b)) := by
  apply isCompact_closure_toWeakSpace_of_forall_exists_isCompact (𝕜 := ℝ) (A := range b)
  intro ε hε
  let a (n : ℕ) := OrderedDual.ofStrongDual (b n)
  have han (n : ℕ) : ‖a n‖ ≤ B := hB n
  obtain ⟨u, hu, hpos⟩ := uniform_positive_truncation a han htest (half_pos hε)
  obtain ⟨v, hv, hneg⟩ := uniform_positive_truncation (fun n => -a n)
    (fun n => by rw [norm_neg]; exact han n)
    (fun w hw hwd γ hγ => (htest w hw hwd γ hγ).mono fun m hm n => by
      simpa only [OrderedDual.neg_apply, abs_neg, a, OrderedDual.ofStrongDual_apply] using hm n)
    (half_pos hε)
  let W := toWeakSpace ℝ (StrongDual ℝ C(K, ℝ))
  let μ := (u + v).toPositiveMap (add_nonneg hu hv)
  let I := {ν : StrongDual ℝ C(K, ℝ) | ∀ f, |ν f| ≤ μ |f|}
  refine ⟨W ⁻¹' closure (W '' I), ?_, ?_⟩
  · rw [image_preimage_eq _ W.surjective]
    exact isCompact_closure_weak_continuousMapDual_orderInterval μ
  rintro _ ⟨n, rfl⟩
  let p := (a n)⁺ ⊓ u
  let q := (a n)⁻ ⊓ v
  have hp0 : 0 ≤ p := le_inf (posPart_nonneg _) hu
  have hq0 : 0 ≤ q := le_inf (negPart_nonneg _) hv
  have habs : |p - q| ≤ u + v := abs_le'.2 ⟨
    ((sub_le_self _ hq0).trans inf_le_right).trans (le_add_of_nonneg_right hv), by
      rw [neg_sub]
      exact ((sub_le_self _ hp0).trans inf_le_right).trans (le_add_of_nonneg_left hu)⟩
  have hmem : (p - q).toStrongDual ∈ I := by
    intro f
    rw [OrderedDual.toStrongDual_apply, OrderedDual.toPositiveMap_apply]
    exact ((p - q).abs_apply_le f).trans (OrderedDual.le_def.1 habs _ (abs_nonneg _))
  have hmem' : W ((p - q).toStrongDual) ∈ closure (W '' I) :=
    subset_closure (mem_image_of_mem W hmem)
  refine ⟨(p - q).toStrongDual, hmem', ?_⟩
  change ‖a n - (p - q)‖ ≤ ε
  have he : a n - (p - q) = ((a n)⁺ - u)⁺ - ((a n)⁻ - v)⁺ := by
    dsimp only [p, q]
    rw [inf_eq_sub_posPart_sub, inf_eq_sub_posPart_sub]
    conv_lhs => lhs; rw [← posPart_sub_negPart (a n)]
    abel
  rw [he]
  have hn := hneg n
  rw [posPart_neg] at hn
  exact (norm_sub_le _ _).trans ((add_le_add (hpos n) hn).trans_eq (add_halves ε))

omit [T2Space K] in
/-- A weak-star null sequence with relatively weakly compact range is weakly null. -/
private theorem tendsto_of_weakCompact_range
    (b : ℕ → StrongDual ℝ C(K, ℝ)) (hb : ∀ f, Tendsto (fun n => b n f) atTop (𝓝 0))
    (hK : IsCompact (closure (toWeakSpace ℝ (StrongDual ℝ C(K, ℝ)) '' range b))) :
    ∀ φ : StrongDual ℝ (StrongDual ℝ C(K, ℝ)), Tendsto (fun n => φ (b n)) atTop (𝓝 0) := by
  let W := toWeakSpace ℝ (StrongDual ℝ C(K, ℝ))
  have huniq (z : WeakSpace ℝ (StrongDual ℝ C(K, ℝ))) (_ : z ∈ closure (W '' range b))
      (hz : MapClusterPt z atTop (fun n => W (b n))) : z = W 0 := by
    apply W.symm.injective
    refine ContinuousLinearMap.ext fun f => ?_
    have he : Continuous fun y => (W.symm y) f :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (StrongDual ℝ C(K, ℝ)))
        (NormedSpace.inclusionInDoubleDual ℝ C(K, ℝ) f)
    have hcl := hz.tendsto_comp (he.tendsto z)
    have ht : Tendsto (fun n => W.symm (W (b n)) f) atTop (𝓝 0) := by
      simpa only [LinearEquiv.symm_apply_apply] using hb f
    have hz0 := eq_of_nhds_neBot (hcl.neBot.mono (inf_le_inf_left _ ht))
    simpa only [LinearEquiv.symm_apply_apply, zero_apply] using hz0
  have hconv := hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_image_of_mem W (mem_range_self n))) huniq
  intro φ
  simpa only [map_zero] using tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hconv φ

/-- Weak-star null sequences in the dual of `C(K)` that pass the uniform disjoint test
converge weakly to zero. -/
theorem tendsto_weak_of_continuousMap_disjoint_tests
    (b : ℕ → StrongDual ℝ C(K, ℝ)) (B : ℝ) (hB : ∀ n, ‖b n‖ ≤ B)
    (hb : ∀ f, Tendsto (fun n => b n f) atTop (𝓝 0))
    (htest : ∀ (v : ℕ → C(K, ℝ)), (∀ m, ‖v m‖ ≤ 1) →
      Pairwise (fun i j => |v i| ⊓ |v j| = 0) →
      ∀ γ > 0, ∀ᶠ m in atTop, ∀ n, |b n (v m)| < γ) :
    ∀ φ : StrongDual ℝ (StrongDual ℝ C(K, ℝ)), Tendsto (fun n => φ (b n)) atTop (𝓝 0) :=
  tendsto_of_weakCompact_range b hb
    (isCompact_closure_weak_of_continuousMap_disjoint_tests b B hB htest)

end TauCeti
