/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.CountableInterpolation
public import TauCeti.MeasureTheory.Function.FunctionNorm

/-!
# Countable interpolation for function norms
-/

public section

namespace TauCeti.FunctionNorm

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The space of a function norm has the countable interpolation property. -/
theorem hasCountableInterpolation (ρ : FunctionNorm μ) : HasCountableInterpolation ρ.space := by
  intro u v hu hv huv
  have huv' (i j : ℕ) : u i ≤ v j :=
    (hu (le_max_left i j)).trans ((huv (max i j)).trans (hv (le_max_right i j)))
  obtain ⟨w, hw⟩ := ρ.exists_between_of_forall_le huv'
  exact ⟨w, fun n ↦ ⟨hw.1 (Set.mem_range_self n), hw.2 (Set.mem_range_self n)⟩⟩

end TauCeti.FunctionNorm
