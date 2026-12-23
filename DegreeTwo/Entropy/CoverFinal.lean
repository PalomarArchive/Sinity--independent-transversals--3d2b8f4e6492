module

public import DegreeTwo.Entropy.Final
public import DegreeTwo.Entropy.CoverHubs
public import DegreeTwo.Entropy.CoverOne
public import DegreeTwo.Entropy.Checks.Certs

@[expose] public section

/-! # The finite inequalities, and the bound for every number of rows -/

namespace DegreeTwo.Entropy

/-- The finite inequalities hold for every good layout. -/
theorem finiteChecks : FiniteChecks := fun _ _ _ _ _ hL =>
  ⟨hub_ok kernelCerts hL, one_ok kernelCerts hL⟩

/-- The strict bound for reduced graphs with at least thirteen rows. -/
theorem largeStrict : LargeStrict := largeStrict_of_finite finiteChecks

/-- The bound for every number of rows. -/
theorem mainBound : MainBound := mainBound_of_finite finiteChecks

end DegreeTwo.Entropy
