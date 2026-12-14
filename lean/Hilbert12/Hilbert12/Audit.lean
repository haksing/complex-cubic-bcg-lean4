/-
Gate-A specification bindings and kernel dependencies for all seven sections.
-/
module

public import Hilbert12.Spec
public import Hilbert12.CoreSpec
public import Hilbert12.Proofs

@[expose] public section

namespace Hilbert12.Audit

/-! ## I. Non-cyclotomic exclusion and benchmark arithmetic -/

theorem audit_I1_SquareClassObstruction :
    Hilbert12.Spec.Spec_I1_SquareClassObstruction :=
  Hilbert12.NonCyclotomic.proof_I1_SquareClassObstruction
#print axioms audit_I1_SquareClassObstruction

theorem audit_I2_AbelianCompositumExclusion :
    Hilbert12.Spec.Spec_I2_AbelianCompositumExclusion :=
  Hilbert12.NonCyclotomic.proof_I2_AbelianCompositumExclusion
#print axioms audit_I2_AbelianCompositumExclusion

theorem audit_I3_CyclotomicFieldExclusion :
    Hilbert12.Spec.Spec_I3_CyclotomicFieldExclusion :=
  Hilbert12.NonCyclotomic.proof_I3_CyclotomicFieldExclusion
#print axioms audit_I3_CyclotomicFieldExclusion

theorem audit_I4_Delta23NonVacuityWitness :
    Hilbert12.Spec.Spec_I4_Delta23NonVacuityWitness :=
  Hilbert12.NonCyclotomic.proof_I4_Delta23NonVacuityWitness
#print axioms audit_I4_Delta23NonVacuityWitness

theorem audit_I5_RadicalCandidate931 :
    Hilbert12.Spec.Spec_I5_RadicalCandidate931 :=
  Hilbert12.NonCyclotomic.proof_I5_RadicalCandidate931
#print axioms audit_I5_RadicalCandidate931

/-! ## II. Simultaneous smoothing and Kummer phases -/

theorem audit_II1_SimultaneousSmoothingQuotient :
    Hilbert12.Spec.Spec_II1_SimultaneousSmoothingQuotient :=
  Hilbert12.Smoothing.proof_II1_SimultaneousSmoothingQuotient
#print axioms audit_II1_SimultaneousSmoothingQuotient

theorem audit_II2_EqualNormDifferenceQuotient :
    Hilbert12.Spec.Spec_II2_EqualNormDifferenceQuotient :=
  Hilbert12.Smoothing.proof_II2_EqualNormDifferenceQuotient
#print axioms audit_II2_EqualNormDifferenceQuotient

theorem audit_II3_OddTupleRootOfUnityRigidity :
    Hilbert12.Spec.Spec_II3_OddTupleRootOfUnityRigidity :=
  Hilbert12.Smoothing.proof_II3_OddTupleRootOfUnityRigidity
#print axioms audit_II3_OddTupleRootOfUnityRigidity

theorem audit_II4_SameRationalPrimeExchange :
    Hilbert12.Spec.Spec_II4_SameRationalPrimeExchange :=
  Hilbert12.Smoothing.proof_II4_SameRationalPrimeExchange
#print axioms audit_II4_SameRationalPrimeExchange

theorem audit_II5_C6PhaseCohomologyAndMod61 :
    Hilbert12.Spec.Spec_II5_C6PhaseCohomologyAndMod61 :=
  Hilbert12.Smoothing.proof_II5_C6PhaseCohomologyAndMod61
#print axioms audit_II5_C6PhaseCohomologyAndMod61

/-! ## III. Bernoulli polynomials and cochains -/

theorem audit_III1_B33CoreIdentities :
    Hilbert12.Spec.Spec_III1_B33CoreIdentities :=
  Hilbert12.Bernoulli.proof_III1_B33CoreIdentities
#print axioms audit_III1_B33CoreIdentities

theorem audit_III2_B33GeneralDistribution :
    Hilbert12.Spec.Spec_III2_B33GeneralDistribution :=
  Hilbert12.Bernoulli.proof_III2_B33GeneralDistribution
#print axioms audit_III2_B33GeneralDistribution

theorem audit_III3_FelderVarchenkoModularity :
    Hilbert12.Spec.Spec_III3_FelderVarchenkoModularity :=
  Hilbert12.Bernoulli.proof_III3_FelderVarchenkoModularity
#print axioms audit_III3_FelderVarchenkoModularity

theorem audit_III4_CochainSmoothingAndRationalSigns :
    Hilbert12.Spec.Spec_III4_CochainSmoothingAndRationalSigns :=
  Hilbert12.Bernoulli.proof_III4_CochainSmoothingAndRationalSigns
#print axioms audit_III4_CochainSmoothingAndRationalSigns

/-! ## IV. Kronecker rigidity -/

theorem audit_IV1_TwoPlaceNonAbelianRigidity :
    Hilbert12.Spec.Spec_IV1_TwoPlaceNonAbelianRigidity :=
  Hilbert12.KroneckerRigidity.proof_IV1_TwoPlaceNonAbelianRigidity
#print axioms audit_IV1_TwoPlaceNonAbelianRigidity

theorem audit_IV2_SingleComplexPlaceAbelianRigidity :
    Hilbert12.Spec.Spec_IV2_SingleComplexPlaceAbelianRigidity :=
  Hilbert12.KroneckerRigidity.proof_IV2_SingleComplexPlaceAbelianRigidity
#print axioms audit_IV2_SingleComplexPlaceAbelianRigidity

theorem audit_IV3_QuadraticTraceRigidity :
    Hilbert12.Spec.Spec_IV3_QuadraticTraceRigidity :=
  Hilbert12.KroneckerRigidity.proof_IV3_QuadraticTraceRigidity
#print axioms audit_IV3_QuadraticTraceRigidity

/-! ## V. Gate-B obstructions -/

theorem audit_V1_MetabelianCommutatorAnd12Conjugates :
    Hilbert12.Spec.Spec_V1_MetabelianCommutatorAnd12Conjugates :=
  Hilbert12.GateBObstructions.proof_V1_MetabelianCommutatorAnd12Conjugates
#print axioms audit_V1_MetabelianCommutatorAnd12Conjugates

theorem audit_V2_DE005NormAnnihilationAndTensorDet :
    Hilbert12.Spec.Spec_V2_DE005NormAnnihilationAndTensorDet :=
  Hilbert12.GateBObstructions.proof_V2_DE005NormAnnihilationAndTensorDet
#print axioms audit_V2_DE005NormAnnihilationAndTensorDet

theorem audit_V3_ToricCorankAnd931SmithTorsion :
    Hilbert12.Spec.Spec_V3_ToricCorankAnd931SmithTorsion :=
  Hilbert12.GateBObstructions.proof_V3_ToricCorankAnd931SmithTorsion
#print axioms audit_V3_ToricCorankAnd931SmithTorsion

theorem audit_V4_FourierGerbeWindingAndShiftBoundary :
    Hilbert12.Spec.Spec_V4_FourierGerbeWindingAndShiftBoundary :=
  Hilbert12.GateBObstructions.proof_V4_FourierGerbeWindingAndShiftBoundary
#print axioms audit_V4_FourierGerbeWindingAndShiftBoundary

/-! ## VI. Resultants, eliminants and fourth-power traces -/

theorem audit_VI1_D931ResultantFactorizationAndMod181 :
    Hilbert12.Spec.Spec_VI1_D931ResultantFactorizationAndMod181 :=
  Hilbert12.EliminationCerts.proof_VI1_D931ResultantFactorizationAndMod181
#print axioms audit_VI1_D931ResultantFactorizationAndMod181

theorem audit_VI2_D243EliminantMod61GcdAndSylvester :
    Hilbert12.Spec.Spec_VI2_D243EliminantMod61GcdAndSylvester :=
  Hilbert12.EliminationCerts.proof_VI2_D243EliminantMod61GcdAndSylvester
#print axioms audit_VI2_D243EliminantMod61GcdAndSylvester

theorem audit_VI3_D23TraceFourthPowerReduction :
    Hilbert12.Spec.Spec_VI3_D23TraceFourthPowerReduction :=
  Hilbert12.EliminationCerts.proof_VI3_D23TraceFourthPowerReduction
#print axioms audit_VI3_D23TraceFourthPowerReduction

/-! ## VII. General dyadic, valuation, reciprocity, and phase-extension machinery -/

theorem audit_VII1_GeneralDyadicUltrametricAndSpan :
    Hilbert12.Spec.Spec_VII1 :=
  Hilbert12.Phase7.dyadic
#print axioms audit_VII1_GeneralDyadicUltrametricAndSpan

theorem audit_VII2_SimultaneousValuationPotential :
    Hilbert12.Spec.Spec_VII2 :=
  Hilbert12.Phase7.potential
#print axioms audit_VII2_SimultaneousValuationPotential

theorem audit_VII3_OptimalSmoothingIdealCriterion :
    Hilbert12.Spec.Spec_VII3 :=
  Hilbert12.Phase7.optimal
#print axioms audit_VII3_OptimalSmoothingIdealCriterion

theorem audit_VII4_FrobeniusComplementGeneration :
    Hilbert12.Spec.Spec_VII4 :=
  Hilbert12.Phase7.frobenius
#print axioms audit_VII4_FrobeniusComplementGeneration

theorem audit_VII5_FixedPointCommutatorIntersection :
    Hilbert12.Spec.Spec_VII5 :=
  Hilbert12.Phase7.intersection
#print axioms audit_VII5_FixedPointCommutatorIntersection

theorem audit_VII6_SymmetricPhaseExtensionAndSplitting :
    Hilbert12.Spec.Spec_VII6 :=
  Hilbert12.Phase7.phase
#print axioms audit_VII6_SymmetricPhaseExtensionAndSplitting

theorem audit_VII7_InverseCyclotomicTwistDistribution :
    Hilbert12.Spec.Spec_VII7 :=
  Hilbert12.Phase7.inverseTwist
#print axioms audit_VII7_InverseCyclotomicTwistDistribution

/-! ## VIII. Core proof chain (§4–§7.1) and conditional master theorem -/

theorem audit_VIII_A1_PrimarySupport :
    Hilbert12.Spec_VIII_A1_PrimarySupport :=
  Hilbert12.spec_VIII_A1
#print axioms audit_VIII_A1_PrimarySupport

theorem audit_VIII_A2_ReciprocalConstancy :
    Hilbert12.Spec_VIII_A2_ReciprocalConstancy :=
  Hilbert12.spec_VIII_A2
#print axioms audit_VIII_A2_ReciprocalConstancy

theorem audit_VIII_A3_ScaledTraceConvolution :
    Hilbert12.Spec_VIII_A3_ScaledTraceConvolution :=
  Hilbert12.spec_VIII_A3
#print axioms audit_VIII_A3_ScaledTraceConvolution

theorem audit_VIII_B1_ExtremalDescent :
    Hilbert12.Spec_VIII_B1_ExtremalDescent :=
  Hilbert12.spec_VIII_B1
#print axioms audit_VIII_B1_ExtremalDescent

theorem audit_VIII_B2_DyadicToQAndRemoveK2 :
    Hilbert12.Spec_VIII_B2_DyadicToQAndRemoveK2 :=
  Hilbert12.spec_VIII_B2
#print axioms audit_VIII_B2_DyadicToQAndRemoveK2

theorem audit_VIII_B3_LocalTranslation :
    Hilbert12.Spec_VIII_B3_LocalTranslation :=
  Hilbert12.spec_VIII_B3
#print axioms audit_VIII_B3_LocalTranslation

theorem audit_VIII_C1_GaussAlgebraicity :
    Hilbert12.Spec_VIII_C1_GaussAlgebraicity :=
  Hilbert12.spec_VIII_C1_GaussAlgebraicity
#print axioms audit_VIII_C1_GaussAlgebraicity

theorem audit_VIII_C2_Theorem5_4 :
    Hilbert12.Spec_VIII_C2_Theorem5_4 :=
  Hilbert12.spec_VIII_C2_Theorem5_4
#print axioms audit_VIII_C2_Theorem5_4

theorem audit_VIII_D1_ArtinReciprocity :
    Hilbert12.Spec_VIII_D1_ArtinReciprocity :=
  Hilbert12.spec_VIII_D1_ArtinReciprocity
#print axioms audit_VIII_D1_ArtinReciprocity

theorem audit_VIII_D2_GlobalUnitness :
    Hilbert12.Spec_VIII_D2_GlobalUnitness :=
  Hilbert12.spec_VIII_D2_GlobalUnitness
#print axioms audit_VIII_D2_GlobalUnitness

theorem audit_VIII_E1_AbelianTowerGeneration :
    Hilbert12.Spec_VIII_E1_AbelianTowerGeneration :=
  Hilbert12.spec_VIII_E1_abelianTowerGeneration
#print axioms audit_VIII_E1_AbelianTowerGeneration

theorem audit_VIII_E2_MasterTheorem1_1 :
    Hilbert12.Spec_VIII_E2_MasterTheorem1_1 :=
  Hilbert12.spec_VIII_E2_MasterTheorem1_1
#print axioms audit_VIII_E2_MasterTheorem1_1

/-! ## IX. Primitive cylinder, matched products, and residue trace (§2.3–§3.2) -/

theorem audit_IX_1_PrimitiveCylinder :
    Hilbert12.Spec_IX_1_PrimitiveCylinder :=
  Hilbert12.spec_IX_1_PrimitiveCylinder
#print axioms audit_IX_1_PrimitiveCylinder

theorem audit_IX_2_MatchedProducts :
    Hilbert12.Spec_IX_2_MatchedProducts :=
  Hilbert12.spec_IX_2_MatchedProducts
#print axioms audit_IX_2_MatchedProducts

theorem audit_IX_3_SheetCorrection :
    Hilbert12.Spec_IX_3_SheetCorrection :=
  Hilbert12.spec_IX_3_SheetCorrection
#print axioms audit_IX_3_SheetCorrection

theorem audit_IX_4_OddSectionAndIncrements :
    Hilbert12.Spec_IX_4_OddSectionAndIncrements :=
  Hilbert12.spec_IX_4_OddSectionAndIncrements
#print axioms audit_IX_4_OddSectionAndIncrements

theorem audit_IX_5_ResidueTraceBridge :
    Hilbert12.Spec_IX_5_ResidueTraceBridge :=
  Hilbert12.spec_IX_5_ResidueTraceBridge
#print axioms audit_IX_5_ResidueTraceBridge

end Hilbert12.Audit

end
