import Formalizations.UniversalNull.SmallFamilies

/-! Compare the upper minimum with the library's uniformity number.
In particular the universal minimum is at least aleph two.
The proof uses the two internal Hartogs numbers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "pairs" => kpair_interpretation_l M (And.left Z)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))

variable (J : kpair_convention_l.Interpretation M) in
set_predicate PositiveSize_d / positiveSize_m (w P a) in M using J :=
  ⟪∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,a) ∧ CantorMass.positive_sat_l(w,P,X)⟫

theoremₛ positive_minimum {w P} (hw : M.IsOmega w) (hp : M.IsPowerSetOf P w) :
    ∃ n, CantorMass.Non_d pairs w P n := by
  obtain_dep ⟨c,hc⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨f,g⟩ := hc.2.symm (ZFC.models_zf_l Z) pairs
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : UnarySchema 2 := {code := closedₛ positiveSize_m (.bound 2) (.bound 1) .newest}
  have read i : φ.denote ρ i ↔ PositiveSize_d pairs w P i :=
    readₛ positiveSize_sat_l pairs Z.1 (ρ.push i) (.bound 2) (.bound 1) .newest
  exact Characteristics.least_size Z (W := CantorMass.Positive_d pairs w P)
    φ ρ read hc.1.1 ⟨P,⟨f,g.1⟩,(CantorMass.positive_iff Z).mpr
      ⟨fun _ k => k,CantorMass.proper Z hw hp⟩⟩

variable (V : StandardWorld.{u})

theorem StandardWorld.non_bound {b n} (m : V.hasMeasure cantorHaar)
    (hi : V.addsAt V.nullForAll b) (g : CantorMass.Non_d V.pairing V.w V.P n) :
    V.model.MemberSubset b n := by
  rcases KP.ordinal_trichotomy_l V.kp hi.1.1 g.1.1 with e|l|l
  · exact e ▸ fun _ k => k
  · exact g.1.1.transitive.memberSubset l
  obtain ⟨X,d,p⟩ := g.2.1
  have a := V.small_null hi l p.1 d cantorHaar inferInstance fairLaw.diffuse m
  exact (((CantorMass.positive_iff V.zfc).mp p).2
    ((V.library_null X).mpr ⟨p.1,a⟩)).elim

theorem StandardWorld.aleph_two_le {κ δ a b}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ)
    (lo : V.addsAt V.haarNull a) (hi : V.addsAt V.nullForAll b) (l : V.model.mem a b) :
    V.model.MemberSubset δ b := by
  rcases KP.ordinal_trichotomy_l V.kp two.1 hi.1.1 with e|h|h
  · exact e ▸ fun _ k => k
  · exact hi.1.1.transitive.memberSubset h
  obtain ⟨F,d,k⟩ := hi.2.1
  have size := CantorMass.trans V.zfc ((two.2 _ hi.1.1).mp h)
    (CantorMass.inc V.zfc (V.aleph_one_le one lo))
  exact (hi.2.2 _ l F (CantorMass.trans V.zfc d size) k).elim

theorem StandardWorld.aleph_one_closed {κ a b}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (lo : V.addsAt V.haarNull a) (hi : V.addsAt V.nullForAll b) (l : V.model.mem a b)
    {F} (d : V.atMost F κ)
    (h : ∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) :
    V.nullForAll (V.unionOf F) :=
  hi.closure l (CantorMass.trans V.zfc d (CantorMass.inc V.zfc (V.aleph_one_le one lo))) h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
