import Formalizations.UniversalNull.DiagonalEvent

/-! Local coordinate copies on Cantor space. The input bits determining
the rule and the exceptional output bits have independent bounds. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

section
variable (M : Structure.{u})
set_predicate Toggled_d / toggled_m (i x j) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ i ∉ x) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ j ∈ x)⟫

set_predicate Copies_d / copies_m (f r y j u) in M :=
  ⟪∀ x z, entry_sat_l(x,z,f) → CantorMass.agree_sat_l(r,y,x) → (j ∈ z ↔ u ∈ x)⟫

set_predicate LocalBits_d / localBits_m (w P f) in M :=
  ⟪∃ r ∈ w, ∃ d ∈ w, ∀ y ∈ P, ∀ j ∈ w, j ∉ d → ∃ u ∈ w, Copies_d(f,r,y,j,u)⟫

set_predicate Source_d / source_m (w f r d n y j u) in M :=
  ⟪j ∈ n ∧ j ∉ d ∧ u ∈ w ∧ Copies_d(f,r,y,j,u)⟫
end

theoremₛ same_source (eq : CantorMass.Agree_d M r y x)
    (h : Source_d M w f r d n y j u) : Source_d M w f r d n x j u :=
  ⟨h.1,h.2.1,h.2.2.1,fun a b ab xa => h.2.2.2 a b ab (link eq xa)⟩

include Z in
theoremₛ toggle (py : pow P w) (hx : M.mem x P) (hi : M.mem i w) :
    ∃ y, M.mem y P ∧ ¬ (M.mem i x ↔ M.mem i y) ∧
      ∀ j, j ≠ i → (M.mem j x ↔ M.mem j y) := by
  obtainₛ y,cut := ⟪j ∈ w | toggled_sat_l(i,x,j)⟫
  refine ⟨y,(py y).mpr (fun _ h => ((cut _).mp h).1),?_,?_⟩
  · intro eq
    by_cases ix : M.mem i x
    · exact (((cut i).mp (eq.mp ix)).2).elim (fun h => h.2 ix) (fun h => h.1 rfl)
    exact ix (eq.mpr ((cut i).mpr ⟨hi,.inl ⟨rfl,ix⟩⟩))
  intro j ne
  exact ⟨fun h => (cut j).mpr ⟨(py x).mp hx j h,.inr ⟨ne,h⟩⟩,
    fun h => ((cut j).mp h).2.elim (fun t => (ne t.1).elim) And.right⟩

variable (py : pow P w) (both : Twin_d pairs w P f g) (hy : M.mem y P)
  (back : Modulus_d M g d r) (ahead : Modulus_d M f m n)
include py both hy

theoremₛ source_bounded (h : Source_d M w f r d n y j u) (rm : M.MemberSubset r m)
    (ahead : Modulus_d M f m n) : M.mem u m := by
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨t,ht,change,same⟩ := toggle Z py hy h.2.2.1
  have eq : CantorMass.Agree_d M m y t := fun i hi => same i (fun e => out (e ▸ hi))
  obtain_dep ⟨x,_,yx⟩ := both.1.2.2 y hy
  obtain_dep ⟨z,_,tz⟩ := both.1.2.2 t ht
  exact change ((h.2.2.2 y x yx (agree_self r y)).symm.trans
    ((ahead y x t z yx tz eq j h.1).trans (h.2.2.2 t z tz (trim rm eq))))

include back

theoremₛ vary_source (nw : M.MemberSubset n w) (h : Source_d M w f r d n y j u) :
    ∃ t, M.mem t P ∧ CantorMass.Agree_d M r y t ∧ ¬ (M.mem u y ↔ M.mem u t) ∧
      ∀ i v, Source_d M w f r d n y i v → i ≠ j → (M.mem v y ↔ M.mem v t) := by
  obtain_dep ⟨x,hx,yx⟩ := both.1.2.2 y hy
  obtain_dep ⟨z,hz,change,same⟩ := toggle Z py hx (nw j h.1)
  obtain_dep ⟨t,ht,zt⟩ := both.2.1.2.2 z hz
  have xz : CantorMass.Agree_d M d x z := fun i hi => same i (fun e => h.2.1 (e ▸ hi))
  have yt := back x y z t ((both.2.2.1 y x).mp yx) zt xz
  have tz := (both.2.2.1 t z).mpr zt
  refine ⟨t,ht,yt,fun eq => change ((h.2.2.2 y x yx (agree_self r y)).trans
    (eq.trans (h.2.2.2 t z tz yt).symm)),?_⟩
  intro i v s ne
  exact (s.2.2.2 y x yx (agree_self r y)).symm.trans ((same i ne).trans (s.2.2.2 t z tz yt))

theoremₛ source_free (nw : M.MemberSubset n w) (h : Source_d M w f r d n y j u) :
    ¬ M.mem u r := by
  obtain_dep ⟨_,_,eq,change,_⟩ := vary_source Z py both hy back nw h
  exact fun ur => change (eq u ur)

theoremₛ source_injective (nw : M.MemberSubset n w)
    (h : Source_d M w f r d n y j u) (l : Source_d M w f r d n y i u) : i = j := by
  obtain_dep ⟨_,_,_,change,same⟩ := vary_source Z py both hy back nw h
  exact Classical.byContradiction fun ne => change (same i u l ne)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
