import Formalizations.UniversalNull.LaneCopy

/-! Write an independent output word into the input bits that were copied.
The selector prefix stays unchanged, so the copied positions are recoverable. -/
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

variable (M : Structure.{u}) in
set_predicate Overwrite_d / overwrite_m (w f r d n m y z c) in M :=
  ⟪c ⊆ m ∧ ∀ u ∈ m,
    (∀ j, source_sat_l(w,f,r,d,n,y,j,u) → (u ∈ c ↔ j ∈ z)) ∧
    ((¬ ∃ j, source_sat_l(w,f,r,d,n,y,j,u)) → (u ∈ c ↔ u ∈ y))⟫

variable (py : pow P w) (both : Twin_d pairs w P f g)
    (nw : M.MemberSubset n w) (rm : M.MemberSubset r m) (back : Modulus_d M g d r)
    (ahead : Modulus_d M f m n)

include py both nw back

theoremₛ overwrite (hy : M.mem y P) (m z : M.Domain) :
    ∃ c, Overwrite_d M w f r d n m y z c := by
  obtainₛ c,cut := ⟪u ∈ m | (∃ j, source_sat_l(w,f,r,d,n,y,j,u) ∧ j ∈ z) ∨
    ((¬ ∃ j, source_sat_l(w,f,r,d,n,y,j,u)) ∧ u ∈ y)⟫
  refine ⟨c,fun _ h => ((cut _).mp h).1,?_⟩
  intro u hu
  constructor
  · intro j h
    refine ⟨?_,fun hz => (cut u).mpr ⟨hu,.inl ⟨j,h,hz⟩⟩⟩
    intro hc
    rcases ((cut u).mp hc).2 with ⟨i,s,iz⟩ | ⟨bad,_⟩
    · exact source_injective Z py both hy back nw h s ▸ iz
    exact (bad ⟨j,h⟩).elim
  intro none
  refine ⟨?_,fun uy => (cut u).mpr ⟨hu,.inr ⟨none,uy⟩⟩⟩
  intro hc
  rcases ((cut u).mp hc).2 with ⟨j,h,_⟩ | ⟨_,uy⟩
  · exact (none ⟨j,h⟩).elim
  exact uy

include rm

theoremₛ kept_prefix (hy : M.mem y P) (ov : Overwrite_d M w f r d n m y z c) :
    CantorMass.Agree_d M r c y := by
  intro u hu
  apply (ov.2 u (rm u hu)).2
  rintro ⟨j,h⟩
  exact source_free Z py both hy back nw h hu

variable {y' z' x' : M.Domain}
theoremₛ recover_input (hy : M.mem y P) (hy' : M.mem y' P) (ym : M.MemberSubset y m)
    (ym' : M.MemberSubset y' m) (yx : ent y x f) (yx' : ent y' x' f)
    (eq : CantorMass.Agree_d M n x x')
    (ov : Overwrite_d M w f r d n m y z c) (ov' : Overwrite_d M w f r d n m y' z' c) :
    y = y' := by
  have yy := link (flip (kept_prefix Z py both nw rm back hy ov))
    (kept_prefix Z py both nw rm back hy' ov')
  apply Z.1.eq_of_same_members
  intro u
  by_cases hu : M.mem u m
  · by_cases yes : ∃ j, Source_d M w f r d n y j u
    · obtain_dep ⟨j,h⟩ := yes
      exact (h.2.2.2 y x yx (agree_self r y)).symm.trans
        ((eq j h.1).trans (h.2.2.2 y' x' yx' yy))
    exact ((ov.2 u hu).2 yes).symm.trans ((ov'.2 u hu).2
      (fun ⟨j,h⟩ => yes ⟨j,same_source (flip yy) h⟩))
  exact ⟨fun h => (hu (ym u h)).elim,fun h => (hu (ym' u h)).elim⟩

omit back in
include ahead in
theoremₛ recover_word (hy : M.mem y P)
    (law : ∀ j, M.mem j w → ¬ M.mem j d → ∃ u, M.mem u w ∧ Copies_d M f r y j u)
    (zn : M.MemberSubset z n) (zn' : M.MemberSubset z' n) (eq : CantorMass.Agree_d M d z z')
    (ov : Overwrite_d M w f r d n m y z c) (ov' : Overwrite_d M w f r d n m y z' c) :
    z = z' := by
  apply Z.1.eq_of_same_members
  intro j
  by_cases jn : M.mem j n
  · by_cases jd : M.mem j d
    · exact eq j jd
    obtain_dep ⟨u,hu,copy⟩ := law j (nw j jn) jd
    have h : Source_d M w f r d n y j u := ⟨jn,jd,hu,copy⟩
    have um := source_bounded Z py both hy h rm ahead
    exact ((ov.2 u um).1 j h).symm.trans ((ov'.2 u um).1 j h)
  exact ⟨fun h => (jn (zn j h)).elim,fun h => (jn (zn' j h)).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
