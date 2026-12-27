import Formalizations.CHBracket.RowCatalog

/-!
# A limit row has few equivalence classes

Code a thread by the earlier representatives above it. For every cut
one of those representatives is equivalent to the restriction there.
Equality of codes therefore gives the required inequality at all cuts.
This includes the empty limit.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

set_predicate Upper_d / upper_m (E V t p) in S :=
  ⟪∀ d, d ∈ t ↔ d ∈ E ∧ entry_sat_l(p,d,V)⟫

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
variable {γ D V F G : S.Domain}

theorem limit_order (h : P.Row γ D V)
    (g : S.IsRestrictionOf I G P.G γ)
    (lim : Row_limit_d I true P.ω γ F G γ D V)
    {E} (cat : P.Catalog γ E) (p q t : S.Domain) (hp : S.mem p D) (hq : S.mem q D)
    (a : Upper_d (S := S) E V t p) (b : Upper_d (S := S) E V t q) : Entry_d S p q V := by
  have ord := P.it.1.conditions.1.mem (P.index h)
  have O := (P.stable h).1.order
  refine (lim.relation p q).mpr ⟨hp,hq,?_⟩
  intro i R ir x y px qy
  obtain ⟨hi,hr⟩ := (g.2 i R).mp ir
  obtain ⟨B,hb⟩ := (P.it.1.conditions.2.2 i).mp ((P.it.1.relations.2.2 i).mpr ⟨R,hr⟩)
  have r : P.Row i B R := ⟨hb,hr⟩
  have link := P.linked r h (ord.transitive.memberSubset hi)
  obtain ⟨u,hu,e⟩ := link.restrict q hq
  have hy := e.eq P.z.1 qy ▸ hu
  obtain ⟨d,de,db,yd,dy⟩ := cat i B R hi r y hy
  have dd := link.mem d db
  have yd' := (link.order y d hy db).mpr yd
  have qd := O.trans q y d hq (link.mem y hy) dd (link.below q y hq qy) yd'
  have pd := ((a d).mp ((b d).mpr ⟨de,qd⟩)).2
  have py := O.trans p d y hp dd (link.mem y hy) pd ((link.order d y db hy).mpr dy)
  exact link.mono p y x y hp (link.mem y hy) px (self_restrict P.z (link.rows y hy)) py

theorem limit_few (lt : Inaccessible_d I κ) (h : P.Row γ D V) (i : S.mem γ κ)
    (few : P.ShortRows γ) (g : S.IsRestrictionOf I G P.G γ)
    (lim : Row_limit_d I true P.ω γ F G γ D V) : Few_d I κ D V := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨E,size,cat⟩ := P.small_catalog lt h i few
  obtain ⟨X,pow⟩ := ZF.exists_powerSet z E
  let ρ := ((Definable.nilEnv E).push E).push V
  let φ : BinarySchema 2 := {
    code := closedₛ upper_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read t p : φ.denote ρ t p ↔ Upper_d (S := S) E V t p :=
    readₛ upper_sat_l P.z.1 ((ρ.push t).push p) (.bound 3) (.bound 2) (.bound 1) .newest
  refine representatives P.z P.ordinal (SmallSet_d.power P.z lt size pow) φ ρ _ read ?_
    (P.limit_order h g lim cat)
  intro p _
  obtainₛ t, a := ⟪d ∈ E | entry_sat_l(p,d,V)⟫
  exact ⟨t,(pow t).mpr (fun d u => ((a d).mp u).1),a⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
