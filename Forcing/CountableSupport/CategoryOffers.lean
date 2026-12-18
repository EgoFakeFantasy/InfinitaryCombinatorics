import CategoryUnion
import TraceMeeting
import BoundTable

/-! An internal selection against countably many rows of possible decisions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open RowQuotient Bounding
section
variable (M : Structure.{u})

/-- The possible positive decisions under q generate a dense open set. -/
set_predicate LiveRow_d / liveRow_m (S D V H q i) in M :=
  ⟪∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ ∃ r ∈ D, entry_sat_l(r,q,V) ∧ mark_sat_l(H,i,t,r)⟫

private set_predicate OfferedWord_d / offeredWord_m (S D V H q u) in M :=
  ⟪∃ i t, kpair_sat_l(u,i,t) ∧
    (liveRow_sat_l(S,D,V,H,q,i) → ∃ r ∈ D, entry_sat_l(r,q,V) ∧ mark_sat_l(H,i,t,r))⟫
end

/-- Meet the possible decisions of all conditions in a countable hull
with one member of the old nonmeager set. An impossible row contributes
no restriction. It will be ruled out in any generic with a dense code. -/
theoremₛ meet_offers (hw : M.IsOmega w) (small : M.CardinalLessOrEqual pairs N w)
    (pos : ¬ Meager_d M w S X) (D V H : M.Domain) :
    ∃ x, M.mem x X ∧ ∀ q, M.mem q N → ∀ i, M.mem i w → LiveRow_d M S D V H q i →
      ∃ t, M.mem t S ∧ M.MemberSubset t x ∧
        ∃ r, M.mem r D ∧ Entry_d M r q V ∧ Mark_d M H i t r := by
  obtainₛ P,prod := ⟪w × S⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push S).push D).push V).push H
  let φ : BinarySchema 4 := {
    code := closedₛ offeredWord_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q u : φ.denote ρ q u ↔ OfferedWord_d M S D V H q u :=
    readₛ offeredWord_sat_l M Z.1 ((ρ.push q).push u)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,L,fn,graph⟩ := request_graph Z φ ρ N P _ rel
  obtainₛ A,ran := ⟪ranₛ(F)⟫
  have dense R (hr : M.mem R A) : DenseRows_d M w S R := by
    obtain_dep ⟨q,qr⟩ := (ran R).mp hr
    intro i hi s hs
    have use t (ht : M.mem t S) (sub : M.MemberSubset s t)
        (test : LiveRow_d M S D V H q i →
          ∃ r, M.mem r D ∧ Entry_d M r q V ∧ Mark_d M H i t r) :
        ∃ y, M.mem y S ∧ M.MemberSubset s y ∧ Entry_d M i y R := by
      obtain_dep ⟨u,ut⟩ := (pairs).total i t
      exact ⟨t,ht,sub,u,ut,(graph q R qr u).mpr
        ⟨(prod u).mpr ⟨i,hi,t,ht,ut⟩,i,t,ut,test⟩⟩
    by_cases h : LiveRow_d M S D V H q i
    · obtain_dep ⟨t,ht,st,ok⟩ := h s hs
      exact use t ht st (fun _ => ok)
    exact use s hs (fun _ h => h) (fun live => (h live).elim)
  obtain_dep ⟨R,hr,join⟩ := merge_codes Z hw S
    (small_range Z (hw.isOrdinal kp) small fn.1 fn.2.1 ran) dense
  have hit : ∃ x, M.mem x X ∧ Meets_d M w S R x :=
    Classical.byContradiction fun no => pos ⟨R,hr,fun x hx h => no ⟨x,hx,h⟩⟩
  obtain_dep ⟨x,hx,all⟩ := hit
  refine ⟨x,hx,fun q hq i hi live => ?_⟩
  obtain_dep ⟨B,qb⟩ := (fn.2.1 q).mp hq
  obtain_dep ⟨t,ht,⟨u,ut,hu⟩,sub⟩ := join x all B ((ran B).mpr ⟨q,qb⟩) i hi
  obtain_dep ⟨_,j,s,js,test⟩ := (graph q B qb u).mp hu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ut js
  exact ⟨t,ht,sub,test live⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
