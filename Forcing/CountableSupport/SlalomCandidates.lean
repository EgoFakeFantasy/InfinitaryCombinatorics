import SlalomTable
import RequestDensity
import BoundPrediction
import SlalomPrefix

/-! Assembling local answer sets into a single slalom. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

/-- A word covering a predense set of possible answers at one coordinate. -/
set_predicate Possible_d / possible_m (D V H q i k m t) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(t,k,m) ∧
    ∀ r ∈ D, entry_sat_l(r,q,V) → ∃ p ∈ D, entry_sat_l(p,r,V) ∧
      ∃ j x, entry_sat_l(j,x,t) ∧ Bounding.mark_sat_l(H,i,x,p)⟫

private set_predicate RowWord_d / rowWord_m (D V H q h a i t) in M using I :=
  ⟪∃ k m, entry_sat_l(i,k,h) ∧ entry_sat_l(i,m,a) ∧ Possible_d(D,V,H,q,i,k,m,t)⟫
end

/-- Choose the words simultaneously, then take the relation given by
their ranges. This is ground-model choice over the internal omega. -/
theoremₛ assemble (hw : M.IsOmega w) (pos : Positive_d pairs w a)
    (width : Budget_d pairs w h) (space : Space_d pairs w a h W)
    (row : ∀ i k m, Entry_d M i k h → Entry_d M i m a →
      ∃ t, Possible_d pairs D V H q i k m t) :
    Controlled_d M w W D V H q := by
  obtainₛ P,prod := ⟪w × w⟫ using pairs
  obtainₛ Y,pow := ⟪𝒫(P)⟫
  let ρ := ((((((Definable.nilEnv w).push D).push V).push H).push q).push h).push a
  let φ : BinarySchema 6 := {
    code := closedₛ rowWord_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i t : φ.denote ρ i t ↔ RowWord_d pairs D V H q h a i t :=
    readₛ rowWord_sat_l pairs Z.1 ((ρ.push i).push t)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Y) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := width.1.1.2.2 i hi
    obtain_dep ⟨m,hm,im⟩ := pos.1.2.2 i hi
    obtain_dep ⟨t,hit⟩ := row i k m ik im
    have ft := hit.1
    refine ⟨t,(pow t).mpr (typed_sub Z prod ⟨ft.1.1,?_⟩),(rel i t).mpr ⟨k,m,ik,im,hit⟩⟩
    intro j x jx
    exact ⟨(hw.isOrdinal kp).transitive k hk j (ft.input_mem_of_pairMember jx),
      (hw.isOrdinal kp).transitive m hm x (ft.output_mem_of_pairMember jx)⟩)
  obtainₛ g,graph,edge := ⟪i,x ∈ w | ∃ t j, entry_sat_l(i,t,F) ∧ entry_sat_l(j,x,t)⟫
  refine ⟨g,(space g).mpr ⟨graph,?_⟩,?_⟩
  · intro i k m ik im
    obtain_dep ⟨t,_,it⟩ := fn.2.2 i (pos.1.input_mem_of_pairMember im)
    obtain_dep ⟨l,n,il,in',ft,_⟩ := (rel i t).mp (law i t it)
    have lk := width.1.1.1.2 i l k il ik
    have nm := pos.1.1.2 i n m in' im
    subst l
    subst n
    refine ⟨t,ft,?_⟩
    intro x ix
    obtain_dep ⟨s,j,is',jx⟩ := ((edge i x).mp ix).2.2
    exact ⟨j,fn.1.2 i s t is' it ▸ jx⟩
  intro i hi r hr rq
  obtain_dep ⟨t,_,it⟩ := fn.2.2 i hi
  obtain_dep ⟨k,m,_,im,ft,pred⟩ := (rel i t).mp (law i t it)
  obtain_dep ⟨p,hp,pr,j,x,jx,mark⟩ := pred r hr rq
  have hx := (hw.isOrdinal kp).transitive m (pos.1.output_mem_of_pairMember im) x
    (ft.output_mem_of_pairMember jx)
  exact ⟨p,hp,pr,x,(edge i x).mpr ⟨hi,hx,t,j,it,jx⟩,mark⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
