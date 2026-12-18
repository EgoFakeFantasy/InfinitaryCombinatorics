import EDHandles
import CenteredPieces

/-! The stem alone gives a countable centered cover independently of the auxiliary colours or the number of side indices. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (M : Structure.{u}) in
set_predicate StemAt_d / stemAt_m (s p) in M :=
  ⟪∃ v c, Matrix.triple_sat_l(p,s,v,c)⟫

theoremₛ centered (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (ed : Ed_d M D P Q) (hc : M.mem c θ) :
    Centered.Sigma_d pairs w P Q := by
  obtain_dep ⟨S,stems⟩ := ZF.fseq_space_exists_l pairs zf hw w
  have sc := ZF.countable_fseq_l pairs zf hw (reflexive_size Z w) stems
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := {code := closedₛ stemAt_m (.bound 1) .newest}
  have rel s p : φ.denote ρ s p ↔ StemAt_d M s p :=
    readₛ stemAt_sat_l M Z.1 ((ρ.push s).push p) (.bound 1) .newest
  obtain_dep ⟨_,_,f,fn,law⟩ := ZF.fiber_function_l pairs zf φ ρ S P
  obtainₛ F,fr := ⟪ranₛ(f)⟫
  refine ⟨F,small_range Z (hw.isOrdinal kp) sc fn.1 fn.2.1 fr,?_,?_⟩
  · intro p hp
    obtain_dep ⟨s,v,a,_,tag,hs,_⟩ := unpack Z ps hp
    obtain_dep ⟨L,_,e⟩ := fn.2.2 s ((stems s).mpr hs)
    exact ⟨p,hp,(pre ed).1 p hp,L,(fr L).mpr ⟨s,e⟩,
      (((law s L).mp e).2 p).mpr ⟨hp,(rel s p).mpr ⟨v,a,tag⟩⟩⟩
  intro L hl
  obtain_dep ⟨s,e⟩ := (fr L).mp hl
  obtain ⟨hs,all⟩ := (law s L).mp e
  have sub : M.MemberSubset L P := fun p hp => ((all p).mp hp).1
  refine ⟨sub,fun X xl fx => merge Z hw ps ed ((stems s).mp hs) hc
    (fun p hp => sub p (xl p hp)) fx ?_⟩
  intro p hp
  obtain_dep ⟨_,_,tag⟩ := (rel s p).mp ((all p).mp (xl p hp)).2
  exact own D tag

theoremₛ linked (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (ed : Ed_d M D P Q) : Matrix.Linked_d pairs w P Q := by
  obtain_dep ⟨S,stems⟩ := ZF.fseq_space_exists_l pairs zf hw w
  obtain_dep ⟨g,gn,inj⟩ := ZF.countable_fseq_l pairs zf hw (reflexive_size Z w) stems
  obtainₛ f,fn,law :=
    ⟪p ∈ P ↦ n ∈ w | ∃ s, StemAt_d(s,p) ∧ entry_sat_l(s,n,g)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨s,v,c,_,tag,hs,_⟩ := unpack Z ps hp
    obtain_dep ⟨n,_,sn⟩ := gn.2.2 s ((stems s).mpr hs)
    exact ⟨n,s,⟨v,c,tag⟩,sn⟩
  case unique =>
    rintro p _ n m ⟨s,⟨_,_,tag⟩,sn⟩ ⟨t,⟨_,_,tg⟩,tm⟩
    have eq := (Matrix.triple_unique tag tg).1
    subst t
    exact gn.1.2 s n m sn tm
  case bound =>
    rintro _ _ _ ⟨_,_,sn⟩
    exact gn.output_mem_of_pairMember sn
  refine ⟨f,fn,?_⟩
  intro x hx p hp n _ xn pn
  obtain_dep ⟨_,s,⟨_,_,tx⟩,sn⟩ := (law x n).mp xn
  obtain_dep ⟨_,t,⟨_,_,tp⟩,tn⟩ := (law p n).mp pn
  have eq := inj s t n sn tn
  subst t
  obtain_dep ⟨q,hq,qx,qp⟩ := join Z hw ps ed hx hp tx (own D tp)
  exact ⟨q,⟨hq,Matrix.nz Z hq,qx⟩,qp⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
