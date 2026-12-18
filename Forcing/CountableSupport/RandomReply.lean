import CantorFatou
import FiniteCharacter

/-! The liminf operator on measurable labels of successors in a pruning game. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

/-- A reply supplies infinitely many children. The indices can have
gaps, as happens when thinning the successors of a splitting node. -/
set_predicate Reply_d / reply_m (w D f) in M :=
  ⟪(∀ i ∈ w, ∀ q, entry_sat_l(i,q,f) → q ∈ D) ∧
    (∀ i ∈ w, ∀ p q, entry_sat_l(i,p,f) → entry_sat_l(i,q,f) → p = q) ∧
    ∀ n ∈ w, ∃ i ∈ w, n ∈ i ∧ ∃ q, entry_sat_l(i,q,f)⟫

set_predicate Child_d / child_m (w b f J) in M :=
  ⟪∀ i X, entry_sat_l(i,X,J) ↔ i ∈ w ∧ ∃ q, entry_sat_l(i,q,f) ∧ entry_sat_l(q,X,b)⟫

/-- The points for which at most finitely many children escape their labels. -/
set_predicate Risk_d / risk_m (w P b f A) in M :=
  ⟪∃ J, Child_d(w,b,f,J) ∧ liminf_sat_l(w,P,J,A)⟫

end

theoremₛ child (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs b D B) (r : Reply_d M w D f) :
    ∃ J, Child_d M w b f J ∧ ∃ I, card I w ∧ ∀ i X, M.mem i w → ent i X J → M.mem X I := by
  obtainₛ W,u := ⟪w ∪ B⟫
  obtainₛ J,graph,read := ⟪i,X ∈ W | i ∈ w ∧ ∃ q, entry_sat_l(i,q,f) ∧
    entry_sat_l(q,X,b)⟫ using pairs
  have law : Child_d M w b f J := by
    intro i X
    refine (read i X).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨hi,q,iq,qx⟩
    exact ⟨(u i).mpr (.inl hi),(u X).mpr (.inr (fn.output_mem_of_pairMember qx)),hi,q,iq,qx⟩
  have func : M.IsSetFunction pairs J := by
    refine ⟨graph.1,?_⟩
    intro i X Y ix iy
    obtain_dep ⟨hi,p,ip,px⟩ := (law i X).mp ix
    obtain_dep ⟨_,q,iq,qy⟩ := (law i Y).mp iy
    have eq := Z.1.eq_of_same_members p q (r.2.1 i hi p q ip iq)
    subst q
    exact fn.1.2 p X Y px qy
  obtainₛ I,cut := ⟪X ∈ B | ∃ i, entry_sat_l(i,X,J)⟫
  have ran : M.IsRangeOf pairs I J := by
    intro X
    refine (cut X).trans ⟨And.right,?_⟩
    rintro ⟨i,ix⟩
    obtain_dep ⟨_,p,_,px⟩ := (law i X).mp ix
    exact ⟨fn.output_mem_of_pairMember px,i,ix⟩
  obtainₛ T,dom := ⟪i ∈ w | ∃ X, entry_sat_l(i,X,J)⟫
  have size := inc Z (fun i h => ((dom i).mp h).1)
  refine ⟨J,law,I,small_range Z (hw.isOrdinal kp) size func ?_ ran,
    fun i X _ ix => (ran X).mpr ⟨i,ix⟩⟩
  intro i
  refine (dom i).trans ⟨And.right,?_⟩
  rintro ⟨X,ix⟩
  exact ⟨((law i X).mp ix).1,X,ix⟩

theorem occurrence (h : Risk_d M w P b f A) (x : M.Domain) :
    M.mem x A ↔ M.mem x P ∧ ∃ n, M.mem n w ∧ ∀ i, M.mem i w → M.mem n i →
      ∀ q X, ent i q f → ent q X b → M.mem x X := by
  obtain_dep ⟨J,law,lim⟩ := h
  refine (lim x).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨n,hn,ok⟩
    exact ⟨n,hn,fun i hi ni q X iq qx => ok i hi ni X ((law i X).mpr ⟨hi,q,iq,qx⟩)⟩
  rintro ⟨n,hn,ok⟩
  refine ⟨n,hn,?_⟩
  intro i hi ni X ix
  obtain_dep ⟨_,q,iq,qx⟩ := (law i X).mp ix
  exact ok i hi ni q X iq qx

theoremₛ risk (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (fn : M.IsSetFunctionFromTo pairs b D B) (r : Reply_d M w D f) :
    ∃ A, Risk_d M w P b f A ∧ Meas_d pairs w P A ∧
      ∀ k, (∀ p X, ent p X b → Bound_d pairs w P k X) → Bound_d pairs w P k A := by
  obtain_dep ⟨J,law,I,count,range⟩ := child Z hw fn r
  obtain_dep ⟨A,lim⟩ := liminf Z w P J
  obtainₛ L,cut := ⟪X ∈ I | X ∈ B⟫
  have cap := trans Z (inc Z (fun X h => ((cut X).mp h).1)) count
  obtain ⟨m,small⟩ := liminf_meas Z hw py cap (fun i X hi ix => by
    obtain_dep ⟨_,p,_,px⟩ := (law i X).mp ix
    exact (cut X).mpr ⟨range i X hi ix,fn.output_mem_of_pairMember px⟩)
    (fun X h => (alg X).mp ((cut X).mp h).2) lim
  refine ⟨A,⟨J,law,lim⟩,m,?_⟩
  intro k bound
  apply small k
  intro n i hn hi
  obtain_dep ⟨j,hj,nj,q,jq⟩ := r.2.2 n hn
  obtain_dep ⟨X,_,qx⟩ := fn.2.2 q (r.1 j hj q jq)
  obtain_dep ⟨U,V,hU,hV,h⟩ := bound q X qx i hi
  exact ⟨j,hj,nj,X,U,V,(law j X).mpr ⟨hj,q,jq,qx⟩,hU,hV,h⟩

theoremₛ risk_mono (hw : M.IsOmega w) (py : pow P w) (r : Reply_d M w D f)
    (fn : M.IsSetFunctionFromTo pairs b D B) (gn : M.IsSetFunctionFromTo pairs g D B)
    (le : ∀ p X Y, ent p X b → ent p Y g → Almost_d pairs w P X Y)
    (a : Risk_d M w P b f A) (c : Risk_d M w P g f C) :
    Almost_d pairs w P A C := by
  obtain_dep ⟨J,law,I,count,range⟩ := child Z hw gn r
  obtain_dep ⟨F,edge,lim⟩ := a
  have h : Liminf_d M w P J C := by
    obtain_dep ⟨U,u,cl⟩ := c
    intro x
    refine (cl x).trans (and_congr_right fun _ => ?_)
    exact exists_congr fun n => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun Y => imp_congr ((u i Y).trans (law i Y).symm) Iff.rfl
  apply liminf_mono Z hw py count range lim h
  intro i Y hi iy
  obtain_dep ⟨_,p,ip,py'⟩ := (law i Y).mp iy
  obtain_dep ⟨X,_,px⟩ := fn.2.2 p (r.1 i hi p ip)
  exact ⟨X,(edge i X).mpr ⟨hi,p,ip,px⟩,le p X Y px py'⟩

end RandomGame
end InfinitaryCombinatorics.CountableSupport
