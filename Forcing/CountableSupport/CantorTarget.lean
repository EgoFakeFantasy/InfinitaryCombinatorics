import CantorSchedules

/-! The limsup and slalom maps for the reduction to null sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

set_predicate Late_d / late_m (w E f n x) in M :=
  ⟪∃ i ∈ w, i ∉ n ∧ ∃ j k, entry_sat_l(i,j,f) ∧
    Formula.satisfies_isSuccessor_iff(k,i) ∧ vacant_sat_l(E,k,j,x)⟫

set_predicate Target_d / target_m (w P E f Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ P ∧ ∀ n ∈ w, Late_d(w,E,f,n,x)⟫
end

/-- A real f selects one cell at each position. The limsup is null
by the geometric estimate with no independence assumption. -/
theoremₛ target (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (ff : M.IsSetFunctionFromTo pairs f w w) :
    ∃ Y, Null_d pairs w P Y ∧ Target_d M w P E f Y := by
  obtainₛ Y,cut := ⟪x ∈ P | ∀ n ∈ w, late_sat_l(w,E,f,n,x)⟫
  obtainₛ Q,q := ⟪𝒫(P)⟫
  obtainₛ G,fn,read := ⟪i ∈ w ↦ A ∈ Q | ∃ j k, entry_sat_l(i,j,f) ∧
    Formula.satisfies_isSuccessor_iff(k,i) ∧ cell_sat_l(P,E,k,j,A)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,_,ij⟩ := ff.2.2 i hi
    obtain_dep ⟨k,r,_⟩ := hw.1.2 i hi
    obtain_dep ⟨A,a⟩ := cell Z P E k j
    exact ⟨A,j,k,ij,r,a⟩
  case unique =>
    rintro i _ A B ⟨j,k,ij,r,a⟩ ⟨l,m,il,t,b⟩
    have eq := ff.1.2 i j l ij il
    have eq' := r.eq Z.1 t
    subst l m
    exact Z.1.eq_of_same_members A B (fun x => (a x).trans (b x).symm)
  case bound =>
    rintro i A _ ⟨_,_,_,_,a⟩
    exact (q A).mpr (fun x hx => ((a x).mp hx).1)
  refine ⟨Y,?_,cut⟩
  have row i A (ia : ent i A G) : Clopen_d M w P A ∧
      ∀ k, M.SuccessorOf k i → Tiny_d pairs w k A := by
    obtain_dep ⟨hi,j,k,ij,t,a⟩ := (read i A).mp ia
    obtain_dep ⟨m,r,hm⟩ := hw.1.2 i hi
    have eq := r.eq Z.1 t
    subst m
    have cost := cell_cost Z hw power g hm (ff.output_mem_of_pairMember ij) a
    exact ⟨cost.1,fun l s => t.eq Z.1 s ▸ cost.2⟩
  refine limsup_null Z hw power (F := G)
    ⟨fun i A B _ => fn.1.2 i A B,fun i A _ e => open_of_clopen (row i A e).1,
      fun i k A _ r _ e => light Z P ((row i A e).2 k r)⟩
    (fun x h => ((cut x).mp h).1) ?_
  intro x hx n hn
  obtain ⟨xp,hits⟩ := (cut x).mp hx
  obtain_dep ⟨i,hi,late,j,k,ij,t,v⟩ := hits n hn
  obtain_dep ⟨A,a⟩ := cell Z P E k j
  exact ⟨i,hi,late,A,(read i A).mpr ⟨hi,j,k,ij,t,a⟩,(a x).mpr ⟨xp,v⟩⟩

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Trap_d / trap_m (w P E F X s) in M using J :=
  ⟪∃ U, open_sat_l(w,P,U) ∧ X ⊆ U ∧ rich_sat_l(w,P,U,P) ∧
    ∀ i ∈ w, ∀ j ∈ w, entry_sat_l(i,j,s) ↔ list_sat_l(w,P,U,E,F,i,j)⟫

theoremₛ trap (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (dict : Book_d M w P B) (names : M.IsSetInjectionFromTo pairs F B w)
    (fh : M.IsSetFunctionFromTo pairs h w w) (scale : ∀ i l, ent i l h → Scale_d pairs i l)
    (small : Null_d pairs w P X) :
    ∃ s, M.IsSetRelationOn pairs s w ∧ WidthCoding.Bounded pairs w h s ∧
      Trap_d pairs w P E F X s := by
  obtain_dep ⟨U,op,sub,rich⟩ := positive_complement Z hw power small
  obtainₛ s,graph,read := ⟪i,j ∈ w | list_sat_l(w,P,U,E,F,i,j)⟫ using pairs
  refine ⟨s,graph,?_,U,op,sub,rich,fun i hi j hj =>
    (read i j).trans ⟨fun p => p.2.2,fun p => ⟨hi,hj,p⟩⟩⟩
  intro i hi
  obtain_dep ⟨l,hl,il⟩ := fh.2.2 i hi
  obtainₛ A,part := ⟪j ∈ w | entry_sat_l(i,j,s)⟫
  exact ⟨l,hl,il,A,slot_size Z hw power g dict names hi (scale i l il)
    (fun j h => ((part j).mp h).1)
    (fun j h => ((read i j).mp ((part j).mp h).2).2.2),
    fun j hj ij => (part j).mpr ⟨hj,ij⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
