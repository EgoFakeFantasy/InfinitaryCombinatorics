import Formalizations.MeetingMADNegativeInner.NativePrune

/-!
# Internal graft of actual child subtrees on an arbitrary alphabet

The native union is an object of the model. Its successor row at the
trunk is exactly the prescribed raw row, and on every child cone its
descendants are exactly those of the selected original subtree.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w D S T s R F P : M.Domain}

theoremₛ native_siblings (space : Fseq_space_d pairs w D S)
    {s u v a b z} (hz : M.mem z S)
    (su : Fseq_end_d pairs w u s a) (sv : Fseq_end_d pairs w v s b)
    (uz : M.MemberSubset u z) (vz : M.MemberSubset v z) : a=b := by
  obtain_dep ⟨_,_,fz⟩ := (space z).mp hz
  obtain_dep ⟨_,i,hu⟩ := su
  obtain_dep ⟨_,j,hv⟩ := sv
  have eq := hu.prefix_sequence.length_unique Z.1 hv.prefix_sequence
  subst j
  obtain_dep ⟨p,hp,pu⟩ := hu.last_value
  obtain_dep ⟨q,hq,qv⟩ := hv.last_value
  exact fz.1.2 i a b ⟨p,hp,uz p pu⟩ ⟨q,hq,vz q qv⟩

/-- Each chosen subtree has a literal child trunk and no nodes
incompatible with that child. Their actual native union is the common
graft. -/
theoremₛ native_graft
    (space : Fseq_space_d pairs w D S) (tree : Tree_d (M := M) S T)
    (hs : M.mem s T) (nonempty : ∃ a, M.mem a R)
    (fn : M.IsSetFunctionFromTo pairs F R P)
    (good : ∀ a Y, Entry_d M a Y F →
      ∃ u, Fseq_end_d pairs w u s a ∧ Tree_d (M := M) S Y ∧ M.MemberSubset Y T ∧
        M.mem u Y ∧ ∀ x, M.mem x Y → M.MemberSubset x u ∨ M.MemberSubset u x) :
    ∃ Q, Tree_d (M := M) S Q ∧ M.MemberSubset Q T ∧ M.mem s Q ∧
      (∀ x, M.mem x Q ↔ ∃ a Y, Entry_d M a Y F ∧ M.mem x Y) ∧
      (∀ a u, Fseq_end_d pairs w u s a → (M.mem u Q ↔ M.mem a R)) ∧
      ∀ a Y u, Entry_d M a Y F → Fseq_end_d pairs w u s a →
        ∀ x, M.MemberSubset u x → (M.mem x Q ↔ M.mem x Y) := by
  obtain_dep ⟨L,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtainₛ Q,union := ⟪⋃ L⟫
  have mem x : M.mem x Q ↔ ∃ a Y, Entry_d M a Y F ∧ M.mem x Y := by
    constructor
    · intro hx
      obtain_dep ⟨Y,hl,hx⟩ := (union x).mp hx
      obtain_dep ⟨a,ay⟩ := (ran Y).mp hl
      exact ⟨a,Y,ay,hx⟩
    rintro ⟨a,Y,ay,hx⟩
    exact (union x).mpr ⟨Y,(ran Y).mpr ⟨a,ay⟩,hx⟩
  have sub : M.MemberSubset Q T := by
    intro x hx
    obtain_dep ⟨a,Y,ay,hx⟩ := (mem x).mp hx
    obtain_dep ⟨_,_,_,yt,_,_⟩ := good a Y ay
    exact yt x hx
  have treeQ : Tree_d (M := M) S Q := by
    refine ⟨fun x hx => tree.1 x (sub x hx),?_⟩
    intro x hx v vs vx
    obtain_dep ⟨a,Y,ay,xy⟩ := (mem x).mp hx
    obtain_dep ⟨_,_,ty,_,_,_⟩ := good a Y ay
    exact (mem v).mpr ⟨a,Y,ay,ty.2 x xy v vs vx⟩
  obtain_dep ⟨a,ar⟩ := nonempty
  obtain_dep ⟨Y,_,ay⟩ := fn.2.2 a ar
  obtain_dep ⟨u,ext,ty,_,uy,_⟩ := good a Y ay
  have sq : M.mem s Q := (mem s).mpr ⟨a,Y,ay,
    ty.2 u uy s (tree.1 s hs) (Fseq_end_d.subset_l pairs ext)⟩
  refine ⟨Q,treeQ,sub,sq,mem,?_ ,?_⟩
  · intro a u ext
    constructor
    · intro uq
      obtain_dep ⟨b,Y,by',uy⟩ := (mem u).mp uq
      obtain_dep ⟨v,vext,ty,_,vy,comp⟩ := good b Y by'
      have eq : a=b := by
        rcases comp u uy with uv | vu
        · exact native_siblings Z space (ty.1 v vy) ext vext uv (fun _ h => h)
        · exact native_siblings Z space (ty.1 u uy) ext vext (fun _ h => h) vu
      exact eq.symm ▸ fn.input_mem_of_pairMember by'
    · intro ha
      obtain_dep ⟨Y,_,ay⟩ := fn.2.2 a ha
      obtain_dep ⟨v,vext,_,_,vy,_⟩ := good a Y ay
      have eq := fseq_end_rebuild_l pairs Z.1 ext vext
      exact (mem u).mpr ⟨a,Y,ay,eq.symm ▸ vy⟩
  intro a Y u ay ext x ux
  constructor
  · intro xq
    obtain_dep ⟨b,V,bv,xv⟩ := (mem x).mp xq
    obtain_dep ⟨v,vext,tv,_,vv,comp⟩ := good b V bv
    have eq : a=b := by
      rcases comp x xv with xv' | vx
      · exact native_siblings Z space (tv.1 v vv) ext vext
          (fun y hy => xv' y (ux y hy)) (fun _ h => h)
      · exact native_siblings Z space (tv.1 x xv) ext vext ux vx
    subst b
    exact (fn.1.2 a V Y bv ay) ▸ xv
  intro xy
  exact (mem x).mpr ⟨a,Y,ay,xy⟩

#print axioms native_siblings
#print axioms native_graft
end Formalizations.MeetingMADNegativeInner
