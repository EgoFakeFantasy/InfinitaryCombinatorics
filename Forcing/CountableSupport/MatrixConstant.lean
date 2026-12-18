import MatrixChecked
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! Coordinates of constant schedules and countability of the Cohen factors. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

/- The coordinate set is exact in both directions. -/
variable (M : Structure.{u}) in
set_predicate Constant_d / constant_m (S X A T t) in M :=
  ⟪Plan_d(S) ∧ (∀ i ∈ X, Pick_d(S,i,A,T,t)) ∧
    ∀ i P Q r, Pick_d(S,i,P,Q,r) → i ∈ X⟫

include Z in
theoremₛ constant (X A T t : M.Domain) : ∃ S, Constant_d M S X A T t := by
  obtain_dep ⟨y,yt⟩ := pairs.total T t
  obtain_dep ⟨x,xy⟩ := pairs.total A y
  obtainₛ N,hN := ⟪succₛ(x)⟫
  obtain_dep ⟨S,fn,edge⟩ := ZF.exists_constantFunction zf pairs (source := X) hN.predecessor_mem
  refine ⟨S,⟨?_,fn.1.2⟩,fun i hi => ⟨x,y,(edge i x).mpr ⟨hi,rfl⟩,xy,yt⟩,?_⟩
  · intro v hv
    obtain_dep ⟨i,c,key⟩ := fn.1.1 v hv
    have eq := ((edge i c).mp ⟨v,key,hv⟩).2
    subst c
    exact ⟨i,x,A,y,T,t,key,xy,yt⟩
  rintro i _ _ _ ⟨c,_,ic,_⟩
  exact ((edge i c).mp ic).1

include Z in
theoremₛ constant_subset (h : Constant_d M S X A T t) (sub : M.MemberSubset Y X) :
    ∃ U, M.MemberSubset U S ∧ Constant_d M U Y A T t := by
  obtainₛ U,law := ⟪v ∈ S | ∃ i ∈ Y, ∃ x, kpair_sat_l(v,i,x)⟫
  have us : M.MemberSubset U S := fun v hv => ((law v).mp hv).1
  refine ⟨U,us,subplan h.1 us,?_,?_⟩
  · intro i hi
    obtain_dep ⟨x,y,⟨v,key,hv⟩,xy,yt⟩ := h.2.1 i (sub i hi)
    exact ⟨x,y,⟨v,key,(law v).mpr ⟨hv,i,hi,x,key⟩⟩,xy,yt⟩
  rintro i _ _ _ ⟨x,y,⟨v,key,hv⟩,_⟩
  obtain_dep ⟨_,j,hj,z,tag⟩ := (law v).mp hv
  exact (kpair_injective_l M key tag).1.symm ▸ hj

theoremₛ constant_ground (h : Constant_d M S X A T t)
    (pre : Preord_d M P Q) (top : Top_d (M := M) P Q r)
    (link : Linked_d pairs w P Q) (ca : Check_d M b P A)
    (ct : Check_d M b Q T) (cy : Check_d M b r t) : Ground_d pairs w b S := by
  intro i D V y pick
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique h.1 pick (h.2.1 i (h.2.2 i D V y pick))
  exact ⟨P,Q,r,ca,ct,cy,pre,top,link⟩

/-- The upstream Cohen presentation Add(ω,ω) has a countable
carrier, by coding a condition as a finite subset of (ω × ω) × 2. -/
theoremₛ cohen_countable (hw : M.IsOmega w) (h : Cohen_spec_d pairs w P Q) : card P w := by
  obtain_dep ⟨m,o,l,Y,X,hm,empty,succ,two,square,conditions,_⟩ := h
  have eq := Z.1.eq_of_same_members m w (fun x => ⟨hm.2 w hw.1 x,hw.2 m hm.1 x⟩)
  subst m
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members z o fun x => iff_of_false (hz x) (empty x)
  subst z
  obtain_dep ⟨j,sj,jw⟩ := hw.1.2 o zw
  have eq := Z.1.eq_of_same_members j l fun x => (sj x).trans (succ x).symm
  subst j
  have cy : card Y w := ZF.exists_inclusionInjection zf pairs fun x hx =>
    ((two x).mp hx).elim (fun h => h ▸ zw) (fun h => h ▸ jw)
  have id' : card w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtainₛ H,prod := ⟪X × Y⟫ using pairs
  have small := ZF.countable_product_l pairs zf hw (ZF.countable_product_l pairs zf hw id' id' square) cy prod
  obtain_dep ⟨B,fin,u,inj⟩ := ZF.finite_family_space_l pairs zf hw ⟨ZF.omega_cardinal_l pairs zf hw,id'⟩ small
  have sub : M.MemberSubset P B := by
    intro p hp
    obtain ⟨⟨fn,dom⟩,fp⟩ := (conditions p).mp hp
    refine (fin p).mpr ⟨?_,fp⟩
    intro v hv
    obtain_dep ⟨x,y,key⟩ := fn.1 v hv
    obtain ⟨hx,hy⟩ := dom x y ⟨v,key,hv⟩
    exact (prod v).mpr ⟨x,hx,y,hy,key⟩
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs sub
  exact ZF.exists_compositionInjection zf pairs hg inj

end Matrix
end InfinitaryCombinatorics.CountableSupport
