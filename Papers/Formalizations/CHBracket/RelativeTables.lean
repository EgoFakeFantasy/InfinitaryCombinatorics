import Formalizations.CHBracket.SupplyModels

/-!
# Relations, graphs and choice in the small model

All graphs in this construction are sets of the model. In particular,
a choice of witnesses for an unbounded predicate may require collection.
Forming a subset of a given rectangle only requires separation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

section
variable {A B G : S.Domain} {R : S.Domain → S.Domain → Prop}

/-- A set of ordered pairs cut out of a rectangle. -/
def Table (A B G : S.Domain) (R : S.Domain → S.Domain → Prop) : Prop :=
  (∀ p, S.mem p G → ∃ x, S.mem x A ∧ ∃ y, S.mem y B ∧ KPair_d S p x y) ∧
  ∀ x y, Rd_entry_d x y G ↔ S.mem x A ∧ S.mem y B ∧ R x y

theorem cut_table (K : S.Models KP) {P} (t : S.IsCartesianProduct (kp_pair_l K) P A B)
    (g : ∀ p, S.mem p G ↔ S.mem p P ∧ ∃ x y, KPair_d S p x y ∧ R x y) :
    Table A B G R := by
  refine ⟨fun p h => (t _).mp ((g _).mp h).1,fun x y => ?_⟩
  constructor
  · rintro ⟨p,c,m⟩
    obtain ⟨u,i,j,d,r⟩ := (g p).mp m
    obtain ⟨a,b,e,f,n⟩ := (t p).mp u
    obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective c n
    obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective c d
    exact ⟨b,f,r⟩
  rintro ⟨b,c,r⟩
  obtain ⟨p,t'⟩ := (kp_pair_l K).total x y
  exact ⟨p,t',(g p).mpr ⟨(t p).mpr ⟨x,b,y,c,t'⟩,x,y,t',r⟩⟩

theorem Table.graph (t : Table A B G R)
    (total : ∀ x, S.mem x A → ∃ y, S.mem y B ∧ R x y)
    (unique : ∀ x, S.mem x A → ∀ y, S.mem y B → ∀ z, S.mem z B → R x y → R x z → y = z) :
    Fn0_d A B G := by
  refine ⟨t.1,fun x m => ?_,fun x m y b z c g h =>
    unique _ m _ b _ c (((t.2 _ _).mp g).2.2) (((t.2 _ _).mp h).2.2)⟩
  obtain ⟨y,n,k⟩ := total _ m
  exact ⟨_,n,(t.2 x y).mpr ⟨m,n,k⟩⟩

theorem schema_table (K : S.Models KP) (sep : Sep_schema_d S) {n}
    (p : BinarySchema n) (ρ : Env S n) (A B : S.Domain) :
    ∃ R, Table A B R (p.denote ρ) := by
  obtain ⟨P,t⟩ := KP.kprod_exists_l K A B
  obtain ⟨G,g⟩ := sep (UnarySchema.relationMember kpair_convention_l p) ρ P
  exact ⟨_,cut_table K t (fun x => (g x).trans (and_congr_right' <|
    Formula.satisfies_relationMember_iff (kp_pair_l K) p ρ x))⟩

end


namespace Frame
variable (W : Frame (S := S) κ)
theorem collect {n} (p : BinarySchema n) (ρ : Env W.X n) (A : W.X.Domain)
    (h : ∀ x, W.X.mem x A → ∃ y, p.denote ρ x y) :
    ∃ B, ∀ x, W.X.mem x A → ∃ y, W.X.mem y B ∧ p.denote ρ x y := by
  have c := W.theory.2 _ (.collection p) ρ.free
  exact (Axioms.Schema.collection_sat_iff_d ρ p).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.collectionCore p)).mp
      c ρ.bound) A h

theorem enumeration (B : W.X.Domain) : ∃ a e : W.X.Domain, W.X.IsOrdinal a ∧
    (∀ y, W.X.mem y B → ∃ i, W.X.mem i a ∧ Rd_entry_d i y e) ∧
    ∀ i, W.X.mem i a → ∀ y, W.X.mem y B → ∀ z, W.X.mem z B →
      Rd_entry_d i y e → Rd_entry_d i z e → y = z := by
  obtain ⟨a,m,o,e,n,t,u⟩ := W.orders _ B.property
  let d : W.X.Domain := ⟨_,m⟩
  let f : W.X.Domain := ⟨_,n⟩
  refine ⟨d,f,(W.ordinal_iff _).mpr (ordinal W.kp o),fun y b => ?_,fun i v y b z c j k => ?_⟩
  · obtain ⟨i,r,g,_⟩ := u _ b
    let l : W.X.Domain := ⟨_,W.down m r⟩
    exact ⟨l,r,(W.entry_iff _ _ _).mpr (link.mp g)⟩
  obtain ⟨w,_,_,q⟩ := t _ v
  exact Subtype.ext ((q _ b <| link.mpr <| (W.entry_iff i y f).mp j).symm.trans
    (q _ c <| link.mpr <| (W.entry_iff i z f).mp k))

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
