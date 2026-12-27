import InfinitaryCombinatorics.Constructible.MorassTwoNativeAmalgam

/-! # Consuming a single universal branch in ordinal coordinates

The entrance, the upper pivot and the response table are
chosen before either input chart. Only the two input order
embeddings need internal graphs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ δ β ν α κ : Ordinal.{u}}
variable {om h a i D A N U H F K W R t m g f c : M.Domain}
variable {p : σ.ToType ↪o δ.ToType} {q : σ.ToType ↪o β.ToType}
  {r : δ.ToType ↪o ν.ToType} {s : β.ToType ↪o ν.ToType}

def AnswersMarks (E : Ordinals.{u,v} M) (α : Ordinal.{u}) (R : M.Domain)
    (r : δ.ToType ↪o ν.ToType) : Prop :=
  ∀ (σ β : Ordinal.{u}) (p : σ.ToType ↪o δ.ToType) (q : σ.ToType ↪o β.ToType)
    (f t : M.Domain), β ≤ α → E.Represents f p → E.Represents t q →
    ∃ z g, ∃ s : β.ToType ↪o ν.ToType,
      TrackCode_d z (E.val σ) (E.val β) f t ∧ Rd_entry_d z g R ∧ E.Represents g s ∧
      IsMarkedAmalgam p q r s ∧
      ∀ x y, r x = s y ↔ ∃ i, p i = x ∧ q i = y

theorem Represents.answers (d : E.Represents m r)
    (all : ExactCuts_d (E.val δ) m)
    (tab : MarkTable_d (E.val δ) (E.val ν) (E.val α) m R) :
    E.AnswersMarks α R r := by
  intro σ β p q f t ba a b
  obtain ⟨z,c⟩ := track_code E.zf (E.val σ) (E.val β) f t
  have job : ReadyChart_d (E.val δ) (E.val α) m (E.val σ) (E.val β) f t :=
    ⟨E.ordinal _,E.ordinal _,E.le.mpr ba,a.arrow,b.arrow,
      fun _ _ e _ => (all _).mpr (a.1.bound_l e).2⟩
  obtain ⟨g,v,h⟩ := tab.get c job
  obtain ⟨s,e⟩ := represents_iff.mpr h.1.1
  have sq := (a.clean_marks b d e).mp h.1
  exact ⟨z,g,s,c,v,e,sq,fun _ _ => a.only_marks b d e sq⟩

theorem common_marked_branch (base : Base E.zf om (E.val κ))
    (src : Tower_d (pairs E.zf) (E.val κ) D N U H h a) (root : Rooted_d U H)
    (ia : Le_d i a) (ci : Cell_d D i (E.val δ) A) (ak : α < κ) :
    ∃ F K W R k l b c m n j g P, ∃ ν < κ, ∃ r : δ.ToType ↪o ν.ToType,
      CommonBranch_d (pairs E.zf) (E.val κ) D U h a i (E.val δ) (E.val α) (E.val δ)
        F K W R k l b c (E.val ν) m n ∧ Leg_d W h j g ∧ CarriesAt_d F a g i b m ∧
      FactorsInto_d F i b (E.val δ) (E.val ν) (E.val α) m g P ∧
      E.Represents m r ∧ E.AnswersMarks α P r := by
  obtain ⟨F,K,W,R,k,l,b,c,w,m,n,hc⟩ :=
    src.common_branch base root ia ci (E.into ak) (X := E.val δ) (fun _ h => h)
  obtain ⟨j,g,P,leg,piv,tab,all⟩ := hc.arrows base src ia ci
  obtain ⟨_,lk,last,_,⟨_,ck⟩,⟨_,⟨_,cb⟩,cuts,room⟩,_⟩ := id hc
  have high := last.upper base.ord
  have kr := high.ord.transitive _ last.2.2.2.2.2.1.predecessor_mem _ lk.predecessor_mem
  have wk := last.2.2.2.1 _ (high.bound _ kr _ _ ck) _ _ cb
  obtain ⟨ν,small,rfl⟩ := (E.members _ _).mp wk
  obtain ⟨r,d⟩ := represents_iff.mpr room.1
  exact ⟨F,K,W,R,k,l,b,c,m,n,j,g,P,ν,small,r,hc,leg,piv,all,d,d.answers cuts tab⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
