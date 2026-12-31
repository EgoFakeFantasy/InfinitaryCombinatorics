import Formalizations.CHBracket.TransferReturn
import Formalizations.CHBracket.TransferAll

/-!
# The case without protected coordinates

A one-node pattern gives one actual stronger condition of the
tail quotient on a measure-one set of labelled vertices. Its
colour assertion concerns the first table at (i,κ).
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

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}
namespace Pattern
variable {C : T.Tables} (t : C.Pattern b N E I D W)
    (c : T.Paint d) (sK : S.MemberSubset K d)
    (X : T.M₀.X.Domain)
    {g u z : S.Domain}
variable (L : C.Roots) {G : S.Domain → Prop} (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)
    {π : Hom C.marking} (h : C.Colours π c H) (sum : C.source.Sum H K V)
    (gb : G b)

include t sK gen h sum gb in
theorem all_nodes (r : Rect T X D W V L G) :
    ∃ Y, S.mem Y T.W.D ∧ S.MemberSubset Y κ ∧
      ∀ i, S.mem i Y → (∃ q, G q ∧ Rd_entry_d i q X.val) →
        Returned T c G K N E I D W i := by
  obtain ⟨Y,m,k,f⟩ := t.transfer c sK X L gen h sum gb r
  refine ⟨Y,m,k,?_⟩
  intro i l v
  obtain ⟨u,o,_,F,p,b⟩ := f i l v
  exact t.returned c p b gen o

theorem singleton (k : T.first.Has s) (x : T.first.Cut κ s b) :
    ∃ N E I D, C.Pattern b N E I D N ∧ (∃ y, S.mem y N) ∧
      ∀ y v, Rd_entry_d y v D → v = s := by
  obtain ⟨E,i,m⟩ := T.hw.1.1
  obtain ⟨N,w,n⟩ := T.hw.1.2 _ m
  obtain ⟨I,u,v⟩ := selection T.W.zfc C.last_mem C.last_mem N N
  obtain ⟨D,p,q⟩ := selection T.W.zfc k k N N
  have z : ∀ y v, Rd_entry_d y v D → v = s := fun y v h => (q y v h).elim And.right And.right
  have end' : ∀ y v, Rd_entry_d y v I → v = T.κ₁ :=
    fun y j h => (v y j h).elim And.right And.right
  have no {a b} : ¬ Rd_entry_d a b E := fun ⟨p,_,e⟩ => i p e
  refine ⟨N,E,I,D,⟨⟨N,n,ZF.exists_inclusionInjection T.W.zf (pairing T.W.zfc) (fun _ h => h)⟩,
    ?_,fun _ a => (i _ a).elim,u,p,(T.lower _).mpr x.1,?_,?_,?_,?_,fun _ a => a,
    fun y j _ => end' y j⟩,⟨E,(w E).mpr (.inr (fun _ => Iff.rfl))⟩,z⟩
  · intro y h
    exact ((w _).mp h).elim (fun l => (i _ l).elim) (fun e => (T.W.zfc.1.eq_of_same_members _ _ e).symm ▸ m)
  · intro y a h
    exact (z _ _ h).symm ▸ x
  · intro y j a l h
    rw [z _ _ h,end' _ _ l]
    exact T.first.total k
  · exact fun _ _ _ _ _ l => (no l).elim
  exact fun _ _ _ _ l => (no l).elim

include sK gen h sum in
theorem single (i : L.Tail G s)
    (r : ∀ p, L.Tail G p → Rd_entry_d κ p (T.A.j X).val → L.Below G p s V) :
    ∃ Y, S.mem Y T.W.D ∧ S.MemberSubset Y κ ∧
      ∀ j, S.mem j Y → (∃ q, G q ∧ Rd_entry_d j q X.val) →
        ∃ p, L.Tail G p ∧ T.first.Le p s ∧
          Shade_d (S := S) T.first.B T.first.R c.first j κ K p := by
  obtain ⟨b,k,o⟩ := i
  obtain ⟨v,l⟩ := (L.single _ _).mp k
  obtain ⟨N,E,I,D,t,⟨x,n⟩,same⟩ := singleton (C := C) v l
  obtain ⟨Y,m,a,z⟩ := t.all_nodes c sK X L gen h sum o (by
    intro p i q g w _ e
    rw [same _ _ e]
    exact r p g w)
  refine ⟨Y,m,a,?_⟩
  intro j b f
  obtain ⟨_,_,y,_⟩ := z _ b f
  obtain ⟨_,s',_,d,_,⟨p,q,pv,u,a',g,e⟩,test⟩ := y x n
  obtain rfl := same x s' d.2.1
  exact ⟨p,(L.tail_iff q.1 e).mpr g,u,test n p pv⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
