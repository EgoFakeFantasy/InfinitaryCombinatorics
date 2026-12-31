import Formalizations.CHBracket.CohenFreePair
import Formalizations.CHBracket.RowMembership
import Formalizations.CHBracket.CohenContinuum

/-!
# Ground certificates for an arbitrary new set

The subset need not be in the ground. Its name supplies a single table
of membership certificates. We use the free pair lemma inside the
extension and return to two finite conditions in the ground.

Haoxuan Ye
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

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


def Clear (g : S.Domain → Prop) (b T i j : S.Domain) : Prop :=
  ∃ p, g p ∧ S.MemberSubset b p ∧ (∃ q, g q ∧ S.MemberSubset q p ∧ Entry_d S q i T) ∧
    ¬ Touch_d (S := S) p i j

variable {M : Board S w k c J B R} {g : S.Domain → Prop}
namespace View
variable (V : View M g)

theorem subset : (M.ext g).MemberSubset (V.e x) (V.e y) ↔ S.MemberSubset x y :=
  image_subset_iff_l V.e V.inj V.full

theorem image_touch (t : Touch_d (S := S) p i j) :
    Touch_d (S := M.ext g) (V.e p) (V.e i) (V.e j) := by
  obtain ⟨v,h,x,a,m,y,u,r,f⟩ := t
  exact ⟨V.e v,V.mem.mpr h,V.e x,V.e a,V.e m,V.e y,image_kpair_l V.e V.full u,
    image_kpair_l V.e V.full r,f.imp (image_kpair_l V.e V.full) (image_kpair_l V.e V.full)⟩

theorem finite : ∀ p, p ∈ V.G → Finite_d (pairing V.z) (V.e w) p := by
  intro y h
  obtain ⟨p,hp,rfl⟩ := (V.filter y).mp h
  exact (image_finite_set_iff_l (ZFC.models_zf_l M.z) (ZFC.models_zf_l V.z)
    V.e V.inj V.full M.hw V.nat).mp ((M.fn _).mp (V.gen.proper p hp).1).2

def Reads (T : S.Domain) (A : (M.ext g).Domain) :=
  ∀ i, S.mem i c → (V.e i ∈ A ↔ ∃ p, g p ∧ Entry_d S p i T)

theorem trace (A : (M.ext g).Domain) : ∃ T, V.Reads T A := by
  have kp := ZF.modelsKP (ZFC.models_zf_l M.z)
  obtain ⟨s,_,v⟩ := value_name_l A
  obtain ⟨X,h⟩ := KP.kprod_exists_l kp B c
  obtain ⟨T,_,t⟩ := trace_exists M.z (A := X) (E := B) (L := c) h B R M.o s
  refine ⟨T,fun i hi => ?_⟩
  have dense p (hp : S.mem p B) :
      ∃ q, YesMetaZFC.Model.Forcing.Internal.Below_d S B R B q p ∧ S.mem q B :=
    ⟨p,⟨hp,fun e => KP.mem_irrefl_d kp B (e ▸ hp),M.order.refl _ hp⟩,hp⟩
  refine (trace_truth M.z M.order V.gen V.base dense t V.e V.check v hi).trans ?_
  exact ⟨fun ⟨p,hp,_,m⟩ => ⟨p,hp,m⟩,fun ⟨p,hp,m⟩ => ⟨p,hp,(V.gen.proper p hp).1,m⟩⟩

theorem project (b T i j : S.Domain)
    (h : ∃ p, Permit_d (S := M.ext g) (V.e b) V.G (V.e T) (V.e i) p ∧
      ¬ Touch_d (S := M.ext g) p (V.e i) (V.e j)) :
    Clear (S := S) g b T i j := by
  obtain ⟨x,⟨u,sub,y,v,t,f⟩,no⟩ := h
  obtain ⟨p,hp,rfl⟩ := (V.filter _).mp u
  obtain ⟨q,hq,rfl⟩ := (V.filter _).mp v
  exact ⟨p,hp,V.subset.mp sub,⟨q,hq,V.subset.mp t,V.entry.mp f⟩,fun t => no (V.image_touch t)⟩

theorem certified {A : (M.ext g).Domain} (sub : (M.ext g).MemberSubset A (V.e c))
    (size : (M.ext g).Equinumerous (pairing V.z) (V.e k) A) (tr : V.Reads T A) (hb : g b) :
    ∃ i, S.mem i c ∧ ∃ j, S.mem j c ∧ S.mem i j ∧
      Clear (S := S) g b T i j ∧ Clear (S := S) g b T j i := by
  have cover x (h : x ∈ A) :
      ∃ p, Permit_d (S := M.ext g) (V.e b) V.G (V.e T) x p := by
    obtain ⟨i,hi,rfl⟩ := (V.full _ x).mp (sub _ h)
    obtain ⟨q,u,t⟩ := (tr i hi).mp h
    obtain ⟨p,hp,pb,pq⟩ := V.gen.directed b q hb u
    exact ⟨V.e p,V.in_filter.mpr hp,V.subset.mpr ((M.le _ _).mp pb).2.2,
      V.e q,V.in_filter.mpr u,V.subset.mpr ((M.le _ _).mp pq).2.2,V.entry.mpr t⟩
  obtain ⟨x,hx,y,hy,ne,r,s⟩ := fresh_pair V.z V.nat V.first size V.finite cover
  obtain ⟨i,hi,rfl⟩ := (V.full _ _).mp (sub _ hx)
  obtain ⟨j,hj,rfl⟩ := (V.full _ _).mp (sub _ hy)
  have u := V.project b T i j r
  have v := V.project b T j i s
  have o := M.two.1.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l M.z)) (o.mem hi) (o.mem hj)
      with rfl | ij | ji
  · exact (ne rfl).elim
  · exact ⟨i,hi,j,hj,ij,u,v⟩
  exact ⟨j,hj,i,hi,ji,v,u⟩

end View

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
