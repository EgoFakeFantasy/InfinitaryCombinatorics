import Formalizations.CHBracket.TransferBound
import Formalizations.CHBracket.TransferCertificate

/-!
# Measure-one transfer for all nodes of a finite pattern

The measure-one set is chosen before the vertex. The certificate in
the first ultrapower gives a common system of dense continuation
requirements. No branch-dependent choice of the earlier generic occurs.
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

include t sK h sum

theorem collision (m : Bounded T C X D W V b g)
    (test : Trial_d (S := S) T.first.B T.first.R (T.A.j X).val g κ r) :
    Transformed (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c r := by
  obtain ⟨a,k⟩ := T.first.cut (.inr T.move) test.1
  have p := (T.lower _).mpr k.1
  have le := (T.lower_order p m.1).mpr (k.2.2 _ (T.on_ground m.1) ((T.lower _).mp m.1) test.2.1)
  have l := T.ground.trans p m.1 t.base le m.2.1
  obtain ⟨P,fn,y⟩ := t.pair_table test.1 k l
  have along (x e) (u : Rd_entry_d x e P) := ((y x e).mp u).2
  refine t.produce c h sK sum (t.pair_tree k fn along) along ?_
  intro x i e w n z
  obtain ⟨s,q,u,v,f⟩ := along _ _ z
  have d := (fn.bound_l z).2
  exact ⟨t.last _ _ w n,d,m.2.2 r a x s q e test k w u v d f⟩

include gen gb

theorem transfer (rect : Rect T X D W V L G) :
    ∃ Y, S.mem Y T.W.D ∧ S.MemberSubset Y κ ∧
      ∀ i, S.mem i Y → (∃ q, G q ∧ Rd_entry_d i q X.val) →
        ∃ u, G u ∧ T.ground.Le u b ∧ Success (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c i u := by
  obtain ⟨_,V',_,_,m,s⟩ := C.project_colours π c h sK
  have o := C.source.sum_unique s sum ▸ π.range m
  obtain ⟨g,k,y⟩ := t.bound X L gen gb o rect
  obtain ⟨Y,z,j,f⟩ := t.apply_transfer c sK X y.1 (fun _ _ => t.collision c sK X h sum y)
  refine ⟨Y,z,j,?_⟩
  rintro i v ⟨q,a,e⟩
  obtain ⟨u,w,l,n⟩ := gen.directed _ _ k a
  have p := (gen.proper _ w).1
  exact ⟨u,w,T.ground.trans p y.1 t.base l y.2.1,f i v _ ⟨p,l,q,(gen.proper _ a).1,e,n⟩⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
