import Formalizations.CHBracket.ReflectImage
import Formalizations.CHBracket.QuotientPair

/-!
# Reading a refusal over the same root generic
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

namespace Lifted.Tables.Roots
variable {T : Lifted S κ w} {C : T.Tables} (P : C.Roots) {i j p q r a b c : S.Domain}
open Cuts.Reflection Palette
variable {g s X Y L : S.Domain} {F A : T.M₀.X.Domain}
  {G : S.Domain → Prop}
    (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)

include gen

theorem to_ground (a : P.Tail G p) (b : T.ground.Has q) (l : T.first.Le p q) : G q := by
  obtain ⟨r,t,n⟩ := a
  obtain ⟨_,k⟩ := (P.single _ _).mp t
  exact gen.upward _ _ n b ((T.lower_order (gen.proper _ n).1 b).mpr
    (k.2.2 _ (T.on_ground b) ((T.lower _).mp b) l))

theorem strengthen (a : P.Tail G s) (b : G g) :
    ∃ p, P.Tail G p ∧ T.first.Le p s ∧ T.first.Le p g := by
  obtain ⟨p,h,l,r,e,k⟩ := P.one.strengthen gen a b
  obtain ⟨u,v⟩ := (P.single _ _).mp e
  have m := (T.lower _).mpr v.1
  have n := (gen.proper _ b).1
  exact ⟨p,h,l,T.first.trans u v.1.1 (T.on_ground n) v.2.1 ((T.lower_order m n).mp k)⟩

theorem encounter (l : S.mem L T.W.D) (x : S.mem X κ) (y : S.mem Y κ)
    (a : P.Tail G s) (b : G g)
    (f : Failure_d (S := S) T.ground.B T.ground.R L X Y F.val A.val g) :
    ∃ p, P.Tail G p ∧ T.first.Le p s ∧
      ∃ r, S.mem r X ∧ (∃ q, S.mem q Y ∧ G q ∧ Rd_entry_d r q F.val) ∧
        ∀ v, T.first.Has v → T.first.Le v p →
          ¬ Cuts.Reflection.Hit_d (S := S) T.first.B T.first.R (T.A.j A).val κ r v := by
  have d := T.failure_image (F := F) (A := A) l x y (gen.proper _ b).1 f
  have Z := T.W.zf
  let B := T.first.B
  let R := T.first.R
  let D := (T.A.j F).val
  let H := (T.A.j A).val
  obtainₛ W, j := ⟪p ∈ B | refusal_sat_l(B,R,X,Y,D,H,κ,p)⟫
  obtain ⟨u,m,n,h⟩ := P.strengthen gen a b
  obtain ⟨p,v,w,k⟩ := P.one.survives T.W.zfc gen (X := W) m (by
    intro q e z
    obtain ⟨p,o,i,c⟩ := d q e (T.first.trans e (P.one.has m) (T.on_ground (gen.proper _ b).1) z h)
    exact ⟨p,o,i,(j p).mpr ⟨o,c⟩⟩)
  obtain ⟨_,r,t,q,z,qb,qr,pq,neg⟩ := (j p).mp k
  have r' := T.W.ord.transitive _ x _ t
  have q' := T.W.ord.transitive _ y _ z
  exact ⟨p,v,T.first.trans (P.one.has v) (P.one.has m) (P.one.has a) w n,
    r,t,⟨q,z,P.to_ground gen v (T.small_ground q' qb) pq,(T.fixed_entry (F := F) r' q').mpr qr⟩,neg⟩

end Lifted.Tables.Roots
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
