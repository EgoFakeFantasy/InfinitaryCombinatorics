import Formalizations.CHBracket.AlternatingExtension

/-!
# Reading a symmetric colouring in the chosen extension

Testing a name at a ground ordered pair in both directions gives
symmetric downward closed decisions. Directedness is enough to
combine the two tests, even over a nonstandard ground model.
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

namespace Palette
open Object
variable {κ d B R L F D V b p q r f x y a n i j : S.Domain}
local notation "under" => YesMetaZFC.Model.Forcing.Internal.Below_d S D V D

set_predicate Reads_d / reads_m (D V b f p x y a) in S :=
  ⟪∃ t, kpair_sat_l(t,x,y) ∧ value_sat_l(D,V,D,b,f,p,t,a)⟫

set_predicate Sees_d / sees_m (D V b f p x y a) in S :=
  ⟪reads_sat_l(D,V,b,f,p,x,y,a) ∧ reads_sat_l(D,V,b,f,p,y,x,a)⟫

theorem reads_lower (O : Cond_order_d S D V D) (u : S.mem p D) (l : under q p)
    (r : Reads_d (S := S) D V b f p x y a) : Reads_d (S := S) D V b f q x y a := by
  obtain ⟨t,k,c⟩ := r
  exact ⟨t,k,value_lower_l O b f t a p q u l c⟩

theorem sees_lower (O : Cond_order_d S D V D) (u : S.mem p D) (l : under q p)
    (r : Sees_d (S := S) D V b f p x y a) : Sees_d (S := S) D V b f q x y a :=
  ⟨reads_lower O u l r.1,reads_lower O u l r.2⟩


variable (P : Run S κ) (h : P.Row κ D V) {U : S.Domain → Prop}
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
    {c : (P.ext D V U).Domain} (v : Qval_d S D V D U f c)
include h gen m v

theorem reads_truth (x y a : S.Domain) :
    (∃ p, U p ∧ Reads_d (S := S) D V P.b f p x y a) ↔
    Edge_d (pairing m.zfc) c (e x) (e y) (e a) := by
  have truth := value_truth_l (P.stable h).1.order (ZFC.models_zf_l P.z) gen
    (P.base h gen) e m.full m.checks v
  constructor
  · rintro ⟨p,g,t,k,u⟩
    exact ⟨e t,image_kpair_l e m.full k,(truth t a).mp ⟨_,g,u⟩⟩
  rintro ⟨u,k,t⟩
  obtain ⟨w,o⟩ := (pairing P.z).total x y
  have eq : u = e w := kpair_unique_l _ m.zfc.1 k (image_kpair_l e m.full o)
  obtain ⟨p,g,l⟩ := (truth w a).mpr (eq ▸ t)
  exact ⟨p,g,w,o,l⟩

theorem sees_truth (paint : Paint_d (pairing m.zfc) (e d) (e κ) c)
    (i : S.mem x κ) (j : S.mem y κ) (k : S.mem a d) :
    (∃ p, U p ∧ Sees_d (S := S) D V P.b f p x y a) ↔
    Edge_d (pairing m.zfc) c (e x) (e y) (e a) := by
  have truth := reads_truth P h gen m v
  refine ⟨fun ⟨p,g,t,_⟩ => (truth x y a).mp ⟨_,g,t⟩,fun t => ?_⟩
  have em {a b} : e a ∈ e b ↔ S.mem a b := image_member_l e m.inj m.full
  have s := (paint _ (em.mpr i) _ (em.mpr j)).2.1 _ (em.mpr k) t
  obtain ⟨p,g,u⟩ := (truth x y a).mpr t
  obtain ⟨q,l,w⟩ := (truth y x a).mpr s
  obtain ⟨r,o,rp,rq⟩ := gen.directed p q g l
  have a' := gen.proper _ o
  have O := (P.stable h).1.order
  exact ⟨r,o,reads_lower O (gen.proper _ g).1 ⟨a'.1,a'.2,rp⟩ u,
    reads_lower O (gen.proper _ l).1 ⟨a'.1,a'.2,rq⟩ w⟩

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
