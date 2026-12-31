import Formalizations.CHBracket.SmallGenerators
import Formalizations.CHBracket.MeasureSetup
import Formalizations.CHBracket.ReflectRoot
import Formalizations.CHBracket.SmallNames

/-!
# Lifting a small family of open generators in the actual quotient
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
namespace Reading
open Palette

set_predicate Basic_d / basic_m (k Q Z) in S :=
  ⟪∀ z ∈ Z, ∃ r ∈ k, ∃ s ∈ Q, kpair0_sat_l(z,r,s)⟫

set_predicate InOpen_d / inOpen_m (Q R Z r p) in S :=
  ⟪∃ s ∈ Q, rd_entry0_sat_l(r,s,Z) ∧ rd_entry0_sat_l(p,s,R)⟫

set_predicate Refines_d / refines_m (k Q R Z Y) in S :=
  ⟪∀ r ∈ k, ∀ p ∈ Q,
    (rd_entry0_sat_l(r,p,Y) → InOpen_d(Q,R,Z,r,p)) ∧
    (InOpen_d(Q,R,Z,r,p) → ∃ x ∈ Q, rd_entry0_sat_l(x,p,R) ∧ rd_entry0_sat_l(r,x,Y))⟫

end Reading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}
open Axiomatization
variable {J : Cuts.TransitiveModel M}
open Cuts.Reading
variable {W₀ F₀ : M.Domain}

theorem generator_domain (z : Basic_d (S := A.N) (A.e A.length) P.Q Z) :
    ∃ D, M.MemberSubset D t.T.M₁.U ∧ (∃ p, M.mem p D) ∧ A.N.MemberSubset Z (A.e D) := by
  obtain ⟨D,b⟩ := KP.kprod_exists_l A.ground_kp A.length t.T.first.B
  have ok : M.MemberSubset D t.T.M₁.U := by
    intro p m
    obtain ⟨r,i,q,j,l⟩ := (b p).mp m
    exact t.T.M₁.pair_mem (t.T.M₁.down t.T.A.contains i) (t.T.A.image_down (t.T.first.small j)) l
  have ne : ∃ p, M.mem p D := by
    obtain ⟨q,m⟩ := t.gen.inhabited
    obtain ⟨p,k⟩ := (pairing A.P.z).total A.P.ω q
    exact ⟨p,(b _).mpr ⟨_,t.T.wk,_,t.T.on_ground (t.gen.proper _ m).1,k⟩⟩
  have sub : A.N.MemberSubset Z (A.e D) := by
    intro p m
    obtain ⟨r,i,q,j,k⟩ := z _ m
    obtain ⟨x,u,rfl⟩ := (A.map.full _ _).mp i
    obtain ⟨s,v,rfl⟩ := (P.tail _).mp j
    obtain ⟨y,l⟩ := (pairing A.P.z).total x s
    have e := kpair_unique_l _ A.map.zfc.1 (A.pair_iff.mp l) k
    exact e ▸ A.mem_iff.mpr ((b _).mpr ⟨_,u,_,P.L.one.has v,l⟩)
  exact ⟨D,ok,ne,sub⟩

theorem generator_name (h : t.Closed) (z : Basic_d (S := A.N) (A.e A.length) P.Q Z)
    (a : A.SmallFamily Z) :
    ∃ D W β F, SmallName (t := t) t.T.M₁ D Z W β F := by
  obtain ⟨D,ok,ne,sub⟩ := P.generator_domain z
  exact ⟨D,P.small_name h.first (fun _ => t.T.M₁.down t.T.A.contains) ok ne sub a⟩

theorem generators_of_name {D W β F} (f : SmallName (t := t) t.T.M₁ D Z W β F) :
    ∃ Y, M.mem Y t.T.A.U ∧ Refines_d (S := A.N) (A.e A.length) P.Q
      (A.e t.T.first.R) Z (A.e Y) := by
  obtain ⟨Y,k,u⟩ := t.T.M₁.generators ⟨_,t.T.A.contains⟩ (t.T.A.j t.T.B)
    (t.T.A.j t.T.R) ⟨W,f.domain⟩ ⟨β,t.T.M₁.down t.T.A.contains f.bound⟩ ⟨F,f.table⟩
  refine ⟨Y,k,fun r v p w => ?_⟩
  obtain ⟨i,l,rfl⟩ := (A.map.full _ _).mp v
  obtain ⟨x,m,rfl⟩ := (P.tail _).mp w
  have hx := P.L.one.has m
  constructor
  · intro y
    obtain ⟨q,b,s,n,tq,le,g,e,hg,rg,xg⟩ := (u i x l hx).mp (A.entry_iff.mpr y)
    have ground := t.T.small_ground (A.P.ordinal.transitive _ f.bound _ e) hg
    have j := (f.reads q b).mpr ⟨_,e,P.L.to_ground t.gen m ground xg,rg⟩
    exact ⟨A.e s,P.tail.read.mpr (P.L.one.upward t.gen m n le),
      ⟨_,A.pair_iff.mp tq,j⟩,A.entry_iff.mp le⟩
  rintro ⟨s,j,⟨q,c,b⟩,sx⟩
  obtain ⟨y,n,rfl⟩ := (P.tail _).mp j
  obtain ⟨q',k,rfl⟩ := (A.map.full _ _).mp (f.above _ b)
  obtain ⟨g,e,tg,rg⟩ := (f.reads _ k).mp b
  obtain ⟨p',w,px,pg⟩ := P.L.strengthen t.gen m tg
  have ps := t.T.first.trans (P.L.one.has w) hx (P.L.one.has n) px (A.entry_iff.mpr sx)
  exact ⟨_,P.tail.read.mpr w,A.entry_iff.mp px,A.entry_iff.mp ((u _ _ l (P.L.one.has w)).mpr
    ⟨q',k,y,P.L.one.has n,A.pair_iff.mpr c,ps,g,e,t.T.on_ground (t.gen.proper _ tg).1,rg,pg⟩)⟩

theorem generators (h : t.Closed) (z : Basic_d (S := A.N) (A.e A.length) P.Q Z)
    (a : A.SmallFamily Z) :
    ∃ Y, M.mem Y t.T.A.U ∧ Refines_d (S := A.N) (A.e A.length) P.Q
      (A.e t.T.first.R) Z (A.e Y) := by
  obtain ⟨D,W,β,F,f⟩ := P.generator_name h z a
  exact P.generators_of_name f

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
