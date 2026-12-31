import Formalizations.CHBracket.LastAbsolute
import Formalizations.CHBracket.LastGraph

/-!
# Bringing both signs of the test table into an initial segment
-/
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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
open Last
variable {K L : M.Domain} {c d a b f g y : A.N.Domain}

theorem three_sacks (a : A.Early Z) (b : A.Early W) (c : A.Early y) :
    ∃ i, ∃ t : A.Stage i, t.Contains Z ∧ t.Contains W ∧ t.Contains y ∧ Nonempty t.SacksStep := by
  obtain ⟨g,k,m⟩ := A.both_early a b
  obtain ⟨h,l,n⟩ := c
  have o := A.P.ordinal
  suffices ∃ i, M.MemberSubset g i ∧ M.MemberSubset h i ∧
      ∃ t : A.Stage i, Nonempty t.SacksStep by
    obtain ⟨i,u,v,t,q⟩ := this
    exact ⟨i,t,(m i u t).1,(m i u t).2,n i v t,q⟩
  rcases KP.ordinal_trichotomy_l A.ground_kp (o.mem k) (o.mem l) with rfl|w|w
  · obtain ⟨i,u,t⟩ := A.later_sacks k
    exact ⟨i,u,u,t⟩
  · obtain ⟨i,u,t⟩ := A.later_sacks l
    exact ⟨i,fun _ x => u _ ((o.mem l).transitive _ w _ x),u,t⟩
  obtain ⟨i,u,t⟩ := A.later_sacks k
  exact ⟨i,u,fun _ x => u _ ((o.mem k).transitive _ w _ x),t⟩

theorem early_requests (m : SmallSet_d (pairing A.P.z) A.length K) (f : A.N.Domain) :
    ∃ g, A.Early g ∧ Table (A.e A.P.X) (A.e K) g (fun i k => Rd_entry_d i k f) := by
  have Z := ZFC.models_zf_l A.map.zfc
  have z := ZF.modelsKP Z
  obtain ⟨U,u⟩ := KP.kprod_exists_l z (A.e A.P.X) (A.e K)
  obtainₛ g, h := ⟪p ∈ U | ∃ i k, kpair0_sat_l(p,i,k) ∧ rd_entry0_sat_l(i,k,f)⟫
  have t : Table (A.e A.P.X) (A.e K) g (fun i k => Rd_entry_d i k f) := cut_table z u h
  exact ⟨_,A.early_table (SmallSet_d.ordinal A.P.z (A.P.first_lt A.ready.2.1)) m t,t⟩

theorem trim (m : SmallSet_d (pairing A.P.z) A.length K)
    (v : Data_d (S := A.N) (A.e A.P.X) (A.e K) (A.e L) f g W) :
    ∃ r s, A.Early r ∧ A.Early s ∧
      Data_d (S := A.N) (A.e A.P.X) (A.e K) (A.e L) r s W := by
  obtain ⟨r,v₁,l⟩ := A.early_requests m f
  obtain ⟨s,v₂,n⟩ := A.early_requests m g
  refine ⟨r,s,v₁,v₂,?_,?_,?_⟩
  · intro V h i b
    obtain ⟨j,a,e,u⟩ := v.1 V h i b
    refine ⟨j,a,e,fun k t w => u _ t (w.imp (fun x => ((l.2 _ _).mp x).2.2)
      (fun x => ((n.2 _ _).mp x).2.2))⟩
  · exact fun i b k t x y => v.2.1 i b k t ((l.2 _ _).mp x).2.2 ((n.2 _ _).mp y).2.2
  intro i a j b h
  rcases v.2.2 i a j b h with ⟨k,t,o⟩|e
  · refine .inl ⟨k,t,?_⟩
    rcases o with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨(l.2 _ _).mpr ⟨a,t,x⟩,(n.2 _ _).mpr ⟨b,t,y⟩⟩
    exact .inr ⟨(n.2 _ _).mpr ⟨a,t,x⟩,(l.2 _ _).mpr ⟨b,t,y⟩⟩
  exact .inr e

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
