import Formalizations.CHBracket.PrefixSupport
import Formalizations.CHBracket.QuotientSets
import Formalizations.CHBracket.ShortTrace

/-!
# Small data in the final extension are read by boundedly many conditions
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

include Z in
theoremₛ turn (X D F : S.Domain) :
    ∃ T, Table X D T (fun i p => Rd_entry_d p i F) := by
  obtain ⟨C,c⟩ := KP.kprod_exists_l kp X D
  obtainₛ T, t := ⟪u ∈ C | ∃ i p, kpair0_sat_l(u,i,p) ∧ rd_entry0_sat_l(p,i,F)⟫
  exact ⟨T,cut_table kp c t⟩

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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}

theorem raw_reading (X : M.Domain) (Z : A.N.Domain) :
    ∃ F, ∀ i, M.mem i X → (A.N.mem (A.e i) Z ↔ ∃ p, A.U p ∧ Rd_entry_d i p F) := by
  obtain ⟨s,_,v⟩ := value_name_l Z
  obtain ⟨C,c⟩ := KP.kprod_exists_l A.ground_kp A.D X
  obtain ⟨U,_,e⟩ := trace_exists A.P.z c A.D A.V A.P.b s
  have o := (A.P.stable A.last).1.order
  obtain ⟨F,f⟩ := turn A.P.z X A.D U
  refine ⟨F,fun i k => ?_⟩
  refine (trace_truth A.P.z o A.gen (A.P.base A.last A.gen) (fun p h =>
    ⟨p,below_refl_l o h (fun x => KP.mem_irrefl_d A.ground_kp _ (x ▸ h)),h⟩)
    e A.e A.map.checks v k).trans (exists_congr fun p => and_congr_right fun g => ?_)
  have m := (A.gen.proper _ g).1
  rw [f.2,and_iff_right k,and_iff_right m,and_iff_right m]
  rfl

def ReadingAt (X : M.Domain) (Z : A.N.Domain) (F B : M.Domain) :=
  ∀ i, M.mem i X → (A.N.mem (A.e i) Z ↔ ∃ p, (M.mem p B ∧ A.U p) ∧ Rd_entry_d i p F)

theorem bounded_reading (s : SmallSet_d (pairing A.P.z) A.length X) (Z : A.N.Domain) :
    ∃ γ F, M.mem γ A.length ∧ ∀ i, M.mem i A.length → M.MemberSubset γ i →
      ∀ B R, A.P.Row i B R → A.ReadingAt X Z F B := by
  obtain ⟨F,f⟩ := A.raw_reading X Z
  obtain ⟨G,g⟩ := A.filter_set
  have b : A.N.MemberSubset G (A.e A.D) := by
    intro p m
    obtain ⟨q,k,rfl⟩ := (g _).mp m
    exact A.mem_iff.mpr (A.gen.proper _ k).1
  obtain ⟨W,n,l⟩ := select_witness A.map.zfc
    ⟨_,A.mem_iff.mpr (A.P.stable A.last).1.base⟩ b (A.e X) (A.e F)
  have h := A.ready.2.1
  obtain ⟨H,u,m,v⟩ := A.P.cover h A.last (A.P.unrestricted h A.last).2.1 A.gen A.map s n
  obtain ⟨γ,k,j⟩ := A.P.contain_small h A.last u m
  refine ⟨γ,F,k,fun i a t B R o x y => (f x y).trans ⟨?_,fun ⟨p,q,w⟩ => ⟨p,q.2,w⟩⟩⟩
  rintro ⟨p,q,w⟩
  obtain ⟨r,_,e⟩ := n.2.2 _ (A.mem_iff.mpr y)
  obtain ⟨p',pH,rfl⟩ := (A.map.full _ _).mp (v _ _ e)
  obtain ⟨d,z⟩ := l _ _ e ⟨_,g.read.mpr q,A.entry_iff.mp w⟩
  exact ⟨_,⟨j _ a t _ _ o _ pH,g.read.mp d⟩,A.entry_iff.mpr z⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
