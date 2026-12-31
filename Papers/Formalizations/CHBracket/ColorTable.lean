import Formalizations.CHBracket.ColorBoxes
import Formalizations.CHBracket.RelativePrepared
import Formalizations.CHBracket.ColorDefault

/-!
# A small ground table for an arbitrary name

The ordinal presentation is chosen before the source model. A complete
decision table is a subset of Vκ, so adjoining it to Vκ still costs
at most κ points. The name itself need not belong to the source.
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
variable {A G : S.Domain}

def Supported (κ d B A : S.Domain) : Prop :=
  ∀ z, S.mem z A → ∃ x, S.mem x κ ∧ ∃ y, S.mem y κ ∧
    ∃ a, S.mem a d ∧ ∃ q, S.mem q B ∧ Box_d (S := S) z x y a q

include Z in
theoremₛ subset_rank_light (r : Ready_d pairs κ) {W} (v : V_d pairs κ W)
    (l : S.MemberSubset A W) : Light_d pairs κ A := by
  obtain ⟨h,⟨⟨w,hw,m⟩,u,s⟩,_⟩ := r
  obtain ⟨f,t⟩ := ZFC.inaccessible_enumeration_l pairs Z hw m u s v
  obtain ⟨g,k⟩ := Structure.Equinumerous.symm zf pairs ⟨f,t⟩
  have b : S.CardinalLessOrEqual pairs W κ := ⟨g,k.1⟩
  obtain ⟨T,e⟩ := KP.exists_insert kp W A
  refine ⟨T,?_,(e _).mpr (.inr rfl),ZF.infinite_insert_l pairs zf hw (infinite zf h hw) b e⟩
  have tr := v_transitive_l pairs v
  intro x a y t
  exact (e _).mpr (.inl (((e x).mp a).elim (fun p => tr _ p _ t) (fun z => l _ (z ▸ t))))

include Z in
theoremₛ small (r : Ready_d pairs κ) (i : S.mem d κ) (b : S.MemberSubset B κ)
    (t : Supported (S := S) κ d B A) : Light_d pairs κ A := by
  obtain ⟨_,W,_,v,_⟩ := r.2.2
  have lim := limit zf r.1
  apply subset_rank_light Z r v
  intro z m
  obtain ⟨x,h,y,j,a,u,q,s,_,_,_,_,_,_,k,l,e⟩ := t z m
  have mem {a} (h : S.mem a κ) : S.mem a W := ZF.v_ordinal_mem_l pairs zf v h
  exact ZF.v_kpair_mem_l zf lim v (ZF.v_kpair_mem_l zf lim v (mem h) (mem j) l)
    (ZF.v_kpair_mem_l zf lim v (mem (r.1.1.1 _ i _ u)) (mem (b _ s)) e) k

set_predicate Recorded_d / recorded_m (D V b f p n F x y a q) in S :=
  ⟪∃ r, entry_sat_l(r,q,F) ∧ shows_sat_l(D,V,b,f,p,n,r,x,y,a)⟫

def Code (κ d B D V b f p n F A : S.Domain) : Prop :=
  ∀ {x y a q}, S.mem x κ → S.mem y κ → S.mem a d → S.mem q B →
    (Cell_d (S := S) A x y a q ↔ Recorded_d (S := S) D V b f p n F x y a q)

include Z in
theoremₛ encode (κ d B D V b f p n F : S.Domain) :
    ∃ A, Supported (S := S) κ d B A ∧ Code (S := S) κ d B D V b f p n F A := by
  obtain ⟨T,t⟩ := box_space Z κ d B
  obtainₛ A, read := ⟪z ∈ T | ∃ x y a q, box_sat_l(z,x,y,a,q) ∧
    recorded_sat_l(D,V,b,f,p,n,F,x,y,a,q)⟫
  refine ⟨A,fun z m => (t _).mp ((read _).mp m).1,?_⟩
  intro x y a q i j k l
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨_,_,_,_,_,g,h⟩ := (read _).mp m
    obtain ⟨rfl,rfl,rfl,rfl⟩ := box_injective e g
    exact h
  intro h
  obtain ⟨u,e⟩ := pairs.total x y
  obtain ⟨v,g⟩ := pairs.total a q
  obtain ⟨z,s⟩ := pairs.total u v
  have o := box_of s e g
  exact ⟨z,(read _).mpr ⟨(t _).mpr ⟨x,i,y,j,a,k,q,l,o⟩,x,y,a,q,o,h⟩,o⟩

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
