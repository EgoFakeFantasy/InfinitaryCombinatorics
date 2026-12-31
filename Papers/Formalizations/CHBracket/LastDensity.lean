import Formalizations.CHBracket.LastCofinal
import Formalizations.CHBracket.PrefixSacks

/-!
# Meeting all final requirements with one Sacks generic

The set of accepted indices is formed by separation in the final
extension. Density is only required in the earlier model.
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
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}

set_predicate Beyond_d / beyond_m (X Y i p) in S :=
  ⟪∃ j ∈ X, i ∈ j ∧ rd_entry0_sat_l(j,p,Y)⟫

set_predicate Frequent_d / frequent_m (X B R Y) in S :=
  ⟪∀ i ∈ X, ∀ p ∈ B, ∃ q ∈ B, rd_entry0_sat_l(q,p,R) ∧ Beyond_d(X,Y,i,q)⟫

include Z in
theoremₛ meet_each {G : S.Domain → Prop} (g : Generic_d S B R B G)
    (f : Frequent_d (S := S) X B R Y) (i : S.Domain) (m : S.mem i X) :
    ∃ j, S.mem j X ∧ S.mem i j ∧ ∃ p, G p ∧ Rd_entry_d j p Y := by
  let ρ := (((Definable.nilEnv X).push X).push Y).push i
  let φ : UnarySchema 3 := { code := closedₛ beyond_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Beyond_d (S := S) X Y i p :=
    readₛ beyond_sat_l Z.1 (ρ.push p) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨p,l,w⟩ := Mathias.meet Z g φ ρ (fun q h => by
    obtain ⟨r,k,a,u⟩ := f i m q h
    exact ⟨r,k,a,(read _).mpr u⟩)
  obtain ⟨j,h,b,k⟩ := (read _).mp w
  exact ⟨j,h,b,p,l,k⟩

end Last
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
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}
namespace SacksStep
variable {t : A.Stage i} (P : t.SacksStep) {Y : t.N.Domain}
open Last

def Often (Y : t.N.Domain) :=
  Frequent_d (S := t.N) (t.e A.P.X) P.Q P.V Y

theorem many (f : P.Often Y) :
    ∃ I, A.N.MemberSubset I (A.e A.P.X) ∧
      (∀ u, A.N.mem u (A.e A.P.X) → ∃ v, A.N.mem v I ∧ A.N.mem u v) ∧
      ∀ v, A.N.mem v I → ∃ r p, t.j r = v ∧ t.N.mem r (t.e A.P.X) ∧
        A.N.mem (t.j p) P.H ∧ Rd_entry_d r p Y := by
  let X := t.j (t.e A.P.X)
  let F := t.j Y
  let G := P.H
  have K := ZFC.models_zf_l A.map.zfc
  obtainₛ I, m := ⟪i ∈ X | ∃ p ∈ G, rd_entry0_sat_l(i,p,F)⟫
  rw [← t.commute]
  refine ⟨I,fun _ h => ((m _).mp h).1,?_,?_⟩
  · intro u h
    obtain ⟨r,i,rfl⟩ := (t.pre.full _ _).mp h
    obtain ⟨s,n,k,p,b,e⟩ := meet_each t.map.zfc P.gen f r i
    exact ⟨_,(m (t.j s)).mpr ⟨t.mem_iff.mpr n,t.j p,b,t.entry_iff.mp e⟩,t.mem_iff.mpr k⟩
  intro v w
  obtain ⟨x,p,b,e⟩ := (m _).mp w
  obtain ⟨r,l,rfl⟩ := (t.pre.full _ _).mp x
  obtain ⟨p',_,rfl⟩ := (t.pre.full _ _).mp (P.sub _ b)
  exact ⟨r,p',rfl,l,b,t.entry_iff.mpr e⟩

end SacksStep
end Stage
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
