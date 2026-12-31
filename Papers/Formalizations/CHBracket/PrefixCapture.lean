import Formalizations.CHBracket.PrefixStage
import Formalizations.CHBracket.MeasureExtension

/-!
# Capturing small data below one stage

This applies to arbitrary new subsets of ground sets of size less than
the iteration length and to small new subsets of larger ground sets.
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
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}

theorem contains_of_reading (s : A.N.MemberSubset Z (A.e X)) (u : A.ReadingAt X Z F t.B) :
    t.Contains Z := by
  have K := ZFC.models_zf_l t.map.zfc
  obtain ⟨G,g⟩ := t.filter_set
  let V := t.e X
  let D := t.e F
  obtainₛ Y, y := ⟪r ∈ V | ∃ p ∈ G, rd_entry0_sat_l(r,p,D)⟫
  refine ⟨Y,A.map.zfc.1.eq_of_same_members _ Z (fun z => ?_)⟩
  constructor
  · intro l
    obtain ⟨a,m,rfl⟩ := (t.pre.full _ _).mp l
    obtain ⟨h,p,k,v⟩ := (y _).mp m
    obtain ⟨x,i,rfl⟩ := (t.map.full _ _).mp h
    obtain ⟨q,w,rfl⟩ := (g _).mp k
    rw [t.commute]
    exact (u _ i).mpr ⟨_,w,t.check_entry.mpr v⟩
  intro b
  obtain ⟨x,k,rfl⟩ := (A.map.full _ _).mp (s _ b)
  obtain ⟨p,l,m⟩ := (u x k).mp b
  exact (t.pre.full _ _).mpr ⟨t.e x,(y _).mpr ⟨t.check_mem.mpr k,
    t.e p,(g _).mpr ⟨_,l,rfl⟩,t.check_entry.mp m⟩,t.commute _⟩

end Stage

def Early (Z : A.N.Domain) :=
  ∃ γ, M.mem γ A.length ∧ ∀ i, M.MemberSubset γ i → ∀ t : A.Stage i, t.Contains Z

theorem capture (s : SmallSet_d (pairing A.P.z) A.length X)
    (v : A.N.MemberSubset Z (A.e X)) : A.Early Z := by
  obtain ⟨γ,F,h,u⟩ := A.bounded_reading s Z
  exact ⟨_,h,fun i b t => t.contains_of_reading v (u i t.early b _ _ t.row)⟩

theorem small_data (s : A.SmallFamily Z) (v : A.N.MemberSubset Z (A.e X)) : A.Early Z := by
  by_cases a : ∃ x, M.mem x X
  · obtain ⟨_,_,h,b⟩ := A.small_cover v s a
    exact A.capture h b
  apply A.capture (SmallSet_d.ordinal A.P.z (A.P.omega_lt A.ready.2.1))
  intro z k
  obtain ⟨x,i,_⟩ := (A.map.full _ _).mp (v _ k)
  exact (a ⟨_,i⟩).elim

theorem both_early (s : A.Early Z) (u : A.Early W) :
    ∃ γ, M.mem γ A.length ∧ ∀ i, M.MemberSubset γ i →
      ∀ t : A.Stage i, t.Contains Z ∧ t.Contains W := by
  obtain ⟨g,k,m⟩ := s
  obtain ⟨h,l,n⟩ := u
  have o := A.P.ordinal
  rcases KP.ordinal_trichotomy_l A.ground_kp (o.mem k) (o.mem l) with rfl|a|a
  · exact ⟨_,l,fun _ s t => ⟨m _ s t,n _ s t⟩⟩
  · exact ⟨_,l,fun _ s t => ⟨m _ (fun _ v => s _ ((o.mem l).transitive _ a _ v)) t,n _ s t⟩⟩
  exact ⟨_,k,fun _ s t => ⟨m _ s t,n _ (fun _ v => s _ ((o.mem k).transitive _ a _ v)) t⟩⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
