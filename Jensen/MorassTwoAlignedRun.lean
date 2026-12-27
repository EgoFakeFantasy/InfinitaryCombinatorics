import MorassTwoAligned

/-! # Internal recursion with fixed projections and prescribed entrances

The recursive relation keeps every table already chosen. Its limit
obligation is local to a single union, so that a failure of the lifting
algorithm can be witnessed by a history of length strictly below κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate NextAligned_d / morassTwoNextAligned_m (κ V P R z) in M using I :=
  ⟪∃ h E T, Formula.satisfies_isDomain_iff(h,R) ∧ kpair_sat_l(z,E,T) ∧
    TowerAt_d(κ,E,T,h) ∧ KeepsPast_d(R,h,E,T) ∧ SeenThrough_d(T,V,h) ∧ Follows_d(P,E,T,h)⟫

set_predicate Routed_d / morassTwoRouted_m (κ V P E T) in M using I :=
  ⟪ProperTables_d(κ,E,T) ∧ Projects_d(T,V,κ) ∧ ∀ j ∈ κ, Follows_d(P,E,T,j)⟫

end

namespace Aligned

theoremₛ read (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextAligned_d (pairs Z) κ V P R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) R H) :
    Aligned Z κ V P R H := by
  have step {i z} (ih : M.mem i H) (iz : Rd_entry_d i z R) :
      ∃ E T, KPair_d M z E T ∧ TowerAt_d (pairs Z) κ E T i ∧ KeepsPast_d R i E T ∧
        SeenThrough_d T V i ∧ Follows_d P E T i := by
    obtain ⟨F,r,u⟩ := run.2 i ih z iz
    obtain ⟨k,E,T,d,m,v,p,b,q⟩ := (sat _ _).mp u
    obtain rfl := d.eq Z.1 (r.isDomainOf run.1.2.2 (run.1.1.transitive _ ih))
    exact ⟨E,T,m,v,fun _ l _ _ c => p _ l _ _ ((restrict_cells r l).mpr c),b,q⟩
  refine ⟨⟨run.1,?_,?_⟩,?_⟩
  · intro i ih
    obtain ⟨z,iz⟩ := (run.1.2.2 _).mp ih
    obtain ⟨E,T,m,v,_⟩ := step ih iz
    exact ⟨E,T,⟨z,iz,m⟩,v⟩
  · rintro i k ik kh A B E T c ⟨z,kz,h⟩
    obtain ⟨_,_,m,_,p,_⟩ := step kh kz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h m
    exact p _ ik _ _ c
  rintro i ih E T ⟨z,iz,h⟩
  obtain ⟨_,_,m,_,_,q⟩ := step ih iz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h m
  exact q

theoremₛ recursion (base : Base Z ω κ) (st : Stage Z V κ) (plan : SplitPlan_d κ V P)
    (close : ∀ H R, M.mem H κ → M.IsLimitOrdinal H → Aligned Z κ V P R H →
      ∃ E T, TowerAt_d (pairs Z) κ E T H ∧ KeepsPast_d R H E T ∧ SeenThrough_d T V H) :
    ∃ R, Aligned Z κ V P R κ := by
  let I := pairs Z
  let ρ : Env M 3 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push V |>.push P
  let φ : BinarySchema 3 := {code :=
    closedₛ morassTwoNextAligned_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextAligned_d I κ V P R z :=
    readₛ morassTwoNextAligned_sat_l I Z.1 ..
  obtain ⟨R,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro H F hk seq
    have hist := read Z sat seq
    suffices ∃ E T, TowerAt_d I κ E T H ∧ KeepsPast_d F H E T ∧
        SeenThrough_d T V H ∧ Follows_d P E T H by
      obtain ⟨E,T,s⟩ := this
      obtain ⟨z,q⟩ := I.total E T
      exact ⟨z,(sat _ _).mpr ⟨H,E,T,seq.1.2.2,q,s⟩⟩
    by_cases ne : ∃ j, M.mem j H
    · obtain ⟨j,jh⟩ := ne
      rcases limit_or_next Z (base.ord.mem hk) jh with lim|⟨_,hj⟩
      · obtain ⟨E,T,s,r,w⟩ := close _ _ hk lim hist
        exact ⟨E,T,s,r,w,fun n => (n lim).elim⟩
      exact hist.successor base st plan hk hj
    have empty : ∀ x, ¬ M.mem x H := fun x m => ne ⟨x,m⟩
    obtain ⟨E,T,t,q⟩ := seen_zero base st hk empty P
    exact ⟨E,T,t,fun _ m => (empty _ m).elim,q⟩)
  exact ⟨R,read Z sat run⟩

theoremₛ finish (ctx : Aligned Z κ V P R κ) (base : Base Z ω κ) (st : Stage Z V κ) :
    ∃ E T, Routed_d (pairs Z) κ V P E T := by
  obtain ⟨E,T,s,past⟩ := ctx.toTowerChain.complete base
  exact ⟨E,T,s,ctx.projects past st (fun _ m => m),ctx.follows past base.ord⟩

end Aligned

end InfinitaryCombinatorics.Jensen.MorassTwo
