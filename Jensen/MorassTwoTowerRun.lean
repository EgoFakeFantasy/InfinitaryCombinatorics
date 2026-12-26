import MorassTwoTowerAdvance

/-! # One internal recursion of length κ

The parameter tables are used unchanged up to the starting index.
Every later step respects the same request table. Transfinite
dependent choice supplies a sequence in the model, including at
externally ill-founded indices.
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


variable (I : kpair_convention_l.Interpretation M) in
set_predicate NextTower_d / morassTwoNextTower_m (κ D U j P R z) in M using I :=
  ⟪∃ h E T, Formula.satisfies_isDomain_iff(h,R) ∧ kpair_sat_l(z,E,T) ∧
    TowerAt_d(κ,E,T,h) ∧ KeepsPast_d(R,h,E,T) ∧
    (Le_d(h,j) → kpair_sat_l(z,D,U)) ∧ (j ∈ h → Respects_d(P,E,T,h))⟫

structure TowerRun (Z : M.Models ZF) (κ D U j P R H : M.Domain) : Prop where
  chain : TowerChain Z κ R H
  fixed : ∀ i, M.mem i H → Le_d i j → Cell_d R i D U
  rule : ∀ i, M.mem i H → M.mem j i → ∀ E T, Cell_d R i E T → Respects_d P E T i

namespace TowerRun

theoremₛ read (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextTower_d (pairs Z) κ D U j P R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) R H) :
    TowerRun Z κ D U j P R H := by
  have step {i z} (ih : M.mem i H) (iz : Rd_entry_d i z R) :
      ∃ E T, KPair_d M z E T ∧ TowerAt_d (pairs Z) κ E T i ∧ KeepsPast_d R i E T ∧
        (Le_d i j → KPair_d M z D U) ∧ (M.mem j i → Respects_d P E T i) := by
    obtain ⟨F,r,u⟩ := run.2 i ih z iz
    obtain ⟨k,E,T,d,m,v,p,b,q⟩ := (sat _ _).mp u
    obtain rfl := d.eq Z.1 (r.isDomainOf run.1.2.2 (run.1.1.transitive _ ih))
    exact ⟨E,T,m,v,fun _ l _ _ c => p _ l _ _ ((restrict_cells r l).mpr c),b,q⟩
  refine ⟨⟨run.1,?_,?_⟩,?_,?_⟩
  · intro i ih
    obtain ⟨z,iz⟩ := (run.1.2.2 _).mp ih
    obtain ⟨E,T,m,v,_⟩ := step ih iz
    exact ⟨E,T,⟨z,iz,m⟩,v⟩
  · rintro i k ik kh A B E T c ⟨z,kz,h⟩
    obtain ⟨_,_,m,_,p,_⟩ := step kh kz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h m
    exact p _ ik _ _ c
  · intro i ih ij
    obtain ⟨z,iz⟩ := (run.1.2.2 _).mp ih
    obtain ⟨_,_,_,_,_,b,_⟩ := step ih iz
    exact ⟨z,iz,b ij⟩
  rintro i ih ji E T ⟨z,iz,h⟩
  obtain ⟨_,_,m,_,_,_,q⟩ := step ih iz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h m
  exact q ji

theoremₛ exists_run (s : TowerAt_d (pairs Z) κ D U j) (base : Base Z ω κ) (P : M.Domain) :
    ∃ R, TowerRun Z κ D U j P R κ := by
  let I := pairs Z
  let ρ : Env M 5 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1)
    |>.push D |>.push U |>.push j |>.push P
  let φ : BinarySchema 5 := {code :=
    closedₛ morassTwoNextTower_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextTower_d I κ D U j P R z :=
    readₛ morassTwoNextTower_sat_l I Z.1 ..
  obtain ⟨R,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro h F hk seq
    have hist := read Z sat seq
    by_cases hj : Le_d h j
    · obtain ⟨z,p⟩ := I.total D U
      refine ⟨z,(sat F z).mpr ⟨h,D,U,seq.1.2.2,p,s.prefix hj base.ord,?_,fun _ => p,
        fun l => (hj.not_lt Z s.ord l).elim⟩⟩
      intro i ih E T c
      obtain ⟨rfl,rfl⟩ := hist.chain.same c (hist.fixed _ ih (.inr (hj.below s.ord ih)))
      exact Keeps_d.ident _ _ _
    have jh := Le_d.lt_of_not_rev Z s.ord (base.ord.mem hk) hj
    obtain ⟨E,T,a,p,v⟩ := hist.chain.advance base P jh hk
    obtain ⟨z,q⟩ := I.total E T
    exact ⟨z,(sat F z).mpr ⟨h,E,T,seq.1.2.2,q,a,p,fun m => (hj m).elim,fun _ => v⟩⟩)
  exact ⟨R,read Z sat run⟩

end TowerRun

end InfinitaryCombinatorics.Jensen.MorassTwo
