import Formalizations.CHBracket.MarkedHom

/-!
# Preservation of every internally finite meet

The recursion is on the finite subsets of the ground. In particular,
the number of children at an assignment can be nonstandard externally.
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
variable {J i j p q a b c x y : S.Domain}

set_predicate Inf_d / inf_m (B X U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ ∀ V ∈ X, p ∈ V⟫

set_predicate InfImage_d / infImage_m (B G X U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ ∀ V ∈ X, ∀ W, rd_entry0_sat_l(V,W,G) → p ∈ W⟫

set_predicate FiniteMeet_d / finiteMeet_m (B C K G X) in S :=
  ⟪X ⊆ K → ∃ U V, Inf_d(C,X,U) ∧ rd_entry0_sat_l(U,V,G) ∧ InfImage_d(B,G,X,V)⟫

namespace System
variable (P : System S J) {U V W X : S.Domain}

abbrev Infimum (X U) := Inf_d (S := S) P.B X U

theorem infimum (X) : ∃ U, P.Infimum X U := by
  have Z := P.zf
  let B := P.B
  obtainₛ U, h := ⟪p ∈ B | ∀ V ∈ X, p ∈ V⟫
  exact ⟨U,h⟩

theorem inf_unique (u : P.Infimum X U) (v : P.Infimum X V) : U = V :=
  P.z.1.eq_of_same_members _ _ fun p => (u p).trans (v p).symm

theorem inf_open (s : ∀ V, S.mem V X → P.Open V) (u : P.Infimum X U) : P.Open U := by
  refine ⟨fun _ h => ((u _).mp h).1,?_,?_⟩
  · intro p h q m r
    exact (u _).mpr ⟨m,fun V a => (s _ a).2.1 _ (((u _).mp h).2 V a) _ m r⟩
  intro p h d
  refine (u _).mpr ⟨h,fun V a => (s _ a).2.2 _ h ?_⟩
  intro q m e
  obtain ⟨x,k,l,t⟩ := d q m e
  exact ⟨x,k,l,((u _).mp t).2 V a⟩

theorem inf_early (s : ∀ V, S.mem V X → P.Early i V) (u : P.Infimum X U) : P.Early i U :=
  fun _ h _ k l => (u _).mpr ⟨k,fun V a => s _ a _ (((u _).mp h).2 V a) _ k l⟩

theorem inf_insert {Y} (v : P.Infimum X U)
    (t : ∀ x, S.mem x Y ↔ S.mem x X ∨ x = V) (l : Inter_d (S := S) U V W) :
    P.Infimum Y W := by
  intro p
  rw [l p,v p]
  exact ⟨fun ⟨⟨h,g⟩,e⟩ => ⟨h,fun x a => ((t _).mp a).elim (g x) (fun y => y.symm ▸ e)⟩,
    fun ⟨h,g⟩ => ⟨⟨h,fun x a => g x ((t _).mpr (.inl a))⟩,g V ((t _).mpr (.inr rfl))⟩⟩

end System

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
    {d U V W X : S.Domain}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

theorem finite_meet (hw : S.IsOmega w) (fin : Finite_d I w X)
    (s : S.MemberSubset X π.dom) :
    ∃ U V, Q.Infimum X U ∧ π.Maps U V ∧ InfImage_d (S := S) P.B π.graph X V := by
  let ρ := ((((Definable.nilEnv P.B).push P.B).push Q.B).push π.dom).push π.graph
  let φ : UnarySchema 4 := {
    code := closedₛ finiteMeet_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read Y : φ.denote ρ Y ↔ FiniteMeet_d (S := S) P.B Q.B π.dom π.graph Y :=
    readₛ finiteMeet_sat_l P.z.1 (ρ.push Y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices g : φ.denote ρ X from (read X).mp g s
  refine ZF.finite_ind_l I P.zf hw φ ρ ?_ ?_ X fin
  · intro E e
    exact (read E).mpr (fun _ => ⟨Q.B,P.B,
      fun _ => ⟨fun t => ⟨t,fun _ l => (e _ l).elim⟩,And.left⟩,π.top,
      fun _ => ⟨fun t => ⟨t,fun _ l => (e _ l).elim⟩,And.left⟩⟩)
  intro A x Y _ ih h
  apply (read Y).mpr
  intro sub
  obtain ⟨a,b,g,t,r⟩ := (read A).mp ih (fun _ l => sub _ ((h _).mpr (.inl l)))
  have xo := (π.input x).mp (sub _ ((h x).mpr (.inr rfl)))
  obtain ⟨y,f⟩ := π.total xo
  obtain ⟨U',o,u⟩ := Q.meet (π.domain t) xo
  obtain ⟨V',z⟩ := π.total o
  have v := π.meet t f z u
  refine ⟨U',V',Q.inf_insert g h u,z,fun p => ?_⟩
  rw [v p,r p]
  constructor
  · rintro ⟨⟨l,c⟩,q⟩
    refine ⟨l,fun a' m' b' e => ?_⟩
    rcases (h _).mp m' with i'|rfl
    · exact c _ i' _ e
    exact π.unique f e ▸ q
  exact fun ⟨l,c⟩ => ⟨⟨l,fun a' j => c _ ((h _).mpr (.inl j))⟩,c _ ((h _).mpr (.inr rfl)) y f⟩

theorem finite_hit (hw : S.IsOmega w) (fin : Finite_d I w X)
    (u : Q.Infimum X U) (t : π.Maps U V) (h : P.Has d)
    (s : ∀ A, S.mem A X → Q.Open A ∧ ∀ B, π.Maps A B → S.mem d B) : S.mem d V := by
  obtain ⟨Y,Z,y,g,z⟩ := π.finite_meet hw fin (fun _ a => (π.input _).mpr (s _ a).1)
  have eq := Q.inf_unique y u
  subst Y
  exact π.unique g t ▸ (z _).mpr ⟨h,fun _ a => (s _ a).2⟩

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
