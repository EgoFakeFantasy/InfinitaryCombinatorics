import Formalizations.CHBracket.CutProjection
import Formalizations.CHBracket.CutFiniteMeet

/-!
# Keeping the Boolean computation in the smaller universe

The allowed family may be a transitive model with only Separation,
without the whole regular open algebra as a member. Closure under
the displayed operations suffices for all the finite meets.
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

set_predicate ClosedInf_d / closedInf_m (B Y X) in S :=
  ⟪X ⊆ Y → ∃ U ∈ Y, Inf_d(B,X,U)⟫

set_predicate Minimum_d / minimum_m (B R p U) in S :=
  ⟪Open_d(B,R,U) ∧ p ∈ U ∧ ∀ A, Open_d(B,R,A) → p ∈ A → U ⊆ A⟫

namespace System
variable (P : System S J)
variable {d U V W X Y K : S.Domain}

structure Closed (P : System S J) (Y : S.Domain) : Prop where
  top : S.mem P.B Y
  inter : ∀ U V, S.mem U Y → S.mem V Y → ∃ W, S.mem W Y ∧ Inter_d (S := S) U V W
  value : ∀ p, P.Has p → ∃ U, S.mem U Y ∧ P.Value p U
  project : ∀ i, S.mem i J → ∀ U, S.mem U Y → ∃ V, S.mem V Y ∧ P.Pr i U V

theorem Closed.inf {P : System S J} (c : P.Closed Y) (hw : S.IsOmega w)
    (fin : Finite_d (pairing P.z) w X) (s : S.MemberSubset X Y) :
    ∃ U, S.mem U Y ∧ P.Infimum X U := by
  let ρ := ((Definable.nilEnv P.B).push P.B).push Y
  let φ : UnarySchema 2 := { code := closedₛ closedInf_m (.bound 2) (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ ClosedInf_d (S := S) P.B Y A :=
    readₛ closedInf_sat_l (ρ.push A) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ X from (read X).mp h s
  refine ZF.finite_ind_l (pairing P.z) P.zf hw φ ρ ?_ ?_ X fin
  · intro E e
    exact (read E).mpr (fun _ => ⟨P.B,c.top,fun _ =>
      ⟨fun h => ⟨h,fun _ a => (e _ a).elim⟩,And.left⟩⟩)
  intro A x D _ ih t
  apply (read D).mpr
  intro l
  obtain ⟨U,u,b⟩ := (read _).mp ih fun _ a => l _ ((t _).mpr (.inl a))
  obtain ⟨V,v,h⟩ := c.inter _ _ u (l x ((t _).mpr (.inr rfl)))
  exact ⟨V,v,P.inf_insert b t h⟩

theorem closed_power (t : S.IsPowerSetOf Y P.B) : P.Closed Y := by
  have Z := P.zf
  refine ⟨(t _).mpr (fun _ h => h),?_,?_,?_⟩
  · intro U V u _
    obtainₛ W, h := ⟪p ∈ U | p ∈ V⟫
    exact ⟨W,(t _).mpr (fun _ k => (t _).mp u _ ((h _).mp k).1),h⟩
  · intro p h
    obtain ⟨U,u⟩ := P.value h
    exact ⟨U,(t _).mpr u.1.1,u⟩
  intro i _ U _
  obtain ⟨V,v⟩ := P.projection i U
  exact ⟨V,(t _).mpr v.1,v⟩

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
