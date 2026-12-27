import Formalizations.CHBracket.StageDemand

/-!
# One finite budget covering all demands from a finite history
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
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

set_predicate Enlarge_d / stageEnlarge_m (E U n H J C) in S :=
  ⟪∀ j ∈ J, ∀ x p A, rd_entry0_sat_l(j,x,H) → kpair0_sat_l(x,p,A) →
    A ⊆ C ∧ Request_d(E,U,n,p,C)⟫

set_predicate Room_d / stageRoom_m (E U n H X J) in S :=
  ⟪J ⊆ n → ∃ C ∈ X, Enlarge_d(E,U,n,H,J,C)⟫

namespace Grades
variable (g₀ : Grades π w)

theorem room (hw : S.IsOmega w) (book : π.Book w U) (space : g₀.Space X)
    (hn : S.mem n w)
    (history : ∀ j, S.mem j n → ∃ x p A, Rd_entry_d j x H ∧ KPair_d S x p A ∧ π.Has p ∧ S.mem A X)
    (fn : S.IsSetFunction (pairing π.z) H) :
    ∃ C, S.mem C X ∧ Enlarge_d (S := S) g₀.E U n H n C := by
  have zf' := ZFC.models_zf_l π.z
  let ρ := (((((Definable.nilEnv g₀.E).push g₀.E).push U).push n).push H).push X
  let φ : UnarySchema 5 := {
    code := closedₛ stageRoom_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read J : φ.denote ρ J ↔ Room_d (S := S) g₀.E U n H X J :=
    readₛ stageRoom_sat_l π.z.1 (ρ.push J) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices g : φ.denote ρ n from (read n).mp g (fun _ e => e)
  refine ZF.finite_ind_l (pairing π.z) zf' hw φ ρ ?_ ?_ n
    ⟨n,hn,ZF.exists_inclusionInjection zf' _ (fun _ m => m)⟩
  · intro O e
    have h : g₀.Mask O := ⟨fun _ v => (e _ v).elim,
      fun _ _ _ _ ⟨_,_,m⟩ => (e _ m).elim⟩
    exact (read O).mpr fun _ => ⟨O,(space _).mpr
      ⟨h,ZF.finite_empty_l _ zf' hw e⟩,fun _ m => (e _ m).elim⟩
  intro J j T _ ih add
  refine (read _).mpr fun sub => ?_
  have l : S.MemberSubset J n := fun _ e => sub _ ((add _).mpr (.inl e))
  obtain ⟨C,c,m⟩ := (read _).mp ih l
  obtain ⟨x,p,A,e,k₀,hp,a⟩ := history _ (sub _ ((add _).mpr (.inr rfl)))
  obtain ⟨D,d,u⟩ := g₀.request hw book hn hp
  obtain ⟨F,f,i₁,i₂⟩ := g₀.budget_union hw ((space _).mp a) d
  obtain ⟨W,v,s,t⟩ := g₀.budget_union hw ((space _).mp c) f
  refine ⟨W,(space _).mpr v,?_⟩
  intro k hk y q B z o
  rcases (add _).mp hk with b|rfl
  · obtain ⟨w',r⟩ := m k b y q B z o
    exact ⟨fun _ b' => s _ (w' _ b'),g₀.request_mono r s⟩
  obtain rfl := fn.2 _ _ _ z e
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k₀ o
  exact ⟨fun _ b => t _ (i₁ _ b),g₀.request_mono u (fun _ b => t _ (i₂ _ b))⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
