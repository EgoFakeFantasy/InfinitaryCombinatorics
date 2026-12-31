import Formalizations.CHBracket.OrdinalCritical
import Formalizations.CHBracket.ColorReading

/-!
# Every internally finite palette restriction is available

The ground model proves finite closure of each transitive model.
No enumeration by external natural numbers is used. A subset of a
fixed initial segment is fixed by each map that fixes the segment
and its members.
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
open Palette

set_predicate InScope_d / inScope_m (U X) in S :=
  ⟪X ⊆ U → X ∈ U⟫

set_predicate Included_d / included_m (X Y) in S :=
  ⟪∀ x ∈ X, x ∈ Y⟫

theorem included_delta {n} (X Y : Term n) : (included_m X Y).IsDelta0 :=
  .forallMem _ (.mem ..)

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem insert {A a D} (t : ∀ x, S.mem x D ↔ S.mem x A ∨ x = a)
    (s : S.mem A M.U) (p : S.mem a M.U) : S.mem D M.U := by
  let X : M.X.Domain := ⟨_,s⟩
  let b : M.X.Domain := ⟨_,p⟩
  obtain ⟨Y,y⟩ := KP.exists_insert (ZFCMinus.models_kp_l M.theory) X b
  suffices D = Y.val by exact this.symm ▸ Y.property
  apply M.z.1.eq_of_same_members
  intro x
  rw [t]
  constructor
  · rintro (h|rfl)
    · exact (y ⟨_,M.down s h⟩).mpr (.inl h)
    exact (y b).mpr (.inr rfl)
  intro q
  exact ((y ⟨_,M.down Y.property q⟩).mp q).imp id (congrArg Subtype.val)

theorem finite {X} (hw : S.IsOmega w) (fin : Finite_d (pairing M.z) w X)
    (s : S.MemberSubset X M.U) : S.mem X M.U := by
  let ρ := (Definable.nilEnv M.U).push M.U
  let φ : UnarySchema 1 := { code := closedₛ inScope_m (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ InScope_d (S := S) M.U A :=
    readₛ inScope_sat_l (ρ.push A) (.bound 1) .newest
  suffices h : φ.denote ρ X from (read X).mp h s
  refine ZF.finite_ind_l (pairing M.z) (ZFC.models_zf_l M.z) hw φ ρ ?_ ?_ X fin
  · intro E e
    apply (read _).mpr
    intro _
    obtain ⟨x,m⟩ := M.ne
    let a : M.X.Domain := ⟨_,m⟩
    obtain ⟨Y,y⟩ := KP.difference_exists_d (ZFCMinus.models_kp_l M.theory) a a
    suffices E = Y.val by exact this.symm ▸ Y.property
    apply M.z.1.eq_of_same_members
    intro q
    exact iff_of_false (e q) fun t => by
      obtain ⟨k,l⟩ := (y ⟨_,M.down Y.property t⟩).mp t
      exact l k
  intro A a D _ ih t
  apply (read D).mpr
  intro l
  exact M.insert t ((read A).mp ih (fun x h => l x ((t _).mpr (.inl h)))) (l _ ((t _).mpr (.inr rfl)))

theorem included (X Y : M.X.Domain) :
    Included_d (S := M.X) X Y ↔ Included_d (S := S) X.val Y.val := by
  let ρ : Env M.X 2 := ⟨![X,Y],fun _ => X⟩
  exact (included_sat_l ρ (.bound 0) (.bound 1)).symm.trans
    ((M.delta (included_delta ..) ρ).trans (included_sat_l _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem included (X Y : M.X.Domain) :
    Included_d (S := S) X.val Y.val ↔
      Included_d (S := S) (e.map X).val (e.map Y).val := by
  let ρ : Env M.X 2 := ⟨![X,Y],fun _ => X⟩
  rw [← M.included X Y,← N.included (e.map X) (e.map Y)]
  exact (included_sat_l ρ (.bound 0) (.bound 1)).symm.trans
    ((e.transfer (included_m_freeClosed _ _ rfl rfl) ρ).trans
      (included_sat_l _ _ _))

theorem fixed_subset {k d E : M.X.Domain} (f : e.Fixes k) (i : S.mem d.val k.val)
    (o : S.IsOrdinal k.val) (l : S.MemberSubset E.val d.val) : (e.map E).val = E.val := by
  have t : S.MemberSubset (e.map E).val (e.map d).val := (e.included E d).mp l
  have a : (e.map d).val = d.val := f _ i
  rw [a] at t
  apply M.z.1.eq_of_same_members
  intro x
  have r (m : S.mem x d.val) := e.point f (o.transitive _ i _ m) E
  exact ⟨fun h => (r (t _ h)).mpr h,fun h => (r (l _ h)).mp h⟩

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
