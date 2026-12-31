import Formalizations.CHBracket.CohenNeighbors
import Formalizations.CHBracket.RelativeBound

/-!
# A free pair for a definable map with finite values

The union of the forbidden sets for a countably infinite family is
countable. A vertex outside the union excludes only finitely many
members of the family in the reverse direction.

Haoxuan Ye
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
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


include Z in
theorem countable_sample (hw : S.IsOmega w) (hk : S.IsHartogsNumber (pairing Z) k w)
    (a : S.Equinumerous (pairing Z) k A) :
    ∃ W, S.MemberSubset W A ∧ S.Equinumerous (pairing Z) w W := by
  have z := ZFC.models_zf_l Z
  let I := pairing Z
  have wk := (hk.2 _ (ZF.omega_cardinal_l I z hw).1).mpr
    (ZF.exists_inclusionInjection z I (fun _ => id))
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := le_comp z (ZF.exists_inclusionInjection z I (hk.1.transitive _ wk))
    (show S.CardinalLessOrEqual I k A from ⟨_,hf.1⟩)
  obtain ⟨W,hW⟩ := ZF.exists_range_of_setFunction z I hg.1.1 hg.1.2.1
  refine ⟨W,fun y hy => ?_,g,⟨⟨hg.1.1,hg.1.2.1,?_⟩,hg.2⟩,?_⟩
  · obtain ⟨x,hxy⟩ := (hW y).mp hy
    exact hg.1.output_mem_of_pairMember hxy
  · intro x hx
    obtain ⟨y,_,hxy⟩ := hg.1.2.2 x hx
    exact ⟨y,(hW y).mpr ⟨x,hxy⟩,hxy⟩
  intro y hy
  obtain ⟨x,hxy⟩ := (hW y).mp hy
  exact ⟨x,hg.1.input_mem_of_pairMember hxy,hxy⟩

include Z in
theoremₛ free_pair (hw : S.IsOmega w) (hk : S.IsHartogsNumber pairs k w)
    (a : S.Equinumerous pairs k A) {r : ℕ} (φ : BinarySchema r) (ρ : Env S r)
    (finite : ∀ i, S.mem i A → ∃ Y, Finite_d pairs w Y ∧
      ∀ j, S.mem j A → φ.denote ρ i j → S.mem j Y) :
    ∃ i, S.mem i A ∧ ∃ j, S.mem j A ∧ ¬ φ.denote ρ i j ∧ ¬ φ.denote ρ j i := by
  obtain ⟨W,sub,e⟩ := countable_sample Z hw hk a
  obtain ⟨f,hf⟩ := e.symm zf pairs
  obtain ⟨g,hg⟩ := e
  have out : ∃ j, S.mem j A ∧ ∀ i, S.mem i W → ¬ φ.denote ρ i j := by
    by_contra! all
    obtain ⟨h,u⟩ := a
    apply hk.not_cardinalLessOrEqual kp
    apply le_comp zf (show S.CardinalLessOrEqual pairs k A from ⟨h,u.1⟩)
    refine ZFC.countable_cover_l pairs Z hw φ ρ ⟨f,hf.1⟩ ?_ all
    intro i m D d
    obtain ⟨Y,y,cov⟩ := finite _ (sub _ m)
    apply ZF.finite_countable_l pairs zf hw
    apply ZF.finite_subset_l pairs zf y
    intro j h
    exact cov _ ((d _).mp h).1 ((d _).mp h).2
  obtain ⟨j,t,avoid⟩ := out
  obtain ⟨Y,⟨n,p,le⟩,cov⟩ := finite _ t
  have left : ∃ i, S.mem i W ∧ ¬ S.mem i Y := by
    by_contra! h
    exact ZF.omega_not_le_finite_l pairs zf hw _ p
      (le_comp zf (show S.CardinalLessOrEqual pairs w W from ⟨g,hg.1⟩)
        (le_comp zf (ZF.exists_inclusionInjection zf pairs h) le))
  obtain ⟨i,u,h⟩ := left
  exact ⟨i,sub _ u,j,t,avoid _ u,fun r => h (cov _ (sub _ u) r)⟩

set_predicate Permit_d / permit_m (b G T i p) in S :=
  ⟪p ∈ G ∧ b ⊆ p ∧ ∃ q ∈ G, q ⊆ p ∧ rd_entry0_sat_l(q,i,T)⟫

set_predicate Blocked_d / blocked_m (b G T i j) in S :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(i,j) ∨
    ∀ p, Permit_d(b,G,T,i,p) → Touch_d(p,i,j)⟫

include Z in
theoremₛ fresh_pair (hw : S.IsOmega w) (hk : S.IsHartogsNumber pairs k w)
    (a : S.Equinumerous pairs k A)
    (finite : ∀ p, S.mem p G → Finite_d pairs w p)
    (cert : ∀ i, S.mem i A → ∃ p, Permit_d (S := S) b G T i p) :
    ∃ i, S.mem i A ∧ ∃ j, S.mem j A ∧ i ≠ j ∧
      (∃ p, Permit_d (S := S) b G T i p ∧ ¬ Touch_d (S := S) p i j) ∧
      ∃ q, Permit_d (S := S) b G T j q ∧ ¬ Touch_d (S := S) q j i := by
  let ρ := (((Definable.nilEnv b).push b).push G).push T
  let φ : BinarySchema 3 := {
    code := closedₛ blocked_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i j : φ.denote ρ i j ↔ Blocked_d (S := S) b G T i j :=
    readₛ blocked_sat_l Z.1 ((ρ.push i).push j) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have bound i (h : S.mem i A) : ∃ Y, Finite_d pairs w Y ∧
      ∀ j, S.mem j A → φ.denote ρ i j → S.mem j Y := by
    obtain ⟨p,u⟩ := cert i h
    obtain ⟨Y,y,cov⟩ := neighbors Z hw (finite p u.1) A i
    refine ⟨Y,y,fun j t r => cov j t ?_⟩
    exact ((read _ _).mp r).imp_right (fun f => f p u)
  obtain ⟨i,hi,j,hj,r,s⟩ := free_pair Z hw hk a φ ρ bound
  have m := mt (read i j).mpr r
  have n := mt (read j i).mpr s
  unfold Blocked_d at m n
  push Not at m n
  exact ⟨i,hi,j,hj,m.1,m.2,n.2⟩

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
