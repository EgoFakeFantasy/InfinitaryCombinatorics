import Formalizations.CHBracket.RowAssemble
import TowerRecursion

/-!
# Binary amalgamation in the alternating iteration

Given two conditions with incompatible restrictions predense below a
specified prefix, we construct a common condition having exactly that
prefix. Below it the two branches are predense. The final clause is the
least-upper-bound property with a prescribed bound on the prefix.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Kit
variable (h : Kit P B R D V K α a b u p q)
include h
open Characteristics.Towers

theorem track : ∃ G, Track P D V K α a b u p q P.δ G := by
  let ρ := ((((((((((Definable.nilEnv P.F).push P.F).push K).push D).push V).push α).push a).push b).push u).push p).push q
  let φ : BinarySchema 10 := {
    code := closedₛ moreRows_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read G r : φ.denote ρ G r ↔ More_d I P.F K D V α a b u p q G r :=
    readₛ moreRows_sat_l I P.z.1 ((ρ.push G).push r) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨G,seq,l,e⟩ := Characteristics.Towers.build P.z P.hw P.it.1.conditions.1
    (Line_d I P.F K D V α a b u p q) (fun j _ x y => S.IsRestrictionOf I x y j)
    φ ρ read (fun _ _ t n d c => h.step t ⟨n.1,n.2,d,c⟩)
  exact ⟨G,seq.1,seq.2,l,e⟩

theorem amalgam :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf I u r α ∧ Within_d (S := S) K r ∧
      Arm_d (S := S) D V a p r ∧ Arm_d (S := S) D V b q r := by
  obtain ⟨G,g⟩ := h.track
  obtain ⟨r,e⟩ := (g.dom _).mp P.next.predecessor_mem
  have hr := g.has h.last e
  obtain ⟨_,x,y,_,_,k,xp,yq,f,b',_⟩ := g.line _ _ e
  have rows := (P.stable h.last).1.rows
  have ex := xp.eq P.z.1 (self_restrict P.z (rows _ h.left))
  have ey := yq.eq P.z.1 (self_restrict P.z (rows _ h.right))
  subst x y
  refine ⟨r,hr,?_,k,f,b'⟩
  have w := h.at_cut g (P.index h.base)
  rcases (P.next _).mp (P.index h.base) with t | t
  · exact g.runs _ _ _ _ t w e
  have eq := P.z.1.eq_of_same_members _ _ t
  subst α
  exact (g.fn.2 _ _ _ e w) ▸ self_restrict P.z (rows _ hr)

end Kit

theorem amalgamate (c : P.Row α B R) (d : P.Row κ D V) (fork : Fork B R a b u)
    (hp : S.mem p D) (hq : S.mem q D)
    (ap : S.IsRestrictionOf I a p α) (bq : S.IsRestrictionOf I b q α) :
    ∃ r, S.IsRestrictionOf I u r α ∧ Fork D V p q r ∧
      Arm_d (S := S) D V a p r ∧ Arm_d (S := S) D V b q r ∧
      ∀ s x, S.mem s D → S.IsRestrictionOf I x s α → Entry_d S u x R →
        Entry_d S p s V → Entry_d S q s V → Entry_d S r s V := by
  have l := final_link c d
  have o := (P.stable d).1.order
  have sz := P.it.2.1
  obtain ⟨K,small,hu,kp',kq⟩ := support P.z P.hw (sz _ _ c.1 _ fork.root)
    (sz _ _ d.1 _ hp) (sz _ _ d.1 _ hq)
  have h : Kit P B R D V K α a b u p q := ⟨c,d,fork,hp,hq,ap,bq,small,hu,kp',kq⟩
  obtain ⟨r,hr,ur,_,f,g⟩ := h.amalgam
  exact ⟨r,ur,lift P.z fork l o hp hq hr ap bq ur f g,f,g,
    fun _ _ => least P.z fork l o hp hq hr ur f g⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
