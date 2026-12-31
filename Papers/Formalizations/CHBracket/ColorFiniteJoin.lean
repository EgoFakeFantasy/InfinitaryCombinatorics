import Formalizations.CHBracket.CutFiniteMeet

/-!
# Finite joins through the homomorphism

Use the internally finite family of complements. If a condition avoided
every projected piece, it would lie below the image of their common
complement. This requires no preservation of infinite suprema.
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

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}

theorem compatible (u : π.Maps U V) (s : π.Maps W A) (a : S.mem p V) (b : S.mem p A) :
    ∃ q, S.mem q U ∧ S.mem q W := by
  obtain ⟨K,o,t⟩ := Q.meet (π.domain u) (π.domain s)
  obtain ⟨L,r⟩ := π.total o
  have k := (π.meet u s r t p).mpr ⟨a,b⟩
  by_contra ne
  have e (q) : ¬ S.mem q K := fun h => ne ⟨q,(t _).mp h⟩
  exact e p (π.unique r (π.bottom e) ▸ k)

omit π in
theorem complements (Q : System S J) (hw : S.IsOmega w)
    (fin : Finite_d (pairing Q.z) w X) :
    ∃ Y, Finite_d (pairing Q.z) w Y ∧ ∀ V, S.mem V Y ↔ ∃ U, S.mem U X ∧ Q.Neg U V := by
  have Z := Q.zf
  let I := kp_pair_l Q.kp
  let B := Q.B
  let R := Q.R
  obtainₛ Y, a, G, fn, g := ⟪U ∈ X ↦ V | complement_sat_l(B,R,U,V)⟫ using I
  case total => exact fun U _ => Q.complement U
  case unique => exact fun _ _ _ _ => Q.neg_unique
  have onto : S.IsSetSurjectiveOnto I G X Y := by
    intro V t
    obtain ⟨U,k,l⟩ := (a _).mp t
    exact ⟨U,k,(g _ _).mpr ⟨k,l⟩⟩
  exact ⟨Y,ZF.finite_image_l I Z hw fin fn onto,a⟩

theorem finite_join (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w X)
    (s : ∀ W, S.mem W X → Q.Open W) (u : π.Maps U V)
    (dense : ∀ q, S.mem q U → ∃ r, Q.Has r ∧ Q.Le r q ∧ ∃ W, S.mem W X ∧ S.mem r W)
    (a : S.mem p V) :
    ∃ q, P.Has q ∧ P.Le q p ∧ ∃ W, S.mem W X ∧ ∃ A, π.Maps W A ∧ S.mem q A := by
  obtain ⟨Y,f,t⟩ := complements Q hw fin
  obtain ⟨G,H,i,h,g⟩ := π.finite_meet hw f (by
    intro A m'
    obtain ⟨W,v,o⟩ := (t _).mp m'
    exact (π.input _).mpr (Q.neg_open (s W v) o))
  by_contra ne
  have b : S.mem p H := by
    have k := (π.range u).1 _ a
    refine (g p).mpr ⟨k,?_⟩
    intro D l A z
    obtain ⟨W,r,n⟩ := (t _).mp l
    obtain ⟨L,v⟩ := π.total (s W r)
    exact (π.neg v z n p).mpr ⟨k,fun q e c w => ne ⟨q,e,c,W,r,L,v,w⟩⟩
  obtain ⟨q,v,y⟩ := π.compatible u h a b
  obtain ⟨r,k,l,W,w,e⟩ := dense q v
  obtain ⟨D,n⟩ := Q.complement W
  exact ((n q).mp (((i q).mp y).2 _ ((t _).mpr ⟨W,w,n⟩))).2 r k l e

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
