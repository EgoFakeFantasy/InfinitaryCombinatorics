import Formalizations.CHBracket.ColorValues

/-!
# Disjointness and density before projection

A band is covered densely by the individual tones whose indices
it contains. This is proved for arbitrary internal sets of colours.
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

namespace System
variable (P : System S J)
open Palette
variable {d A E U V W r s : S.Domain}

variable (t : Slice_d (S := S) d P.B P.R A x y)
include t

theorem decided (h : S.mem a d) (u : P.Tone A x y a U) (l : P.Has p)
    (g : Cell_d (S := S) A x y a p) : S.mem p U :=
  (u _).mpr ⟨l,fun q k e => ⟨q,k,P.refl k,t.1 _ h _ l g _ k e⟩⟩

theorem band_decided (h : S.mem a d) (u : P.Band A x y E U) (l : P.Has p)
    (g : Cell_d (S := S) A x y a p) (k : S.mem a E) : S.mem p U := by
  obtain ⟨V,v⟩ := P.tone A x y a
  exact P.in_band v u k _ (P.decided t h v l g)

theorem same_tone (h : S.mem a d) (k : S.mem b d)
    (u : P.Tone A x y a U) (v : P.Tone A x y b V)
    (i : S.mem p U) (j : S.mem p V) : a = b := by
  obtain ⟨l,f⟩ := (u p).mp i
  obtain ⟨q,m,e,s⟩ := f _ l (P.refl l)
  obtain ⟨r,n,g,w⟩ := ((v p).mp j).2 q m e
  exact t.2.1 _ n _ h _ k (t.1 _ h _ m s _ n g) w

theorem outside (h : S.mem a d) (s : S.MemberSubset E d)
    (u : P.Tone A x y a U) (v : P.Band A x y E V)
    (i : S.mem p U) (j : S.mem p V) : S.mem a E := by
  obtain ⟨l,f⟩ := (u p).mp i
  obtain ⟨q,m,e,g⟩ := f _ l (P.refl l)
  obtain ⟨r,n,l,b,k,w⟩ := ((v p).mp j).2 q m e
  exact (t.2.1 _ n _ h _ (s _ k) (t.1 _ h _ m g _ n l) w).symm ▸ k

theorem band_all (u : P.Band A x y d U) : U = P.B :=
  P.z.1.eq_of_same_members _ _ (fun p => (u p).trans ⟨And.left,fun h =>
    ⟨h,fun q m _ => t.2.2 q m⟩⟩)

theorem band_dense (s : S.MemberSubset E d) (u : P.Band A x y E U) (i : S.mem p U) :
    ∃ q, P.Has q ∧ P.Le q p ∧ ∃ a, S.mem a E ∧
      ∃ V, P.Tone A x y a V ∧ S.mem q V := by
  obtain ⟨l,f⟩ := (u _).mp i
  obtain ⟨q,m,e,a,h,g⟩ := f _ l (P.refl l)
  obtain ⟨V,v⟩ := P.tone A x y a
  exact ⟨q,m,e,a,h,V,v,P.decided t (s _ h) v m g⟩

omit t in
theorem tones_finite (A x y : S.Domain) (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w E) :
    ∃ X, Finite_d (pairing P.z) w X ∧
      ∀ U, S.mem U X ↔ ∃ a, S.mem a E ∧ P.Tone A x y a U := by
  have Z := P.zf
  let I := kp_pair_l P.kp
  let B := P.B
  let R := P.R
  obtainₛ X, h, G, fn, g := ⟪a ∈ E ↦ U | tone_sat_l(B,R,A,x,y,a,U)⟫ using I
  case total => exact fun a _ => P.tone A x y a
  case unique => exact fun _ _ _ _ => P.tone_unique
  have onto : S.IsSetSurjectiveOnto I G E X := by
    intro U t
    obtain ⟨a,k,l⟩ := (h _).mp t
    exact ⟨a,k,(g _ _).mpr ⟨k,l⟩⟩
  exact ⟨X,ZF.finite_image_l I Z hw fin fn onto,h⟩

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
