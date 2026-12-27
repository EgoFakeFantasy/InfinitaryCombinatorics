import Formalizations.CHBracket.ColorSeed

/-!
# Boolean values of individual colours and of sets of colours

The value of a set of colours is the regular open hull of the
decisions into that set. Empty fibres are allowed.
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
variable {J i j p q a b c x y : S.Domain}

set_predicate Band_d / band_m (B R A x y E U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ shade_sat_l(B,R,A,x,y,E,p)⟫

set_predicate Tone_d / tone_m (B R A x y a U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ ∀ q ∈ B, rd_entry0_sat_l(q,p,R) →
    ∃ r ∈ B, rd_entry0_sat_l(r,q,R) ∧ cell_sat_l(A,x,y,a,r)⟫

namespace System
variable (P : System S J)
variable {d A E U V W r s : S.Domain}

abbrev Band (A x y E U) := Band_d (S := S) P.B P.R A x y E U
abbrev Tone (A x y a U) := Tone_d (S := S) P.B P.R A x y a U

theorem band (A x y E : S.Domain) : ∃ U, P.Band A x y E U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ U, t := ⟪p ∈ B | shade_sat_l(B,R,A,x,y,E,p)⟫
  exact ⟨U,t⟩

theorem band_unique (u : P.Band A x y E U) (v : P.Band A x y E V) : U = V :=
  P.z.1.eq_of_same_members _ _ fun p => (u p).trans (v p).symm

theorem tone_unique (u : P.Tone A x y a U) (v : P.Tone A x y a V) : U = V :=
  P.z.1.eq_of_same_members _ _ fun p => (u p).trans (v p).symm

theorem band_open (t : P.Band A x y E U) : P.Open U := by
  refine ⟨fun _ h => ((t _).mp h).1,?_,?_⟩
  · intro p m q h l
    obtain ⟨k,v⟩ := (t _).mp m
    exact (t _).mpr ⟨h,fun _ b e => v _ b (P.trans b h k e l)⟩
  intro p m v
  refine (t _).mpr ⟨m,fun q h l => ?_⟩
  obtain ⟨r,u,e,z⟩ := v q h l
  obtain ⟨s,f,g,t⟩ := ((t _).mp z).2 r u (P.refl u)
  exact ⟨s,f,P.trans f u h g e,t⟩

theorem single_band (k : ∀ v, S.mem v E ↔ v = a) :
    P.Band A x y E U ↔ P.Tone A x y a U := by
  have c (p) : (∃ z, S.mem z E ∧ Cell_d (S := S) A x y z p) ↔ Cell_d (S := S) A x y a p := by
    refine ⟨?_,fun t => ⟨a,(k _).mpr rfl,t⟩⟩
    rintro ⟨z,m,t⟩
    exact (k _).mp m ▸ t
  simp only [Band,Band_d,Shade_d,Tone,Tone_d,c]

theorem tone (A x y a : S.Domain) : ∃ U, P.Tone A x y a U := by
  obtain ⟨E,k⟩ := KP.exists_pair P.kp a a
  obtain ⟨U,t⟩ := P.band A x y E
  exact ⟨U,(P.single_band (fun v => (k v).trans (Iff.of_eq (or_self _)))).mp t⟩

theorem tone_open (t : P.Tone A x y a U) : P.Open U := by
  obtain ⟨E,k⟩ := KP.exists_pair P.kp a a
  exact P.band_open ((P.single_band (fun v => (k v).trans (Iff.of_eq (or_self _)))).mpr t)

theorem in_band (u : P.Tone A x y a U) (v : P.Band A x y E V) (h : S.mem a E) :
    S.MemberSubset U V := by
  intro p m
  obtain ⟨s,f⟩ := (u _).mp m
  refine (v _).mpr ⟨s,fun q l e => ?_⟩
  obtain ⟨r,g,t,w⟩ := f _ l e
  exact ⟨r,g,t,a,h,w⟩

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
