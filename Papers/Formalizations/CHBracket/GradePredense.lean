import Formalizations.CHBracket.GradeAssemble

/-!
# Finite predense subfamilies under a single condition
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate FiniteCover_d / finiteCoverRows_m (w B R D p) in S using I :=
  ⟪∃ U, finite_sat_l(w,U) ∧ U ⊆ D ∧ ∀ x ∈ B, rd_entry0_sat_l(x,p,R) →
    ∃ y ∈ B, rd_entry0_sat_l(y,x,R) ∧ ∃ z ∈ U, rd_entry0_sat_l(y,z,R)⟫

namespace Filtration
variable (π : Filtration S)

abbrev FiniteCover (w D p) := FiniteCover_d (pairing π.z) w π.B π.R D p

theorem cover_one (hw : S.IsOmega w) (v : S.mem p D) : π.FiniteCover w D p := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨U,u⟩ := KP.exists_singleton kp' p
  obtain ⟨O,e⟩ := KP.exists_empty kp'
  have fin : Finite_d (pairing π.z) w U := ZF.finite_insert_l (pairing π.z) zf' hw
    (ZF.finite_empty_l _ zf' hw e) (a := p) fun x => (u x).trans
      (or_iff_right (e x)).symm
  exact ⟨U,fin,fun x l => (((u _).mp l).symm ▸ v),
    fun x hx xp => ⟨x,hx,π.refl hx,p,(u _).mpr rfl,xp⟩⟩

theorem cover_sub (hp : π.Has p) (hq : π.Has q) (qp : π.Le q p) (v : π.FiniteCover w D p) :
    π.FiniteCover w D q := by
  obtain ⟨U,r,s,l⟩ := v
  exact ⟨U,r,s,fun x hx xq => l x hx (π.trans hx hq hp xq qp)⟩

theorem cover_divide (hw : S.IsOmega w) (d : π.Divides q r p)
    (a : π.FiniteCover w D q) (b : π.FiniteCover w D r) : π.FiniteCover w D p := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨U,f,e,l⟩ := a
  obtain ⟨V,g,h,t⟩ := b
  obtainₛ W,v := ⟪U ∪ V⟫
  refine ⟨W,ZF.finite_union_l (pairing π.z) zf' hw f g v,
    fun z hz => ((v _).mp hz).elim (e _) (h _),?_⟩
  intro x hx xp
  obtain ⟨y,hy,yx,u|u⟩ := d.2.2.2 x hx xp
  · obtain ⟨z,hz,zy,r,m,b'⟩ := l y hy u
    exact ⟨z,hz,π.trans hz hy hx zy yx,r,(v _).mpr (.inl m),b'⟩
  obtain ⟨z,hz,zy,r,m,b'⟩ := t y hy u
  exact ⟨z,hz,π.trans hz hy hx zy yx,r,(v _).mpr (.inr m),b'⟩

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
