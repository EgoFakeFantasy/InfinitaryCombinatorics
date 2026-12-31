import Formalizations.CHBracket.StageRoot
import Formalizations.CHBracket.StageLower

/-!
# Meeting the sets of roots supplied by ground fusion

Each fixed comparison has a dense set of witnesses. The set of roots of
conditions giving the full lower-bound test is also dense below the readout.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}
variable {G₀' : S.Domain → Prop}

namespace RootFilter
variable (f₀ : RootFilter π α G₀')
include f₀

theorem actual_lower (h : InTail π α G₀' r) (l : Lower π w α F r)
    (hn : S.mem n w) (hit : Hit π α G₀' F n p) : Below π α G₀' p r := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ D,d := ⟪c ∈ B | ∃ y ∈ B, stageOver_sat_l(k,B,R,L,α,r,c,y) ∧ rd_entry0_sat_l(y,p,R)⟫
  obtain ⟨hr,a,g,ra⟩ := h
  obtain ⟨x,v,u⟩ := hit
  obtain ⟨z,k₀,az,xz⟩ := f₀.pair _ _ g v
  obtain ⟨c,j,m⟩ := f₀.meets _ k₀ D (by
    intro b e
    obtain ⟨t,rt,tb⟩ := π.rebase_to (.inr f₀.ak) hr ra e.1 (sub_trans π ra.1 az e).2
    have lb := label_down π u (sub_trans π u.1 xz e)
    obtain ⟨y,hy,ty,yp⟩ := l _ (π.rebase_le rt).1 rt _ e.1.1 tb _ hn _ u.2.1 lb
    obtain ⟨ht,c,hc,yc,_⟩ := id ty
    exact ⟨c,⟨yc.1,π.mono hy ht (π.rebase_le ty).2 yc tb⟩,
      (d _).mpr ⟨hc,y,hy,⟨π.rebase_trans rt ty,yc⟩,yp⟩⟩)
  obtain ⟨_,y,_,e,u'⟩ := (d _).mp m
  exact ⟨c,y,j,e,u'⟩

theorem realize_bound (v₀ : Readout g₀ α F d₀) (d : G₀' d₀)
    (iv : g₀.Intervals) (comb : π.Combines) (counted : π.Counted w) (fusion : g₀.Fusion)
    (hc : g₀.Budget C) (back : g₀.BackOf α C) (hn : S.mem n w)
    (label : Label π α F n p d₀) (init : Steady g₀ α F C d₀ n) :
    ∃ r, InTail π α G₀' r ∧ g₀.Save C p r ∧ Lower π w α F r := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  let E := g₀.E
  obtainₛ D,d' := ⟪c ∈ B | ∃ r ∈ B, restrict_sat_l(k,B,R,L,α,r,c) ∧
    saveGrades_sat_l(k,w,B,R,L,E,N,C,p,r) ∧ stageLower_sat_l(k,w,B,R,L,α,F,r)⟫
  obtain ⟨c,g,m⟩ := f₀.meets _ d D (by
    intro a e
    have l := label_down π label e
    obtain ⟨q,u⟩ := from_label π f₀.ak l
    have h := g₀.rebase_save back u.1
    obtain ⟨r,t,b⟩ := v₀.bound iv comb counted fusion hc h.2.1 (by
      intro i _ empty
      exact ⟨a,e.1.1,e,n,hn,empty _,p,l.2.1,l,u,
        steady_down g₀ v₀.ld init e (fun _ z => z)⟩)
    obtain ⟨y,ry⟩ := π.cut (.inr f₀.ak) t.2.1
    exact ⟨y,⟨ry.1,π.mono t.2.1 t.1 t.2.2.1 ry u.2⟩,
      (d' _).mpr ⟨ry.1.1,r,t.2.1,ry,g₀.save_trans h t,b⟩⟩)
  obtain ⟨_,r,hr,rc,t,b⟩ := (d' _).mp m
  exact ⟨r,⟨hr,c,g,rc⟩,t,b⟩

end RootFilter
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
