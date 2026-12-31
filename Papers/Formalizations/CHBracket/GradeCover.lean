import Formalizations.CHBracket.GradeDivision
import Formalizations.CHBracket.FusionLaws
import Formalizations.CHBracket.FusionChanges

/-!
# Checking a protected level by cases on an earlier coordinate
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

namespace Grades
variable (g₀ : Grades π w)

theorem no_change (ei : g₀.Active i) (hm : S.mem m w) (hp : π.Has p) (hq : π.Has q)
    (qp : π.Le q p) (h : ¬ π.Change q i) : g₀.KeepsAt i m p q := by
  obtain ⟨j,jk,sc,l⟩ := g₀.next ei
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  obtain ⟨y,qy⟩ := π.cut (.inr jk) hq
  have ly : π.Level i y := by
    by_contra v
    exact h ⟨j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr sc,y,qy.1.1,qy,v⟩
  have yx := π.mono hq hp qp qy px
  exact (g₀.grade_iff jk sc px qy).mpr ((l.2.2.2 _ hm _ px.1.1 px.1 _ qy.1.1).1 _ ly.1 ly
    ⟨ly.1,yx,π.refl ly.1,fun _ _ _ e => e⟩)

theorem keep_cover (ei : g₀.Active i) (hm : S.mem m w)
    (hp : π.Has p) (hs : π.Has s) (ht : π.Has t) (hu : π.Has u)
    (sp : π.Le s p) (ts : π.Le t s) (us : π.Le u s)
    (sx : π.Cut i s x) (ta : π.Cut i t a) (ub : π.Cut i u b)
    (div : π.Divides a b x) (k₁ : g₀.KeepsAt i m p t) (k₂ : g₀.KeepsAt i m p u) :
    g₀.KeepsAt i m p s := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  have v : π.Valid j := .inr jk
  have d : i = j ∨ S.mem i j := .inr sc.predecessor_mem
  obtain ⟨p',cp⟩ := π.cut v hp
  obtain ⟨s',cs⟩ := π.cut v hs
  obtain ⟨t',ct⟩ := π.cut v ht
  obtain ⟨u',cu⟩ := π.cut v hu
  apply (g₀.grade_iff jk sc cp cs).mpr
  exact (h.2.2.2 _ hm _ cp.1.1 cp.1 _ cs.1.1).2 cs.1 (π.mono hs hp sp cs cp)
    _ sx.1.1 (π.past v d hs cs sx) _ ct.1.1 _ cu.1.1
    ((g₀.grade_iff jk sc cp ct).mp k₁) ((g₀.grade_iff jk sc cp cu).mp k₂)
    (π.mono ht hs ts ct cs) (π.mono hu hs us cu cs) _ ta.1.1 _ ub.1.1
    (π.past v d ht ct ta) (π.past v d hu cu ub) div

theorem keep_later (ei : g₀.Active i) (hm : S.mem m w)
    (hp : π.Has p) (hs : π.Has s) (ht : π.Has t) (hu : π.Has u)
    (sp : π.Le s p) (ji : j = i ∨ S.mem j i)
    (ty : π.Cut j t y) (uz : π.Cut j u z) (apart : π.Apart y z)
    (d : π.Divides t u s) (k₁ : g₀.KeepsAt i m p t) (k₂ : g₀.KeepsAt i m p u) :
    g₀.KeepsAt i m p s := by
  have ik := g₀.below ei
  obtain ⟨x,sx⟩ := π.cut (.inr ik) hs
  obtain ⟨a,ta⟩ := π.cut (.inr ik) ht
  obtain ⟨b,ub⟩ := π.cut (.inr ik) hu
  exact g₀.keep_cover ei hm hp hs ht hu sp d.1 d.2.1 sx ta ub
    (π.divide_later ik ji hs ht hu ty uz apart sx ta ub d) k₁ k₂

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
