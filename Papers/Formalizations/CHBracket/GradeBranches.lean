import Formalizations.CHBracket.GradeFork

/-!
# Descending to the two children and reassembling refinements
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

theorem fork_down (hw : S.IsOmega w) (ei : g₀.Active i)
    (hm : S.mem m w) (hn : S.mem n w) (succ : S.SuccessorOf n m)
    (d : g₀.Fork i p q r) (e : g₀.Fork i s t u)
    (sp : π.Le s p) (k₀ : g₀.KeepsAt i n p s) :
    π.Le t q ∧ π.Le u r ∧ g₀.KeepsAt i m q t ∧ g₀.KeepsAt i m r u := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,y,z,px,qy,rz,v,f₀,b₀⟩ := g₀.read_fork d sc
  obtain ⟨a,b,c,sa,tb,uc,l,f₁,b₁⟩ := g₀.read_fork e sc
  have ss := (next_index π.z.1 ((hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))).mem hn)).mpr succ
  obtain ⟨g₁,g₂⟩ := (h.2.2.1 _ hm _ hn ss _ px.1.1 _ qy.1.1 _ rz.1.1 v
    _ tb.1.1 _ uc.1.1).1 _ sa.1.1 l ((g₀.grade_iff jk sc px sa).mp k₀)
  have by' := (((h.2.1 _ hm _ qy.1.1).2 _ tb.1.1).2 g₁).2.2.1
  have cz := (((h.2.1 _ hm _ rz.1.1).2 _ uc.1.1).2 g₂).2.2.1
  exact ⟨f₀.2.2.2 _ f₁.1 (π.trans f₁.1 e.1 d.1 f₁.2.1 sp)
      (π.trans f₁.1 tb.1.1 qy.1.1 tb.2.1 by'),
    b₀.2.2.2 _ b₁.1 (π.trans b₁.1 e.1 d.1 b₁.2.1 sp)
      (π.trans b₁.1 uc.1.1 rz.1.1 uc.2.1 cz),
    (g₀.grade_iff jk sc qy tb).mpr g₁,(g₀.grade_iff jk sc rz uc).mpr g₂⟩

theorem fork_up (hw : S.IsOmega w) (comb : π.Combines) (ei : g₀.Active i)
    (hm : S.mem m w) (hn : S.mem n w) (succ : S.SuccessorOf n m)
    (d : g₀.Fork i p q r) (ht : π.Has t) (hu : π.Has u) (tq : π.Le t q) (ur : π.Le u r)
    (ta : π.Cut i t a) (ua : π.Cut i u a)
    (k₁ : g₀.KeepsAt i m q t) (k₂ : g₀.KeepsAt i m r u) :
    ∃ s, g₀.Fork i s t u ∧ π.Cut i s a ∧ π.Le s p ∧ g₀.KeepsAt i n p s ∧ π.Join t u s := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,y,z,px,qy,rz,v,f₀,b₀⟩ := g₀.read_fork d sc
  obtain ⟨b,tb⟩ := π.cut (.inr jk) ht
  obtain ⟨c,uc⟩ := π.cut (.inr jk) hu
  have ss := (next_index π.z.1 ((hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))).mem hn)).mpr succ
  have ij : i = j ∨ S.mem i j := .inr sc.predecessor_mem
  obtain ⟨w',hw',pair,keep⟩ := (h.2.2.1 _ hm _ hn ss _ px.1.1 _ qy.1.1 _ rz.1.1 v
    _ tb.1.1 _ uc.1.1).2 ((g₀.grade_iff jk sc qy tb).mp k₁) ((g₀.grade_iff jk sc rz uc).mp k₂)
      _ ta.1.1 (π.past (.inr jk) ij ht tb ta) (π.past (.inr jk) ij hu uc ua)
  obtain ⟨lw,_,_,lub,_⟩ := h.1.2 _ hw' _ tb.1.1 _ uc.1.1 pair
  obtain ⟨s,hs,sw,g,m₁,m₂⟩ := π.join_over comb jk ht hu tb uc lw lub
  have l : g₀.Fork i s t u := ⟨hs,j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr sc,
    w',hw',b,tb.1.1,c,uc.1.1,sw,tb,uc,pair,m₁,m₂⟩
  obtain ⟨_,_,_,v',sv,tv,_⟩ := g₀.fork_spec ei l
  obtain rfl := π.unique ta tv
  exact ⟨s,l,sv,g.2 _ d.1 (π.trans ht f₀.1 d.1 tq f₀.2.1)
    (π.trans hu b₀.1 d.1 ur b₀.2.1),(g₀.grade_iff jk sc px sw).mpr keep,g⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
