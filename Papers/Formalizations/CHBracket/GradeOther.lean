import Formalizations.CHBracket.GradeBranches

/-!
# Preservation away from a selected split

Earlier coordinates see the common prefix. Later coordinates can be
tested on the two disjoint cases given by the split.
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

theorem keep_project (ek : g₀.Active k) (ik : S.mem i π.k) (ki : S.mem k i)
    (hp : π.Has p) (hq : π.Has q) (hs : π.Has s) (ht : π.Has t)
    (pa : π.Cut i p a) (qa : π.Cut i q a) (sb : π.Cut i s b) (tb : π.Cut i t b) :
    g₀.KeepsAt k m p s ↔ g₀.KeepsAt k m q t := by
  obtain ⟨j,jk,sc,_⟩ := g₀.next ek
  have le := π.succ_le jk sc ik ki
  obtain ⟨x,ax⟩ := π.cut (.inr jk) pa.1.1
  obtain ⟨y,by'⟩ := π.cut (.inr jk) sb.1.1
  exact (g₀.grade_iff jk sc (π.compose (.inr ik) le hp pa ax)
    (π.compose (.inr ik) le hs sb by')).trans
      (g₀.grade_iff jk sc (π.compose (.inr ik) le hq qa ax)
        (π.compose (.inr ik) le ht tb by')).symm

theorem other_down (iv : g₀.Intervals) (ei : g₀.Active i)
    (ek : g₀.Active k) (ne : i ≠ k) (hm : S.mem m w)
    (d : g₀.Fork i p q r) (e : g₀.Fork i s t u)
    (tq : π.Le t q) (ur : π.Le u r) (v : g₀.KeepsAt k m p s) :
    g₀.KeepsAt k m q t ∧ g₀.KeepsAt k m r u := by
  obtain ⟨hq,hr,g,_⟩ := g₀.fork_spec ei d
  obtain ⟨ht,hu,_,_⟩ := g₀.fork_spec ei e
  obtain ⟨st,su⟩ := g₀.fork_away ei e ek ne hm
  exact ⟨iv _ ek _ hm _ d.1 _ hq _ ht g.1 tq (g₀.keep_trans ek hm v st),
    iv _ ek _ hm _ d.1 _ hr _ hu g.2.1 ur (g₀.keep_trans ek hm v su)⟩

theorem other_up (ei : g₀.Active i)
    (ek : g₀.Active k) (ne : i ≠ k) (hm : S.mem m w)
    (d : g₀.Fork i p q r) (e : g₀.Fork i s t u) (sp : π.Le s p)
    (v : g₀.KeepsAt k m q t) (v' : g₀.KeepsAt k m r u) :
    g₀.KeepsAt k m p s := by
  obtain ⟨hq,_,_,a,pa,qa,_⟩ := g₀.fork_spec ei d
  obtain ⟨ht,hu,g,b,sb,tb,_⟩ := g₀.fork_spec ei e
  have ik := g₀.below ei
  rcases (π.ord.compare_eq_l π.z.1 ik (g₀.below ek)).resolve_left ne with l|l
  · obtain ⟨j,jk,sc,h⟩ := g₀.next ei
    obtain ⟨_,_,_,sx,ty,uz,f₀,_⟩ := g₀.read_fork e sc
    have join := (h.1.2 _ sx.1.1 _ ty.1.1 _ uz.1.1 f₀).2.2.2.1
    obtain ⟨pq,pr⟩ := g₀.fork_away ei d ek ne hm
    exact g₀.keep_later ek hm d.1 e.1 ht hu sp (π.succ_le jk sc (g₀.below ek) l)
      ty uz join.1.2.2.1 g (g₀.keep_trans ek hm pq v) (g₀.keep_trans ek hm pr v')
  exact (g₀.keep_project ek ik l d.1 hq e.1 ht pa qa sb tb).mpr v

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
