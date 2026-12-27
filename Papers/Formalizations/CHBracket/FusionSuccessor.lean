import Formalizations.CHBracket.FusionMarked

/-!
# Successor bounds with controlled support

Outside the common support, every next projection is already an old
condition. On the support use graded fusion or countable closure according
to the ordinal tag.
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

namespace Grading
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Spine
variable (H₁ : Spine Δ G K)
include H₁

theorem unmarked (jk : S.mem j π.k) (sc : S.SuccessorOf j i) (off : ¬ S.mem i E)
    (b₀ : P.Row i B R) (d : P.Row j X Y)
    (hy : S.mem y B) (cy : Entry_d S y b F) (l : H₁.BoundAt i b) :
    ∃ r a, S.mem r X ∧ S.IsRestrictionOf I y r i ∧ Entry_d S r a F ∧ H₁.BoundAt j a := by
  have ik := π.ord.transitive _ jk _ sc.predecessor_mem
  obtain ⟨γ,e | e⟩ := parity P.z (π.ord.mem ik)
  · exact (off ((Δ.chosen _).mpr ⟨ik,γ,e⟩)).elim
  obtain ⟨T,t⟩ := KP.exists_successor (ZF.modelsKP (ZFC.models_zf_l P.z)) γ
  obtain ⟨tr,closed⟩ := collapse_transition H₁.count b₀ d sc (P.collapse e t sc b₀ d)
  obtain ⟨H,h⟩ := H₁.sample jk d
  obtain ⟨r,hr,yr,low⟩ := tr.closed_bound closed (h.below jk sc b₀ d tr hy cy l)
  obtain ⟨a,_,ca⟩ := Δ.name d hr
  refine ⟨r,a,hr,yr,ca,?_⟩
  intro n _ p _ np
  obtain ⟨s,x,ns,cs,px⟩ := h.lookup np
  refine ⟨x,px.1.1,px,(Δ.read_order d hr (h.fn.output_mem_of_pairMember ns) ca cs).mpr
    (low _ _ ns),?_⟩
  intro i' ei sc'
  obtain rfl := Structure.SuccessorOf.predecessor_eq P.z.1 (π.ord.mem ik)
    sc ((next_index P.z.1 (π.ord.mem jk)).mp sc')
  exact (off ei).elim

theorem reuse (jk : S.mem j π.k) (sc : S.SuccessorOf j i) (free : ¬ S.mem i K)
    (lb : π.Level i b) (l : H₁.BoundAt i b) : H₁.BoundAt j b := by
  have oj := π.ord.mem jk
  have ik := π.ord.transitive _ jk _ sc.predecessor_mem
  have ss := (next_index P.z.1 oj).mpr sc
  intro n hn p hp np
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  have lx : π.Level i x := by
    by_contra h
    exact free (H₁.cov _ _ np _ ik ⟨j,jk,ss,x,px.1.1,px,h⟩)
  obtain ⟨a,_,pa,ba,_⟩ := l _ hn _ hp np
  have bx : π.Le b x := by
    obtain rfl := π.unique pa (π.compose (.inr jk) (.inr sc.predecessor_mem) hp px (π.self lx))
    exact ba
  refine ⟨x,px.1.1,px,bx,?_⟩
  intro i' ei sc' m hm _
  obtain rfl := Structure.SuccessorOf.predecessor_eq P.z.1 (π.ord.mem ik) sc
    ((next_index P.z.1 oj).mp sc')
  obtain ⟨l₀⟩ := Δ.slice H₁.count ei jk sc
  exact l₀.guard_prefix (π.ord.transitive _ H₁.wk _ hm) px.1 lb
    ⟨lb.1,bx,π.refl lb.1,fun _ _ _ w => w⟩

theorem advance (jk : S.mem j π.k) (sc : S.SuccessorOf j i)
    (b₀ : P.Row i B R) (d : P.Row j X Y) (v : H₁.At i y) :
    ∃ r, H₁.At j r ∧ S.IsRestrictionOf I y r i := by
  obtain ⟨B',b,e,hy,ky,cy,l⟩ := v
  obtain rfl := P.it.1.conditions.2.1.2 _ _ _ e b₀.1
  by_cases ik : S.mem i K
  · have step : ∃ r a, S.mem r X ∧ S.IsRestrictionOf I y r i ∧
        Entry_d S r a F ∧ H₁.BoundAt j a := by
      by_cases ei : S.mem i E
      · obtain ⟨l₀⟩ := Δ.slice H₁.count ei jk sc
        obtain ⟨rfl,rfl⟩ := P.unique b₀ l₀.before
        obtain ⟨rfl,rfl⟩ := P.unique d l₀.after
        obtain ⟨H,h⟩ := H₁.sample jk l₀.after
        exact h.marked_bound l₀ ei hy cy l
      exact H₁.unmarked jk sc ei b₀ d hy cy l
    obtain ⟨r,a,hr,yr,ca,l'⟩ := step
    refine ⟨r,⟨X,a,d.1,hr,?_,ca,l'⟩,yr⟩
    intro n s u
    rcases (sc _).mp (((P.stable d).1.rows _ hr).domain _ _ u) with ni | ni
    · exact ky _ _ ((yr.2 _ _).mpr ⟨ni,u⟩)
    exact (P.z.1.eq_of_same_members _ _ ni).symm ▸ ik
  have link := P.linked b₀ d (fun _ h => (sc _).mpr (.inl h))
  exact ⟨y,⟨X,b,d.1,link.mem _ hy,ky,cy,H₁.reuse jk sc ik (Δ.at_level b₀ hy cy) l⟩,
    self_restrict P.z (link.rows _ hy)⟩

end Spine
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
