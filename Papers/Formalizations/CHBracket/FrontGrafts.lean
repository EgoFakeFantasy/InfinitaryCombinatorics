import Formalizations.CHBracket.FrontDiagram
import Formalizations.CHBracket.PackingLocal

/-!
# Completions of the grouped diagram

Any completion at a child can follow a stronger prefix at the parent.
Compatible child completions yield a predense cover of a protected parent.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}

namespace Branches
variable {g₀ : Grades π w} (v₀ : g₀.Branches α a A U)
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Numbering
variable {v₀ : g₀.Branches α a A U} (e₀ : v₀.Numbering N V)

namespace Diagram
variable {e₀ : v₀.Numbering N V} (d₀' : e₀.Diagram J E I₀ D T)
include d₀'
open Packing

theorem terminal (hx : S.mem x N) (m : Rd_entry_d x π.k I₀) (d : Rd_entry_d x s D)
    (hp : π.Has p) (ps : π.Le p s) : Rd_entry_d x p T := by
  obtain ⟨q,C,v⟩ := e₀.at_node hx
  have hq := (v₀.nodes _ _ (member v)).1
  obtain rfl := π.unique (d₀'.label v m d) (π.self (π.total hq))
  have e := g₀.first_empty (d₀'.index v m)
  exact (d₀'.complete.2 _ _).mpr
    ⟨hx,hp,_,C,v,hq,hp,ps,fun _ _ _ _ ⟨_,_,l⟩ => (e _ l).elim⟩

theorem lower (hy : S.mem y N) (e : Rd_entry_d x y E) (m : Rd_entry_d x i I₀)
    (hq : π.Has q) (v : Rd_entry_d y q T) (qa : π.Cut i q a₀) (lb : π.Level i b₀)
    (ba : π.Le b₀ a₀) : ∃ r, π.Has r ∧ Rd_entry_d y r T ∧ π.Cut i r b₀ ∧ π.Le r q := by
  obtain ⟨p,C,u⟩ := e₀.at_node hy
  obtain ⟨j,_,z⟩ := d₀'.cuts.2.1 _ hy
  have ij := d₀'.strict e m z
  have h := d₀'.index u z
  have valid := g₀.first_valid h
  have ik := valid.elim (fun eq => eq ▸ ij) (fun v => π.ord.transitive _ v _ ij)
  have back : g₀.BackOf i C := by
    intro l el n hn t
    rcases g₀.first_back h _ el _ hn t with rfl|v
    · exact .inr ij
    exact .inr ((π.ord.mem (g₀.below el)).transitive _ v _ ij)
  obtain ⟨r,t,d⟩ := π.rebase_to (.inr ik) hq qa lb ba
  obtain ⟨hr,rq⟩ := π.rebase_le t
  exact ⟨r,hr,(d₀'.complete.2 _ _).mpr ⟨hy,hr,p,C,u,
    g₀.save_trans (d₀'.save u v) (g₀.rebase_save back t)⟩,d,rq⟩

theorem join (comb : π.Combines) (hx : S.mem x N) (m : Rd_entry_d x i I₀)
    (ik : S.mem i π.k) (n : Rd_entry_d x s D) (t : S.MemberSubset Y π.B)
    (l : ∀ y, S.mem y N → Rd_entry_d x y E → Possible π T Y i y p) :
    ∃ r, π.Has r ∧ Rd_entry_d x r T ∧ π.Cut i r p ∧ π.Covered Y r := by
  obtain ⟨q,C,u⟩ := e₀.at_node hx
  have e := member u
  have b := g₀.first_back (d₀'.index u m)
  have a' : g₀.Gather U i s p Y C := by
    apply v₀.gather comb ik (v₀.small e) b
    intro r A' j hr rs fj ij
    obtain ⟨y,hy,v⟩ := e₀.has_node hr
    obtain ⟨j',_,c⟩ := d₀'.cuts.2.1 _ hy
    obtain rfl := g₀.first_unique fj (d₀'.index v c)
    obtain ⟨r',_,w'⟩ := d₀'.nodes.2.1 _ hy
    have d := d₀'.label v c w'
    obtain ⟨z,f⟩ := π.cut (.inr ik) d.1.1
    have a := π.compose (g₀.first_valid fj) (.inr ij) (v₀.nodes _ _ hr).1 d f
    obtain rfl := π.unique a rs
    have edge := (d₀'.edges.2 _ _).mpr ⟨hx,hy,i,j,_,r',m,c,n,w',ij,f⟩
    obtain ⟨w,m',g,o⟩ := l _ hy edge
    exact ⟨w,t _ m',d₀'.save v g,o,
      fun _ hv vw => ⟨_,hv,π.refl hv,w,m',vw⟩⟩
  obtain ⟨r,hr,h,rc,o⟩ := a' q (v₀.nodes _ _ e).1 e (d₀'.label u m n)
  exact ⟨r,hr,(d₀'.complete.2 _ _).mpr ⟨hx,hr,q,C,u,h⟩,rc,o⟩

theorem grafts (comb : π.Combines) : Grafts π N E I₀ D T :=
  ⟨fun _ _ m i d _ hp l => d₀'.terminal m i d hp l,
    fun _ _ _ _ _ _ _ hy e m hq v qa lb ba => d₀'.lower hy e m hq v qa lb ba,
    fun _ _ _ _ hx m ik n _ _ _ t l => d₀'.join comb hx m ik n t l⟩

end Diagram
end Numbering
end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
