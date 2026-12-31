import Formalizations.CHBracket.HeightAvoid
import Formalizations.CHBracket.HeightMeet

/-!
# Lowering a height obstruction to the ordinal presentation

A choice of raw prefix below the obstruction cannot force the
height bound for the name of the parent. Read all comparisons
back on the original ordinal row.

Haoxuan Ye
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
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

namespace Slice
variable (v₁ : Grading.Slice Δ i j)
include v₁

theorem prefix_order (hx : S.mem x' v₁.B) (hy : S.mem y' v₁.B)
    (a : Entry_d S x' x F) (b : Entry_d S y' y F) :
    π.Le x y ↔ Entry_d S x' y' v₁.R :=
  (Δ.code.read_order (P.stable Δ.last).1.order a b).trans
    ((final_link v₁.before Δ.last).order _ _ hx hy)

theorem prefix_name (hx : S.mem x' v₁.B) :
    ∃ x, π.Level i x ∧ Entry_d S x' x F := by
  obtain ⟨x,m,g⟩ := Δ.code.fn.2.2 _ ((final_link v₁.before Δ.last).mem _ hx)
  exact ⟨x,⟨m,.inr (P.on_level Δ.code v₁.ik v₁.before hx g)⟩,g⟩

theorem prefix_choice (hx : π.Level i x) :
    ∃ x', S.mem x' v₁.B ∧ Entry_d S x' x F := by
  have ne : i ≠ π.k := fun e =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (e ▸ v₁.ik)
  exact P.from_level Δ.code v₁.before (hx.2.resolve_left ne)

theorem prefix_bound (hw : S.IsOmega w)
    (u : Entry_d S p' p F) (g : v₁.tr.Cell x' s p')
    (px : π.Cut i p x) (la : π.Level i a) (ax : π.Le a x) :
    ∃ n, S.mem n w ∧ ∃ b, π.Level i b ∧ π.Le b a ∧
      ∀ c c', S.mem c' v₁.B → Entry_d S c' c F → π.Le c b → ¬ v₁.tr.TallAt n c' s := by
  obtain ⟨y,_,cy⟩ := prefix_name v₁ g.pre
  obtain rfl := π.unique px (Presentation.encode Δ.last Δ.code v₁.ik v₁.before u g.pre cy g.cut)
  obtain ⟨a',ha,ca⟩ := prefix_choice v₁ la
  obtain ⟨n,hn,b',hb,l,v⟩ := v₁.tr.bound v₁.sacks hw g ha
    ((prefix_order v₁ ha g.pre ca cy).mp ax)
  obtain ⟨b,lb,cb⟩ := prefix_name v₁ hb
  exact ⟨n,hn,b,lb,(prefix_order v₁ hb ha cb ca).mpr l,
    fun _ _ hc cc e => v _ hc ((prefix_order v₁ hc hb cc cb).mp e)⟩

theorem prefix_tall (f : v₁.tr.Cell x' s p') (g : v₁.tr.Duo p' q' r')
    (cq : Entry_d S q' q F) (cr : Entry_d S r' r F) (ct : Entry_d S t' t F)
    (high : v₁.tr.Rank n t')
    (lu : π.Level j u) (lv : π.Level j v) (uq : π.Le u q) (vr : π.Le v r)
    (ut : π.Le u t) (vt : π.Le v t) (ub : π.Cut i u b) (vc : π.Cut i v c)
    (cb : π.Le c b) :
    ∃ c', S.mem c' v₁.B ∧ Entry_d S c' c F ∧ v₁.tr.TallAt n c' s := by
  obtain ⟨u',hu,cu⟩ := v₁.choose lu
  obtain ⟨v',hv,cv⟩ := v₁.choose lv
  obtain ⟨b',hb,db,rb⟩ := Presentation.decode Δ.last Δ.code v₁.ik v₁.before cu ub
  obtain ⟨c',hc,dc,rc⟩ := Presentation.decode Δ.last Δ.code v₁.ik v₁.before cv vc
  obtain ⟨_,a⟩ := v₁.tr.decode hu rb
  obtain ⟨_,d⟩ := v₁.tr.decode hv rc
  exact ⟨c',hc,dc,v₁.tr.tall_below v₁.sacks f g a d
    ((v₁.read_order hu g.2.1 cu cq).mp uq) ((v₁.read_order hv g.2.2.1 cv cr).mp vr)
    ((v₁.read_order hu high.1 cu ct).mp ut) ((v₁.read_order hv high.1 cv ct).mp vt) high
    hc ((prefix_order v₁ hc hb dc db).mp cb) (v₁.tr.start.order.refl _ hc)⟩

end Slice

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
