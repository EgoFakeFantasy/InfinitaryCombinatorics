import Formalizations.CHBracket.AlternatingRule

/-!
# Two branches over a fixed cut

We keep both the order and the actual partial functions in the iteration.
A branch records its cone after a prefix decision. This makes it possible
to use tail regularity without assuming separativity of the name order.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}

set_predicate Apart_d / apartRows_m (B R p q) in S :=
  ⟪∀ x ∈ B, entry_sat_l(x,p,R) → ¬ entry_sat_l(x,q,R)⟫

set_predicate Arm_d / armRows_m (D V a p r) in S :=
  ⟪entry_sat_l(p,r,V) ∧ (∀ x ∈ D, entry_sat_l(x,r,V) → entry_sat_l(x,a,V) →
    entry_sat_l(x,p,V))⟫

structure Fork (B R a b u : S.Domain) : Prop where
  left : S.mem a B
  right : S.mem b B
  root : S.mem u B
  le : Entry_d S a u R
  ge : Entry_d S b u R
  apart : Apart_d (S := S) B R a b
  cover : ∀ x, S.mem x B → Entry_d S x u R →
    ∃ y, S.mem y B ∧ Entry_d S y x R ∧ (Entry_d S y a R ∨ Entry_d S y b R)

theorem Fork.flip (h : Fork B R a b u) : Fork B R b a u := by
  refine ⟨h.right,h.left,h.root,h.ge,h.le,fun x hx xa xb => h.apart x hx xb xa,?_⟩
  intro x hx xu
  obtain ⟨y,hy,yx,o⟩ := h.cover _ hx xu
  exact ⟨y,hy,yx,o.symm⟩

include Z

theoremₛ lift (h : Fork B R a b u)
    (l : Row_link_d pairs α B R D V) (o : Cond_order_d S D V D)
    (hp : S.mem p D) (hq : S.mem q D) (hr : S.mem r D)
    (ap : S.IsRestrictionOf pairs a p α) (bq : S.IsRestrictionOf pairs b q α)
    (ur : S.IsRestrictionOf pairs u r α)
    (f : Arm_d (S := S) D V a p r) (g : Arm_d (S := S) D V b q r) :
    Fork D V p q r := by
  refine ⟨hp,hq,hr,f.1,g.1,?_,?_⟩
  · intro x hx xp xq
    obtain ⟨y,hy,res⟩ := l.restrict x hx
    exact h.apart y hy (l.mono _ _ _ _ hx hp res ap xp) (l.mono _ _ _ _ hx hq res bq xq)
  intro x hx xr
  obtain ⟨y,hy,res⟩ := l.restrict x hx
  obtain ⟨v,hv,vy,d⟩ := h.cover _ hy (l.mono _ _ _ _ hx hr res ur xr)
  obtain ⟨w,m⟩ := row_splice_exists_l S zf α v x
  obtain ⟨hw,wx,wv⟩ := l.splice _ _ _ _ hx res hv vy m
  refine ⟨w,hw,wx,?_⟩
  have wr := o.trans _ _ _ hw hx hr wx xr
  rcases d with d | d
  · exact .inl (f.2 w hw wr (o.trans _ _ _ hw (l.mem _ hv) (l.mem _ h.left) wv
      ((l.order _ _ hv h.left).mpr d)))
  · exact .inr (g.2 w hw wr (o.trans _ _ _ hw (l.mem _ hv) (l.mem _ h.right) wv
      ((l.order _ _ hv h.right).mpr d)))

theoremₛ least (h : Fork B R a b u)
    (l : Row_link_d pairs α B R D V) (o : Cond_order_d S D V D)
    (hp : S.mem p D) (hq : S.mem q D) (hr : S.mem r D)
    (ur : S.IsRestrictionOf pairs u r α)
    (f : Arm_d (S := S) D V a p r) (g : Arm_d (S := S) D V b q r)
    (hs : S.mem s D) (ds : S.IsRestrictionOf pairs d s α) (ud : Entry_d S u d R)
    (ps : Entry_d S p s V) (qs : Entry_d S q s V) : Entry_d S r s V := by
  refine l.tail _ _ _ _ hr hs ur ds ud ?_
  intro x hx
  obtain ⟨y,hy,yx,z⟩ := h.cover _ hx.1 hx.2.2
  refine ⟨y,⟨hy,fun eq => KP.mem_irrefl_d kp B (eq ▸ hy),yx⟩,?_⟩
  intro w m
  have yu := (show Entry_d S y u R from by
    exact (l.order _ _ hy h.root).mp (o.trans _ _ _ (l.mem _ hy) (l.mem _ hx.1)
      (l.mem _ h.root) ((l.order _ _ hy hx.1).mpr yx) ((l.order _ _ hx.1 h.root).mpr hx.2.2)))
  obtain ⟨hw,wr,wy⟩ := l.splice _ _ _ _ hr ur hy yu m
  rcases z with z | z
  · exact o.trans _ _ _ hw hp hs (f.2 w hw wr (o.trans _ _ _ hw (l.mem _ hy)
      (l.mem _ h.left) wy ((l.order _ _ hy h.left).mpr z))) ps
  · exact o.trans _ _ _ hw hq hs (g.2 w hw wr (o.trans _ _ _ hw (l.mem _ hy)
      (l.mem _ h.right) wy ((l.order _ _ hy h.right).mpr z))) qs

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
