import MorassLabelBound

/-! # Labels preserved by every allowed projection

The cutoff d is fixed under the collapse. A layer small over d
above the source height would therefore pull back to a forbidden
layer above the target height.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

structure LabelSpace (Z : M.Models ZF) (ω κ θ d T A : M.Domain) : Prop
    extends TopArchive Z ω κ θ T A where
  wd : M.mem ω d
  dk : M.mem d κ
  bounds : ∀ h, M.mem h κ →
    ∃ b, M.mem b κ ∧ ∀ β, RawLabel_d (pairs Z) ω κ θ d h β → M.mem β b
  club : ∃ C, Oc_club_d θ C ∧ ∀ β, M.mem β C → SmallLimit_d (pairs Z) ω κ β

theoremₛ label_space (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) : ∃ d T A, LabelSpace Z ω κ θ d T A := by
  obtain ⟨T,A,u⟩ := top_archive base ht all
  obtain ⟨d,wd,dk,bd⟩ := label_bound base all θ
  exact ⟨d,T,A,u,wd,dk,bd,small_limit_club base ht all⟩

theoremₛ SourceHeight_d.below (h' : SourceHeight_d d κ h)
    (ko : M.IsOrdinal κ) : M.MemberSubset h κ := by
  rcases h'.2.2 with rfl|m
  · exact sub_id _
  exact ko.transitive _ m

namespace LabelSpace
variable (data : LabelSpace Z ω κ θ d T A)
include data

theoremₛ wh (r : RawLabel_d (pairs Z) ω κ θ d h β) : M.mem ω h :=
  r.1.2.1.1.transitive _ r.1.1 _ data.wd

theoremₛ earlier (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (ab : M.mem α β) (sm : SmallLimit_d (pairs Z) ω h α) :
    RawLabel_d (pairs Z) ω κ θ d h α := r.earlier data.base data.ht ab sm

theoremₛ project (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (x : Crossing_d (pairs Z) ω A h β i X) (di : M.mem d i) (il : M.IsLimitOrdinal i)
    (ih : M.mem i h) (win : SpanChart Z ω T A h β U L X P S j i δ)
    (sm : SmallLimit_d (pairs Z) ω i δ) :
    RawLabel_d (pairs Z) ω κ θ d i δ := by
  have ik := r.1.below data.base.ord _ ih
  have c := win.chart
  have dk := x.small_projection data.base data.arc ik c.iso win.tr sm.2.1
  have dt := data.ht.1.transitive _ data.sm.1 _ dk
  refine ⟨⟨di,il,.inr ik⟩,dt,fun _ => dk,sm,?_⟩
  intro ξ xd ix layer
  obtain ⟨η,hb,hx,e⟩ := win.tr.back c.iso xd
  have he := (c.mem win.ki e).mpr ix
  have dh := (r.sm.2.1.mem hb).transitive _ he _ r.1.1
  obtain ⟨_,l⟩ := win.layer
  obtain ⟨γ,_,gx,hg,b⟩ := x.1.1.1 _ hb hx
  obtain ⟨_,_,_,ctx⟩ := visible_layer c.hw l win.floor c.sub gx
    (b.2.1.1.transitive _ b.1 _ win.wk) b.2.1
  exact r.2.2.2.2 η hb he ((ctx.small_iff l c data.wd dh hg (win.fixed _ di) e).mpr layer)

end LabelSpace

end InfinitaryCombinatorics.Jensen.Morass
