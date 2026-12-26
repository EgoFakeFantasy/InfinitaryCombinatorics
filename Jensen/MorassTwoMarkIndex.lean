import MorassTwoMarkFamily
import StrongGuessPress

/-! # A stationary set of readings from one old point

Code the stage, level and source point together below the first
cardinal. Apply internal pressing down to the relation of possible
representatives of a path on any prescribed stationary set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate MarkKey_d / morassTwoMarkKey_m (J k i a u) in M :=
  ⟪∃ t, Parts_d(t,i,a,u) ∧ rd_entry0_sat_l(t,k,J)⟫

structure MarkIndex (Z : M.Models ZF) (κ J : M.Domain) : Prop where
  key : ∀ {i a u}, M.mem i κ → M.mem a κ → M.mem u κ → ∃ k, M.mem k κ ∧ MarkKey_d J k i a u
  one : ∀ {i a u j b v k}, MarkKey_d J k i a u → MarkKey_d J k j b v → i = j ∧ a = b ∧ u = v

theoremₛ mark_index (base : Base Z ω κ) : ∃ J, MarkIndex Z κ J := by
  let I := pairs Z
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨base.reg.isCardinal,ZF.exists_inclusionInjection Z I (base.ord.transitive _ base.wk)⟩
  obtainₛ P, pair := ⟪κ × κ⟫ using I
  obtainₛ T, triple := ⟪κ × P⟫ using I
  have h := ZF.infinite_product_l I Z base.hw inf self self pair
  obtain ⟨J,fn,inj⟩ := ZF.infinite_product_l I Z base.hw inf self h triple
  refine ⟨J,?_,?_⟩
  · intro i a u ik ak uk
    obtain ⟨r,p⟩ := I.total a u
    obtain ⟨t,q⟩ := I.total i r
    have tt := (triple _).mpr ⟨i,ik,r,(pair _).mpr ⟨a,ak,u,uk,p⟩,q⟩
    obtain ⟨_,m,e⟩ := fn.2.2 _ tt
    exact ⟨_,m,t,⟨r,q,p⟩,e⟩
  rintro i a u j b v k ⟨_,s,t⟩ ⟨_,l,r⟩
  obtain rfl := inj _ _ _ t r
  exact s.unique l

set_predicate ReadsMark_d / morassTwoReadsMark_m (D V κ R i a u p x) in M :=
  ⟪AtMark_d(D,V,κ,i,a,u,x) ∧ ∃ v, AtRow_d(R,x,i,u,v) ∧ rd_entry0_sat_l(x,v,p)⟫

set_predicate ReadsKey_d / morassTwoReadsKey_m (D V κ R J k p x) in M :=
  ⟪∃ i a u, MarkKey_d(J,k,i,a,u) ∧ ReadsMark_d(D,V,κ,R,i,a,u,p,x)⟫

set_predicate StationaryKey_d / morassTwoStationaryKey_m (D V κ R J θ S k p) in M :=
  ⟪∀ C, Oc_club_d(θ,C) → ∃ x ∈ C, x ∈ S ∧ ReadsKey_d(D,V,κ,R,J,k,p,x)⟫

namespace PanelLimit
variable (ctx : PanelLimit Z D κ U V κ L θ R E)
include ctx

theoremₛ key_at (low : Low_d κ D) (index : MarkIndex Z κ J)
    (hp : Path_d E θ p) (xt : M.mem x θ) :
    ∃ k, M.mem k κ ∧ ReadsKey_d D V κ R J k p x := by
  obtain ⟨_,v⟩ := hp.get xt
  obtain ⟨i,u,q⟩ := ctx.cover xt ((ctx.label_iff xt).mp (hp.point v))
  obtain ⟨a,e,d⟩ := ctx.site xt q
  obtain ⟨_,_,c,l⟩ := d
  have ak := ctx.original e
  have uk := ctx.ord.transitive _ (low _ ak _ _ c) _ l
  obtain ⟨_,m,h⟩ := index.key e.lt ak uk
  exact ⟨_,m,i,a,u,h,⟨e,_,_,c,l⟩,_,q,v⟩

theoremₛ stationary_key (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (low : Low_d κ D) (index : MarkIndex Z κ J) (stat : Oc_stationary_d θ S)
    (hp : Path_d E θ p) : ∃ k, M.mem k κ ∧ StationaryKey_d D V κ R J θ S k p := by
  let I := pairs Z
  have c : StrongGuessing.Context Z ω κ θ :=
    ⟨base.choice,base.hw,base.reg.isCardinal,base.wk,ht⟩
  obtainₛ G, _g, read := ⟪k, x ∈ θ | k ∈ κ ∧ x ∈ S ∧ ReadsKey_d(D,V,κ,R,J,k,p,x)⟫ using I
  apply c.press_small (P := fun k x => M.mem x S ∧ ReadsKey_d D V κ R J k p x) read
  intro C club
  obtain ⟨x,m,t⟩ := stat.2 _ club
  obtain ⟨_,l,h⟩ := ctx.key_at low index hp (stat.1 _ m)
  exact ⟨x,t,_,l,m,h⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
