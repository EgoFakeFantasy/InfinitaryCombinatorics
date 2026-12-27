import MorassTwoTwinShift
import MorassTwoSinglePass
import MorassTwoExposedLabels

/-! # The projected limit and its two exceptional columns

All terminal legs in the selected table have the same two jump values.
The first-bad-column theorem therefore reduces the full minimum test to
the two ancestor columns, even at countable cofinality.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TwinFront_d / morassTwoTwinFront_m
    (κ D N U H J P Q L V θ ξ R K p q) in M using I :=
  ⟪SmallStart_d(κ,D,N,U,V,H,L,θ) ∧ LimitArrows_d(V,H,J,R,K) ∧
    TwinSteps_d(P,Q,R) ∧ TwinEnd_d(V,H,N,P,Q,K,θ,ξ,p,q)⟫

theoremₛ OpenTower_d.twin_front (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (motion : TwinShift_d U H N J P Q) (suc : M.SuccessorOf L H) :
    ∃ F θ ξ R K p q, TwinFront_d (pairs Z) κ D N U H J P Q L F θ ξ R K p q := by
  obtain ⟨V,v,st,width,resets⟩ := op.reset_view base root moves
  obtain ⟨R,F,K,θ,ξ,p,q,r,e,tk,m⟩ :=
    (motion.motion v).complete st base op.1 op.2.2.2.1.1 width resets suc
  exact ⟨F,θ,ξ,R,K,p,q,op.marked_view moves suc v e tk m.1,e.1.2.1,r,m⟩

theoremₛ Approached_d.pair (h : Approached_d T z) (Z : M.Models ZF)
    (o : M.IsOrdinal ξ) (m : M.mem N ξ) (two : ∀ y, M.mem y T → y = N ∨ y = ξ) :
    z = N ∨ z = ξ := by
  have stop : ¬ M.mem ξ z := by
    intro l
    obtain ⟨_,a,b,_⟩ := h.2 _ l
    rcases two _ a with rfl|rfl
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (o.transitive _ m _ b)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ b
  have last {t} (l : M.mem t T) (r : Le_d t z) : t = z ∨ t = N ∧ M.mem N z := by
    rcases r with e|e
    · exact .inl e
    rcases two _ l with rfl|rfl
    · exact .inr ⟨rfl,e⟩
    exact (stop e).elim
  obtain ⟨_,wz⟩ := h.1
  obtain ⟨_,u,_,l⟩ := h.2 _ wz
  rcases last u l with rfl|⟨rfl,nz⟩
  · exact two _ u
  obtain ⟨_,v,nv,r⟩ := h.2 _ nz
  rcases last v r with rfl|⟨rfl,_⟩
  · exact two _ v
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ nv).elim

theoremₛ LimitProjection.twin_targets (ctx : LimitProjection Z D N U V H L θ)
    (arrows : LimitArrows_d V H J R K) (end₀ : TwinEnd_d V H N P Q K θ ξ p q) :
    ∃ T, GapCover_d V H θ T ∧ ∀ z, Approached_d T z → z = N ∨ z = ξ := by
  obtain ⟨_,nξ,l,_,_,_,_,legs⟩ := end₀
  obtainₛ T, pair := ⟪{N,ξ}⟫
  have cov : GapCover_d V H θ T := by
    apply ctx.terminal_cover arrows
    intro i f d x y xy gap
    obtain ⟨_,_,_,_,t⟩ := legs _ _ d
    have m := (arrows.2.1 _ _ d).2
    apply (pair _).mpr
    rcases (t.2.2.2.2.2 _).mp gap with rfl|rfl
    · exact .inl (ctx.top.value ctx.hl m xy t.2.2.2.1)
    exact .inr (ctx.top.value ctx.hl m xy t.2.2.2.2.1)
  exact ⟨T,cov,fun _ t => t.pair Z (ctx.target.mem l) nξ (fun _ => (pair _).mp)⟩

theoremₛ LimitProjection.twin_iff (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (arrows : LimitArrows_d V H J R K)
    (end₀ : TwinEnd_d V H N P Q K θ ξ p q) :
    AllMin_d D U V H θ ↔ ColumnMin_d D U p ∧ ColumnMin_d D U q := by
  obtain ⟨_,cov,two⟩ := ctx.twin_targets arrows end₀
  obtain ⟨_,nξ,l,ap,aq,_⟩ := end₀
  refine ⟨fun h => ⟨h _ (ctx.target.transitive _ l _ nξ) _ ap,h _ l _ aq⟩,?_⟩
  rintro ⟨hp,hq⟩
  apply (ctx.sparse_iff ln cov).mpr
  intro z _ t r a
  rcases two _ t with rfl|rfl
  · exact a.eq ap ctx.top ctx.hl ▸ hp
  exact a.eq aq ctx.top ctx.hl ▸ hq

end InfinitaryCombinatorics.Jensen.MorassTwo
