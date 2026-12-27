import MorassTwoTrackSuccessor

/-! # Starting a run and recognizing its last entrance

The initial tower and entrance are stored unchanged until the
starting index. At a later stage the new entrance either finishes
the request or is a legitimate state for the next recursive call.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FinishTrack_d / morassTwoFinishTrack_m (κ D U j a i X s) in M using I :=
  ⟪∃ F K V G H c v f, j ∈ H ∧ Tower_d(κ,F,K,V,G,H,c) ∧ Keeps_d(D,U,j,F,V) ∧
    GrowingMap_d(F,i,X,a,c,s,v,f) ∧ ExactCuts_d(X,v)⟫

theoremₛ EntranceRun.initial (ctx : EntranceRun Z κ D U j a i X s P H)
    (base : Base Z ω κ) (top : TowerAt_d (pairs Z) κ D U j)
    (start : Outstanding_d i X j D U a s) (hj : Le_d H j) :
    TrackRule_d (pairs Z) κ D U j a i X s P H D U a s := by
  refine ⟨top.prefix hj base.ord,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro jh
    obtain rfl := hj.antisymm Z top.ord jh
    exact start
  intro k kh _ _ _ _ p
  have kj := hj.below top.ord kh
  obtain ⟨rfl,rfl,_,_⟩ := (ctx.rule kh p).2.1 (.inr kj)
  exact ⟨Keeps_d.ident _ _ _,fun jk => (jk.not_lt Z (top.ord.mem kj) kj).elim⟩

theoremₛ TrackExtension.continue_run (ext : TrackExtension Z κ j i X P H F V c v)
    (ctx : EntranceRun Z κ D U j a i X s P H) (base : Base Z ω κ) (jh : M.mem j H)
    (miss : ¬ FinishTrack_d (pairs Z) κ D U j a i X s) :
    TrackRule_d (pairs Z) κ D U j a i X s P H F V c v := by
  obtain ⟨N,L,d⟩ := ext.last
  have prev := ctx.start jh
  obtain ⟨top,_,active,_⟩ := ctx.rule jh prev
  obtain ⟨⟨_,u⟩,two,lab,m,_⟩ := active (.inl rfl)
  obtain ⟨_,_,src,_⟩ := top.top u
  obtain ⟨keep,g⟩ := ext.past _ jh _ _ _ _ prev
  obtain ⟨f,edge⟩ := (g (.inl rfl)).2
  have l := growingMap_iff.mp edge
  have st := (src.upper base.ord).low
  have cp : LowerCopy Z D F _ := ⟨st.ord,(keep.copies src).1⟩
  refine ⟨d.at_index base.ord,fun hj => (hj.not_lt Z top.ord jh).elim,
    fun _ => ⟨d.2.2.2.2.2.2.2.1,two.pass (base.ord.mem d.1) l.leg.1,?_,l.dst,ext.safe,?_⟩,
    ext.past⟩
  · exact fun _ z => cp.label (st.down src.2.1.predecessor_mem m.1) (lab _ z)
  exact ext.safe.pending fun done' => miss ⟨F,N,V,L,H,c,v,f,jh,d,keep,edge,done'⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
