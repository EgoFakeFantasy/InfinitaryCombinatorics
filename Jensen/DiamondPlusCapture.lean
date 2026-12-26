import DiamondPlusProfiles
import MorassTerminalHulls
import ScheduleProjection

/-! # The two guesses at a closure point

The collapse gives the target section directly. For the club section
we transport the entire schedule. Agreement on a proper initial
segment of the schedule would not identify the same closure points.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.DiamondPlus
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Knows_d / knowsPlus_m (i A x) in M :=
  ⟪∃ y ∈ A, ∀ a, a ∈ y ↔ a ∈ i ∧ a ∈ x⟫

theoremₛ section_image (ch : Chart Z ω U L X Q R j)
    (ki : Rd_entry_d κ i j) (fix : FixedBy_d j i)
    (xk : M.MemberSubset x κ) (xy : Rd_entry_d x y j) :
    ∀ a, M.mem a y ↔ M.mem a i ∧ M.mem a x := by
  intro a
  constructor
  · intro ay
    obtain ⟨b,bx,ba⟩ := ch.pre xy ay
    have ai := (ch.mem ba ki).mp (xk _ bx)
    exact ⟨ai,(ch.mem (fix _ ai) xy).mpr ay⟩
  exact fun h => (ch.mem (fix _ h.1) xy).mp h.2

theoremₛ Profile_d.captures (prof : Profile_d (pairs Z) ω μ κ i A)
    (s : Successor Z ω μ κ) (arc : Archive Z ω U H)
    (src : Level_d H U L B W E) (ku : M.mem κ U) (xu : M.mem x U)
    (fp : Finite_d (pairs Z) ω p) (lab : LabelParameters_d κ μ x p)
    (read : ∀ a, M.mem a C ↔ M.mem a κ ∧ M.IsLimitOrdinal a ∧ Fix_d B E κ p a)
    (ic : M.mem i C) (xk : M.MemberSubset x κ) :
    Knows_d i A x ∧ Knows_d i A C := by
  have base := s.base
  obtain ⟨ik,lim,fix⟩ := (read _).mp ic
  have sub := base.ord.transitive _ ik
  have good := arc.good src
  have pu := lab.sub ku (arc.tr _ ku _ s.below) xu
  obtain ⟨X,h⟩ := good.hull (sub_comp sub (arc.tr _ ku)) pu pu
  have cut := h.fix_iff.mp fix
  have px := h.2.1.2.1
  have mi := cut _ s.below (px _ ((lab _).mpr (.inr (.inl rfl))))
  obtain ⟨_,d,dk,bd,T,P,top,data⟩ := prof.resolve_left (fun a => a.1 mi)
  have cl := h.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,v,_,seg,g⟩ := arc.collapse src (Seg_d.refl _ _) h.1 cl.1 cl.2
  obtain ⟨m,cp⟩ := copy_ex Z g.sy.iso px
  have dst := arc.good v
  have cc : Condensed Z ω U B W E κ p X i V D R t m j :=
    ⟨good.toBasis,dst.toBasis.cut seg.1,lim,sub,h,cut,g.sy,g.base,dst.tr,cp⟩
  have ki := cc.mark (px _ ((lab _).mpr (.inl rfl)))
  obtain ⟨_,⟨τ,l⟩,u,w,e⟩ := arc.read.mp src
  obtain ⟨η,r⟩ := (arc.read.mp v).2.1
  have floor := u.closed arc.hw l h.1 cl.1
  have ch : Chart Z ω U L X V N j :=
    ⟨arc.hw,floor.1,h.1,good.tr,dst.tr,good.well,dst.well,g.sy.iso,g.order,g.pull⟩
  have ed := bd.bounds s dk mi l floor ch r ki cc.id
  have vt := r.mem top arc.hw ed
  have inc := top.tr arc.hw _ vt
  constructor
  · obtain ⟨y,xy⟩ := ch.map (px _ ((lab _).mpr (.inr (.inr rfl))))
    have sec := section_image ch ki cc.id xk xy
    exact ⟨y,(data _).mpr ⟨fun _ a => ((sec _).mp a).1,.inl (inc _ (ch.tar xy))⟩,sec⟩
  obtain ⟨w',e'⟩ := (arc.read.mp v).2.2.2
  have route : Route Z ω U L X V N j E W F R := ⟨ch,e,e',w,w'⟩
  have mir : Mirror X V j B D E F := ⟨g.sy.iso,g.base,route.full cl.2⟩
  obtainₛ y, sec := ⟪a ∈ i | a ∈ C⟫
  refine ⟨y,(data _).mpr ⟨fun _ a => ((sec _).mp a).1,.inr ⟨V,vt,m,sub_comp cc.mv inc,
    cp.finite Z arc.hw g.sy.iso fp,N,D,R,F,⟨.inl rfl,(arc.read.mp v).2⟩,?_⟩⟩,sec⟩
  intro a
  rw [sec a,read a]
  apply and_congr_right
  intro ai
  rw [and_iff_right (sub _ ai),mir.fixed Z cl.1 cl.2 dst.base.shut dst.top.shut cc.id sub cut
    (lim.1.transitive _ ai) cp]

end InfinitaryCombinatorics.Jensen.DiamondPlus
