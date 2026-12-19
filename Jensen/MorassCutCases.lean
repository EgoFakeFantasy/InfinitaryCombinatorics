import MorassLastSource

/-! # Cuts for three types of last predecessor

At the first point use inclusion. At a successor first lift its
immediate predecessor, then straighten there. When a comparison has
a lower companion agreeing throughout the strict prefix, simply read
the rank of that companion.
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

set_predicate SingleValued_d / singleValuedMorass_m (g) in M :=
  ⟪∀ a b c, rd_entry0_sat_l(a,b,g) → rd_entry0_sat_l(a,c,g) → Same_d(b,c)⟫

set_predicate Companion_d / companionMorass_m (G h i g x y) in M :=
  ⟪∃ z ∈ y, ∃ r, Recorded_d(G,i,h,r) ∧ rd_entry0_sat_l(x,z,r) ∧
    ∀ t ∈ x, ∀ b, rd_entry0_sat_l(t,b,g) → rd_entry0_sat_l(t,b,r)⟫

theoremₛ SegmentTable_d.function (tab : SegmentTable_d (pairs Z) ω κ θ B G)
    (m : Recorded_d G i j g) : SingleValued_d g := by
  obtain ⟨_,_,_,_,_,s⟩ := (tab _ _ _).mp m
  exact fun _ _ _ a b => s.value a b

theoremₛ Companion_d.cut_record (p : Companion_d G h i g x y)
    (yo : M.IsOrdinal y) (r : Arrow_d y w F) (lift : LiftsInto_d G D S h h F)
    (ih : M.mem i h) (ka : Located_d S i x k a) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d ∧
      ∃ z r', Recorded_d G i h r' ∧ Rd_entry_d x z r' ∧ Rd_entry_d z d F ∧
        ∀ t, M.mem t x → ∀ b, Rd_entry_d t b g → Rd_entry_d t b r' := by
  obtain ⟨z,zy,s,m,xz,eq⟩ := p
  obtain ⟨d,zd⟩ := r.get zy
  obtain ⟨f,mf,ad,read,gaps⟩ := lift _ ih _ _ _ _ _ _ m xz ka zd
  refine ⟨d,(r.fn.bound_l zd).2,⟨f,mf,ad,
    fun _ tx _ _ tb => read _ tx _ _ (eq _ tx _ tb),?_⟩,z,s,m,xz,zd,eq⟩
  intro t ta c tc v vc
  rcases gaps _ ta _ tc _ vc with e|⟨b,bz,u⟩
  · exact .inl e
  exact .inr ⟨b,yo.transitive _ zy _ bz,u⟩

theoremₛ Companion_d.cut (p : Companion_d G h i g x y)
    (yo : M.IsOrdinal y) (r : Arrow_d y w F) (lift : LiftsInto_d G D S h h F)
    (ih : M.mem i h) (ka : Located_d S i x k a) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d := by
  obtain ⟨d,dw,cut,_⟩ := p.cut_record yo r lift ih ka
  exact ⟨d,dw,cut⟩

theoremₛ Stage.first_cut (ctx : Stage Z D n) (hn : M.mem h n)
    (inc : Inclusions_d D n) (layout : Addresses_d D h S)
    (c : Cell_d D h w A) (ih : M.mem i h)
    (ka : Located_d S i x k a) (zero : ∀ t, ¬ M.mem t x) (F g y : M.Domain) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d := by
  obtain ⟨kh,_,u,B,b,au⟩ := layout.place ih ka
  obtain ⟨f,m,fix⟩ := ctx.fixed_map inc hn kh b
  have arrow := ctx.arrow hn b c m
  refine ⟨a,(arrow.fn.bound_l (fix _ au)).2,f,m,fix _ au,?_,?_⟩
  · intro t tx
    exact (zero _ tx).elim
  intro t ta v tv z zv
  have o := (ctx.row (ctx.down hn kh) b).1
  obtain rfl := arrow.eq (fix _ (o.transitive _ au _ ta)) tv
  exact .inl ⟨z,fix _ (o.transitive _ (o.transitive _ au _ ta) _ zv)⟩

theoremₛ Stage.next_cut_record (ctx : Stage Z D n) (hn : M.mem h n)
    (st : Straighten_d D n) (prep : Prepared_d G D h S) (law : NodeLaws_d G h)
    (c : Cell_d D h w A) (ih : M.mem i h)
    (ka : Located_d S i x k a) (m : Recorded_d G i h g)
    (xy : Rd_entry_d x y g) (fn : SingleValued_d g)
    (rank : Arrow_d y w F) (lift : LiftsInto_d G D S h h F)
    (s : M.SuccessorOf x t) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d ∧
      ∃ z b v p, Rd_entry_d t z g ∧ Located_d S i t k b ∧ Rd_entry_d z v F ∧
        Map_d D k h p ∧ Rd_entry_d b v p ∧ Rd_entry_d a d p ∧ Straight_d p v := by
  have tx := s.predecessor_mem
  obtain ⟨z,zy,tz⟩ := (law.1 _ ih _ _ _ m xy _ tx).1
  obtain ⟨l,b,tb⟩ := prep.2.2.2 _ ih _ _ ⟨g,m,tz⟩
  obtain rfl := (prep.1.rows ih ih ka tb).2.mp rfl
  obtain ⟨v,zv⟩ := rank.get zy
  obtain ⟨f,mf,bv,read,_⟩ := lift _ ih _ _ _ _ _ _ m tz tb zv
  obtain ⟨p,mp,e,straight⟩ := st h hn k b v ⟨f,mf,bv⟩
  obtain ⟨d,ad⟩ := ctx.get hn mp (prep.1.place ih ka).2.2
  refine ⟨d,ctx.point hn c (ctx.bounds hn mp ad).2,⟨p,mp,ad,?_,?_⟩,z,b,v,p,tz,tb,zv,mp,e,ad,straight⟩
  · intro u ux r q ur uq
    rcases pred_cases Z s ux with rfl|ut
    · obtain rfl := fn _ _ _ tz ur
      obtain rfl := (prep.1.order ih tb uq).2.mp rfl
      exact ⟨v,zv,e⟩
    obtain ⟨j,rj,qj⟩ := read _ ut _ _ ur uq
    exact ⟨j,rj,(ctx.agree hn mf mp bv e).2 _ ((prep.1.order ih uq tb).1.mp ut) _ qj⟩
  intro u _ r ur j jr
  have o := (ctx.row hn c).1
  have jw := o.transitive _ (ctx.point hn c (ctx.bounds hn mp ur).2) _ jr
  rcases o.compare_eq_l Z.1 jw (rank.fn.bound_l zv).2 with eq|jv|vj
  · exact .inr ⟨z,zy,v,zv,.inl eq⟩
  · exact .inr ⟨z,zy,v,zv,.inr jv⟩
  exact .inl (straight _ _ _ ur vj jr)

theoremₛ Stage.next_cut (ctx : Stage Z D n) (hn : M.mem h n)
    (st : Straighten_d D n) (prep : Prepared_d G D h S) (law : NodeLaws_d G h)
    (c : Cell_d D h w A) (ih : M.mem i h)
    (ka : Located_d S i x k a) (m : Recorded_d G i h g)
    (xy : Rd_entry_d x y g) (fn : SingleValued_d g)
    (rank : Arrow_d y w F) (lift : LiftsInto_d G D S h h F)
    (s : M.SuccessorOf x t) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d := by
  obtain ⟨d,dw,cut,_⟩ := ctx.next_cut_record hn st prep law c ih ka m xy fn rank lift s
  exact ⟨d,dw,cut⟩

end InfinitaryCombinatorics.Jensen.Morass
