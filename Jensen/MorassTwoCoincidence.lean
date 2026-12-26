import MorassTwoPointAction

/-! # Agreement of ranks on an initial interval

Use foundation inside the given model for the set of disagreements.
The first copied row is the actual old last row. Every later rank
is independent of the enumeration chosen to compute it.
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


theoremₛ same_position (Z : M.Models ZF) (ou : M.IsOrdinal u)
    (rel : M.Domain → M.Domain → Prop)
    (read : ∀ x, M.mem x X ↔ M.mem x u ∧ ∃ y, rel x y ∧ x ≠ y)
    (forth : ∀ {x y r}, rel x y → M.mem r x → ∃ s, M.mem s y ∧ rel r s)
    (back : ∀ {x y s}, rel x y → M.mem s y → ∃ r, M.mem r x ∧ rel r s)
    (xu : M.mem x u) (xy : rel x y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨x,(read x).mpr ⟨xu,y,xy,ne⟩⟩
  obtain ⟨ru,s,rs,d⟩ := (read _).mp m
  have agree : ∀ {a b}, M.mem a r → rel a b → a = b := by
    intro a b ar ab
    exact Classical.byContradiction fun n =>
      min _ ((read a).mpr ⟨ou.transitive _ ru _ ar,b,ab,n⟩) ar
  apply d
  refine Z.1.eq_of_same_members _ _ fun a => ⟨fun ar => ?_,fun as' => ?_⟩
  · obtain ⟨b,bs,ab⟩ := forth rs ar
    exact (agree ar ab).symm ▸ bs
  obtain ⟨b,br,ba⟩ := back rs as'
  exact agree br ba ▸ br

theoremₛ CopyRank_d.initial (src : CopyRank_d D i t V j R u)
    (dst : CopyRank_d D i t V k S w) (Z : M.Models ZF)
    (sub : ∀ {c y}, CopyPoint_d D i t V j c y → CopyPoint_d D i t V k c y)
    (init : ∀ {c y d z}, CopyPoint_d D i t V j c y → CopyPoint_d D i t V k d z →
      SlotLt_d d z c y → CopyPoint_d D i t V j d z)
    (p : AtSlot_d R c z x) : AtSlot_d S c z x := by
  obtainₛ X, read := ⟪a ∈ u | ∃ b,
    (∃ d y, AtSlot_d(R,d,y,a) ∧ AtSlot_d(S,d,y,b)) ∧ ¬ Same_d(a,b)⟫
  obtain ⟨b,q⟩ := dst.get (sub (src.read p))
  have eq : x = b := by
    refine same_position Z src.1
      (fun a b => ∃ d y, AtSlot_d R d y a ∧ AtSlot_d S d y b)
      read ?_ ?_ (src.mem p) ⟨c,z,p,q⟩
    · rintro _ _ r ⟨d,y,l,m⟩ h
      obtain ⟨e,v,n⟩ := src.from_rank (src.1.transitive _ (src.mem l) _ h)
      obtain ⟨s,k'⟩ := dst.get (sub (src.read n))
      exact ⟨s,(dst.lt k' m).mp ((src.lt n l).mpr h),e,v,n,k'⟩
    rintro _ _ s ⟨d,y,l,m⟩ h
    obtain ⟨e,v,n⟩ := dst.from_rank (dst.1.transitive _ (dst.mem m) _ h)
    have lt := (dst.lt n m).mpr h
    obtain ⟨r,k'⟩ := src.get (init (src.read l) (dst.read n) lt)
    exact ⟨r,(src.lt k' l).mp lt,e,v,k',n⟩
  exact eq.symm ▸ q

theoremₛ CopyRank_d.agree (src : CopyRank_d D i t V j R u)
    (dst : CopyRank_d D i t V j S w) (Z : M.Models ZF) (p : AtSlot_d R c z x) :
    AtSlot_d S c z x := src.initial dst Z (fun m => m) (fun _ m _ => m) p

theoremₛ CopyRank_d.width (src : CopyRank_d D i t V j R u)
    (dst : CopyRank_d D i t V j S w) (Z : M.Models ZF) : u = w := by
  refine Z.1.eq_of_same_members _ _ fun _ => ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨_,_,p⟩ := src.from_rank m
    exact dst.mem (src.agree dst Z p)
  obtain ⟨_,_,p⟩ := dst.from_rank m
  exact src.mem (dst.agree src Z p)

namespace Insertion
variable (ins : Insertion Z D H i a t V)
include ins

theoremₛ start_point (yV : M.mem y V) : ∃ c, CopyPoint_d D i t V i c y := by
  obtain ⟨_,_,ci⟩ := ins.cell ins.first
  obtain ⟨c,_,pc⟩ := PreCut_d.make Z (ins.row ins.first ci).1
    (ins.final_ord.mem yV) (ins.incoming ci)
  exact ⟨c,yV,c,pc,.inl ⟨rfl,rfl⟩⟩

omit ins in
theoremₛ start_cut (Z : M.Models ZF) (p : CopyPoint_d D i t V i c y) : PreCut_d t y c := by
  obtain ⟨_,_,pre,⟨_,rfl⟩|⟨_,leg,_⟩⟩ := p
  · exact pre
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ leg.1).elim

theoremₛ start_strict (p : CopyPoint_d D i t V i c y) (q : CopyPoint_d D i t V i d z)
    (yz : M.mem y z) : SlotLt_d c y d z := by
  obtain ⟨_,_,ci⟩ := ins.cell ins.first
  have ou := (ins.row ins.first ci).1
  have sub := (start_cut Z p).mono (start_cut Z q) (ins.final_ord.mem q.1) yz
  rcases Le_d.of_sub Z ((ins.bound ins.first ci p).ord ou)
      ((ins.bound ins.first ci q).ord ou) sub with e|m
  · exact .inr ⟨e,yz⟩
  exact .inl m

theoremₛ start_position (r : CopyRank_d D i t V i R u) (b : AtSlot_d R c y x) : x = y := by
  obtainₛ X, read := ⟪a ∈ u | ∃ z, (∃ d, AtSlot_d(R,d,z,a)) ∧ ¬ Same_d(a,z)⟫
  refine same_position Z r.1 (fun a z => ∃ d, AtSlot_d R d z a) read ?_ ?_
    (r.mem b) ⟨c,b⟩
  · rintro a z q ⟨d,m⟩ h
    obtain ⟨e,v,l⟩ := r.from_rank (r.1.transitive _ (r.mem m) _ h)
    have p := r.read l
    have s := r.read m
    refine ⟨v,?_,e,l⟩
    rcases ins.final_ord.compare_eq_l Z.1 p.1 s.1 with rfl|vz|zv
    · obtain rfl := (start_cut Z p).unique Z (start_cut Z s)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (r.unique Z l m ▸ h)).elim
    · exact vz
    have aq := (r.lt m l).mp (ins.start_strict s p zv)
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((r.1.mem (r.mem m)).transitive _ h _ aq)).elim
  rintro a z v ⟨d,m⟩ h
  obtain ⟨e,p⟩ := ins.start_point (ins.final_ord.transitive _ (r.read m).1 _ h)
  obtain ⟨q,l⟩ := r.get p
  exact ⟨q,(r.lt l m).mp (ins.start_strict p (r.read m) h),e,l⟩

theoremₛ start_width (r : CopyRank_d D i t V i R u) : u = V := by
  refine Z.1.eq_of_same_members _ _ fun _ => ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨_,_,p⟩ := r.from_rank m
    exact (ins.start_position r p).symm ▸ (r.read p).1
  obtain ⟨_,q⟩ := ins.start_point m
  obtain ⟨_,p⟩ := r.get q
  exact ins.start_position r p ▸ r.mem p

theoremₛ start_bar (r : CopyRank_d D i t V i R u)
    (xy : Rd_entry_d x y t) : Bar_d D i t i R x y := by
  obtain ⟨_,_,ci,h⟩ := (ins.bounds ins.last ins.enter xy).1
  obtain ⟨c,_,sc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ((ins.row ins.first ci).1.mem h)
  have tag : Tag_d D i t i x y := ⟨x,.inl ⟨rfl,rfl⟩,xy⟩
  obtain ⟨_,b⟩ := r.get (ins.tag_point ins.first tag sc)
  exact ⟨c,y,sc,tag,ins.start_position r b ▸ b⟩

end Insertion

end InfinitaryCombinatorics.Jensen.MorassTwo
