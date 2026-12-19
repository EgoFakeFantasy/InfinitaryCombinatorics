import FineRow
import Transitions
import YesMetaZFC.SetTheory.FunctionImage

/-! # Images of external parameters of a collapse

The finite set of parameters need not itself be an element of the
hull. We use the graph on each of its elements and the image set
formed in the ambient model. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f : M.Domain}

set_predicate Copies_d / copies_m (j p q) in M :=
  ⟪(∀ x ∈ p, ∃ y ∈ q, rd_entry0_sat_l(x,y,j)) ∧
    ∀ y ∈ q, ∃ x ∈ p, rd_entry0_sat_l(x,y,j)⟫

theoremₛ Copies_d.left (h : Copies_d j p q) (g : Mc_iso_d X V j) : M.MemberSubset p X := by
  intro x hx
  obtain ⟨_,_,e⟩ := h.1 x hx
  exact (g.function.bound_l e).1

theoremₛ Copies_d.right (h : Copies_d j p q) (g : Mc_iso_d X V j) : M.MemberSubset q V := by
  intro x hx
  obtain ⟨_,_,e⟩ := h.2 x hx
  exact (g.function.bound_l e).2

theoremₛ Copies_d.at_edge (h : Copies_d j p q) (g : Mc_iso_d X V j)
    (xy : Rd_entry_d x y j) : M.mem x p ↔ M.mem y q := by
  constructor
  · intro xp
    obtain ⟨y',yq,e⟩ := h.1 x xp
    exact Transitions.value_unique g.function e xy ▸ yq
  · intro yq
    obtain ⟨x',xp,e⟩ := h.2 y yq
    exact g.injective _ _ _ e xy ▸ xp

theoremₛ Copies_d.sub (h : Copies_d j p q) (g : Mc_iso_d X V j) (k : Copies_d j m n) :
    M.MemberSubset p m ↔ M.MemberSubset q n := by
  constructor
  · intro pm y yq
    obtain ⟨x,xp,xy⟩ := h.2 y yq
    exact (k.at_edge g xy).mp (pm x xp)
  · intro qn x xp
    obtain ⟨y,yq,xy⟩ := h.1 x xp
    exact (k.at_edge g xy).mpr (qn y yq)

theoremₛ Copies_d.unique (Z : M.Models ZF) (h : Copies_d j p q) (g : Mc_iso_d X V j)
    (k : Copies_d j p n) : q = n :=
  sub_eq Z ((h.sub g k).mp (sub_id _)) ((k.sub g h).mp (sub_id _))

theoremₛ Copies_d.image (Z : M.Models ZF) (h : Copies_d j p q) (g : Mc_iso_d X V j) :
    Ev_image_d (pairs Z) j p q :=
  fun y => ⟨h.2 y,fun ⟨_,xp,xy⟩ => (h.at_edge g xy).mp xp⟩

theoremₛ Copies_d.finite (Z : M.Models ZF) (hw : M.IsOmega ω) (h : Copies_d j p q)
    (g : Mc_iso_d X V j) (fp : Finite_d (pairs Z) ω p) : Finite_d (pairs Z) ω q :=
  Ev_image_d.finite_l (pairs Z) (h.image Z g) Z hw (g.bijection_l (ZF.modelsKP Z)).1.1
    (h.left g) fp

theoremₛ Copies_d.finite_back (Z : M.Models ZF) (hw : M.IsOmega ω) (h : Copies_d j p q)
    (g : Mc_iso_d X V j) (fq : Finite_d (pairs Z) ω q) : Finite_d (pairs Z) ω p := by
  obtain ⟨u,inv,rev⟩ := ZF.exists_inverseBijectionWithPairs Z (pairs Z)
    (g.bijection_l (ZF.modelsKP Z))
  have im : Ev_image_d (pairs Z) u q p := fun x => by
    refine ⟨fun xp => ?_,fun ⟨y,yq,yx⟩ => (h.at_edge g ((rev y x).mp yx)).mpr yq⟩
    obtain ⟨y,yq,xy⟩ := h.1 x xp
    exact ⟨y,yq,(rev y x).mpr xy⟩
  exact Ev_image_d.finite_l (pairs Z) im Z hw inv.1.1 (h.right g) fq

theoremₛ copy_ex (Z : M.Models ZF) (g : Mc_iso_d X V j) (sub : M.MemberSubset p X) :
    ∃ q, Copies_d j p q := by
  obtain ⟨q,im⟩ := ev_image_l (pairs Z) Z (g.bijection_l (ZF.modelsKP Z)).1.1 sub
  refine ⟨q,?_,fun y => (im y).mp⟩
  intro x xp
  obtain ⟨y,_,xy⟩ := g.function.2.1 x (sub x xp)
  exact ⟨y,(im y).mpr ⟨x,xp,xy⟩,xy⟩

theoremₛ copy_back (Z : M.Models ZF) (g : Mc_iso_d X V j) (sub : M.MemberSubset q V) :
    ∃ p, Copies_d j p q := by
  obtainₛ p, im := ⟪x ∈ X | ∃ y ∈ q, rd_entry0_sat_l(x,y,j)⟫
  refine ⟨p,fun x xp => ((im x).mp xp).2,?_⟩
  intro y yq
  obtain ⟨x,xy⟩ := g.onto y (sub y yq)
  exact ⟨x,(im x).mpr ⟨(g.function.bound_l xy).1,y,yq,xy⟩,xy⟩

theoremₛ copies_all (g : Mc_iso_d X V j) : Copies_d j X V :=
  ⟨g.function.2.1,fun y hy => (g.onto y hy).imp fun _ e => ⟨(g.function.bound_l e).1,e⟩⟩

set_predicate FixedBy_d / fixedBy_m (j a) in M :=
  ⟪∀ x ∈ a, rd_entry0_sat_l(x,x,j)⟫

theoremₛ FixedBy_d.sub (h : FixedBy_d j a) (ba : M.MemberSubset b a) : FixedBy_d j b :=
  fun x hx => h x (ba x hx)

theoremₛ FixedBy_d.copy (h : FixedBy_d j a) : Copies_d j a a :=
  ⟨fun x hx => ⟨x,hx,h x hx⟩,fun x hx => ⟨x,hx,h x hx⟩⟩

theoremₛ fixes_transitive (Z : M.Models ZF) (g : Mc_iso_d X V j) (tr : M.TransitiveSet V)
    (at' : M.TransitiveSet a) (ax : M.MemberSubset a X) : FixedBy_d j a := by
  classical
  obtainₛ D, read := ⟪x ∈ a | ¬ rd_entry0_sat_l(x,x,j)⟫
  intro x hx
  apply Classical.byContradiction
  intro n
  obtain ⟨t,td,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x,(read x).mpr ⟨hx,n⟩⟩
  obtain ⟨ta,no⟩ := (read t).mp td
  obtain ⟨u,uv,tu⟩ := g.function.2.1 t (ax t ta)
  have ih y (yt : M.mem y t) : Rd_entry_d y y j :=
    Classical.byContradiction fun h => min y ((read y).mpr ⟨at' t ta y yt,h⟩) yt
  have eq : u = t := Z.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro yu
      obtain ⟨z,zy⟩ := g.onto y (tr u uv y yu)
      have zt := (g.member _ _ _ _ zy tu).mpr yu
      exact Transitions.value_unique g.function (ih z zt) zy ▸ zt
    · exact fun yt => (g.member _ _ _ _ (ih y yt) tu).mp yt
  subst u
  exact no tu

end InfinitaryCombinatorics.Jensen.Fine
