import FineProjection

/-! # Transporting hulls and fixed points

The least-hull assertion ranges over all ambient sets. To pull a
competitor across the collapse, first intersect it with the closed
carrier. No closure of the carrier under arbitrary subsets is used. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d u l : M.Domain}

theoremₛ Shut_d.inter (h : Shut_d s Y) (g : Shut_d s X)
    (cut : ∀ x, M.mem x T ↔ M.mem x Y ∧ M.mem x X) : Shut_d s T := by
  intro e es p q r sub z zq
  exact (cut z).mpr ⟨h e es p q r (fun x hx => ((cut x).mp (sub _ hx)).1) z zq,
    g e es p q r (fun x hx => ((cut x).mp (sub _ hx)).2) z zq⟩

theoremₛ Contains_d.inter (Z : M.Models ZF) (h : Contains_d B s i p q Y)
    (g : Contains_d B s i p q X) :
    ∃ T, M.MemberSubset T Y ∧ M.MemberSubset T X ∧ Contains_d B s i p q T := by
  obtainₛ T, cut := ⟪x ∈ Y | x ∈ X⟫
  exact ⟨T,fun x hx => ((cut x).mp hx).1,fun x hx => ((cut x).mp hx).2,
    fun x hx => (cut x).mpr ⟨h.1 x hx,g.1 x hx⟩,
    fun x hx => (cut x).mpr ⟨h.2.1 x hx,g.2.1 x hx⟩,
    fun x hx => (cut x).mpr ⟨h.2.2.1 x hx,g.2.2.1 x hx⟩,
    h.2.2.2.1.inter g.2.2.2.1 cut,h.2.2.2.2.inter g.2.2.2.2 cut⟩

structure Mirror (X V j B D s t : M.Domain) : Prop where
  iso : Mc_iso_d X V j
  base : ∀ {Y T}, Copies_d j Y T → (Shut_d B Y ↔ Shut_d D T)
  top : Match X j s t

theoremₛ Mirror.contains (g : Mirror X V j B D s t)
    (seed : Copies_d j i k) (par : Copies_d j p m) (aux : Copies_d j q n)
    (cp : Copies_d j Y T) :
    Contains_d B s i p q Y ↔ Contains_d D t k m n T :=
  and_congr (seed.sub g.iso cp) (and_congr (par.sub g.iso cp) (and_congr (aux.sub g.iso cp)
    (and_congr (g.base cp) (g.top.shut g.iso cp))))

theoremₛ Mirror.hull (Z : M.Models ZF) (g : Mirror X V j B D s t)
    (seed : Copies_d j i k) (par : Copies_d j p m) (aux : Copies_d j q n)
    (h : Hull_d U B s i p q Y) (cp : Copies_d j Y T)
    (dc : Shut_d D V) (tc : Shut_d t V) : Hull_d V D t k m n T := by
  refine ⟨cp.right g.iso,(g.contains seed par aux cp).mp h.2.1,?_⟩
  intro A c
  obtain ⟨N,na,nv,u⟩ := c.inter Z
    ⟨seed.right g.iso,par.right g.iso,aux.right g.iso,dc,tc⟩
  obtain ⟨L,f⟩ := copy_back Z g.iso nv
  exact sub_comp ((cp.sub g.iso f).mp (h.2.2 L ((g.contains seed par aux f).mpr u))) na

theoremₛ Mirror.copy_hull (Z : M.Models ZF) (g : Mirror X V j B D s t)
    (seed : Copies_d j i k) (par : Copies_d j p m) (aux : Copies_d j q n)
    (h : Hull_d U B s i p q Y) (sub : M.MemberSubset Y X)
    (dc : Shut_d D V) (tc : Shut_d t V) :
    ∃ T, Copies_d j Y T ∧ Hull_d V D t k m n T := by
  obtain ⟨T,cp⟩ := copy_ex Z g.iso sub
  exact ⟨T,cp,g.hull Z seed par aux h cp dc tc⟩

theoremₛ Mirror.fixed (Z : M.Models ZF) (g : Mirror X V j B D s t)
    (bc : Shut_d B X) (sc : Shut_d s X) (dc : Shut_d D V) (tc : Shut_d t V)
    (id' : FixedBy_d j d) (db : M.MemberSubset d β)
    (cut : ∀ x, M.mem x β → M.mem x X → M.mem x d)
    (ii : M.MemberSubset i d) (par : Copies_d j p m) :
    Fix_d B s β p i ↔ Fix_d D t d m i := by
  have fi := (id'.sub ii).copy
  constructor
  · rintro ⟨A,c,sub⟩
    obtain ⟨N,na,nx,u⟩ := c.inter Z
      ⟨fi.left g.iso,par.left g.iso,par.left g.iso,bc,sc⟩
    obtain ⟨T,h⟩ := copy_ex Z g.iso nx
    exact ⟨T,(g.contains fi par par h).mp u,fun x xd xt =>
      sub x (db _ xd) (na _ ((h.at_edge g.iso (id' x xd)).mpr xt))⟩
  · rintro ⟨A,c,sub⟩
    obtain ⟨N,na,nv,u⟩ := c.inter Z
      ⟨fi.right g.iso,par.right g.iso,par.right g.iso,dc,tc⟩
    obtain ⟨T,h⟩ := copy_back Z g.iso nv
    refine ⟨T,(g.contains fi par par h).mpr u,?_⟩
    intro x xb xt
    have xd := cut x xb (h.left g.iso _ xt)
    exact sub x xd (na _ ((h.at_edge g.iso (id' x xd)).mp xt))

theoremₛ Mirror.rise (Z : M.Models ZF) (g : Mirror X V j B D s t)
    (sy : Sync X V j W s R t) (dc : Shut_d D V) (tc : Shut_d t V)
    (seed : Copies_d j i k) (par : Copies_d j p m) (aux : Copies_d j q n)
    (h : Hull_d U B s i p q Y) (sub : M.MemberSubset Y X)
    (re : Reach_d W s Y r) :
    ∃ v, Projects j W s R t r v ∧ Rise_d V D R t m n k v := by
  obtain ⟨T,cp,f⟩ := g.copy_hull Z seed par aux h sub dc tc
  obtain ⟨v,d⟩ := reach_ex Z R t T
  exact ⟨v,sy.reach Z cp re d,T,f,d⟩

end InfinitaryCombinatorics.Jensen.Fine
