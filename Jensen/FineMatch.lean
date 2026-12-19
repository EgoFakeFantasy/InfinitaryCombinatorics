import FineCopies

/-! # Images of supported instructions

At a collapse only instructions supported by the source hull are
visible. Their outputs lie in the hull as well. We copy the two sets
of coordinates and retain the label, which distinguishes occurrences
even when the support and output coincide. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f : M.Domain}

set_predicate Twin_d / twin_m (j e f) in M :=
  ⟪∃ a b c d k, Rd_triple_d(e,a,b,k) ∧ Rd_triple_d(f,c,d,k) ∧
    Copies_d(j,a,c) ∧ Copies_d(j,b,d)⟫

theoremₛ Copies_d.unique_left (Z : M.Models ZF) (h : Copies_d j p q)
    (g : Mc_iso_d X V j) (r : Copies_d j m q) : p = m :=
  sub_eq Z ((h.sub g r).mpr (sub_id _)) ((r.sub g h).mpr (sub_id _))

theoremₛ Twin_d.left (h : Twin_d j e f) (g : Mc_iso_d X V j) : On_d e X := by
  obtain ⟨a,b,_,_,k,r,_,u,_⟩ := h
  exact ⟨a,b,⟨k,r⟩,u.left g⟩

theoremₛ Twin_d.unique (Z : M.Models ZF) (h : Twin_d j e f) (g : Mc_iso_d X V j)
    (r : Twin_d j e n) : f = n := by
  obtain ⟨_,_,_,_,_,t,d,h₁,h₂⟩ := h
  obtain ⟨_,_,_,_,_,u,k,r₁,r₂⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t u
  obtain rfl := h₁.unique Z g r₁
  obtain rfl := h₂.unique Z g r₂
  exact pn_triple_unique_l Z.1 d k

theoremₛ Twin_d.unique_left (Z : M.Models ZF) (h : Twin_d j e f) (g : Mc_iso_d X V j)
    (r : Twin_d j m f) : e = m := by
  obtain ⟨_,_,_,_,_,t,d,h₁,h₂⟩ := h
  obtain ⟨_,_,_,_,_,u,k,r₁,r₂⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l d k
  obtain rfl := h₁.unique_left Z g r₁
  obtain rfl := h₂.unique_left Z g r₂
  exact pn_triple_unique_l Z.1 t u

theoremₛ Twin_d.on_iff (h : Twin_d j e f) (g : Mc_iso_d X V j)
    (cp : Copies_d j Y T) : On_d e Y ↔ On_d f T := by
  obtain ⟨a,b,c,d,k,u,v,hp,_⟩ := h
  have l : Rule_d e a b := ⟨k,u⟩
  have r : Rule_d f c d := ⟨k,v⟩
  constructor
  · rintro ⟨m,n,w,s⟩
    obtain ⟨rfl,rfl⟩ := rule_unique l w
    exact ⟨c,d,r,(hp.sub g cp).mp s⟩
  · rintro ⟨m,n,w,s⟩
    obtain ⟨rfl,rfl⟩ := rule_unique r w
    exact ⟨a,b,l,(hp.sub g cp).mpr s⟩

/-- Two-way coverage only for instructions supported by X. -/
structure Match (X j s t : M.Domain) : Prop where
  push : ∀ e, M.mem e s → On_d e X → ∃ f, M.mem f t ∧ Twin_d j e f
  pull : ∀ f, M.mem f t → ∃ e, M.mem e s ∧ Twin_d j e f

theoremₛ Match.shut (h : Match X j s t) (g : Mc_iso_d X V j)
    (cp : Copies_d j Y T) : Shut_d s Y ↔ Shut_d t T := by
  constructor
  · intro cl f ft c d r sub
    obtain ⟨e,es,a,b,_,_,l,u,v,hp,hq⟩ := h.pull f ft
    obtain ⟨rfl,rfl⟩ := rule_unique r ⟨l,v⟩
    exact (hq.sub g cp).mp (cl e es a b ⟨l,u⟩ ((hp.sub g cp).mpr sub))
  · intro cl e es a b r sub
    obtain ⟨f,ft,_,_,c,d,l,u,v,hp,hq⟩ := h.push e es ⟨a,b,r,sub_comp sub (cp.left g)⟩
    obtain ⟨rfl,rfl⟩ := rule_unique r ⟨l,u⟩
    exact (hq.sub g cp).mpr (cl f ft c d ⟨l,v⟩ ((hp.sub g cp).mp sub))

structure Sync (X V j W s R t : M.Domain) : Prop extends Match X j s t where
  iso : Mc_iso_d X V j
  src : Order W s
  dst : Order R t
  cmp : ∀ {e f a b}, M.mem e s → M.mem f s → M.mem a t → M.mem b t →
    Twin_d j e a → Twin_d j f b → (Rd_entry_d e f W ↔ Rd_entry_d a b R)

structure Projects (j W s R t r v : M.Domain) : Prop where
  src : Seg_d W s r
  dst : Seg_d R t v
  edge : ∀ {e f}, M.mem e s → M.mem f t → Twin_d j e f → (M.mem e r ↔ M.mem f v)

theoremₛ projects_all (j W s R t : M.Domain) : Projects j W s R t s t :=
  ⟨Seg_d.refl _ _,Seg_d.refl _ _,fun {_ _} hs ht _ => ⟨fun _ => ht,fun _ => hs⟩⟩

theoremₛ Sync.cut (h : Sync X V j W s R t) (pr : Projects j W s R t r v) :
    Sync X V j W r R v := by
  refine ⟨⟨?_,?_⟩,h.iso,h.src.sub pr.src.1,h.dst.sub pr.dst.1,?_⟩
  · intro e er a
    have es := pr.src.1 _ er
    obtain ⟨f,ft,k⟩ := h.push e es a
    exact ⟨f,(pr.edge es ft k).mp er,k⟩
  · intro f fv
    have ft := pr.dst.1 _ fv
    obtain ⟨e,es,k⟩ := h.pull f ft
    exact ⟨e,(pr.edge es ft k).mpr fv,k⟩
  · intro e f a b er fr av bv
    exact h.cmp (pr.src.1 _ er) (pr.src.1 _ fr) (pr.dst.1 _ av) (pr.dst.1 _ bv)

end InfinitaryCombinatorics.Jensen.Fine
