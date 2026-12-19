import MicroHierarchy

/-! # Uniform bounds for rudimentary outputs

One new layer suffices for pairing and for a fiber. Two suffice
for an ordered pair. The inner and outer ordered pairs of a
triple together take four. These bounds apply to every tuple from
the old level at once, even to an internally infinite family. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

/-- A step with all its inputs available. -/
structure Inc (Z : M.Models ZF) (ω U V : M.Domain) : Prop where
  hw : M.IsOmega ω
  tr : M.TransitiveSet U
  sub : M.MemberSubset U V
  nat : M.MemberSubset ω U
  next : Next_d U V

variable {Z : M.Models ZF}

theoremₛ Inc.eval (h : Inc Z ω U V) (a : Fin 10) (xu : M.mem x U) (yu : M.mem y U)
    (sub : M.MemberSubset w U) (f : Rd_fun_d (operation a) x y y w) : M.mem w V := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) (a.val + 3)
  refine (h.next w).mpr ⟨i,x,y,h.nat _ (num_mem_l Z.1 h.hw t),xu,yu,fun z => ?_⟩
  exact ⟨fun p => ⟨sub z p,(query_op Z a t).mpr ((f z).mp p)⟩,
    fun p => (f z).mpr ((query_op Z a t).mp p.2)⟩

theoremₛ Inc.pair (h : Inc Z ω U V) (xu : M.mem x U) (yu : M.mem y U)
    (p : Pair_d M w x y) : M.mem w V :=
  h.eval (w := w) 0 xu yu (fun z hz =>
    ((p z).mp hz).elim (fun e => e.symm ▸ xu) (fun e => e.symm ▸ yu)) p

theoremₛ Inc.kpair (h : Inc Z ω U V) (g : Inc Z ω V X)
    (xu : M.mem x U) (yu : M.mem y U) (p : KPair_d M w x y) : M.mem w X := by
  obtain ⟨s,t,b,c,d⟩ := p
  have su := h.pair (w := s) xu xu fun z =>
    (b z).trans ⟨Or.inl,fun e => e.elim id id⟩
  exact g.pair su (h.pair xu yu c) d

theoremₛ Inc.fiber (h : Inc Z ω U V) (xu : M.mem x U) (yu : M.mem y U)
    (p : Rd_fiber_d x y w) : M.mem w V :=
  h.eval (w := w) 9 xu yu (fun z hz =>
    (rd_entry_transitive_l h.tr xu ((p z).mp hz)).1) p

theoremₛ Inc.triple (h : Inc Z ω U V) (g : Inc Z ω V X)
    (r : Inc Z ω X Y) (s : Inc Z ω Y T)
    (xu : M.mem x U) (yu : M.mem y U) (zu : M.mem z U)
    (p : Rd_triple_d w x y z) : M.mem w T := by
  obtain ⟨t,a,b⟩ := p
  exact r.kpair s (g.sub _ (h.sub _ xu)) (h.kpair g yu zu a) b

theoremₛ Inc.product (h : Inc Z ω U V) (g : Inc Z ω V X)
    (r : Inc Z ω X Y) (xu : M.mem x U) (yu : M.mem y U)
    (f : Rd_fun_d .prod x y z w) : M.mem w Y := by
  have sub := sub_comp h.sub g.sub
  refine r.eval 2 (sub _ xu) (sub _ yu) ?_ f
  intro t tw
  obtain ⟨a,b,ax,byy,p⟩ := (f t).mp tw
  exact h.kpair g (h.tr _ xu _ ax) (h.tr _ yu _ byy) p

theoremₛ Inc.rud (h : Inc Z ω U V) (g : Inc Z ω V X)
    (r : Inc Z ω X Y) (s : Inc Z ω Y T) (m : Inc Z ω T S)
    (xu : M.mem x U) (yu : M.mem y U) (zu : M.mem z U)
    (op : Rd_sym) (f : Rd_fun_d op x y z w) : M.mem w S := by
  have xt := sub_comp r.sub s.sub
  have vt := sub_comp g.sub xt
  have ut := sub_comp h.sub vt
  have ax := ut _ xu
  have by' := ut _ yu
  cases op with
  | pair => exact m.pair ax by' f
  | diff =>
    exact m.eval 1 ax by' (fun t tw => m.tr _ ax _ ((f t).mp tw).1) f
  | prod => exact m.sub _ (s.sub _ (h.product g r xu yu f))
  | mid =>
    refine m.eval 3 ax by' ?_ f
    intro t tw
    obtain ⟨a,b,c,bx,e,p⟩ := (f t).mp tw
    obtain ⟨au,cu⟩ := rd_entry_transitive_l h.tr yu e
    exact h.triple g r s au (h.tr _ xu _ bx) cu p
  | last =>
    refine m.eval 4 ax by' ?_ f
    intro t tw
    obtain ⟨a,b,c,cx,e,p⟩ := (f t).mp tw
    obtain ⟨au,bu⟩ := rd_entry_transitive_l h.tr yu e
    exact h.triple g r s au bu (h.tr _ xu _ cx) p
  | union =>
    refine m.eval 5 ax by' ?_ f
    intro t tw
    obtain ⟨a,b,c⟩ := (f t).mp tw
    exact m.tr _ (m.tr _ ax _ b) _ c
  | range =>
    refine m.eval 6 ax by' ?_ f
    intro t tw
    obtain ⟨a,e⟩ := (f t).mp tw
    exact (rd_entry_transitive_l m.tr ax e).2
  | mem =>
    refine m.eval 7 ax by' ?_ f
    intro t tw
    obtain ⟨a,b,k,l,_,p⟩ := (f t).mp tw
    exact xt _ (h.kpair g (h.tr _ xu _ k) (h.tr _ xu _ l) p)
  | fibers =>
    refine m.eval 8 ax by' ?_ f
    intro t tw
    obtain ⟨a,b,c⟩ := (f t).mp tw
    exact vt _ (h.fiber xu (h.tr _ yu _ b) c)
  | fiber => exact m.fiber ax by' f
  | opair =>
    obtain ⟨p,k⟩ := (pairs Z).total x y
    have kp : KPair_d M p x y := k
    obtain rfl := rd_fun_unique_l Z.1 f (rd_opair_value_l Z.1 kp)
    exact m.sub _ (xt _ (h.kpair g xu yu kp))
  | triple =>
    obtain ⟨p,k⟩ := (pairs Z).total y z
    obtain ⟨q,d⟩ := (pairs Z).total x p
    have t : Rd_triple_d q x y z := ⟨p,k,d⟩
    obtain rfl := rd_fun_unique_l Z.1 f (rd_triple_value_l Z.1 t)
    exact m.sub _ (h.triple g r s xu yu zu t)
  | adj =>
    obtain ⟨p,k⟩ := (pairs Z).total y z
    have kp : KPair_d M p y z := k
    have a : Pair_d M w x p := by
      intro t
      exact (f t).trans (or_congr Iff.rfl
        ⟨fun e => kpair_unique_l M Z.1 e kp,fun e => e.symm ▸ kp⟩)
    exact m.pair ax (xt _ (h.kpair g yu zu kp)) a


end InfinitaryCombinatorics.Jensen.Fine
