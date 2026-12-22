import Formalizations.UniversalNull.Front
import RandomFinite

/-! Read the label at an arbitrary branch of a later model. Only the
finite prefixes have to exist in the ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {N : Structure.{u}} (L : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ x y, N.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
  (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (pw : M.IsPowerSetOf P w)
  (Y : N.Domain)

/-- Agreement is always tested at a level of the original model. -/
def Read (M N : Structure.{u}) (e : M.Domain → N.Domain) (Y : N.Domain)
    (w P b k p a : M.Domain) : Prop :=
  ∃ n, M.mem n w ∧ Level_d M w P b p n ∧
    ∃ x, M.mem x P ∧ CantorMass.Agree_d N (e n) (e x) Y ∧ Label_d M p k x a

include Z L inj full hw nat pw in
theoremₛ old_prefix (hn : M.mem n w) :
    ∃ x, M.mem x P ∧ CantorMass.Agree_d N (e n) (e x) Y := by
  obtainₛ U,power := ⟪𝒫(n)⟫
  have same := RandomCode.finite_power Z L e inj full hw nat ⟨n,hn,refl Z n⟩ power
  obtainₛ v,cut := ⟪i ∈ e n | i ∈ Y⟫
  obtain_dep ⟨x,hx,ex⟩ := (full U v).mp ((same v).mpr fun i hi => ((cut i).mp hi).1)
  have subset := (power x).mp hx
  refine ⟨x,(pw x).mpr (fun i hi => (hw.isOrdinal kp).transitive n hn i (subset i hi)),?_⟩
  intro i hi
  rw [ex]
  exact (cut i).trans ⟨And.right,fun h => ⟨hi,h⟩⟩

local_alias "reads" => Read M N e Y w P b k
variable (sys : System_d pairs w P X T R b D V) (hk : M.mem k w)

include sys hk L inj full hw nat pw in
theoremₛ has_label (hp : M.mem p D) : ∃ a, reads p a := by
  obtain_dep ⟨fn,n,hn,level⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨x,hx,h⟩ := old_prefix Z L e inj full hw nat pw Y hn
  obtain_dep ⟨a,_,label⟩ := lookup Z sys.1 fn hk hx
  exact ⟨a,n,hn,level,x,hx,h,label⟩

include sys hk L inj full hw nat pw in
theoremₛ label_order (pq : ent p q V) (ha : reads p a) (hc : reads q c) : ent a c R := by
  obtain_dep ⟨i,hi,li,u,hu,au,pu⟩ := ha
  obtain_dep ⟨j,hj,lj,v,hv,av,qv⟩ := hc
  obtain_dep ⟨m,hm,im,jm⟩ := join_nat Z hw hi hj
  obtain_dep ⟨x,hx,ag⟩ := old_prefix Z L e inj full hw nat pw Y hm
  have same n (nm : M.MemberSubset n m) y (ey : CantorMass.Agree_d N (e n) (e y) Y) :
      CantorMass.Agree_d M n y x := by
    intro d hd
    have eq := (ey (e d) ((image_member_l e inj full).mpr hd)).trans
      (ag (e d) ((image_member_l e inj full).mpr (nm d hd))).symm
    exact (image_member_l e inj full).symm.trans (eq.trans (image_member_l e inj full))
  exact ((sys.2.2 p q).mp pq).2.2 k hk x hx a c
    (li.2 k hk u hu x hx (same i im u au) a pu)
    (lj.2 k hk v hv x hx (same j jm v av) c qv)

/-- The label filter on the original order. -/
def trace (M N : Structure.{u}) (e : M.Domain → N.Domain) (Y : N.Domain)
    (w P b T R k : M.Domain) (Ω : M.Domain → Prop) (t : M.Domain) : Prop :=
  M.mem t T ∧ ∃ p a, Ω p ∧ Read M N e Y w P b k p a ∧ Entry_d M a t R

variable (M : Structure.{u}) in
set_predicate Decision_d / decision_m (T R t E a) in M :=
  ⟪a ∈ E ∨ ¬ (∃ c ∈ T, entry_sat_l(c,a,R) ∧ entry_sat_l(c,t,R))⟫

variable (labels : Cond_order_d M T R T) (hb : M.mem b T) {Ω : M.Domain → Prop}
    (gen : Generic_d M D V D Ω)

include hw sys hk labels hb gen in
theoremₛ generic_front {E} (dense : DenseLabels_d M T R E) :
    ∃ p, Ω p ∧ Front_d M P k E p := by
  obtain_dep ⟨q,gq⟩ := gen.inhabited
  obtainₛ H,cut := ⟪p ∈ D | front_sat_l(P,k,E,p)⟫
  obtain_dep ⟨p,gp,hp⟩ := gen.meets q gq H (by
    intro r hr
    obtain_dep ⟨s,hs,sr,front⟩ := fronts_in_model Z w P X T R b D V hw sys labels hb k hk E
      dense r hr.1
    exact ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp D (eq ▸ hs),sr⟩,(cut s).mpr ⟨hs,front⟩⟩)
  exact ⟨p,gp,((cut p).mp hp).2⟩

include sys hk L inj full hw nat pw labels hb gen in
theoremₛ branch_generic : Generic_d M T R T (trace M N e Y w P b T R k Ω) := by
  have lookup' p (hp : Ω p) := has_label Z L e inj full hw nat pw Y sys hk (gen.proper p hp).1
  have mem p a (hp : Ω p) (h : reads p a) : M.mem a T := by
    obtain_dep ⟨_,_,_,_,_,_,l⟩ := h
    exact label_mem Z ((sys.2.1 p).mp (gen.proper p hp).1).1 l
  have ord p q a c (pq : ent p q V) (x : reads p a) (y : reads q c) :=
    label_order Z L e inj full hw nat pw Y sys hk pq x y
  have ne a (ha : M.mem a T) : a ≠ T := fun eq => KP.mem_irrefl_d kp T (eq ▸ ha)
  refine ⟨fun t h => ⟨h.1,ne t h.1⟩,?_,?_,?_,?_⟩
  · obtain_dep ⟨p,gp⟩ := gen.inhabited
    obtain_dep ⟨a,h⟩ := lookup' p gp
    have ma := mem p a gp h
    exact ⟨a,ma,p,a,gp,h,labels.refl a ma⟩
  · rintro t s ⟨ht,p,a,gp,h,at'⟩ hs ts
    exact ⟨hs,p,a,gp,h,labels.trans a t s (mem p a gp h) ht hs at' ts⟩
  · rintro t s ⟨ht,p,a,gp,h,at'⟩ ⟨hs,q,c,gq,f,cs⟩
    obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
    obtain_dep ⟨d,l⟩ := lookup' r gr
    have md := mem r d gr l
    exact ⟨d,⟨md,r,d,gr,l,labels.refl d md⟩,
      labels.trans d a t md (mem p a gp h) ht (ord r p d a rp l h) at',
      labels.trans d c s md (mem q c gq f) hs (ord r q d c rq l f) cs⟩
  rintro t ⟨ht,q,c,gq,f,ct⟩ E dense
  obtainₛ K,cut := ⟪a ∈ T | decision_sat_l(T,R,t,E,a)⟫
  have dk : DenseLabels_d M T R K := by
    intro a ha
    by_cases h : ∃ d, M.mem d T ∧ ent d a R ∧ ent d t R
    · obtain_dep ⟨d,hd,da,dt⟩ := h
      obtain_dep ⟨s,hs,se⟩ := dense d ⟨hd,ne d hd,dt⟩
      exact ⟨s,hs.1,(cut s).mpr ⟨hs.1,.inl se⟩,labels.trans s d a hs.1 hd ha hs.2.2 da⟩
    exact ⟨a,ha,(cut a).mpr ⟨ha,.inr h⟩,labels.refl a ha⟩
  obtain_dep ⟨p,gp,front⟩ := generic_front Z hw sys hk labels hb gen dk
  obtain_dep ⟨a,h⟩ := lookup' p gp
  have ma := mem p a gp h
  have hit : M.mem a K := by
    obtain_dep ⟨_,_,_,x,hx,_,l⟩ := h
    exact front x hx a l
  refine ⟨a,⟨ma,p,a,gp,h,labels.refl a ma⟩,?_⟩
  rcases ((cut a).mp hit).2 with done | outside
  · exact done
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨d,rd⟩ := lookup' r gr
  have md := mem r d gr rd
  exact (outside ⟨d,md,ord r p d a rp rd h,
    labels.trans d c t md (mem q c gq f) ht (ord r q d c rq rd f) ct⟩).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
