import RandomList
import QuotientSelection

/-! Input to the interval lemma, including membership in the lifted hull and activity. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable (M : Structure.{u}) in
set_predicate Six_d / six_m (a B C D E F G) in M :=
  ⟪∃ u v, kpair_sat_l(a,u,v) ∧ triple_sat_l(u,B,C,D) ∧ triple_sat_l(v,E,F,G)⟫

include Z in
theoremₛ six (B C D E F G : M.Domain) : ∃ a, Six_d M a B C D E F G := by
  have triple (x y z : M.Domain) : ∃ t, Triple_d M t x y z := by
    obtain_dep ⟨u,yz⟩ := pairs.total y z
    obtain_dep ⟨t,xu⟩ := pairs.total x u
    exact ⟨t,u,yz,xu⟩
  obtain_dep ⟨u,h⟩ := triple B C D
  obtain_dep ⟨v,k⟩ := triple E F G
  obtain_dep ⟨a,tag⟩ := pairs.total u v
  exact ⟨a,u,v,tag,h,k⟩

theoremₛ six_eq (h : Six_d M a B C D E F G) (k : Six_d M a p q r s t u) :
    B = p ∧ C = q ∧ D = r ∧ E = s ∧ F = t ∧ G = u := by
  obtain_dep ⟨x,y,xy,hx,hy⟩ := h
  obtain_dep ⟨_,_,zw,hz,hw⟩ := k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy zw
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj_l M hx hz
  exact ⟨rfl,rfl,rfl,triple_inj_l M hy hw⟩

theoremₛ image_six {L : Structure.{u}} (e : M.Domain → L.Domain)
    (all : ∀ a y, L.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) (h : Six_d M a B C D E F G) :
    Six_d L (e a) (e B) (e C) (e D) (e E) (e F) (e G) := by
  obtain_dep ⟨x,y,xy,hx,hy⟩ := h
  exact ⟨_,_,image_kpair_l e all xy,image_triple e all hx,image_triple e all hy⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Options_d / options_m (w B D V Q N G L r F) in M using I :=
  ⟪F ∈ L ∧ (∃ W, Formula.satisfies_isFunctionFromTo_iff(F,w,W)) ∧
    ∀ n ∈ w, ∃ p ∈ D, ∃ H ∈ Q, ∃ l ∈ w, p ∈ N ∧ H ∈ N ∧
    accepted_sat_l(B,V,G,p) ∧ entry_sat_l(p,r,V) ∧ at_sat_l(F,n,p,H,l)⟫

set_predicate OptionsKey_d / optionsKey_m (a G L r F) in M using I :=
  ⟪∃ w B D V Q N, six_sat_l(a,w,B,D,V,Q,N) ∧ Options_d(w,B,D,V,Q,N,G,L,r,F)⟫
end

noncomputable def inList : UnarySchema 4 :=
  { code := closedₛ optionsKey_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ options_law (η : Env M 4) (key : Six_d M (η.bound 3) w B D V Q N) (F : M.Domain) :
    inList.denote η F ↔ Options_d pairs w B D V Q N (η.bound 2) (η.bound 1) (η.bound 0) F := by
  have law : inList.denote η F ↔
      OptionsKey_d pairs (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) F := by
    unfold inList
    exact readₛ optionsKey_sat_l pairs Z.1 (η.push F)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨w,B,D,V,Q,N,key,h⟩⟩
  rintro ⟨_,_,_,_,_,_,key',ok⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq key key'
  exact ok

theoremₛ options_iff (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {G L : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ x, Ω x ∧ e x = y)
    (ng : ∀ y, y ∈ L ↔ Ng_mem_d M B R B Ω N y) (F : (later).Domain) :
    Options_d (pairing ez) (e w) (e B) (e D) (e V) (e Q) (e N) G L (e r) F ↔
      ListAt Z w B R D V Q N r Ω ez e F := by
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  have active := accepted_iff Z ez.1 e all inj filter D V
  refine and_congr (ng F) (and_congr Iff.rfl ?_)
  constructor
  · intro h n hn
    obtain_dep ⟨a,ha,c,hc,d,hd,an,cn,acc,ar,ok⟩ := h _ (mem.mpr hn)
    obtain ⟨p,hp,rfl⟩ := (all D a).mp ha
    obtain ⟨H,hq,rfl⟩ := (all Q c).mp hc
    obtain ⟨l,hl,rfl⟩ := (all w d).mp hd
    exact ⟨p,H,l,(active p).mp ⟨mem.mpr hp,acc⟩,mem.mp an,(edge p r V).mpr ar,
      hq,mem.mp cn,hl,(at_iff Z ez e all F n p H l).mp ok⟩
  intro h a ha
  obtain ⟨n,hn,rfl⟩ := (all w a).mp ha
  obtain_dep ⟨p,H,l,hp,pn,pr,hq,hN,hl,ok⟩ := h n hn
  exact ⟨e p,mem.mpr hp.1,e H,mem.mpr hq,e l,mem.mpr hl,mem.mpr pn,mem.mpr hN,
    ((active p).mpr hp).2,(edge p r V).mp pr,(at_iff Z ez e all F n p H l).mpr ok⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
