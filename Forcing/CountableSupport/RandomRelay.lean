import RandomMatching

/-! The exact relation used in passing from one trial sequence to the next. -/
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
/-- An input trial n and a single set of witnesses for every
continuation index k. Each trial decides every digit before k,
so all compatible refinements respect the window. The distinguished index i supplies the
condition to be used by the proper iteration thread. -/
def Relay {L : Structure.{u}} (e₀ : M.Domain → L.Domain)
    (w D V Q E J x i Y U : M.Domain) (X F : L.Domain) : Prop :=
  ∃ n p H l j T r, M.mem n w ∧ M.mem p D ∧ M.mem H Q ∧ M.mem l w ∧ Trial M e₀ X n p H l ∧
    M.mem j w ∧ M.SuccessorOf j l ∧ M.mem T Q ∧ Insert_d M J l H U T ∧
    M.mem r D ∧ M.mem r Y ∧ ent r p V ∧
    ∀ k, M.mem k w → ∃ q, M.mem q D ∧ ent q r V ∧ (k = i → q = r) ∧
      Trial M e₀ F k q T j ∧ Window_d pairs E J x n k j T q ∧
      ∀ u, M.mem u k → ∃ v, mark T u v q

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RelayBody_d / relayBody_m (w D V Q E J x i Y U X F) in M using I :=
  ⟪∃ n ∈ w, ∃ p ∈ D, ∃ H ∈ Q, ∃ l ∈ w, at_sat_l(X,n,p,H,l) ∧
    ∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,l) ∧ ∃ T ∈ Q, insert_sat_l(J,l,H,U,T) ∧
    ∃ r ∈ D, r ∈ Y ∧ entry_sat_l(r,p,V) ∧
    ∀ k ∈ w, ∃ q ∈ D, entry_sat_l(q,r,V) ∧
      (Formula.satisfies_extensionalEq_iff_eq(k,i) → Formula.satisfies_extensionalEq_iff_eq(q,r)) ∧
      at_sat_l(F,k,q,T,j) ∧ window_sat_l(E,J,x,n,k,j,T,q) ∧
      ∀ u ∈ k, ∃ v, Bounding.mark_sat_l(T,u,v,q)⟫

variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀) (all : ∀ a y, L.mem y (e₀ a) ↔ ∃ u, M.mem u a ∧ e₀ u = y)
include Z z₀ inj all

theoremₛ pull_mark {c u v : L.Domain} (h : Bounding.Mark_d L (e₀ H) u v c) :
    ∃ i x p, mark H i x p ∧ e₀ i = u ∧ e₀ x = v ∧ e₀ p = c := by
  obtain_dep ⟨a,key,entry⟩ := h
  obtain_dep ⟨d,p,dp,da,pc⟩ := image_entry_pull_l kp z₀.1 e₀ inj all entry
  obtain_dep ⟨i,x,ix,iu,xv⟩ := image_kpair_pull_l kp z₀.1 e₀ inj all (da.symm ▸ key)
  exact ⟨i,x,p,⟨d,ix,dp⟩,iu,xv,pc⟩

theoremₛ insert_iff :
    Insert_d L (e₀ J) (e₀ l) (e₀ H) (e₀ U) (e₀ T) ↔ Insert_d M J l H U T := by
  have edge := image_entry_iff_l e₀ inj all (KP.exists_pair kp) z₀.1
  have fixed A i v p :
      Bounding.Mark_d L (e₀ A) (e₀ i) (e₀ v) (e₀ p) ↔ mark A i v p := by
    refine ⟨?_,Bounding.mark_image e₀ all⟩
    intro h
    obtain_dep ⟨a,c,m,ai,cv⟩ := Bounding.mark_pull Z z₀ e₀ inj all h
    exact inj ai ▸ inj cv ▸ m
  constructor
  · intro h i v p
    exact (fixed T i v p).symm.trans ((h _ _ _).trans (or_congr
      (and_congr (edge i l J).symm (fixed U i v p))
      (and_congr (not_congr (edge i l J).symm) (fixed H i v p))))
  intro h a c d
  constructor
  · intro m
    obtain_dep ⟨i,v,p,iv,rfl,rfl,rfl⟩ := pull_mark Z z₀ e₀ inj all m
    exact ((h i v p).mp iv).imp (fun t => ⟨(edge i l J).mp t.1,Bounding.mark_image e₀ all t.2⟩)
      (fun t => ⟨fun e => t.1 ((edge i l J).mpr e),Bounding.mark_image e₀ all t.2⟩)
  rintro (⟨yes,m⟩ | ⟨no,m⟩)
  · obtain_dep ⟨i,v,p,iv,rfl,rfl,rfl⟩ := pull_mark Z z₀ e₀ inj all m
    exact Bounding.mark_image e₀ all ((h i v p).mpr (.inl ⟨(edge i l J).mpr yes,iv⟩))
  obtain_dep ⟨i,v,p,iv,rfl,rfl,rfl⟩ := pull_mark Z z₀ e₀ inj all m
  exact Bounding.mark_image e₀ all ((h i v p).mpr (.inr ⟨fun e => no ((edge i l J).mp e),iv⟩))

/-- Exactly the two sequences can be new. All the witnesses
between their entries range over checked sets. -/
theoremₛ relay_iff (hw : M.IsOmega w) (nat : L.IsOmega (e₀ w)) (alpha : Alphabet_d pairs w E)
    (X F : L.Domain) :
    RelayBody_d (pairing z₀) (e₀ w) (e₀ D) (e₀ V) (e₀ Q) (e₀ E) (e₀ J) (e₀ x) (e₀ i)
      (e₀ Y) (e₀ U) X F ↔ Relay Z e₀ w D V Q E J x i Y U X F := by
  have mem {a b} : L.mem (e₀ a) (e₀ b) ↔ M.mem a b := image_member_l e₀ inj all
  have edge := image_entry_iff_l e₀ inj all (KP.exists_pair kp) z₀.1
  constructor
  · rintro ⟨a,ha,c,hc,d,hd,g,hg,t,h,hh,s,T',ht,mix,u,hu,uy,uc,slots⟩
    obtain ⟨n,hn,rfl⟩ := (all w a).mp ha
    obtain ⟨p,hp,rfl⟩ := (all D c).mp hc
    obtain ⟨H,hq,rfl⟩ := (all Q d).mp hd
    obtain ⟨l,hl,rfl⟩ := (all w g).mp hg
    obtain ⟨j,hj,rfl⟩ := (all w h).mp hh
    obtain ⟨T,ht',rfl⟩ := (all Q T').mp ht
    obtain ⟨r,hr,rfl⟩ := (all D u).mp hu
    refine ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,(at_iff Z z₀ e₀ all X n p H l).mp t,hj,
      (image_successor_iff_l kp z₀.1 e₀ inj all).mpr s,ht',(insert_iff Z z₀ e₀ inj all).mp mix,hr,mem.mp uy,(edge r p V).mpr uc,?_⟩
    intro k hk
    obtain_dep ⟨y,hy,yr,eq,trial,safe,locked⟩ := slots _ (mem.mpr hk)
    obtain ⟨q,qd,rfl⟩ := (all D y).mp hy
    refine ⟨q,qd,(edge q r V).mpr yr,fun ki => inj (eq (congrArg e₀ ki)),
      (at_iff Z z₀ e₀ all F k q T j).mp trial,(window_iff Z z₀ e₀ inj all hw nat alpha
        ((hw.isOrdinal kp).transitive.memberSubset hk)).mp safe,?_⟩
    intro u hu
    obtain_dep ⟨v,hit⟩ := locked _ (mem.mpr hu)
    obtain_dep ⟨a,b,ab,au,_⟩ := Bounding.mark_pull Z z₀ e₀ inj all hit
    exact ⟨b,inj au ▸ ab⟩
  rintro ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,t,hj,s,ht,mix,hr,ry,rp,slots⟩
  refine ⟨_,mem.mpr hn,_,mem.mpr hp,_,mem.mpr hq,_,mem.mpr hl,
    (at_iff Z z₀ e₀ all X n p H l).mpr t,_,mem.mpr hj,(image_successor_iff_l kp z₀.1 e₀ inj all).mp s,_,mem.mpr ht,
    (insert_iff Z z₀ e₀ inj all).mpr mix,_,mem.mpr hr,mem.mpr ry,(edge r p V).mp rp,?_⟩
  intro a ha
  obtain ⟨k,hk,rfl⟩ := (all w a).mp ha
  obtain_dep ⟨q,qd,qr,eq,trial,safe,locked⟩ := slots k hk
  refine ⟨e₀ q,mem.mpr qd,(edge q r V).mp qr,fun ki => congrArg e₀ (eq (inj ki)),
    (at_iff Z z₀ e₀ all F k q T j).mpr trial,(window_iff Z z₀ e₀ inj all hw nat alpha
      ((hw.isOrdinal kp).transitive.memberSubset hk)).mpr safe,?_⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := (all k y).mp hy
  obtain_dep ⟨v,hit⟩ := locked u hu
  exact ⟨e₀ v,Bounding.mark_image e₀ all hit⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
