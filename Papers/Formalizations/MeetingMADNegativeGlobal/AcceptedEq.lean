import Formalizations.MeetingMADNegativeGlobal.SupportEval
import YesMetaZFC.Model.Forcing.Atomic.Truth

/-! A set-coded equality book for all names in one actual support.
The terminal model reads accepted equality from that ground book and
the literal accepted set; it never has to believe the latter generic
over the terminal model. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
local_alias "kp" => ZF.modelsKP ZM
local_alias "pairs" => kp_pair_l kp

variable (M : Structure.{u}) in
set_predicate BookEntry_d / bookEntry_m (E s t p) in M :=
  ⟪∃ d, kpair_sat_l(d,s,t) ∧ entry_sat_l(d,p,E)⟫

variable (M : Structure.{u}) in
set_predicate AcceptedEq_d / acceptedEq_m (E H s t) in M :=
  ⟪∃ p ∈ H, BookEntry_d(E,s,t,p)⟫

variable {B R z S : M.Domain}

include ZM

theoremₛ equality_book_exists (B R z S : M.Domain) :
    ∃ E, ∀ s t p, M.mem s S → M.mem t S → M.mem p B →
      (BookEntry_d M E s t p ↔ Eq_force_d M B R z p s t) := by
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct ZM pairs S S
  obtain_dep ⟨Q,qprod⟩ := ZF.exists_cartesianProduct ZM pairs D B
  obtainₛ E,read := ⟪q ∈ Q | ∃ d p s t, kpair_sat_l(q,d,p) ∧
    kpair_sat_l(d,s,t) ∧ eq_force_sat_l(B,R,z,p,s,t)⟫
  refine ⟨E,fun s t p hs ht hp => ?_⟩
  constructor
  · rintro ⟨d,dst,q,qdp,qe⟩
    obtain_dep ⟨d',p',s',t',qdp',dst',force⟩ := ((read q).mp qe).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qdp qdp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dst dst'
    exact force
  · intro force
    obtain_dep ⟨d,dst⟩ := (pairs).total s t
    obtain_dep ⟨q,qdp⟩ := (pairs).total d p
    exact ⟨d,dst,q,qdp,(read q).mpr ⟨(qprod q).mpr
      ⟨d,(prod d).mpr ⟨s,hs,t,ht,dst⟩,p,hp,qdp⟩,d,p,s,t,qdp,dst,force⟩⟩

variable (O : Cond_order_d M B R z)
variable {G : M.Domain → Prop} (gen : Generic_d M B R z G)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {H : N.Domain} (hits : ∀ p, G p ↔ N.mem (e p) H)
variable (hH : N.MemberSubset H (e B))

include ZN O gen ei ef hits hH

/-- Accepted equality in the real terminal object exactly represents
equality in the actual quotient extension. -/
theorem accepted_eq_read {E : M.Domain}
    (book : ∀ s t p, M.mem s S → M.mem t S → M.mem p B →
      (BookEntry_d M E s t p ↔ Eq_force_d M B R z p s t))
    {s t : M.Domain} (hs : M.mem s S) (ht : M.mem t S)
    {x y : (extension_l M ZM B R z G).Domain}
    (sx : Qval_d M B R z G s x) (ty : Qval_d M B R z G t y) :
    AcceptedEq_d N (e E) H (e s) (e t) ↔ x=y := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  refine Iff.trans ?_ (qval_eq_l O ZM gen sx ty)
  constructor
  · rintro ⟨p,pH,d,dst,dp⟩
    obtain ⟨p₀,pB,rfl⟩ := (ef B p).mp (hH p pH)
    obtain ⟨d₀,dst₀⟩ := (pairs).total s t
    have eq := kpair_unique_l N ZN.1 dst (image_kpair_l e ef dst₀)
    subst d
    exact ⟨p₀,(hits p₀).mpr pH,(book s t p₀ hs ht pB).mp
      ⟨d₀,dst₀,(edge d₀ p₀ E).mpr dp⟩⟩
  · rintro ⟨p,pG,force⟩
    obtain ⟨d,dst,dp⟩ := (book s t p hs ht (gen.proper p pG).1).mpr force
    exact ⟨e p,(hits p).mp pG,e d,image_kpair_l e ef dst,(edge d p E).mp dp⟩

#print axioms equality_book_exists
#print axioms accepted_eq_read
end Formalizations.MeetingMADNegativeGlobal
