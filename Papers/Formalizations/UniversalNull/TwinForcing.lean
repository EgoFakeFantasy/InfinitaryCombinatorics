import Formalizations.UniversalNull.TwinRead

/-! An internal forcing test for two independent readings of a decision
table. The coordinate projections act on the same product filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open Insertion
variable {C : M.Domain} {Ω : M.Domain → Prop}

section
variable (M : Structure.{u})
set_predicate CoordinateHit_d / coordinateHit_m (G H f i) in M :=
  ⟪∃ z ∈ G, ∃ a, entry_sat_l(z,a,f) ∧ entry_sat_l(i,a,H)⟫
set_predicate Twins_d / twins_m (G w H f g) bound in M :=
  ⟪∃ i ∈ w, CoordinateHit_d(G,H,f,i) ↔ ¬ CoordinateHit_d(G,H,g,i)⟫

set_predicate Independent_d / independent_m (w H C S f g) in M :=
  ⟪∃ b ∈ C, (∀ p ∈ C, entry_sat_l(p,b,S)) ∧
    ∃ v m h a d, gname_sat_l(C,b,v) ∧ check_sat_l(b,w,m) ∧ check_sat_l(b,H,h) ∧
      check_sat_l(b,f,a) ∧ check_sat_l(b,g,d) ∧
      force_all_anchor_sat_l[⟨twins_m,twins_m_freeClosed⟩] (rowₛ[v,m,h,a,d],C,S,C)⟫

set_predicate Decisions_d / decisions_m (w T R H K) in M :=
  ⟪(∀ p ∈ T, ∀ q ∈ T, entry_sat_l(q,p,R) → ∀ x,
      (entry_sat_l(x,p,H) → entry_sat_l(x,q,H)) ∧ (entry_sat_l(x,p,K) → entry_sat_l(x,q,K))) ∧
    (∀ p ∈ T, ∀ x, entry_sat_l(x,p,H) → ¬ entry_sat_l(x,p,K)) ∧
    (∀ p ∈ T, ∀ x ∈ w, ∃ q ∈ T, entry_sat_l(q,p,R) ∧ RowQuotient.answer_sat_l(H,K,x,q))⟫
end

theoremₛ to_bits (ord : Cond_order_d M T R T) (h : Decisions_d M w T R H K) :
    RowQuotient.Bits M w T R H K :=
  ⟨ord.refl,ord.trans,fun p q hp hq => h.1 p hp q hq,h.2.1,h.2.2⟩

theoremₛ from_bits (h : RowQuotient.Bits M w T R H K) : Decisions_d M w T R H K :=
  ⟨fun p hp q hq => h.down p q hp hq,h.disjoint,h.decide⟩

theoremₛ hit_projection
    (ord : Cond_order_d M T R T) (bits : RowQuotient.Bits M w T R H K)
    (left : Projection_d pairs C S T R f) {N : Structure.{u}} (Z' : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {G' : N.Domain} (gs : ∀ v, N.mem v G' ↔ ∃ p, Ω p ∧ e p = v) (i : M.Domain) :
    CoordinateHit_d N G' (e H) (e f) (e i) ↔ ∃ a, projected M T R f Ω a ∧ ent i a H := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
  constructor
  · rintro ⟨z,gz,a,za,ia⟩
    obtain_dep ⟨p,x,px,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj all za
    obtain_dep ⟨q,gq,eq⟩ := (gs _).mp gz
    have hx := left.1.output_mem_of_pairMember px
    exact ⟨x,⟨hx,p,x,inj eq ▸ gq,px,ord.refl x hx⟩,(edge i x H).mpr ia⟩
  rintro ⟨a,⟨ha,p,x,gp,px,xa⟩,ia⟩
  have ix := (bits.down a x ha (left.1.output_mem_of_pairMember px) xa i).1 ia
  exact ⟨e p,(gs _).mpr ⟨p,gp,rfl⟩,e x,(edge p x f).mp px,(edge i x H).mp ix⟩

theoremₛ different_in_product (ord : Cond_order_d M T R T) (bits : RowQuotient.Bits M w T R H K)
    (co : Cond_order_d M C S C) (left : Projection_d pairs C S T R f)
    (right : Projection_d pairs C S T R g) (forced : Independent_d M w H C S f g) :
    Differs M w T R H C S f g := by
  obtain_dep ⟨b,hb,top,v,m,h,a,d,ng,cm,ch,ca,cd,force⟩ := forced
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have hp := (gen.proper p gp).1
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l co Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l co zf gen gb
  obtain_dep ⟨G,gv⟩ := name_value_l (R := S) (z := C) (U := Ω) ng.1
  let N := extension_l M zf C S C Ω
  let ρ : Env M 5 := ⟨Surface.sp_cons v (Surface.sp_cons m (Surface.sp_cons h
    (Surface.sp_cons a (Surface.sp_cons d Fin.elim0)))),fun _ => C⟩
  let ξ : Env N 5 := (((((Definable.nilEnv G).push (e g)).push (e f)).push (e H)).push (e w)).push G
  have val : ∀ i, Qval_d M C S C Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases gv (Fin.cases (chk w m cm) (Fin.cases (chk H h ch)
      (Fin.cases (chk f a ca) (Fin.cases (chk g d cd) (fun i => i.elim0)))))
  have sat := (forcing_closed_truth_l zf co gen twins_m twins_m_freeClosed ρ ξ val).mp
    ⟨p,gp,force p hp (proper Z hp)⟩
  have res : Twins_d N G (e w) (e H) (e f) (e g) := (twins_sat_l N ez.1 ξ).mp sat
  obtain_dep ⟨j,hj,opp⟩ := res
  obtain_dep ⟨i,hi,rfl⟩ := (all w j).mp hj
  have gs := gname_value_l zf co gen ng gv e chk
  exact ⟨i,hi,(hit_projection Z ord bits left ez e inj all gs i).symm.trans
    (opp.trans (not_congr (hit_projection Z ord bits right ez e inj all gs i)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
