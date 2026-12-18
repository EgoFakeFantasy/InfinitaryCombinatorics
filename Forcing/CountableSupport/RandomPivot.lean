import RandomInduction

/-! The pivot in a mixed list, with the zero case kept separate. -/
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
set_predicate Lead_d / lead_m (i t F r) in M :=
  ⟪((∀ z, z ∉ i) ∧ Formula.satisfies_extensionalEq_iff_eq(r,t)) ∨
    (∃ z ∈ i, ∃ H l, at_sat_l(F,i,r,H,l))⟫

noncomputable def lead : UnarySchema 3 :=
  { code := closedₛ lead_m (.bound 3) (.bound 2) (.bound 1) .newest }

include Z in
theoremₛ lead_iff (η : Env M 3) (r : M.Domain) :
    lead.denote η r ↔ Lead_d M (η.bound 2) (η.bound 1) (η.bound 0) r := by
  unfold lead
  exact readₛ lead_sat_l M Z.1 (η.push r) (.bound 3) (.bound 2) (.bound 1) .newest

theoremₛ lead_unique (fn : M.IsSetFunction pairs F) (ha : Lead_d M i t F p)
    (hb : Lead_d M i t F q) : p = q := by
  rcases ha with ⟨zero,rfl⟩ | ⟨z,hz,H,l,a,tag,ia⟩
  · rcases hb with ⟨_,rfl⟩ | ⟨z,hz,_⟩
    · rfl
    exact (zero z hz).elim
  rcases hb with ⟨zero,_⟩ | ⟨_,_,_,_,c,tag',ic⟩
  · exact (zero z hz).elim
  have eq := fn.2 _ _ _ ia ic
  subst c
  exact (tag_eq tag tag').1

/-- At the initial row keep the original anchor. At each subsequent
row use the upper condition at the designated slot. The same
condition meets the dense request and bounds all the other trials. -/
def PreparedList (w b B R D V Q N i Y m τ θ : M.Domain) : Prop :=
  ∀ G, Generic_d M B R B G → G m →
    let L := extension_l M zf B R B G
    ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
      (∀ a c, Check_d M b a c → Qval_d M B R B G c (e a)) →
      ∀ t, Qval_d M B R B G τ (e t) → ∀ F, Qval_d M B R B G θ F →
        ∃ p, M.mem p N ∧ Active M B D V G p ∧ ent p t V ∧ M.mem p Y ∧
          Lead_d L (e i) (e t) F (e p) ∧ ListAt Z w B R D V Q N p G ez e F

theoremₛ initial_list (zero : ∀ x, ¬M.mem x b)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (O : Cond_order_d M D V D)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (valid : Valid Z w b B R D V Q N m τ θ) :
    PreparedList Z w b B R D V Q N b D m τ θ := by
  intro G gen gm L ez e chk t vt F vf
  obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hit.1)) e chk
  obtain_dep ⟨r,rn,act,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
  have same := inj (qval_unique_l vr vt)
  subst r
  refine ⟨t,rn,act,O.refl t act.1,act.1,
    .inl ⟨?_,rfl⟩,valid.2 G gen gm ez e chk t vt F vf⟩
  intro z hz
  obtain_dep ⟨x,hx,_⟩ := (all b z).mp hz
  exact zero x hx

theoremₛ relay_list (hi : M.mem i w) (ji : M.mem j i)
    (row : Row_stage_d M α B R b) (hm : M.mem m B)
    (nt : Name_d M B θ) (valid : Valid Z w b B R D V Q N m τ ψ)
    (tr : Transit Z w b B R D V Q E J x i Y U m θ ψ) :
    PreparedList Z w b B R D V Q N i Y m τ ψ := by
  intro G gen gm L ez e chk t vt F vf
  obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hm)) e chk
  obtain_dep ⟨X,vx⟩ := name_value_l (R := R) (z := B) (U := G) nt
  obtain_dep ⟨_,_,_,_,l,T,r,_,_,_,_,_,_,_,_,_,_,ry,_,slots⟩ := tr G gen gm e chk X F vx vf
  obtain_dep ⟨ng,⟨W,seq⟩,old⟩ := valid.2 G gen gm ez e chk t vt F vf
  obtain_dep ⟨p,H,u,act,pn,pt,_,_,_,trial⟩ := old i hi
  obtain_dep ⟨p',_,_,eq,same,_⟩ := slots i hi
  obtain ⟨rfl,rfl,rfl⟩ := trial_unique ez e inj seq.1 trial same
  have pr := eq rfl
  subst r
  refine ⟨p, pn,act,pt,ry,.inr ⟨e j,(image_member_l e inj all).mpr ji,e H,e u,
    (at_iff Z ez e all F i p H u).mpr trial⟩,ng,⟨W,seq⟩,?_⟩
  intro k hk
  obtain_dep ⟨q,H',v,aq,qn,_,hq,hn,hv,qt⟩ := old k hk
  obtain_dep ⟨s,_,sp,_,st,_⟩ := slots k hk
  have qs := (trial_unique ez e inj seq.1 qt st).1
  subst s
  exact ⟨q,H',v,aq,qn,sp,hq,hn,hv,qt⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
