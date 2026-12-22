import Formalizations.UniversalNull.SectionLaw

/-! Force almost inclusion into the union of the reinterpreted closed cores. The lift retains the second name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')


variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate CoreBelow_d / coreBelow_m (w P L X s) bound in M using K₀ :=
  ⟪∃ U, cores_sat_l(w,P,L,X,U) ∧ CantorMass.almost_sat_l(w,P,s,U)⟫

variable (M : Structure.{u}) in
set_predicate CoreRect_d / coreRect_m (B R k t l u p s) in M :=
  ⟪force_closed_read_l[⟨coreBelow_m,coreBelow_m_freeClosed⟩] (rowₛ[k,t,l,u,s],B,R,B,p,B)⟫

variable {w' L' : (Ext).Domain}
    (vk : Qval_d M B R B Ω k w') (vp : Qval_d M B R B Ω t P')
    (vl : Qval_d M B R B Ω l L') (vu : Qval_d M B R B Ω u X')
    (vs : Qval_d M B R B Ω s s')

include Z ord gen vk vp vl vu vs in
theoremₛ core_rect_truth :
    (∃ p, Ω p ∧ CoreRect_d M B R k t l u p s) ↔ CoreBelow_d tar w' P' L' X' s' := by
  let ρ : Env M 5 := ⟨Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons s (Fin.elim0))))),fun _ => B⟩
  let η : Env (Ext) 5 := ⟨Surface.sp_cons w' (Surface.sp_cons P' (Surface.sp_cons L' (Surface.sp_cons X' (Surface.sp_cons s' (Fin.elim0))))),fun _ => s'⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vk (Fin.cases vp (Fin.cases vl (Fin.cases vu (Fin.cases vs (fun i => i.elim0)))))
  exact (forcing_closed_truth_l zf ord gen coreBelow_m coreBelow_m_freeClosed ρ η vals).trans
    (coreBelow_sat_l tar (ez).1 η)

include Z ord step big gen vt vk vp vl vu in
theoremₛ core_rect_lift (xc : M.mem x C) (xp : KPair_d M x p s) (gp : Ω p)
    (value : Qval_d M B R B Ω s s') (inside : CoreBelow_d tar w' P' L' X' s') :
    ∃ y q, Below_d M C S C y x ∧ KPair_d M y q s ∧ Ω q ∧ CoreRect_d M B R k t l u q s := by
  obtain_dep ⟨d,gd,good⟩ := (core_rect_truth Z ord gen vk vp vl vu value).mpr inside
  obtain_dep ⟨q,gq,qp,qd⟩ := gen.directed p d gp gd
  obtain ⟨hq,ne⟩ := gen.proper q gq
  obtain_dep ⟨y,yq,yx⟩ := two_step_lift_l ord zf step big (qval_name_l vt) xc xp
    (r := q) ⟨hq,ne,qp⟩
  let ρ : Env M 5 := ⟨Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons s (Fin.elim0))))),fun _ => B⟩
  have names : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases (qval_name_l vk) (Fin.cases (qval_name_l vp) (Fin.cases (qval_name_l vl) (Fin.cases (qval_name_l vu) (Fin.cases (qval_name_l value) (fun i => i.elim0)))))
  exact ⟨y,q,yx,yq,gq,(forces_closed_regular_l ord zf coreBelow_m coreBelow_m_freeClosed ρ names).1
    d q (gen.proper _ gd).1 ⟨hq,ne,qd⟩ good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
