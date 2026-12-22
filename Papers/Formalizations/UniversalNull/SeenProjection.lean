import Formalizations.UniversalNull.LocalForestReads
import Formalizations.UniversalNull.GenericBoolean
import Formalizations.UniversalNull.OrbitProduct

/-! A label seen at any key lies in the quotient by the actual first generic. Reflect that implication into the completed forest order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)

    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    (pre : Forces_d M v L v (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) d)
    (mark : MarkRelation_d M v L d k P s C W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "first" => First_generic_d M v L pulled
local_alias "Base" => extension_l M zf v L v first
local_alias "Stage" => extension_l M zf e J e Δ
local_alias "second" => Second_generic_d M zf v L v first pulled
variable (values : ForestValues Z w s G R b v L d A T t₀ ord)
    (nh : Name_d M v t₀) (hk : M.mem k w)
    (os : Cond_order_d M s R s) (pr : Projection_d pairs s R v L G)
open Support BooleanZF
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
    (leg : ProjectSection_d pairs e J v L g i)
    (comp : Composite_d M W g f)
    (col : ProjectSection_d pairs s R v L G j)
    (alg : Cba_d pairs Y O z) (part : PositivePart_d M Y O z e J)

include ord step dst nt dense oe pre mark gen values nh in
theoremₛ seen_projects (hx : M.mem x P) (ha : M.mem a s)
    (seen : Seen M μ x a Δ) : Accepted M G first a := by
  obtain_dep ⟨r,gr⟩ := gen.inhabited
  obtain_dep ⟨u,check,_⟩ := check_map_l oe zf gen gr
  obtain_dep ⟨bg,gd,ι,chk,inj,all,D',J',va,vt,cg,see,_⟩ :=
    mark_generic Z ord step dst nt dense oe pre mark gen gr u check
  have zn := preserves_zfc_l ord Z bg
  obtain_dep ⟨t',vh⟩ := name_value_l (R := L) (z := v) (U := first) nh
  obtain_dep ⟨_,gs,_,_,_,_,_,sel,_,_,_,sys,_⟩ := values _ bg gd ι chk D' J' t' va vt vh
  obtain_dep ⟨c,gc,ca⟩ := (see _ hx _ ha).mp seen
  have live := relative_live Z zn ι inj all gs sel
  obtain_dep ⟨p,_,ap,eq⟩ := (live _).mp (label_mem zn ((sys.2.1 _).mp (cg.proper _ gc).1).1 ca)
  exact inj eq ▸ ap

include dense gen coord leg comp in
theoremₛ prefix_in_filter (qr : ent q r i) (gq : first q) : Δ r := by
  obtain_dep ⟨_,x,p,t,⟨y,xy,gy⟩,xt,pq⟩ := gq
  have xp := (coord _ _).mpr ⟨(dense.domain _ _ xy).1.1,t,xt⟩
  obtain_dep ⟨a,xa,ap⟩ := (comp _ _).mp xp
  have eq := dense.functional _ _ _ xa xy
  exact gen.upward _ _ (eq.symm ▸ gy : Δ a) (leg.2.1.output_mem_of_pairMember qr)
    ((leg.2.2.2 _ _ _ _ ap qr).mpr pq)

include ord step dst nt dense oe pre mark values nh onto coord leg comp col alg part in
theoremₛ settled_below_prefix (hx : M.mem x P) (ha : M.mem a s) (hp : M.mem p e)
    (settled : SettledLabel_d M v L d C W e J k x a p)
    (aq : ent a t R) (qt : ent q t j) (qr : ent q r i) : ent p r J := by
  have hr := leg.2.1.output_mem_of_pairMember qr
  refine (part.2 _ _).mpr ⟨hp,hr,Birth.reflect_order Z alg part enum onto
    ((part.1 _).mp hp).1 ((part.1 _).mp hr).1 ?_⟩
  intro Δ gen gp
  obtain_dep ⟨b,ab,gb⟩ := seen_projects Z ord step dst nt dense oe pre mark gen values nh hx ha
    (settled_seen Z mark gen hx ha gp settled)
  have bq := (col.2.2.2 _ _ _ _ ab qt).mp aq
  obtain_dep ⟨_,a₁,c,l,ga₁,ac,cb⟩ := gb
  obtain_dep ⟨y,ay,gy⟩ := ga₁
  have hc := ((two_step_mem_l step ac).mp (dense.domain _ _ ay).1.1).2.1.1
  exact prefix_in_filter Z dense gen coord leg comp qr
    ⟨col.2.1.input_mem_of_pairMember qt,a₁,c,l,⟨y,ay,gy⟩,ac,ord.trans _ _ _ hc
      (col.1.1.output_mem_of_pairMember ab) (col.2.1.input_mem_of_pairMember qt) cb bq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
