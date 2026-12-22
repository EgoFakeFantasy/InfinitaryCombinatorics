import Formalizations.UniversalNull.MountedOverlap
import Formalizations.UniversalNull.ColumnMap
import Formalizations.UniversalNull.OrbitProduct

/-! The fixed algebra of the relative forest equals precisely the prefix column. -/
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
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)
variable {G' Γ : M.Domain} (fam : Family_d pairs w P X F)
    (act : LabelAction_d pairs F Y O G' Γ)
    (read : ∀ φ h, ent φ h Γ ↔ M.mem φ F ∧ MountedMove_d pairs w P X v L d A T C g Y O φ h)
    (high : ∀ a, M.mem a s → ent a b R)
open BooleanZF Support
variable {Z₀ O₀ K₀' L₀ z₀ : M.Domain} (base : PositivePart_d M K₀' L₀ z₀ v L)
    (pos : PositivePart_d M Y O z e J) (raw : Projection_d pairs C K v L f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
    (col : ColumnMap_d pairs K₀' L₀ z₀ Y O z f h)
    (leg : ProjectSection_d pairs e J v L j i)
    (inc : ∀ p x, ent p x i ↔ M.mem p v ∧ ent p x h)
    (fixed : Action_d pairs Y O G' Z₀)

include step id act read coord col fixed in
theoremₛ prefix_column_fixed (pq : ent p q h) : M.mem q Z₀ := by
  have hq := col.1.1.output_mem_of_pairMember pq
  refine (fixed.2.2.2.2 _).mpr ⟨hq,?_⟩
  intro l hl
  obtain_dep ⟨σ,sl⟩ := (act.2.1 l).mp hl
  obtain_dep ⟨_,H,_,diag⟩ := ((read _ _).mp sl).2
  refine (diag.2.2 q q).mpr ⟨hq,hq,?_⟩
  intro x y xy
  obtain_dep ⟨r,a,b',xr,yr,_⟩ := stationary_match Z step id xy
  have rule := col.2.2.2 _ _ pq
  exact (rule _ _ ((coord x r).mpr ⟨xy.1,a,xr⟩)).trans
    (rule _ _ ((coord y r).mpr ⟨xy.2.1,b',yr⟩)).symm

include base pos raw coord col leg inc ord dst reg in
theoremₛ fixed_over_column (he : M.mem E e) (ep : ent E p j) (pq : ent p q i)
    (join : ∀ x y u r l, M.mem x C → M.mem y C → KPair_d M x u r → KPair_d M y u l →
      M.mem x E → ∃ a, M.mem a E ∧ ∃ t, Below_d M C K C t a ∧ ent t y K) :
    E = q := by
  have hp := leg.1.1.output_mem_of_pairMember ep
  have hE := ((pos.1 _).mp he).1
  have hq := ((pos.1 _).mp (leg.2.1.output_mem_of_pairMember pq)).1
  have eq := (leg.2.2.2 _ _ _ _ ep pq).mpr (ord.refl _ hp)
  have sub := ((reg.2.2 _ _).mp (((pos.2 _ _).mp eq).2.2)).2.2
  apply Z.1.eq_of_same_members
  intro u
  refine ⟨sub u,?_⟩
  intro uq
  obtain ⟨uc,nc⟩ := ((reg.1 _).mp hq).1 _ uq
  apply ((reg.1 _).mp hE).2.2 _ uc nc
  intro y yu
  have yq := ((reg.1 _).mp hq).2.1 _ _ uc yu uq
  obtain_dep ⟨r,hr,yr⟩ := raw.1.2.2 _ yu.1
  have rp := (base.2 _ _).mpr ⟨hr,hp,
    (col.2.2.2 _ _ (((inc _ _).mp pq).2) _ _ yr).mp yq⟩
  obtain_dep ⟨V,hv,ve,vr⟩ := leg.1.2.2.2 _ _ ep _ hr rp
  obtain ⟨hV,nV⟩ := (pos.1 _).mp hv
  obtain_dep ⟨x,xv⟩ := nonempty_open Z reg nV
  have xc := (((reg.1 _).mp hV).1 _ xv).1
  have xE := ((reg.2.2 _ _).mp (((pos.2 _ _).mp ve).2.2)).2.2 _ xv
  obtain_dep ⟨w,hw',xw⟩ := raw.1.2.2 _ xc
  obtain_dep ⟨b',_,rb⟩ := leg.2.1.2.2 _ hr
  have vb := (leg.2.2.2 _ _ _ _ vr rb).mpr (ord.refl _ hr)
  have xb := ((reg.2.2 _ _).mp (((pos.2 _ _).mp vb).2.2)).2.2 _ xv
  have wr := (base.2 _ _).mpr ⟨hw',hr,
    (col.2.2.2 _ _ (((inc _ _).mp rb).2) _ _ xw).mp xb⟩
  obtain_dep ⟨v',hv',vy,vw⟩ := raw.2.2.2 _ _ yr _ hw' wr
  obtain_dep ⟨_,a,xa⟩ := (coord _ _).mp xw
  obtain_dep ⟨_,b,vb'⟩ := (coord _ _).mp vw
  obtain_dep ⟨d,dE,t,td,tv⟩ := join x v' w a b xc hv' xa vb' xE
  exact ⟨t,⟨td.1,td.2.1,dst.trans _ _ _ td.1 hv' yu.1 tv vy⟩,
    ((reg.1 _).mp hE).2.1 _ _ ((((reg.1 _).mp hE).1 _ dE).1) td dE⟩

include hw py ord hd top names onto prodX id pool step dst reg fam act read high
    base pos raw coord col leg inc fixed in
theoremₛ mounted_fixed (he : M.mem E e) : M.mem E Z₀ ↔ ∃ p, ent p E i := by
  refine ⟨fun hE => ?_,fun ⟨_,pq⟩ => prefix_column_fixed Z id step act read coord col fixed
    (((inc _ _).mp pq).2)⟩
  obtain_dep ⟨p,hp,ep⟩ := leg.1.1.2.2 _ he
  obtain_dep ⟨q,_,pq⟩ := leg.2.1.2.2 _ hp
  have eq := fixed_over_column Z ord dst reg base pos raw coord col leg inc he ep pq
    (fun _ _ _ _ _ hx hy xp yp xE => mounted_overlap Z hw py ord hd top names enum onto prodX
      id pool step dst fam act read high hx hy xp yp xE ((fixed.2.2.2.2 _).mp hE).2)
  exact ⟨p,eq.symm ▸ pq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
