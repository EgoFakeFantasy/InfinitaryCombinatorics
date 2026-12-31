import Formalizations.UniversalNull.OpenTiles
import Formalizations.UniversalNull.LocalSectionOrder
import Formalizations.UniversalNull.ClopenSections

/-! A section inside an open set is bounded on a column by a join of rectangles. Every rectangle uses an old clopen, even when the open set itself is new. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
    (rows : OpenTiles_d pairs w P B D V Φ Ψ L I)
    (sup : BooleanZF.Bsup_d pairs D V I Y)
    (table : ∀ U, Clopen_d M w P U → ∀ u', ex U u' →
      ((Ext).MemberSubset u' O' ↔ ∃ p, Ω p ∧ ent p U L))

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random rows sup table in
theoremₛ open_columns (op : Open_d Ext (ι w) P' O') (hx : M.mem X D)
    (le : ∀ s, hit X s → Almost_d tar (ι w) P' s O') :
    ∃ p i d, Ω p ∧ ent p i Φ ∧ BooleanZF.Meet_d pairs D V X i d ∧ ent d Y V := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,pr,coord,reg,alg,_,_,map,ff,col,_⟩ := st
  have oa := random.2.2.1
  apply local_section_order Z ord step big reg alg pr coord col gen va vt gb oa ff hx sup.1
  intro s sx
  have hs := Prefix.fiber_member Z ord step reg gen va gb hx sx
  apply Prefix.fiber_regular Z ord step big reg gen va vt gb sup.1 hs
  intro v hv vs
  have vx := hit_lower Z ord step big reg gen va vt gb oa hx sx ⟨hv,proper ez hv,vs⟩
  obtain_dep ⟨r,hr,rv,U',cu,uo,ru⟩ := clopen_part_of_open ez nat random hv op (le v vx)
  obtain_dep ⟨U,cl,pos,exp⟩ := trace_cell Z hw py ord gen ι inj all nat random hr cu ru
  obtain_dep ⟨p,gp,pu⟩ := (table U cl U' exp).mp uo
  have hp := (gen.proper _ gp).1
  obtain_dep ⟨i,hi,pi⟩ := ff.2.2 _ hp
  obtain_dep ⟨j,hj,uj⟩ := map.1 _ cl
  obtain_dep ⟨d,m⟩ := alg.meet _ _ hi hj
  have hd := (rows d).mpr ⟨m.1,p,hp,U,i,j,cl,pos,pu,pi,uj,m⟩
  have u : hit d r := (section_inter Z ord step big reg alg gen va vt gb oa hi hj m r).mpr
    ⟨(column_hits Z gen va vt gb stage pi r).mpr ⟨hr,gp⟩,
      (clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random uj pos exp r).mpr
        ⟨hr,almost_incl ez nat P' ru⟩⟩
  obtain_dep ⟨x,a,z',xd,ga,xa,h⟩ := u
  exact ⟨r,⟨x,a,z',((reg.2.2 _ _).mp (sup.2.1 d hd)).2.2 _ xd,ga,xa,h⟩,
    r,⟨hr,proper ez hr,rv⟩,oa.refl _ hr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
