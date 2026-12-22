import Formalizations.UniversalNull.InputRigidity
import Formalizations.UniversalNull.NormalMatching
import Formalizations.UniversalNull.OpenPart

/-! The rejection argument for the trivial action gives a dense normal form using only the stage columns and clopen events. -/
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

open Prefix Support Compression

include stage hw py onto in
theoremₛ rejection_normal (bs : BooleanStage_d pairs B R) (hy : M.mem Y D) (nz : Y ≠ z) :
    ∃ d U J, CellNormal_d pairs D V z Φ Ψ U J d ∧ d ≠ z ∧ ent d Y V ∧
      DyadicBox_d M w P U ∧ ∀ p L t, DyadicBox_d M w P L → M.MemberSubset L U →
        ¬ HasMajority_d M B R b w Y L p → CellPiece_d pairs D V Φ Ψ p L t → M.mem t J := by
  obtain_dep ⟨K₀,L,o,base,part⟩ := bs
  obtain_dep ⟨j,H',col,_,idle,lift⟩ :=
    fixed_input Z enum onto w P K₀ L o B R b K H z A T t W C S c f D V F E k Ψ Φ hw py base part stage
  obtain_dep ⟨G,grp,act,one⟩ := singleton_action Z K₀ L
  obtain_dep ⟨F',r,Q,new,⟨h,fh,inj⟩,group,fixed,_⟩ := lift G K₀ grp act
  obtain ⟨a,ha,id⟩ := group.2.1
  obtain ⟨i,ig,ai⟩ := fh.2.2 _ ha
  have inv (Y) (hy : M.mem Y D) : M.mem Y Q := by
    refine (fixed.2.2.2.2 Y).mpr ⟨hy,?_⟩
    intro b hb
    obtain ⟨r,rg,br⟩ := fh.2.2 b hb
    have er := one r i rg ig
    exact (inj b a i (er ▸ br) ai).symm ▸ id Y hy
  have st := stage
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,big,_,_,_,_,_,proj,reg,alg,_,ev,map,ff,_⟩ := st
  obtain_dep ⟨U,box,keep⟩ := positive_test Z hw py enum onto ord top names pool step big reg ev.1 hy nz
  obtain_dep ⟨s,slot⟩ := full_slot Z hw py ord names pool step enum onto (box_clopen box)
    ev.1 (positive_box box)
  obtain_dep ⟨i,hi,ui,pr⟩ := slot_column Z hw py enum onto ord top names step reg ev map.1 box slot
  obtainₛ J,read := ⟪X ∈ D | rejectedBlock_sat_l(w,P,B,R,b,A,t,k,C,S,Y,U,K₀,j,D,V,X)⟫ using pairs
  obtain_dep ⟨O,sup⟩ := alg.sup J (fun X h => ((read X).mp h).1)
  obtain_dep ⟨n,neg⟩ := alg.imp O z sup.1 alg.bot_mem
  obtain_dep ⟨d,meet⟩ := alg.meet i n hi neg.1
  refine ⟨d,U,J,⟨?_,i,O,n,ui,sup,neg,meet⟩,?_,
    kept_in_target Z hw py enum onto ord top names pool step big reg alg hy base act part idle new
      fixed col proj ev map.1 read sup slot pr hi (inv Y hy) box neg meet,box,?_⟩
  · intro X hx
    obtain_dep ⟨p,hp,_,I,bi,_,_,a,g,v,pa,slot',_,vi,m⟩ := ((read _).mp hx).2
    obtain_dep ⟨l,_,il,gl⟩ := slot_column Z hw py enum onto ord top names step reg ev map.1 bi slot'
    exact ⟨p,I,a,v,principal_input_column Z base part stage col hp pa,gl.unique_l zf vi ▸ il,m⟩
  · intro zero
    have io := (alg.toBoolean_d.neg_test_l pairs hi sup.1 neg meet).mpr zero
    exact keep s slot (rejection_dense Z ord step big reg alg part col proj read sup slot pr io)
  rintro p A' x cell sub miss ⟨a',u,pa,au,m⟩
  have pb := ff.input_mem_of_pairMember pa
  have pk := ((part.1 p).mp pb).1
  obtain_dep ⟨v,_,pv⟩ := col.1.1.2.2 _ pk
  have eq := ff.1.2 _ _ _ (principal_input_column Z base part stage col pb pv) pa
  obtain_dep ⟨l,sl⟩ := full_slot Z hw py ord names pool step enum onto (box_clopen cell)
    ev.1 (positive_box cell)
  obtain_dep ⟨u',_,au',pr'⟩ := slot_column Z hw py enum onto ord top names step reg ev map.1 cell sl
  have same := (map.2 _ _ au').2.2.1 _ au
  exact (read _).mpr ⟨m.1,p,pb,pk,A',cell,sub,miss,a',l,u,eq ▸ pv,sl,
    (map.2 _ _ au).2.1,same ▸ pr',m⟩

include stage hw py onto in
theoremₛ random_normal (bs : BooleanStage_d pairs B R) :
    DenseNormals_d pairs D V z Φ Ψ := by
  intro Y hy nz
  obtain_dep ⟨d,U,J,normal,ne,le,_⟩ := rejection_normal Z hw py stage enum onto bs hy nz
  exact ⟨d,U,J,normal,ne,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
