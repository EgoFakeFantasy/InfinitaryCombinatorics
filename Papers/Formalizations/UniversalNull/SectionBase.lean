import Formalizations.UniversalNull.CorrectSquare
import Formalizations.UniversalNull.ConditionalName
import Formalizations.UniversalNull.FiberRegular

/-! Cylinders become zero or one in the fibre. A supported event
has a nonempty section by genericity below its projected value. -/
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

include ord step big gen va vt gb pr coord base emb in
theoremₛ section_base (xy : ent X Y F) (s' : (Ext).Domain) :
    hit Y s' ↔ (Ext).mem s' A' ∧ ∃ p, Ω p ∧ M.mem p X := by
  obtain ⟨hx,pull⟩ := (emb.2.1 _ _).mp xy
  constructor
  · rintro ⟨x,p,s,xy,gp,xp,vs⟩
    have xc := ((pull _).mp xy).1
    exact ⟨(two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,xp,vs⟩,
      p,gp,(read_pull Z pr pull ((coord _ _).mpr ⟨xc,s,xp⟩)).mp xy⟩
  rintro ⟨hs,q,gq,qx⟩
  obtain_dep ⟨x,p,s,xc,gp,xp,vs⟩ := (two_step_fiber_l ord zf gen step gb va _).mp hs
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  have hr := gen.proper _ gr
  obtain_dep ⟨y,yr,yx⟩ := two_step_lift_l ord zf step big (qval_name_l vt) xc xp
    (r := r) ⟨hr.1,hr.2,rp⟩
  have rx := ((base.1 _).mp hx).2.1 q r (gen.proper _ gq).1 ⟨hr.1,hr.2,rq⟩ qx
  exact ⟨y,r,s,(read_pull Z pr pull ((coord _ _).mpr ⟨yx.1,s,yr⟩)).mpr rx,gr,yr,vs⟩

include ord step reg gen pr coord base emb in
theoremₛ section_positive (hy : M.mem Y D) (gp : Ω p) (support : Supports_d M D V K F Y p) :
    ∃ s, hit Y s := by
  have op := (reg.1 _).mp hy
  obtain_dep ⟨X,proj,dense⟩ := regular_projection Z ord pr op
  have hx := (base.1 _).mpr proj.1
  obtain_dep ⟨U,hu,xu⟩ := emb.1.function.2.2 X hx
  have cover : ent Y U V := by
    refine (reg.2.2 _ _).mpr ⟨hy,hu,?_⟩
    intro y yy
    obtain_dep ⟨q,_,yq⟩ := pr.1.2.2 _ (op.1 y yy).1
    exact (read_pull Z pr ((emb.2.1 _ _).mp xu).2 yq).mpr (proj.2.1 y yy q yq)
  have px := support X hx U hu xu cover
  obtainₛ I,cut := ⟪q ∈ B | ∃ y ∈ Y, entry_sat_l(y,q,f)⟫
  obtain_dep ⟨q,gq,qi⟩ := gen.meets p gp I (by
    intro j jp
    obtain_dep ⟨q,qj,h⟩ := dense _ px _ jp
    exact ⟨q,qj,(cut _).mpr ⟨qj.1,h⟩⟩)
  obtain_dep ⟨_,y,yy,yq⟩ := (cut _).mp qi
  obtain_dep ⟨yc,s,ys⟩ := (coord _ _).mp yq
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step ys).mp yc).1,step.closed⟩
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  exact ⟨u,y,q,s,yy,gq,ys,vu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
