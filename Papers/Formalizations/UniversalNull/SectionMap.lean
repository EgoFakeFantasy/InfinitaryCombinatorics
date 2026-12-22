import Formalizations.UniversalNull.CorePrice
import Formalizations.UniversalNull.FiberUnion
import Formalizations.UniversalNull.RandomFibreGraph
import Formalizations.UniversalNull.CorrectSquare

/-! Regular open sections of two-step events, collected as an actual
function on the old completion in the first forcing extension. -/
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

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

include ord step big reg gen va vt gb oa in
theoremₛ section_open (hy : M.mem Y D) (cut : ∀ s, (Ext).mem s Y' ↔ hit Y s) :
    Ropen_d A' T' A' Y' := by
  refine ⟨?_,?_,?_⟩
  · intro s ys
    have hs := Prefix.fiber_member Z ord step reg gen va gb hy ((cut _).mp ys)
    exact ⟨hs,proper ez hs⟩
  · intro s t hs ts sy
    apply (cut _).mpr
    apply Prefix.fiber_regular Z ord step big reg gen va vt gb hy ts.1
    intro v hv h
    exact ⟨s,(cut _).mp sy,v,below_refl_l oa hv (proper ez hv),oa.trans v t s hv ts.1 hs h ts.2.2⟩
  intro s hs _ dense
  apply (cut _).mpr
  apply Prefix.fiber_regular Z ord step big reg gen va vt gb hy hs
  intro v hv h
  obtain ⟨u,uv,uy⟩ := dense _ ⟨hv,proper ez hv,h⟩
  exact ⟨u,(cut _).mp uy,u,uv,oa.refl u uv.1⟩

include ord step big reg gen va vt gb oa ro inj all read chk in
theoremₛ section_map :
    ∃ G, (Ext).IsSetFunctionFromTo tar G (ι D) K' ∧
      ∀ Y, M.mem Y D → ∀ y, Entry_d Ext (ι Y) y G ↔ ∀ s, (Ext).mem s y ↔ hit Y s := by
  obtain_dep ⟨X,L,_,graph⟩ := evaluated_graph Z ord gen step gb ι inj all read va chk
  have nz := preserves_zfc_l ord Z gen
  have ext : Extensional (Ext) := nz.1
  have az : (Ext).Models ZF := ZFC.models_zf_l nz
  let D₁ := ι D
  have relate Y (hy : M.mem Y D) s : (∃ x, (Ext).mem x (ι Y) ∧ Entry_d Ext x s L) ↔ hit Y s := by
    constructor
    · rintro ⟨x,xy,xs⟩
      obtain ⟨c,p,u,_,gp,cp,rfl,v⟩ := (graph _ _).mp xs
      exact ⟨c,p,u,(member).mp xy,gp,cp,v⟩
    rintro ⟨c,p,u,cy,gp,cp,v⟩
    exact ⟨ι c,(member).mpr cy,(graph _ _).mpr ⟨c,p,u,(((reg.1 _).mp hy).1 _ cy).1,gp,cp,rfl,v⟩⟩
  obtainₛ G,fg,facts := ⟪Y ∈ D₁ ↦ y ∈ K' | ∀ s, s ∈ y ↔ ∃ x ∈ Y, entry_sat_l(x,s,L)⟫ using tar
  case total =>
    intro v hv
    obtain ⟨Y,hy,rfl⟩ := (all D _).mp hv
    let I := ι Y
    obtainₛ y,cut := ⟪s ∈ A' | ∃ x ∈ I, entry_sat_l(x,s,L)⟫
    refine ⟨y,fun s => (cut s).trans ⟨And.right,fun h =>
      ⟨Prefix.fiber_member Z ord step reg gen va gb hy ((relate _ hy s).mp h),h⟩⟩⟩
  case unique =>
    exact fun _ _ u v h k => (ez).1.eq_of_same_members u v (fun s => (h s).trans (k s).symm)
  case bound =>
    intro v y hv h
    obtain ⟨Y,hy,rfl⟩ := (all D _).mp hv
    exact (ro.1 _).mpr (section_open Z ord step big reg gen va vt gb oa hy
      (fun s => (h s).trans (relate _ hy s)))
  refine ⟨G,fg,?_⟩
  intro Y hy y
  refine (facts (ι Y) y).trans ?_
  exact ⟨fun h s => (h.2 s).trans (relate _ hy s),fun h =>
    ⟨(member).mpr hy,fun s => (h s).trans (relate _ hy s).symm⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
