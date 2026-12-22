import Formalizations.UniversalNull.MoveSide
import Formalizations.UniversalNull.DiagonalLift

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
open Forest Insertion
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)


variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate IdleFibre_d / idleFibre_m (P B R b A T H) in M using I₀ :=
  ⟪∃ l d, Formula.satisfies_isFunctionFromTo_iff(l,P,P) ∧ (∀ x y, entry_sat_l(x,y,l) ↔ x ∈ P ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    check_sat_l(b,l,d) ∧ namedSpatial_sat_l(B,R,A,T,d,H)⟫

theoremₛ admissible_id (ff : fn l P P) (id : ∀ x y, ent x y l ↔ M.mem x P ∧ x = y) :
    Admissible_d pairs w P l l := by
  have unif : RandomInput.Uniform_d M w l := by
    intro n hn
    refine ⟨n,hn,?_⟩
    intro x y u v xy uv h
    exact ((id x y).mp xy).2 ▸ ((id u v).mp uv).2 ▸ h
  have small : SmallPre_d pairs w P l := by
    intro i hi
    refine ⟨i,hi,?_⟩
    intro X Y cl pre tx
    have eq := Z.1.eq_of_same_members Y X (fun x => (pre x).trans
      ⟨fun ⟨_,y,hy,xy⟩ => ((id _ _).mp xy).2.symm ▸ hy,fun h =>
        ⟨cl.1 x h,x,h,(id x x).mpr ⟨cl.1 x h,rfl⟩⟩⟩)
    exact eq.symm ▸ tx
  refine ⟨⟨ff,ff,?_,unif,unif⟩,small,small⟩
  intro x y
  rw [id x y,id y x]
  exact ⟨fun ⟨h,e⟩ => ⟨e ▸ h,e.symm⟩,fun ⟨h,e⟩ => ⟨e ▸ h,e.symm⟩⟩

include Z hw py enum onto ord top names in
theoremₛ idle_fibre (hb : M.mem b B) :
    ∃ H, IdleFibre_d pairs P B R b A T H ∧ FibreAut_d M B R A T H := by
  obtain_dep ⟨l,aut,read⟩ := aut_id_l zf P P P
  have id x y : ent x y l ↔ M.mem x P ∧ x = y :=
    (read x y).trans (and_congr Iff.rfl eq_comm)
  have adm := admissible_id Z (w := w) (aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1 id
  obtain_dep ⟨d,H,c,_,sp⟩ := spatial_name Z enum onto ord top names hw py adm hb
  exact ⟨H,⟨l,d,(aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1,id,c,sp⟩,spatial_motion Z enum onto ord names sp⟩

include hw py enum onto ord top names pool step reg in
theoremₛ idle_majority (idle : IdleFibre_d pairs P B R b A T H)
    (aut : Aut_d M B R B g) (fix : ent b b g)
    (diag : Diagonal_d pairs B R C g H D V h)
    (cu : Clopen_d M w P U) (fy : ent Y Y h) (pq : ent p q g) :
    MajorityWitness_d M B R b w Y U p ↔ MajorityWitness_d M B R b w Y U q := by
  obtain_dep ⟨l,d,ff,id,cf,named⟩ := idle
  have pre : Pre_d M P l U U := by
    intro x
    exact ⟨fun h => ⟨cu.1 x h,x,h,(id x x).mpr ⟨cu.1 x h,rfl⟩⟩,
      fun ⟨_,y,hy,xy⟩ => ((id x y).mp xy).2.symm ▸ hy⟩
  have tail : TailMap_d M w U l := by
    intro n hn
    refine ⟨n,hn,?_⟩
    intro x _ y _ agree a c xa yc
    exact ((id x a).mp xa).2 ▸ ((id y c).mp yc).2 ▸ agree
  have law := (diag.2.2 _ _).mp fy
  exact witness_moves Z enum onto hw py ord top names pool step reg aut fix
    (admissible_id Z ff id) cf named cu pre tail tail law.1 law.2.2 pq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
