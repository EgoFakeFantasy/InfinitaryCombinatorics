import Formalizations.UniversalNull.OrbitReverse
import Formalizations.UniversalNull.FaCohen
import Formalizations.UniversalNull.FaFirst

/-! Enlargement of the common base at the first cut. Both relative state conditions follow without assuming a relative price for the first cut over its own fixed algebra. -/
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
open Forest Insertion Samples
open Support
variable (alg : BooleanZF.Cba_d pairs B W z) (act : Action_d pairs B W G A)
    (part : PositivePart_d M B W z C S) (fixedPart : PositivePart_d M A W z D V)
    (pr : Projection_d pairs C S D V f)
    (read : ∀ p i, ent p i f ↔ M.mem p C ∧ Ceiling_d M W A p i)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "baseGen" => projected M D V f Ξ
local_alias "alive" => Accepted M f baseGen
variable (fnG : fn N w G) (ontoG : ∀ g, M.mem g G → ∃ n, M.mem n w ∧ ent n g N)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
    (pg : Projection_d pairs U T C S l) (comp : Composite_d M l f g)
    (hb : M.mem b C) (top : ∀ x, M.mem x C → ent x b S)
    (paid : Fa_d pairs w C S b U T l)
    (flat : Grid_d M U T C S g f X R)
    (ph : Projection_d pairs X R C S h)
    (snd : ∀ x p, ent x p h ↔ M.mem x X ∧ ∃ u, KPair_d M x u p)

include hw alg act part fixedPart pr read ou right hc high pg comp hb top paid flat ph snd in
theoremₛ change_base (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (count : card G w) (pj : Projection_d pairs X R U T j)
    (fst : ∀ x u, ent x u j ↔ M.mem x X ∧ ∃ p, KPair_d M x u p) :
    Fa_d pairs w U T c X R j ∧ Fa_d pairs w C S b X R h := by
  obtain_dep ⟨g₀,hg₀,_⟩ := act.2.1 _ ((part.1 _).mp hb).1
  obtain_dep ⟨i,inj⟩ := count
  obtain_dep ⟨N,fnG,ret⟩ := ZF.injection_retract_l pairs zf inj (fun _ h => h) hg₀
  have sur k (hk : M.mem k G) : ∃ n, M.mem n w ∧ ent n k N := by
    obtain_dep ⟨n,hn,kn⟩ := inj.1.2.2 _ hk
    exact ⟨n,hn,ret _ _ kn⟩
  have oc := part_order Z alg (fun _ h => h) part
  refine ⟨fa_first Z flat enum onto ou oc right pr hc high pj fst ?_,
    orbit_reverse Z hw alg act part fixedPart pr read fnG sur ou right pg comp hb top paid
      flat ph snd enum onto⟩
  intro Y J H rev pb last
  exact orbit_grid Z hw alg act part fixedPart pr read fnG sur ou right hc high pg comp
    rev pb last enum onto

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ChangeBase_d / changeBase_m () bound in M using I₀ :=
  ⟪∀ w B W z G A C S D V f, Formula.satisfies_isOmega_iff(w) →
    BooleanZF.cba_sat_l(B,W,z) → action_sat_l(B,W,G,A) →
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) →
    positivePart_sat_l(B,W,z,C,S) → positivePart_sat_l(A,W,z,D,V) →
    Insertion.projection_sat_l(C,S,D,V,f) →
    (∀ p i, entry_sat_l(p,i,f) ↔ p ∈ C ∧ ceiling_sat_l(W,A,p,i)) →
    ∀ U T c g l b, cond_order_sat_l(U,T,U) → Insertion.projection_sat_l(U,T,D,V,g) →
    c ∈ U → (∀ u ∈ U, entry_sat_l(u,c,T)) → Insertion.projection_sat_l(U,T,C,S,l) →
    composite_sat_l(l,f,g) → b ∈ C → (∀ p ∈ C, entry_sat_l(p,b,S)) → fa_sat_l(w,C,S,b,U,T,l) →
    ∀ X R h j, grid_sat_l(U,T,C,S,g,f,X,R) → Insertion.projection_sat_l(X,R,C,S,h) →
    (∀ x p, entry_sat_l(x,p,h) ↔ x ∈ X ∧ ∃ u, kpair_sat_l(x,u,p)) →
    Insertion.projection_sat_l(X,R,U,T,j) →
    (∀ x u, entry_sat_l(x,u,j) ↔ x ∈ X ∧ ∃ p, kpair_sat_l(x,u,p)) →
    fa_sat_l(w,U,T,c,X,R,j) ∧ fa_sat_l(w,C,S,b,X,R,h)⟫

def changeBase : Sentence := ⟨changeBase_m,changeBase_m_freeClosed⟩

theoremₛ derives_changeBase : Derives ZFC changeBase := by
  apply Values.derive_on_countable_grounds
  intro N Z' enum onto η
  apply (changeBase_sat_l (kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l Z')))) Z'.1 (ZFC.models_zf_l Z') η).mpr
  intro w B W z G A C S D V f hw alg act count part fixedPart pr read U T c g l b
    ou right hc high pg comp hb top paid X R h j flat ph snd pj fst
  exact change_base Z' hw alg act part fixedPart pr read ou right hc high pg comp hb top
    paid flat ph snd enum onto count pj fst

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
